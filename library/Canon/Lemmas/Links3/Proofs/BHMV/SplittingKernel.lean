/-
The kernel of the pairing of a Heegaard splitting is the radical of the standard handlebody.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingOddOrder
import Canon.Bridge.Proofs.Export.TQFT.SplittingStandard
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Canon.Lemmas.Skein.Bracket.Free

/-!
# The kernel of a Heegaard splitting

The first handlebody of a Heegaard splitting of the three-sphere is carried onto the standard
handlebody of its genus by a chart of the sphere that compresses heights.  Compressing the heights
is a motion inside the standard handlebody, so a skein which pairs to zero with the second
handlebody also pairs to zero with every link of space off the standard handlebody.

## Main results

* `Published3.Links.unionMap_compress`: compression does not change pairings.
* `Published3.Links.mem_pairingRadical_of_hopfPairing_eq_zero`: the kernel lies in the radical.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Published3.Links

open Canon Canon.BHMVPlanar Canon.HandlebodyProfile Skein.OtherBridge

variable {g : ℕ}

/-- The factor by which the distance from the middle height is compressed at time `s`. -/
def compressFactor (g : ℕ) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.smoothTransition s + Real.smoothTransition s * √(profile g q)

/-- Compression of the heights towards the middle height at time `s`. -/
def compress (g : ℕ) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, 1 / 2 + (q 2 - 1 / 2) * compressFactor g s q]

/-- The inverse of the compression. -/
def uncompress (g : ℕ) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, 1 / 2 + (q 2 - 1 / 2) / compressFactor g s q]

/-- The factor is positive over the handlebody. -/
theorem compressFactor_pos {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < profile g q) :
    0 < compressFactor g s q := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have h2 := Real.sqrt_pos.2 hq
  simp only [compressFactor]
  rcases h1.lt_or_eq with h | h
  · nlinarith
  · rw [h]; linarith

/-- The factor is at most one. -/
theorem compressFactor_le_one {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    compressFactor g s q ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg s
  have hglue : ∀ t, expNegInvGlue t ≤ 1 := fun t => by
    unfold expNegInvGlue
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
  have h1 : √(profile g q) ≤ 1 := Real.sqrt_le_one.2 ((profile_le_edge g q).trans (hglue _))
  simp only [compressFactor]
  nlinarith

/-- The factor depends on the horizontal coordinates alone. -/
theorem compressFactor_congr {s : ℝ} {q q' : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = q' 0)
    (h1 : q 1 = q' 1) : compressFactor g s q = compressFactor g s q' := by
  rw [compressFactor, compressFactor, profile_congr h0 h1]

/-- Compression keeps the standard handlebody. -/
theorem compress_mem {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ standardHandlebodyUnion [g]) : compress g s q ∈ standardHandlebodyUnion [g] := by
  obtain ⟨hp, h0, h1⟩ := mem_handlebody.1 hq
  have hc := compressFactor_pos (s := s) hp
  have hc' := compressFactor_le_one (g := g) (s := s) (q := q)
  refine mem_handlebody.2 ⟨?_, ?_, ?_⟩
  · rwa [profile_congr (q' := q) (by simp [compress]) (by simp [compress])]
  · simp only [compress]
    show 0 < 1 / 2 + (q 2 - 1 / 2) * compressFactor g s q
    nlinarith
  · simp only [compress]
    show 1 / 2 + (q 2 - 1 / 2) * compressFactor g s q < 1
    nlinarith

/-- Uncompressing undoes compression over the handlebody. -/
theorem uncompress_compress {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < profile g q) :
    uncompress g s (compress g s q) = q := by
  have hc := (compressFactor_pos (s := s) hq).ne'
  have e : compressFactor g s (compress g s q) = compressFactor g s q :=
    compressFactor_congr (by simp [compress]) (by simp [compress])
  ext i
  fin_cases i
  · simp [uncompress, compress]
  · simp [uncompress, compress]
  · show 1 / 2 + ((compress g s q) 2 - 1 / 2) / compressFactor g s (compress g s q) = q 2
    rw [e]
    show 1 / 2 + (1 / 2 + (q 2 - 1 / 2) * compressFactor g s q - 1 / 2) / compressFactor g s q = q 2
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hc]
    ring

/-- The factor is smooth over the handlebody. -/
theorem contDiffAt_compressFactor {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < profile g q) :
    ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => compressFactor g p.1 p.2) (s, q) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.smoothTransition p.1)
      (s, q) := Real.smoothTransition.contDiff.contDiffAt.comp (s, q) contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => √(profile g p.2)) (s, q) :=
    ((contDiff_profile g).contDiffAt.comp (s, q) contDiffAt_snd).sqrt hq.ne'
  exact (contDiffAt_const.sub h1).add (h1.mul h2)

/-- Compression is smooth over the handlebody. -/
theorem contDiffAt_compress {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < profile g q) :
    ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => compress g p.1 p.2) (s, q) := by
  have hcoord : ∀ i : Fin 3, ContDiffAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i) (s, q) :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  refine contDiffAt_piLp _ |>.2 fun i => ?_
  fin_cases i
  · simpa [compress] using hcoord 0
  · simpa [compress] using hcoord 1
  · exact contDiffAt_const.add
      (((hcoord 2).sub contDiffAt_const).mul (contDiffAt_compressFactor hq))

/-- Uncompressing is smooth over the handlebody. -/
theorem contDiffAt_uncompress {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 < profile g q) :
    ContDiffAt ℝ ∞ (uncompress g s) q := by
  have hcoord : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) q :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (compressFactor g s) q :=
    (contDiffAt_compressFactor (s := s) hq).comp q (contDiffAt_const.prodMk contDiffAt_id)
  refine contDiffAt_piLp _ |>.2 fun i => ?_
  fin_cases i
  · simpa [uncompress] using hcoord 0
  · simpa [uncompress] using hcoord 1
  · exact contDiffAt_const.add
      (((hcoord 2).sub contDiffAt_const).div hf (compressFactor_pos hq).ne')

/-- The compression of the handlebody as a family of maps. -/
theorem contMDiff_compress (g : ℕ) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × standardHandlebodyUnion [g] => compress g p.1 p.2 := fun p => by
  have h : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => compress g p.1 p.2) (p.1, p.2) := by
    have := (contDiffAt_compress (s := p.1) (mem_handlebody.1 p.2.2).1).contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact this
  exact ContMDiffAt.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => compress g p.1 p.2)
    (f := fun p : ℝ × standardHandlebodyUnion [g] => (p.1, (p.2 : EuclideanSpace ℝ (Fin 3)))) p h
    (contMDiffAt_fst.prodMk
      ((contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g])).contMDiffAt.comp p
        contMDiffAt_snd))

/-- Each compression of the handlebody is injective. -/
theorem injective_compress (g : ℕ) (s : ℝ) :
    Injective fun q : standardHandlebodyUnion [g] => compress g s q := fun a b h =>
  Subtype.ext (by
    rw [← uncompress_compress (s := s) (mem_handlebody.1 a.2).1,
      ← uncompress_compress (s := s) (mem_handlebody.1 b.2).1]
    exact congrArg _ h)

/-- Each compression of the handlebody is an immersion. -/
theorem injective_mfderiv_compress (g : ℕ) (s : ℝ) (q : standardHandlebodyUnion [g]) :
    Injective (mfderiv (𝓡 3) (𝓡 3)
      (fun q : standardHandlebodyUnion [g] => compress g s q) q) := by
  have hv := (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv q
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ fun q : standardHandlebodyUnion [g] => compress g s q :=
    (contMDiff_compress g).comp (contMDiff_const.prodMk contMDiff_id)
  have hp := (mem_handlebody.1 (compress_mem (s := s) q.2)).1
  have e := mfderiv_comp q ((contDiffAt_uncompress (s := s) hp).contMDiffAt.mdifferentiableAt
    (by simp)) (hc.mdifferentiableAt (by simp))
  rw [show uncompress g s ∘ (fun q : standardHandlebodyUnion [g] => compress g s q) = Subtype.val
    from funext fun q => uncompress_compress (mem_handlebody.1 q.2).1] at e
  intro a b hab
  exact hv ((DFunLike.congr_fun e a).trans ((congrArg _ hab).trans (DFunLike.congr_fun e b).symm))

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A skein of the standard handlebody pairs with a link outside as its compression does. -/
theorem unionMap_compress {m : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)}
    (hm : ContMDiff (𝓡 3) (𝓡 3) ∞ m) (hmi : Injective m)
    (hmo : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3) m)
    (hmc : ∀ q, m q = compress g 1 q) (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3))))
    (hK' : Disjoint K.image (range m))
    (x : Canon.SkeinModule (standardHandlebodyOrientation [g]) R A) :
    Canon.SkeinModule.unionMap R A hm hmi hmo K hK' x =
      Canon.SkeinModule.unionMap R A
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) K hK
        x := by
  refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext fun L => ?_) x
  simp only [Canon.SkeinModule.unionMap_mk]
  refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic (.symm _ _ ?_)
  have hid : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p) := fun p => by
    rw [mfderiv_id]; exact injective_id
  have h0 : (fun q : standardHandlebodyUnion [g] => compress g 0 q) = Subtype.val :=
    funext fun q => by
      ext i
      fin_cases i <;> simp [compress, compressFactor]
  have hd : Disjoint (L.map (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv).image
      K.image := L.disjoint_image_map _ _ _ hK
  have hd' : Disjoint (L.map hm hmi hmo.injective_mfderiv).image K.image :=
    L.disjoint_image_map _ _ _ hK'
  have key := L.isIsotopic_union_families K
    (g := fun s (q : standardHandlebodyUnion [g]) => compress g s q) (g' := fun _ => id)
    (contMDiff_compress g) contMDiff_snd (injective_compress g) (fun _ => injective_id)
    (injective_mfderiv_compress g) (fun _ => hid) (fun s => by
      rw [image_id, disjoint_left]
      rintro _ ⟨q, -, rfl⟩ hq
      exact disjoint_left.1 hK hq ⟨⟨_, compress_mem q.2⟩, rfl⟩)
    (f₀ := Subtype.val) (f₁ := m) (f₀' := id) (f₁' := id) h0 (funext fun q => (hmc q).symm) rfl rfl
    (hf₀ := contMDiff_subtype_val) (hi₀ := Subtype.val_injective)
    (hd₀ := (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv)
    (hf₁ := hm) (hi₁ := hmi) (hd₁ := hmo.injective_mfderiv)
    (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
    (hf₁' := contMDiff_id) (hi₁' := injective_id) (hd₁' := hid)
    (by simpa only [Canon.FramedLink.map_id_eq] using hd)
    (by simpa only [Canon.FramedLink.map_id_eq] using hd')
  simp only [Canon.FramedLink.map_id_eq] at key
  exact key

/-- The doubling of heights, which carries the heights between zero and one to those between
minus one and one. -/
def stretch : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 1, 2 * p 2 - 1]
  invFun p := !₂[p 0, p 1, (p 2 + 1) / 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp; ring
  contMDiff_toFun := by
    refine ContDiff.contMDiff (contDiff_piLp _ |>.2 fun i => ?_)
    have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    fin_cases i
    exacts [h 0, h 1, (contDiff_const.mul (h 2)).sub contDiff_const]
  contMDiff_invFun := by
    refine ContDiff.contMDiff (contDiff_piLp _ |>.2 fun i => ?_)
    have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    fin_cases i
    exacts [h 0, h 1, ((h 2).add contDiff_const).div_const _]

/-- The doubled heights. -/
theorem stretch_apply (p : EuclideanSpace ℝ (Fin 3)) : stretch p = !₂[p 0, p 1, 2 * p 2 - 1] := rfl

/-- Doubling the heights keeps the orientation of space. -/
theorem isOrientationPreserving_stretch :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) stretch := fun p => by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (Matrix.diagonal ![(1 : ℝ), 1, 2]))
  have hD : ∀ q, stretch q = D q - EuclideanSpace.single 2 1 := fun q => by
    ext i
    fin_cases i <;> simp [D, stretch_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hder : HasFDerivAt stretch D p := by
    rw [show ⇑stretch = fun q => D q - EuclideanSpace.single 2 1 from funext hD]
    exact D.hasFDerivAt.sub_const _
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) stretch p).toLinearMap
    ((standardOrientation 3).orient _) ((standardOrientation 3).orient _)
  rw [show differential (𝓡 3) (𝓡 3) stretch p = D from mfderiv_eq_fderiv.trans hder.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  show 0 < LinearMap.det D.toLinearMap
  simp [D, LinearMap.coe_toContinuousLinearMap, Matrix.toLpLin_eq_toLin,
    LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Doubling the heights after full compression is unsqueezing. -/
theorem stretch_compress (q : EuclideanSpace ℝ (Fin 3)) :
    stretch (compress g 1 q) = unsqueeze g q := by
  ext i
  fin_cases i <;> simp [stretch_apply, compress, compressFactor, unsqueeze]
  ring

/-- The standard handlebody is bounded. -/
theorem isCompact_closure_standardHandlebody (g : ℕ) : IsCompact
    (closure (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) := by
  refine Bornology.IsBounded.isCompact_closure ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := √((3 * g + 2) ^ 2 + 1))).subset fun q hq => ?_
  obtain ⟨hp, h0, h1⟩ := mem_handlebody.1 hq
  have hn := factor_nonneg hp.le none
  simp only [factor] at hn
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_three]
  nlinarith

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} (s : WRT.HeegaardSplitting oF g)

/-- **The kernel lies in the radical.**  Let a chart of the sphere read a diffeomorphism of the
standard handlebody onto the first handlebody of a splitting as unsqueezing.  A skein whose image
pairs to zero with the second handlebody pairs to zero with every link of space outside the
standard handlebody. -/
theorem mem_pairingRadical_of_hopfPairing_eq_zero
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther R A →ₗ[R]
      Skein.SkeinModule s.lowerOrientation R A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk s.lowerOrientation R A V)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    {σ : EuclideanSpace ℝ (Fin 3) → SphereThree}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    (hσ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ) (hσi : Injective σ)
    (hσo : IsOrientationPreserving (standardOrientation 3) s.orientation.toOther σ)
    (hσe : ∀ x, (e x : SphereThree) = σ (unsqueeze g x.1))
    {x : Canon.SkeinModule (standardHandlebodyOrientation [g]) R A}
    (hx : WRT.BHMVSpace.hopfPairing s R A
      (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he x)) = 0) :
    x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) := by
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  refine Export.mem_pairingRadical_of_disjoint_closure fun K hK hKcl => ?_
  -- the chart that compresses heights
  let τ := σ ∘ stretch
  have hτ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ τ := fun p =>
    (stretch.isLocalDiffeomorph p).comp _ _ (hσ _)
  have hτi : Injective τ := hσi.comp stretch.injective
  have hτo : IsOrientationPreserving (standardOrientation 3) s.orientation.toOther τ :=
    hσo.comp isOrientationPreserving_stretch (hσ.mdifferentiable (by simp))
      (stretch.mdifferentiable (by simp))
  let m : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3) := fun q => compress g 1 q
  have hm : ContMDiff (𝓡 3) (𝓡 3) ∞ m :=
    (contMDiff_compress g).comp (contMDiff_const.prodMk contMDiff_id)
  have hmi : Injective m := injective_compress g 1
  have hτm : τ ∘ m = Subtype.val ∘ e := funext fun q => by
    show σ (stretch (compress g 1 q)) = e q
    rw [stretch_compress, hσe]
  have hLe : IsOrientationPreserving (standardHandlebodyOrientation [g]) s.orientation.toOther
      (Subtype.val ∘ e) :=
    s.isOrientationPreserving_val_lower.comp he
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (e.mdifferentiable (by simp))
  have hmo : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3)
      m := fun q => PreservesOrientationAt.of_comp_left (hτo _) (hτm ▸ hLe q)
        (hτ.mdifferentiable (by simp) _) (hm.mdifferentiableAt (by simp))
  have hKm : Disjoint K.image (range m) := hK.mono_right (by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨_, compress_mem q.2⟩, rfl⟩)
  -- the link lies in the second handlebody
  have hup : (K.map hτ.contMDiff hτi hτo.injective_mfderiv).image ⊆ s.upper := by
    rw [Canon.FramedLink.image_map]
    rintro _ ⟨k, hk, rfl⟩
    by_contra hn
    have hcl : τ k ∈ closure (s.lower : Set SphereThree) := by
      rw [s.closure_lower]
      exact hn
    have hsub : (s.lower : Set SphereThree) ⊆
        τ '' closure (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun y hy => ⟨m (e.symm ⟨y, hy⟩), subset_closure (compress_mem (e.symm ⟨y, hy⟩).2), by
        have := congrFun hτm (e.symm ⟨y, hy⟩)
        simpa using this⟩
    obtain ⟨u, hu, huk⟩ := closure_minimal hsub
      ((isCompact_closure_standardHandlebody g).image hτ.contMDiff.continuous).isClosed hcl
    exact disjoint_left.1 hKcl hk (hτi huk ▸ hu)
  obtain ⟨K', hK'⟩ := (K.map hτ.contMDiff hτi hτo.injective_mfderiv).exists_map_subtypeVal_eq
    s.upper hup
  obtain ⟨V, hV⟩ := Quotient.exists_rep (linkClass K')
  have hd : ∀ (u : s.lower) (v : s.upper), (u : SphereThree) ≠ v := fun u v h =>
    Set.disjoint_left.1 s.isSplittingCollar.disjoint u.2 (h ▸ v.2)
  have key : (WRT.BHMVSpace.hopfPairing s R A (ΦL (Canon.SkeinModule.map R A e.contMDiff
      e.injective he x))) (Skein.SkeinModule.mk s.upperOrientation R A V) =
      ΦS (Canon.SkeinModule.map R A hτ.contMDiff hτi hτo
        (Canon.SkeinModule.unionMap R A hm hmi hmo K hKm x)) := by
    refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext
      (g := ((WRT.BHMVSpace.hopfPairing s R A).flip
        (Skein.SkeinModule.mk s.upperOrientation R A V)).comp
        (ΦL.comp (Canon.SkeinModule.map R A e.contMDiff e.injective he)))
      (h := ΦS.comp ((Canon.SkeinModule.map R A hτ.contMDiff hτi hτo).comp
        (Canon.SkeinModule.unionMap R A hm hmi hmo K hKm))) fun L => ?_) x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Canon.SkeinModule.map_mk,
      Canon.SkeinModule.unionMap_mk]
    have hh : Disjoint ((L.map e.contMDiff e.injective he.injective_mfderiv).map
        contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_lower.injective_mfderiv).image
        (K'.map contMDiff_subtype_val Subtype.val_injective
          s.isOrientationPreserving_val_upper.injective_mfderiv).image := by
      simp only [Canon.FramedLink.image_map]
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
      exact hd u v hv.symm
    rw [Export.hopfPairing_thicken s ΦL hΦL ΦS hΦS _ K' V hV.symm hh]
    refine congrArg ΦS (congrArg _ ?_)
    have hdm : Disjoint ((L.map hm hmi hmo.injective_mfderiv).map hτ.contMDiff hτi
        hτo.injective_mfderiv).image (K.map hτ.contMDiff hτi hτo.injective_mfderiv).image := by
      simp only [Canon.FramedLink.image_map]
      exact disjoint_image_of_injective hτi ((hKm.mono_right (image_subset_range _ _)).symm)
    rw [Canon.FramedLink.map_union_eq _ _ _ hτ.contMDiff hτi hτo.injective_mfderiv hdm]
    refine Canon.FramedLink.union_congr ?_ (hK' _ _) _ _
    rw [Canon.FramedLink.map_map (hgf := hτ.contMDiff.comp hm) (hgfinj := hτi.comp hmi)
        (hgfimm := injective_mfderiv_comp hτ.contMDiff hm hτo.injective_mfderiv
          hmo.injective_mfderiv),
      Canon.FramedLink.map_map (hgf := contMDiff_subtype_val.comp e.contMDiff)
        (hgfinj := Subtype.val_injective.comp e.injective) (hgfimm := hLe.injective_mfderiv)]
    exact Canon.FramedLink.map_congr _ hτm.symm
  rw [hx, LinearMap.zero_apply] at key
  rw [← unionMap_compress hm hmi hmo (fun _ => rfl) K hK hKm]
  -- the skein module of space is spanned by the empty link, which is free in the sphere
  obtain ⟨r, hr⟩ : ∃ r : R, Canon.SkeinModule.unionMap R A hm hmi hmo K hKm x =
      r • Canon.SkeinModule.mk _ R A (Canon.FramedLink.emptyLink _ _) := by
    induction Canon.SkeinModule.unionMap R A hm hmi hmo K hKm x using
      Canon.SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hadd a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨r + t, (add_smul _ _ _).symm⟩
    | hmk r L =>
      obtain ⟨t, ht⟩ := spanSpace R A L
      exact ⟨r * t, by rw [ht, smul_smul]⟩
  obtain ⟨ε, -, -, hε, -⟩ := Skein.SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  rw [hr, map_smul, map_smul, Canon.SkeinModule.map_mk,
    hΦS _ ∅ (linkClass_eq_empty _ rfl)] at key
  have h0 := congrArg ε key
  rw [map_zero, map_smul, hε, smul_eq_mul, mul_one] at h0
  rw [hr, ← h0, zero_smul]

end Published3.Links

end
