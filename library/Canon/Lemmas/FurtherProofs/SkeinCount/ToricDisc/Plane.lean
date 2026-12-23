/-
Four-chains of the toric brane with every linking number with the disc.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainCycle
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve

/-!
# Linking numbers of the disc on the toric brane

The complex plane `z = 0` misses the toric brane and meets the disc once.  So for each integer the
brane has a four-chain with this linking number with the disc.

## Main result

* `SkeinCount.ToricDisc.exists_chain`.
-/

open Canon.Models.CayleyDisc Filter Set SkeinsOnBranes SkeinsOnBranes.Flat
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount.ToricDisc

/-- The half-space without its edge. -/
def openHalf : TopologicalSpace.Opens (EuclideanHalfSpace 4) :=
  ⟨{v | 0 < v.1 0}, isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val)⟩

/-- The open half-space has no boundary. -/
theorem boundary_openHalf : (𝓡∂ 4).boundary openHalf = ∅ := by
  have h := isBoundary_edge.restrictOpens (U := ⊥) (V := openHalf) (f := fun x => x.2.elim)
    (fun x => x.2.elim) fun x hx => (hx.ne' (congrFun (edgeLinear_apply x) 0)).elim
  rw [← h.2.2.1]
  exact range_eq_empty_iff.2 ⟨fun x => x.2⟩

/-- The complex plane `z = 0`, with the logarithm of the first coordinate. -/
def planeFormula (v : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ × ℂ :=
  (0, Real.log (v 0) + v 1 * Complex.I, v 2 + v 3 * Complex.I)

/-- The plane, as a map of the open half-space. -/
def plane (v : openHalf) : ℂ × ℂ × ℂ := planeFormula v.1.1

/-- The derivative of the plane. -/
theorem hasFDerivAt_planeFormula {v : EuclideanSpace ℝ (Fin 4)} (hv : v 0 ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ × ℂ, HasFDerivAt planeFormula L v ∧
      ∀ u, L u = (0, (v 0)⁻¹ * u 0 + u 1 * Complex.I, u 2 + u 3 * Complex.I) := by
  have hp : ∀ k : Fin 4, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => v k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) v := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hr : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℝ) (f' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ),
      HasFDerivAt f f' v → HasFDerivAt (fun v => (f v : ℂ)) (Complex.ofRealCLM.comp f') v :=
    fun f f' h => Complex.ofRealCLM.hasFDerivAt.comp v h
  refine ⟨_, (hasFDerivAt_const (0 : ℂ) v).prodMk (((hr _ _ ((hp 0).log hv)).add
    ((hr _ _ (hp 1)).mul_const Complex.I)).prodMk
      ((hr _ _ (hp 2)).add ((hr _ _ (hp 3)).mul_const Complex.I))), fun u => ?_⟩
  simp [mul_comm]

/-- The formula of the plane is smooth for `v₀ ≠ 0`. -/
theorem contDiffAt_planeFormula {v : EuclideanSpace ℝ (Fin 4)} (hv : v 0 ≠ 0) :
    ContDiffAt ℝ ∞ planeFormula v := by
  have hp : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) => v k) v := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hr : ∀ f : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiffAt ℝ ∞ f v →
      ContDiffAt ℝ ∞ (fun v => (f v : ℂ)) v := fun f h =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp v h
  exact contDiffAt_const.prodMk (((hr _ ((hp 0).log hv)).add ((hr _ (hp 1)).mul
    contDiffAt_const)).prodMk ((hr _ (hp 2)).add ((hr _ (hp 3)).mul contDiffAt_const)))

/-- The plane is smooth. -/
theorem contMDiff_plane : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ plane := fun v =>
  (contDiffAt_planeFormula v.2.ne').contMDiffAt.comp v
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 4)).comp contMDiff_subtype_val v)

/-- The plane is proper. -/
theorem isProperMap_plane : IsProperMap plane := by
  refine isProperMap_iff_ultrafilter_of_t2.2 ⟨contMDiff_plane.continuous, fun 𝒰 b hb => ?_⟩
  let G : ℂ × ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun b =>
    !₂[Real.exp b.2.1.re, b.2.1.im, b.2.2.re, b.2.2.im]
  have hG : Continuous G := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have h : ∀ v, G (plane v) = v.1.1 := fun v => by
    ext k
    fin_cases k <;> simp [G, plane, planeFormula, Real.exp_log v.2]
  let s : openHalf := ⟨⟨G b, (Real.exp_pos _).le⟩, Real.exp_pos _⟩
  refine ⟨s, ?_⟩
  have hφ : Topology.IsInducing fun v : openHalf => v.1.1 :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hφ.nhds_eq_comap]
  exact tendsto_iff_comap.1 (((hG.tendsto b).comp hb).congr h)

/-- The plane misses the brane. -/
theorem plane_notMem_range (v : openHalf) : plane v ∉ range torus := by
  rintro ⟨m, hm⟩
  have h0 := mem_thickening_punctured.1 m.2
  have h1 : horizontal m.1 / ‖horizontal m.1‖ * √(1 + ‖level m.1‖ ^ 2) = 0 := congrArg Prod.fst hm
  refine mul_ne_zero (div_ne_zero h0 ?_) ?_ h1
  · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  · exact Complex.ofReal_ne_zero.2 (by positivity)

/-- The point where the plane meets the disc. -/
def hit : openHalf := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [openHalf]⟩

/-- The disc meets the plane in one point. -/
theorem eq_hit {p : Surface} {v : openHalf} (h : disc p = plane v) : p = Disc.middle ∧ v = hit := by
  have h1 : (Real.log (v.1.1 0) : ℂ) + v.1.1 1 * Complex.I = 0 :=
    congrArg (fun b => b.2.1) h.symm
  have h2 : (v.1.1 2 : ℂ) + v.1.1 3 * Complex.I = 0 := congrArg (fun b => b.2.2) h.symm
  have h3 : Real.log (v.1.1 0) = 0 := by simpa using congrArg Complex.re h1
  have h4 : v.1.1 1 = 0 := by simpa using congrArg Complex.im h1
  have h5 : v.1.1 2 = 0 := by simpa using congrArg Complex.re h2
  have h6 : v.1.1 3 = 0 := by simpa using congrArg Complex.im h2
  have h7 : v.1.1 0 = 1 := by
    rw [← Real.exp_log v.2, h3, Real.exp_zero]
  refine ⟨val_injective (congrArg Prod.fst h), Subtype.ext (Subtype.ext ?_)⟩
  ext k
  fin_cases k <;> simp [hit, h4, h5, h6, h7]

/-- The middle of the disc lies on the plane. -/
theorem disc_middle : disc Disc.middle = plane hit := by
  simp [disc, plane, planeFormula, hit, Disc.val_middle]

/-- The tangent spaces of the disc and of the plane where they meet. -/
theorem sumDeriv_eq (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) disc plane Disc.middle hit x =
      (velocity Disc.middle x.1, (x.2 0 : ℂ) + x.2 1 * Complex.I, x.2 2 + x.2 3 * Complex.I) := by
  obtain ⟨L, hL, h⟩ := hasFDerivAt_planeFormula hit.2.ne'
  have h1 : (show ℂ × ℂ × ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) disc Disc.middle x.1) =
      (velocity Disc.middle x.1, 0, 0) := mfderiv_disc Disc.middle x.1
  have h2 : (show ℂ × ℂ × ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) plane hit x.2) = L x.2 :=
    DFunLike.congr_fun (hasMFDerivAt_wall hL).mfderiv x.2
  have h3 : hit.1.1 0 = 1 := by simp [hit]
  refine (Manifold.sumDeriv_apply _ _ _ _ _ _).trans ?_
  rw [h1, h2, h, h3]
  simp

/-- The disc is transverse to the plane. -/
theorem bijective_sumDeriv : Function.Bijective
    (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) disc plane Disc.middle hit) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (ℂ × ℂ × ℂ) := by simp [Module.finrank_prod, Complex.finrank_real_complex]
  have h2 : Function.Injective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) disc plane Disc.middle hit) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [sumDeriv_eq] at hx
    refine Prod.ext (eq_zero_of_velocity_eq_zero (congrArg Prod.fst hx)) ?_
    have h5 : (x.2 0 : ℂ) + x.2 1 * Complex.I = 0 := congrArg (fun b => b.2.1) hx
    have h6 : (x.2 2 : ℂ) + x.2 3 * Complex.I = 0 := congrArg (fun b => b.2.2) hx
    ext k
    fin_cases k
    · simpa using congrArg Complex.re h5
    · simpa using congrArg Complex.im h5
    · simpa using congrArg Complex.re h6
    · simpa using congrArg Complex.im h6
  exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 h2⟩

/-- The plane meets the disc once. -/
theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡∂ 4) openHalf,
    Manifold.intersectionNumber (BorderedRiemannSurface.orientation Surface) o
      (almostComplexOrientation (isAlmostComplexStructure_acs 0)) disc plane = 1 := by
  let o : Manifold.Orientation (𝓡∂ 4) openHalf := halfOrientation.restrictOpens openHalf
  have h1 := Manifold.intersectionNumber_eq_single (BorderedRiemannSurface.orientation Surface) o
    (almostComplexOrientation (isAlmostComplexStructure_acs 0)) Disc.middle hit fun _ _ => eq_hit
  have h2 := Manifold.intersectionSign_ne_zero_iff
    (oA := BorderedRiemannSurface.orientation Surface) (oB := o)
    (oN := almostComplexOrientation (isAlmostComplexStructure_acs 0)) |>.2
      ⟨disc_middle, bijective_sumDeriv⟩
  rcases Manifold.intersectionSign_mem (BorderedRiemannSurface.orientation Surface) o
    (almostComplexOrientation (isAlmostComplexStructure_acs 0)) disc plane Disc.middle hit
    with h | h | h
  · exact ⟨o, h1.trans h⟩
  · refine ⟨-o, (Manifold.intersectionNumber_neg_right _ _ _ _ _).trans ?_⟩
    rw [h1, h, neg_neg]
  · exact absurd h h2

/-- Adding the plane to a four-chain adds its intersection number to the linking number. -/
theorem exists_addCycle {C : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _)}
    (h : C.IsTransverse disc) (o : Manifold.Orientation (𝓡∂ 4) openHalf) :
    ∃ C' : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _),
      C'.IsTransverse disc ∧ C'.linkingNumber (isAlmostComplexStructure_acs 0) disc =
        C.linkingNumber (isAlmostComplexStructure_acs 0) disc +
          Manifold.intersectionNumber (BorderedRiemannSurface.orientation Surface) o
            (almostComplexOrientation (isAlmostComplexStructure_acs 0)) disc plane := by
  have hL := isLagrangianEmbedding_brane isTube_punctured
  obtain ⟨s, hs, -⟩ := h.exists_linkingNumber_eq_sum (isAlmostComplexStructure_acs 0)
    isTamed_acs_zero hL fun p _ => (isHolomorphic_bareDisc 0).2 p
  refine ⟨C.addCycle boundary_openHalf o contMDiff_plane isProperMap_plane plane_notMem_range,
    h.addCycle _ _ _ _ fun p _ w hw => ?_,
    FourChain.linkingNumber_addCycle _ _ _ _ _ (s.finite_toSet.subset fun x hx => ?_)
      ((finite_singleton (Disc.middle, hit)).subset fun x hx => ?_)⟩
  · obtain ⟨rfl, rfl⟩ := eq_hit hw
    exact bijective_sumDeriv.2
  · refine (hs x).2 ⟨?_, (Manifold.intersectionSign_ne_zero_iff.1 hx).1⟩
    by_contra hp
    exact hx (h.intersectionSign_eq_zero hL.1.isEmbedding hL.1.injective_mfderiv _ _
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x.1 |>.resolve_left hp) x.2)
  · exact Prod.ext_iff.2 (eq_hit (Manifold.intersectionSign_ne_zero_iff.1 hx).1)

/-- **The toric brane has four-chains with all linking numbers with the disc.** -/
theorem exists_chain (n : ℤ) :
    ∃ C : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _),
      C.IsTransverse disc ∧ C.linkingNumber (isAlmostComplexStructure_acs 0) disc = n := by
  obtain ⟨o, ho⟩ := exists_orientation
  induction n with
  | zero => exact ⟨chain, isTransverse_disc, linkingNumber_disc⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨C', hC', h'⟩ := exists_addCycle hC o
    exact ⟨C', hC', by rw [h', h, ho]⟩
  | pred n ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨C', hC', h'⟩ := exists_addCycle hC (-o)
    refine ⟨C', hC', h'.trans ?_⟩
    rw [h, Manifold.intersectionNumber_neg_right, ho]
    ring

end SkeinCount.ToricDisc
