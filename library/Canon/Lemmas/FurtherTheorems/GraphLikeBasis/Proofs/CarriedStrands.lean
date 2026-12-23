/-
The classes of 3-manifolds with tangles depend on the strands of the banded points alone.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CylinderAbsorption
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughBands
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackCylinder
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFraming
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RawMaps
import Canon.Lemmas.FurtherNotions.PointAction.WideIntervals
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.WRT.PointStateSpace.Carried

/-!
# Banded points with corresponding strands

A tangle meets the strands of the banded points alone: two banded points may have the same strands
as one with a longer interval.  So a diffeomorphism which carries the strands of one family to those
of another one carries the 3-manifolds with tangles, and their classes.

## Main definitions

* `WRT.BandedPoints.IsStrandMap`: a diffeomorphism carries strands to strands.
* `WRT.PointFilling.carry`: the 3-manifold with a tangle, with its boundary read through it.

## Main statements

* `FurtherTheorems.GraphLikeBasis.exists_carryEquiv`: the classes correspond.
* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.image_diffeomorph`: so do bands along the collar.
* `WRT.PointFilling.turnsBackAt_carry_iff`: so do the turnbacks.
* `WRT.HasUniqueValues.mk_carry`: for a diffeomorphism isotopic to the identity the 3-manifold is
  the same, with the tangle moved.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Function Manifold FurtherNotions.PointAction Set WRT

noncomputable section

namespace WRT

variable {S : ExtendedSurface} {P Q : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

namespace BandedPoints

/-- The images of banded points under a diffeomorphism. -/
def map (P : BandedPoints S) (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    BandedPoints S where
  count := P.count
  interval i := f ∘ P.interval i
  colour := P.colour
  contMDiffOn_interval i := f.contMDiff.comp_contMDiffOn (P.contMDiffOn_interval i)
  mfderivWithin_interval_ne_zero i t ht h := by
    refine P.mfderivWithin_interval_ne_zero i t ht (ContinuousLinearMap.ext fun v =>
      (f.mfderivToContinuousLinearEquiv (by simp) (P.interval i t)).injective ?_)
    have h1 := mfderiv_comp_mfderivWithin t (f.mdifferentiable (by simp) (P.interval i t))
      ((P.contMDiffOn_interval i t ht).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt)
    exact (DFunLike.congr_fun (h1.symm.trans h) v).trans (map_zero _).symm
  interval_injective i j t ht s hs h := P.interval_injective i j t ht s hs (f.injective h)

/-- The diffeomorphism `f` carries banded points onto their images. -/
theorem isCarried_map (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) : P.IsCarried (P.map f) f :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The strands of the banded points `Q` are the images of those of `P` under the diffeomorphism
`f`. -/
structure IsStrandMap (P Q : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) : Prop where
  /-- The image of a strand of `P` is a strand of `Q`. -/
  image : ∀ k, ∃ k', ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable k' t = f (P.cable k t)
  /-- Every strand of `Q` is the image of one of `P`. -/
  surj : ∀ k', ∃ k, ∀ t ∈ Icc (-1 : ℝ) 1, f (P.cable k t) = Q.cable k' t

/-- The strands correspond as soon as those of the single points do. -/
theorem IsStrandMap.of_intervals
    (h : ∀ i N (_ : P.colour i = N) (k : Fin N), ∃ i' N', ∃ (_ : Q.colour i' = N') (k' : Fin N'),
      ∀ t ∈ Icc (-1 : ℝ) 1,
        Q.interval i' (Skein.cableStrand N' k' t) = f (P.interval i (Skein.cableStrand N k t)))
    (h' : ∀ i N (_ : Q.colour i = N) (k : Fin N), ∃ i' N', ∃ (_ : P.colour i' = N') (k' : Fin N'),
      ∀ t ∈ Icc (-1 : ℝ) 1,
        f (P.interval i' (Skein.cableStrand N' k' t)) = Q.interval i (Skein.cableStrand N k t)) :
    P.IsStrandMap Q f := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨i', _, rfl, k', hk⟩ := h _ _ rfl (finSigmaFinEquiv.symm k).2
    obtain ⟨j, hj⟩ := exists_cable_eq Q i' k'
    exact ⟨j, fun t ht => (hj t).trans (hk t ht)⟩
  · obtain ⟨i', _, rfl, k', hk⟩ := h' _ _ rfl (finSigmaFinEquiv.symm k).2
    obtain ⟨j, hj⟩ := exists_cable_eq P i' k'
    exact ⟨j, fun t ht => (congrArg f (hj t)).trans (hk t ht)⟩

/-- The points of the strands correspond. -/
theorem IsStrandMap.apply_mem_cableSet_iff (h : P.IsStrandMap Q f) (x : S.surface.carrier) :
    f x ∈ Q.cableSet ↔ x ∈ P.cableSet := by
  constructor
  · rintro ⟨k', t, ht, hx⟩
    obtain ⟨k, hk⟩ := h.surj k'
    exact ⟨k, t, ht, f.injective ((hk t ht).trans hx)⟩
  · rintro ⟨k, t, ht, rfl⟩
    obtain ⟨k', hk⟩ := h.image k
    exact ⟨k', t, ht, hk t ht⟩

/-- The strands of `Q` are the images of those of `P`, in some order. -/
theorem IsStrandMap.exists_equiv (h : P.IsStrandMap Q f) :
    ∃ π : Fin Q.strandCount ≃ Fin P.strandCount,
      ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, f (P.cable (π k) t) = Q.cable k t := by
  choose g hg using h.surj
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨.ofBijective g ⟨fun k k' hk => (Q.cable_eq_cable h0 h0 ?_).1, fun k => ?_⟩, hg⟩
  · rw [← hg k 0 h0, hk, hg k' 0 h0]
  · obtain ⟨k', hk'⟩ := h.image k
    exact ⟨k', (P.cable_eq_cable h0 h0 (f.injective ((hg k' 0 h0).trans (hk' 0 h0)))).1⟩

/-- The tangles of the images of the strands are those of `Q`. -/
theorem IsStrandMap.isTangle_iff (h : P.IsStrandMap Q f) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X} :
    (P.map f).IsTangle c L ↔ Q.IsTangle c L := by
  have hc : (P.map f).cableSet = Q.cableSet := by
    ext x
    obtain ⟨x, rfl⟩ := f.surjective x
    refine Iff.trans ?_ (h.apply_mem_cableSet_iff x).symm
    exact ⟨fun ⟨k, t, ht, hx⟩ => ⟨k, t, ht, f.injective hx⟩, fun ⟨k, t, ht, hx⟩ =>
      ⟨k, t, ht, congrArg f hx⟩⟩
  obtain ⟨π, hπ⟩ := h.exists_equiv
  rw [IsTangle, IsTangle, hc]
  refine and_congr_left fun _ => ⟨fun hL => hL.reindex π fun k t ht => ?_,
    fun hL => hL.reindex π.symm fun k t ht => ?_⟩ <;>
      refine congrArg (fun y => c (halfLineMk 0, y)) ?_
  · exact (hπ k t ht).symm
  · exact (congrArg (fun k => f (P.cable k t)) (π.apply_symm_apply k)).symm.trans (hπ _ t ht)

end BandedPoints

namespace PointFilling

variable (hf : S.surface.orientation.Preserves S.surface.orientation f) (h : P.IsStrandMap Q f)

/-- A 3-manifold with a tangle that ends in the images of the strands of `P`. -/
def ofStrands (G : PointFilling Q) : PointFilling (P.map f) :=
  ⟨G.1, G.2.1, G.2.2.1, h.isTangle_iff.2 G.2.2.2⟩

/-- The 3-manifold `F` with its tangle, with its boundary read through `f`. -/
def carry (F : PointFilling P) : PointFilling Q :=
  ⟨F.1, (F.mapped hf (P.isCarried_map f) 0).2.1, F.2.2.1,
    h.isTangle_iff.1 (F.mapped hf (P.isCarried_map f) 0).2.2.2⟩

/-- The 3-manifold with a tangle whose boundary read through `f` gives `G`. -/
def uncarry (G : PointFilling Q) : PointFilling P :=
  (ofStrands h G).unmapped hf (P.isCarried_map f) 0

/-- Reading the boundary through `f` undoes `WRT.PointFilling.uncarry`. -/
theorem carry_uncarry (G : PointFilling Q) : (G.uncarry hf h).carry hf h = G :=
  congrArg (fun F : PointFilling (P.map f) => (⟨F.1, F.2.1, F.2.2.1, h.isTangle_iff.1 F.2.2.2⟩ :
    PointFilling Q)) (mapped_unmapped hf (P.isCarried_map f) (ofStrands h G) 0)

/-- `WRT.PointFilling.uncarry` undoes reading the boundary through `f`. -/
theorem uncarry_carry (F : PointFilling P) : (F.carry hf h).uncarry hf h = F :=
  unmapped_mapped hf (P.isCarried_map f) F 0

/-- The flat rectangle depends on the piece of the surface alone. -/
theorem flatRectangle_eq (F : PointFilling P) (i : Fin P.count) (a b δ : ℝ) :
    F.flatRectangle i a b δ = F.2.1.toBordismB.outCollar ''
      ((halfLineMk '' Icc 0 δ) ×ˢ (P.interval i '' Icc a b)) := by
  rw [prod_image_image_eq, image_image]
  rfl

/-- A turnback over a piece of the surface is one over its image. -/
theorem turnsBackAt_carry_iff (F : PointFilling P) {i : Fin P.count} {k k' : Fin (P.colour i)}
    {l : Fin Q.count} {m m' : Fin (Q.colour l)}
    (hi : f '' (P.interval i '' Icc (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1)) =
      Q.interval l '' Icc (Skein.cableStrand _ m (-1)) (Skein.cableStrand _ m' 1)) :
    (F.carry hf h).TurnsBackAt l m m' ↔ F.TurnsBackAt i k k' := by
  have hR : ∀ δ, (F.carry hf h).flatRectangle l (Skein.cableStrand _ m (-1))
      (Skein.cableStrand _ m' 1) δ = F.flatRectangle i (Skein.cableStrand _ k (-1))
        (Skein.cableStrand _ k' 1) δ := fun δ => by
    rw [flatRectangle_eq, flatRectangle_eq, ← hi]
    show (fun q : EuclideanHalfSpace 1 × S.surface.carrier =>
      F.2.1.toBordismB.outCollar (q.1, f.symm q.2)) '' _ = _
    rw [← image_id (halfLineMk '' Icc 0 δ), ← prodMap_image_prod, image_image, image_id]
    exact image_congr fun q _ => congrArg F.2.1.toBordismB.outCollar
      (Prod.ext rfl (f.symm_apply_apply q.2))
  simp only [TurnsBackAt, hR]
  rfl

/-- The weight is not corrected for a diffeomorphism homotopic to the identity. -/
theorem mappedCorrection_eq_zero
    (hh : (⟨f, f.continuous⟩ : C(S.surface.carrier, S.surface.carrier)).Homotopic (.id _))
    (F : PointFilling P) : F.mappedCorrection hf = 0 := by
  have hb : (ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB.pullLagrangian
      S.lagrangian = S.lagrangian := by
    refine (map_comap_map_outEnd_relabelIn_cylinder _ hf S.lagrangian).trans ?_
    rw [singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hh, singularCohomologyB.map_id,
      Submodule.map_id]
  rw [mappedCorrection, hb]
  exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
    S.intersectionForm_apply_eq_zero

end PointFilling

/-- **A 3-manifold with its boundary read through a diffeomorphism isotopic to the identity** is the
same one with its tangle moved. -/
theorem HasUniqueValues.mk_carry {p : ℕ} {A : ℂˣ} (hu : HasUniqueValues p A)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hh : (⟨f, f.continuous⟩ : C(S.surface.carrier, S.surface.carrier)).Homotopic (.id _))
    (h : P.IsStrandMap Q f) (F : PointFilling P)
    {Φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ F.2.1.toBordismB.carrier}
    (hΦ : F.2.1.toBordismB.orientation.Preserves F.2.1.toBordismB.orientation Φ) {ε : ℝ}
    (hε : 0 < ε) (hΦf : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
      Φ (F.2.1.toBordismB.outCollar q) = F.2.1.toBordismB.outCollar (q.1, f q.2)) :
    ∃ hT : Q.IsTangle F.2.1.toBordismB.outCollar (Φ '' F.2.2.1),
      PointStateSpace.mk p A (F.carry hf h) =
        PointStateSpace.mk p A ⟨F.1, F.2.1, Φ '' F.2.2.1, hT⟩ := by
  have hc : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
      Φ ((F.carry hf h).2.1.toBordismB.outCollar q) = F.2.1.toBordismB.outCollar q := fun q hq =>
    (hΦf (q.1, f.symm q.2) hq).trans (by rw [f.apply_symm_apply])
  refine ⟨(F.carry hf h).2.2.2.image_diffeomorph Φ ⟨ε, hε, hc⟩,
    hu.mk_eq_mk_of_diffeomorph (F.carry hf h) Φ hΦ ⟨ε, hε, hc⟩ ?_ rfl⟩
  show F.2.1.weight = F.2.1.weight + 0 - F.mappedCorrection hf
  rw [F.mappedCorrection_eq_zero hf hh, add_zero, sub_zero]

end WRT

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P Q : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

/-- Bands along a collar go to such bands under a diffeomorphism which moves the boundary by `f`. -/
theorem IsCollaredFraming.image_diffeomorph {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [T2Space X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {T K : Set X}
    (hT : IsCollaredFraming P c T K) (h : P.IsStrandMap Q f)
    (Φ : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X) {ε : ℝ} (hε : 0 < ε)
    (hΦ : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
      Φ (c q) = c (q.1, f q.2)) : IsCollaredFraming Q c (Φ '' T) (Φ '' K) := by
  obtain ⟨n, m, b, a, δ, hp, rfl, rfl, hδ, hend⟩ := hT
  have h0 : halfLineCoord (halfLineMk 0) < ε := (halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  choose ι v hv hend using hend
  obtain ⟨ρ, hρ, hρv⟩ := Pi.exists_forall_pos_add_lt (x := 0)
    (y := fun x : Fin m × Bool => ε / v x.1 x.2) fun x => div_pos hε (hv x.1 x.2)
  refine ⟨n, m, _, _, min δ ρ, (hp.image_diffeomorph Φ fun _ _ _ => rfl).congr_framedPoints
    (fun k => ?_) fun k' => ?_, ?_, ?_, lt_min hδ hρ, fun j e => ?_⟩
  · exact (h.image k).imp fun k' hk t ht =>
      (congrArg (fun y => c (halfLineMk 0, y)) (hk t ht)).trans
        (hΦ (halfLineMk 0, P.cable k t) h0).symm
  · exact (h.surj k').imp fun k hk t ht => (hΦ (halfLineMk 0, P.cable k t) h0).trans
      (congrArg (fun y => c (halfLineMk 0, y)) (hk t ht))
  · rw [image_union, Skein.bandSet_comp, Skein.arcSet_map]
  · ext x
    constructor
    · rintro ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, rfl⟩
      exacts [Or.inl ⟨i, s, rfl⟩, Or.inr ⟨j, s, hs0, hs1, rfl⟩]
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
      exacts [⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨j, s, hs0, hs1, rfl⟩, rfl⟩]
  · obtain ⟨i', hi'⟩ := h.image (ι j e)
    refine ⟨i', v j e, hv j e, fun p hp hpδ => ?_⟩
    have h1 : halfLineCoord (halfLineMk (v j e * p.1)) < ε := by
      have h2 : ρ < ε / v j e := by simpa using hρv (j, e)
      rw [halfLineCoord_mk_of_nonneg (mul_nonneg (hv j e).le hp.1.1), ← lt_div_iff₀' (hv j e)]
      exact (hpδ.trans (min_le_right _ _)).trans_lt h2
    calc Skein.endGerm (fun p => Φ (a j p)) e p = Φ (Skein.endGerm (a j) e p) := by
          cases e <;> rfl
      _ = c (halfLineMk (v j e * p.1), f (P.cable (ι j e) p.2)) := by
          rw [hend j e p hp (hpδ.trans (min_le_left _ _))]
          exact hΦ (halfLineMk _, _) h1
      _ = Skein.productEnd c (Q.cable i') (v j e) p := by rw [← hi' _ hp.2, Skein.productEnd]

/-- **The classes depend on the strands alone**, up to a diffeomorphism of the surface. -/
theorem exists_carryEquiv (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (h : P.IsStrandMap Q f) {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) : ∃ χ : RawSpace p A P ≃ₗ[ℂ] RawSpace p A Q,
      ∀ F, χ (rawMk p A F) = rawMk p A (F.carry hf h) := by
  have hfP := P.isCarried_map f
  obtain ⟨T, hT⟩ := exists_rawMap hp hA (PointFilling.carry hf h) fun ⟨E', N, K, hK⟩ => by
    obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff hf hfP 0 N
    exact ⟨⟨E', ⟨N.toBordismB.relabelIn f hf, w⟩, K, (h.isTangle_iff.2 hK).comp_prodMap hfP⟩,
      fun F => testValue_eq_of_isGluedValue_iff hp hA fun z => hw p A F K z⟩
  obtain ⟨U, hU⟩ := exists_rawMap hp hA (PointFilling.uncarry hf h) fun ⟨E', N, K, hK⟩ => by
    obtain ⟨c, hc⟩ := PointFilling.exists_forall_isGluedValue_mapped_iff hf hfP 0
      (N.toBordismB.relabelIn f.symm (preserves_symm f hf))
    refine ⟨⟨E', ⟨N.toBordismB.relabelIn f.symm (preserves_symm f hf), N.weight - c⟩, K,
      h.isTangle_iff.1 (hK.comp_prodMap hfP.symm)⟩, fun G =>
        testValue_eq_of_isGluedValue_iff hp hA fun z => ?_⟩
    have h1 := hc (N.weight - c) p A (G.uncarry hf h) K z
    rw [show (G.uncarry hf h).mapped hf hfP 0 = PointFilling.ofStrands h G from
      PointFilling.mapped_unmapped hf hfP _ 0, sub_add_cancel] at h1
    exact (h1.trans (PointFilling.isGluedValue_congr
      (relabelIn_relabelIn_symm N.toBordismB f.symm (preserves_symm f hf) hf) HEq.rfl)).symm
  refine ⟨LinearEquiv.ofLinearMap T U (raw_hom_ext fun G => ?_) (raw_hom_ext fun F => ?_), hT⟩
  · rw [LinearMap.comp_apply, hU, hT, G.carry_uncarry hf h]
    rfl
  · rw [LinearMap.comp_apply, hT, hU, F.uncarry_carry hf h]
    rfl

end FurtherTheorems.GraphLikeBasis
