/-
Tetrahedral points of a foam lie on no facet and on no seam.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.FoamSeams.TetrahedralPoints
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata

/-!
# Tetrahedral points

A smooth surface in space-time is a plane in smooth coordinates.  So the points of facets and of
seams are those with the local models of these, and a tetrahedral point is neither.

## Main definition

* `FoamBifolds.HasTetrahedralModel`: points near which a set is the cone on six arcs of a sphere.

## Main results

* `FoamBifolds.IsSurfaceAt.hasLocalModel`, `FoamBifolds.IsSeamAt.exists_hasLocalModel`: the local
  models of facets and seams.
* `FoamBifolds.HasTetrahedralModel.not_isSurfaceAt`, `FoamBifolds.HasTetrahedralModel.not_isSeamAt`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb FurtherNotions.FoamSeams

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {p : SpaceTime}

/-- **Surfaces** are planes in smooth coordinates. -/
theorem IsSurfaceAt.hasLocalModel (h : IsSurfaceAt S p) (hp : p ∈ S) :
    HasLocalModel S p facetModel := by
  obtain ⟨f, hf, hs⟩ := h
  set L := fderiv ℝ f p
  obtain ⟨P, hP⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  let e : L.ker ≃L[ℝ] ℝ × ℝ := .ofFinrankEq (by
    have h2 := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top, Complex.finrank_real_complex] at h2
    simp at h2 ⊢
    omega)
  let D : (ℝ × ℝ) × ℂ →L[ℝ] SpaceTime := LinearMap.toContinuousLinearMap
    { toFun := fun w => (w.1.1, WithLp.toLp 2 ![w.1.2, w.2.re, w.2.im])
      map_add' := fun w w' => Prod.ext rfl (by ext k; fin_cases k <;> rfl)
      map_smul' := fun c w => Prod.ext rfl (by ext k; fin_cases k <;> simp) }
  have hD (w) : D w = (w.1.1, WithLp.toLp 2 ![w.1.2, w.2.re, w.2.im]) := rfl
  have h1 : HasFDerivAt (fun q => D (e (P (q - p)), f q)) (D ∘L ((e ∘L P).prod L)) p :=
    D.hasFDerivAt.comp p ((((e : L.ker →L[ℝ] ℝ × ℝ) ∘L P).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const p)).prodMk
        (hf.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt)
  have h2 : Function.Injective (D ∘L ((e ∘L P).prod L)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 : e (P v) = 0 ∧ L v = 0 := by
      have h4 := hD (e (P v), L v)
      rw [show D (e (P v), L v) = 0 from hv] at h4
      have h5 := congrArg Prod.fst h4
      have h6 (k : Fin 3) := congrArg (fun q : SpaceTime => q.2 k) h4
      have h7 := h6 0
      have h8 := h6 1
      have h9 := h6 2
      simp at h5 h7 h8 h9
      exact ⟨Prod.ext h5.symm h7.symm, Complex.ext h8.symm h9.symm⟩
    exact congrArg Subtype.val ((hP ⟨v, h3.2⟩).symm.trans (e.map_eq_zero_iff.1 h3.1))
  refine hasLocalModel_comap (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (hf.mono fun q hq => ?_) h1 ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩) (Y := facetModel)
      (hf.mono fun q hq => ?_) ?_
  · exact D.contDiff.contDiffAt.comp q (((e.contDiff.comp P.contDiff).comp
      (contDiff_id.sub contDiff_const)).contDiffAt.prodMk hq.1)
  · rw [← hq.2, hD]
    simp [facetModel, Complex.ext_iff]
  · have h3 : D (e (P (p - p)), f p) = 0 := by
      rw [(hf.self_of_nhds.2).2 hp, sub_self, map_zero, map_zero]
      exact map_zero D
    rw [h3]
    exact hasLocalModel_of_eventually (.refl ℝ SpaceTime) (by simp)

/-- **Seams** have the local model of a seam. -/
theorem IsSeamAt.exists_hasLocalModel (h : IsSeamAt S Z p) :
    ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
      HasLocalModel S p (seamModel d) := by
  obtain ⟨κ, d, h0, hd, hd', hκ, he⟩ := h
  refine ⟨d, hd, hd', hasLocalModel_comap (Y := seamModel d) hκ (he.mono fun q hq => hq.1) ?_⟩
  rw [h0]
  exact hasLocalModel_of_eventually (.refl ℝ SpaceTime) (by simp)

/-- Near the point `p` the set `S` is the cone on six arcs between four points of a sphere, in
smooth coordinates. -/
def HasTetrahedralModel (S : Set SpaceTime) (p : SpaceTime) : Prop :=
  ∃ (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space), IsTetrahedralData v mid ∧
    HasLocalModel S p (tetrahedralModel v mid)

namespace HasTetrahedralModel

theorem mem (h : HasTetrahedralModel S p) : p ∈ S :=
  let ⟨_, _, _, h⟩ := h
  (mem_iff_of_hasLocalModel h).2 ⟨rfl, 0, 1, by decide, 0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩

/-- Tetrahedral points are not points of facets. -/
theorem not_isSurfaceAt (h : HasTetrahedralModel S p) : ¬ IsSurfaceAt S p := fun hS =>
  let ⟨_, _, hv, h'⟩ := h
  not_hasSeamModel_of_data hv h' (.inl (hS.hasLocalModel h.mem))

/-- Tetrahedral points are not points of seams. -/
theorem not_isSeamAt (h : HasTetrahedralModel S p) : ¬ IsSeamAt S Z p := fun hS =>
  let ⟨_, _, hv, h'⟩ := h
  not_hasSeamModel_of_data hv h' (.inr hS.exists_hasLocalModel)

end HasTetrahedralModel

end FoamBifolds
