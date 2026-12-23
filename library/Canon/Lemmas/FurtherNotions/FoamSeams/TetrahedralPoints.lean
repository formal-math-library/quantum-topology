/-
Tetrahedral points are a kind of their own, and those on any two tetrahedra are alike.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Canon.Lemmas.FurtherNotions.FoamSeams.Tetrahedron
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Tetrahedral

/-!
# Tetrahedral points are a kind of their own

Four seams end at a tetrahedral point, so it is no point of a facet or a seam, while the other
points near it are.  The cones on the edges of any two tetrahedra about their apexes are carried to
each other by a linear map.

## Main results

* `FurtherNotions.FoamSeams.not_hasSeamModel_of_data`: the other models are excluded.
* `FurtherNotions.FoamSeams.eventually_of_data`: the points near a tetrahedral point.
* `FurtherNotions.FoamSeams.hasLocalModel_tetrahedralCone_iff`: any tetrahedron gives the same model.
-/

open Set Filter InstantonWeb InstantonWeb.Tetrahedron
open FoamBifolds (tetrahedralCone tetrahedronVertex)
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.FoamSeams

variable {X : Set SpaceTime} {q : SpaceTime}

/-- Near the point `q` the set `X` is a surface or three half-planes along a line. -/
def HasSeamModel (X : Set SpaceTime) (q : SpaceTime) : Prop :=
  HasLocalModel X q facetModel ∨ ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ HasLocalModel X q (seamModel d)

/-- The points near a point of a facet or a seam lie on facets and seams. -/
theorem HasSeamModel.eventually (h : HasSeamModel X q) : ∀ᶠ z in 𝓝 q, z ∈ X → HasSeamModel X z := by
  obtain h | ⟨d, hd, hne, φ, hp, -, hφ, hφ', hX⟩ := h
  · exact (eventually_facet h).mono fun z hz h => .inl (hz h)
  · filter_upwards [φ.open_source.mem_nhds hp] with z hz hzX
    by_cases h1 : HasLocalModel X z facetModel
    · exact .inl h1
    have h2 : φ z ∈ offFacets (seamModel d) :=
      ⟨(hX z hz).1 hzX, fun h => h1 (hasLocalModel_of_chart hφ hφ' hX hz h)⟩
    rw [offFacets_seamModel hd hne] at h2
    -- the model is kept by translations along the seam
    exact .inr ⟨d, hd, hne, hasLocalModel_of_chart hφ hφ' hX hz
      (hasLocalModel_of_eventually (ContinuousLinearEquiv.refl ℝ SpaceTime) (.of_forall fun w => by
        simp [seamModel, show (φ z).2 = 0 from h2]))⟩

section Data

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space} (h : IsTetrahedralData v mid)
  (hq : HasLocalModel X q (tetrahedralModel v mid))
include h hq

/-- **Four seams end at a tetrahedral point.** -/
theorem hasLocalModel_offFacets_of_data : HasLocalModel (offFacets X) q
    {z | z.1 = 0 ∧ ∃ i, ∃ r : ℝ, 0 ≤ r ∧ z.2 = r • v i} :=
  offFacets_tetrahedralModel h ▸ hasLocalModel_offFacets hq

/-- **A tetrahedral point lies on no facet and on no seam.** -/
theorem not_hasSeamModel_of_data : ¬ HasSeamModel X q := by
  have h1 := hasLocalModel_offFacets_of_data h hq
  rintro (hf | ⟨d, hd, hne, hs⟩)
  · exact ((mem_iff_of_hasLocalModel h1).2 ⟨rfl, 0, 0, le_rfl, by simp⟩).2 hf
  have h2 := hasLocalModel_offFacets hs
  rw [offFacets_seamModel hd hne] at h2
  -- the linear part of a change of model carries the four rays into a line
  obtain ⟨L, L', hL, hm, -⟩ := GaugeAnalysis.WebsProbes.exists_linear_of_models h2 h1
    (isClosed_eq continuous_snd continuous_const)
    (fun r _ v hv => show r • v.2 = 0 by rw [show v.2 = 0 from hv, smul_zero])
    fun r hr v ⟨h3, i, s, hs, e⟩ => ⟨by simp [h3], i, r * s, by positivity, by simp [e, smul_smul]⟩
  have hi : Function.Injective L := Function.LeftInverse.injective hL
  have h3 (i) : (L (0, v i)).2 = 0 := hm ⟨rfl, i, 1, zero_le_one, (one_smul _ _).symm⟩
  set c : Fin 4 → ℝ := fun i => (L (0, v i)).1
  have h4 (i j) : c j • v i = c i • v j := by
    have : L (c j • (0, v i)) = L (c i • (0, v j)) := by
      rw [map_smul, map_smul]
      exact Prod.ext (mul_comm _ _) (by simp [h3])
    exact congrArg Prod.snd (hi this)
  have h5 (i) : c i ≠ 0 := fun h0 => by
    have : L (0, v i) = L 0 := by
      rw [map_zero]
      exact Prod.ext h0 (h3 i)
    simpa [show v i = 0 from congrArg Prod.snd (hi this)] using h.1 i
  have h6 (i j) (hij : i ≠ j) : c i = -c j := by
    have h7 := congrArg norm (h4 i j)
    rw [norm_smul, norm_smul, h.1, h.1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_eq_abs] at h7
    refine h7.elim (fun e => (hij (h.2.1 ?_)).elim) fun e => by rw [e, neg_neg]
    exact smul_right_injective Space (h5 j) ((h4 i j).trans (by rw [e]))
  have h7 := h6 0 1 (by decide)
  rw [h6 1 2 (by decide), neg_neg, h6 0 2 (by decide)] at h7
  exact h5 2 (by linarith)

/-- The other points near a tetrahedral point lie on facets and seams. -/
theorem eventually_of_data : ∀ᶠ z in 𝓝[≠] q, z ∈ X → HasSeamModel X z := by
  obtain ⟨φ, hp, h0, hφ, hφ', hX⟩ := hq
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp), self_mem_nhdsWithin]
    with z hz hzq hzX
  have hz0 : φ z ≠ 0 := fun e => hzq (φ.injOn hz hp (e.trans h0.symm))
  have hzm := (hX z hz).1 hzX
  by_cases hn : ∃ i, ∃ r : ℝ, 0 ≤ r ∧ (φ z).2 = r • v i
  · obtain ⟨i, r, hr, e⟩ := hn
    have e' : φ z = (0, r • v i) := Prod.ext hzm.1 e
    have hr' : 0 < r := lt_of_le_of_ne hr fun hr0 => hz0 (by rw [e', ← hr0, zero_smul]; rfl)
    obtain ⟨d, hd, hne, h1⟩ := hasLocalModel_seam_tetrahedral h i hr'
    exact .inr ⟨d, hd, hne, hasLocalModel_of_chart hφ hφ' hX hz (e' ▸ h1)⟩
  · exact .inl (hasLocalModel_of_chart hφ hφ' hX hz
      (hasLocalModel_facet_tetrahedral h hzm fun i r hr e => hn ⟨i, r, hr, e⟩))

end Data

/-! ### Any tetrahedron -/

/-- A linear map carries the regular tetrahedron to positive multiples of the vertices of any
tetrahedron about the origin. -/
theorem exists_linearEquiv_tetrahedron {w : Fin 4 → Space} (hw : AffineIndependent ℝ w)
    (h0 : (0 : Space) ∈ interior (convexHull ℝ (range w))) : ∃ (L : Space ≃L[ℝ] Space)
      (c : Fin 4 → ℝ), (∀ i, 0 < c i) ∧ ∀ i, L (tetrahedronVertex i) = c i • w i := by
  let b : AffineBasis (Fin 4) ℝ Space :=
    ⟨w, hw, hw.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  have hc : ∀ i, 0 < b.coord i 0 := by
    have : (0 : Space) ∈ interior (convexHull ℝ (range b)) := h0
    rwa [b.interior_convexHull] at this
  let M : Space →ₗ[ℝ] Space :=
    ∑ i, (LinearMap.toSpanSingleton ℝ Space (b.coord i 0 • w i)).comp
      ((3 / 4 : ℝ) • (innerSL ℝ (corner i)).toLinearMap)
  have hM (j) : M (corner j) = b.coord j 0 • w j := by
    have h1 : ∑ i, b.coord i 0 • w i = 0 := b.linear_combination_coord_eq_self 0
    have h2 (i) : (3 / 4 * inner ℝ (corner i) (corner j)) • b.coord i 0 • w i =
        (if i = j then b.coord i 0 • w i else 0) - (4⁻¹ : ℝ) • b.coord i 0 • w i := by
      rw [inner_corner]
      split_ifs <;> module
    simp [M, h2, ← Finset.smul_sum, h1]
  have hs : Function.Surjective M := fun x => by
    refine ⟨∑ i, (b.coord i x / b.coord i 0) • corner i, ?_⟩
    simp_rw [map_sum, map_smul, hM, smul_smul, div_mul_cancel₀ _ (hc _).ne']
    exact b.linear_combination_coord_eq_self x
  refine ⟨(LinearEquiv.ofInjectiveEndo M (LinearMap.injective_iff_surjective.2
    hs)).toContinuousLinearEquiv, fun i => √3 * b.coord i 0, fun i => by have := hc i; positivity,
      fun i => ?_⟩
  have hv : tetrahedronVertex i = √3 • corner i := by
    rw [show corner i = (√3)⁻¹ • tetrahedronVertex i from rfl, smul_inv_smul₀ (by positivity)]
  change M _ = _
  rw [hv, map_smul, hM, smul_smul]

/-- A linear change of the model. -/
theorem hasLocalModel_iff_of_linear {S S' : Set SpaceTime} (L : SpaceTime ≃L[ℝ] SpaceTime)
    (hL : ∀ z, z ∈ S ↔ L z ∈ S') : HasLocalModel X q S ↔ HasLocalModel X q S' := by
  have key {S S' : Set SpaceTime} (L : SpaceTime ≃L[ℝ] SpaceTime) (hL : ∀ z, z ∈ S ↔ L z ∈ S')
      (h : HasLocalModel X q S) : HasLocalModel X q S' := by
    obtain ⟨φ, hp, h0, hφ, hφ', hX⟩ := h
    exact hasLocalModel_of_chart hφ hφ' hX hp
      (hasLocalModel_of_eventually L (.of_forall fun z => by rw [h0, sub_zero, hL]))
  exact ⟨key L hL, key L.symm fun z => by rw [hL, L.apply_symm_apply]⟩

/-- **The cone on the edges of any tetrahedron about its apex** is that of the regular one, in
linear coordinates. -/
theorem hasLocalModel_tetrahedralCone_iff {w : Fin 4 → Space} (hw : AffineIndependent ℝ w)
    (h0 : (0 : Space) ∈ interior (convexHull ℝ (range w))) :
    HasLocalModel X q tetrahedralCone ↔ HasLocalModel X q {z | z.1 = 0 ∧ ∃ (j k : Fin 4) (s t : ℝ),
      0 ≤ s ∧ 0 ≤ t ∧ z.2 = s • w j + t • w k} := by
  obtain ⟨L, c, hc, hL⟩ := exists_linearEquiv_tetrahedron hw h0
  refine hasLocalModel_iff_of_linear ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L) fun z => ?_
  refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨j, k, s, t, hs, ht, e⟩
  · refine ⟨j, k, s * c j, t * c k, mul_nonneg hs (hc j).le, mul_nonneg ht (hc k).le, ?_⟩
    change L z.2 = _
    rw [e, map_add, map_smul, map_smul, hL, hL, smul_smul, smul_smul]
  · refine ⟨j, k, s / c j, t / c k, div_nonneg hs (hc j).le, div_nonneg ht (hc k).le, ?_⟩
    apply L.injective
    rw [map_add, map_smul, map_smul, hL, hL, smul_smul, smul_smul, div_mul_cancel₀ _ (hc j).ne',
      div_mul_cancel₀ _ (hc k).ne']
    exact e

end FurtherNotions.FoamSeams
