/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.MarkedSurface.DiskTangle.StarSchoenflies
import Canon.Lemmas.MarkedSurface.GeneralPosition.Fan
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.ModelMap

/-!
# Tripods in the lower half of the pair of pants

A tripod in the lower half of the standard pair of pants joins an inner point to the lowest points
of the three circles.  The Schoenflies theorem for stars carries any tripod to any other one, leg by
leg, and moves only inner points of the lower half.

## Main definition

* `FurtherNotions.LegoGraph.IsTripod`: the tripods.

## Main results

* `FurtherNotions.LegoGraph.exists_homeomorph_tripod`: any two tripods correspond.
* `FurtherNotions.LegoGraph.isTripod_image_symm`, `isTripod_segment`: stars give tripods.
-/

open Set Metric Jordan Surface Surface.Planar BordismPresentation BordismPresentation.GenusZero
open scoped Topology

noncomputable section

namespace FurtherNotions.LegoGraph

/-- The open lower half of the standard pair of pants. -/
def lowerPants : Set ℂ := openHoledDisc 2 pantsHoles ∩ {z | z.im < 0}

/-- The arcs `L p` form a *tripod* with centre `v`: they join `v` to the lowest points `p` of the
three circles of the standard pair of pants, run in the open lower half but for their ends there,
and meet in `v` only. -/
structure IsTripod (L : ℂ → Set ℂ) (v : ℂ) : Prop where
  isArc : ∀ p ∈ vertices 2 pantsHoles, IsArc (L p) v p
  subset : ∀ p ∈ vertices 2 pantsHoles, L p ⊆ lowerPants ∪ {p}
  inter_eq : ∀ p ∈ vertices 2 pantsHoles, ∀ q ∈ vertices 2 pantsHoles, p ≠ q → L p ∩ L q = {v}

/-- The holes of the standard pair of pants lie on the real axis inside the disc. -/
theorem pantsHoles_spec : ∀ z ∈ pantsHoles, z.im = 0 ∧ ‖z‖ + 1 / 2 < 2 := by
  simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton]
  rintro z (rfl | rfl) <;> norm_num

/-- The lower half is the inside of a Jordan curve through the lowest points of the circles. -/
theorem exists_isJordanCurve_lowerPants :
    ∃ J, IsJordanCurve J ∧ inside J = lowerPants ∧ vertices 2 pantsHoles ⊆ J := by
  obtain ⟨F, G, -, hG, hFm, hGm, hGF, hFG, -⟩ := exists_lowerChart
  have hcell : cell (sphere (0 : ℂ) 2) = closedBall 0 2 := by
    rw [cell, inside_sphere two_pos, ball_union_sphere]
  have himg : G '' closedBall 0 2 = {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0} :=
    (image_subset_iff.2 hGm).antisymm fun z hz => ⟨F z, hFm hz, hGF z hz⟩
  obtain ⟨hJ, hJc⟩ := image_cell_eq (isJordanCurve_sphere two_pos) (hcell ▸ hG)
    (hcell ▸ fun x hx y hy e => by rw [← hFG x hx, e, hFG y hy])
  rw [hcell, himg] at hJc
  have hin : inside (G '' sphere 0 2) = lowerPants := by
    have hA : {z | z ∈ holedDisc 2 pantsHoles ∧ z.im ≤ 0} =
        holedDisc 2 pantsHoles ∩ {z | z.im ≤ 0} := rfl
    rw [← hJ.interior_cell, ← hJc, hA, interior_inter, Complex.interior_setOfPred_im_le, holedDisc,
      sdiff_eq, interior_inter, interior_compl, interior_closedBall _ two_ne_zero,
      pantsHoles.closure_biUnion]
    simp only [closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rfl
  refine ⟨_, hJ, hin, fun p hp => ?_⟩
  obtain ⟨him, -, hp'⟩ := FurtherTheory.vertex_bounds pantsHoles_spec (by norm_num) hp
  have hpc : p ∈ cell (G '' sphere 0 2) :=
    hJc ▸ ⟨FurtherTheory.vertices_subset_holedDisc pantsHoles_spec (by norm_num) hp, by linarith⟩
  exact hpc.resolve_left fun h => hp' (hin ▸ h : p ∈ lowerPants).1

/-- **Any two tripods correspond.**  A homeomorphism of the plane which moves only points of the
open lower half carries one tripod onto the other, leg by leg. -/
theorem exists_homeomorph_tripod {L L' : ℂ → Set ℂ} {v v' : ℂ} (h : IsTripod L v)
    (h' : IsTripod L' v') : ∃ k : ℂ ≃ₜ ℂ, (∀ z ∉ lowerPants, k z = z) ∧
      ∀ p ∈ vertices 2 pantsHoles, k '' L p = L' p := by
  obtain ⟨J, hJ, hin, hv⟩ := exists_isJordanCurve_lowerPants
  have hfin : (vertices 2 pantsHoles).Finite := (pantsHoles.finite_toSet.image _).insert _
  have hmem : ∀ {p}, p ∈ hfin.toFinset ↔ p ∈ vertices 2 pantsHoles := hfin.mem_toFinset
  obtain ⟨H, hc, hi, him, he, -, hL⟩ := hJ.exists_homeomorph_cell_of_star (a := L) (a' := L')
    (w := id) (w' := id) (h₀ := id) (s := hfin.toFinset) (i₀ := leftPoint) (i₁ := rightPoint)
    (hmem.2 (by simp [PantsModel.vertices_eq])) (hmem.2 (by simp [PantsModel.vertices_eq]))
    (fun e => by norm_num [leftPoint, rightPoint] at e) hJ continuousOn_id (injOn_id _) (image_id _)
    (fun p hp => ⟨h.isArc p (hmem.1 hp), hin ▸ h.subset p (hmem.1 hp), hv (hmem.1 hp)⟩)
    (fun p hp => ⟨h'.isArc p (hmem.1 hp), hin ▸ h'.subset p (hmem.1 hp), rfl⟩)
    (fun p hp q hq => h.inter_eq p (hmem.1 hp) q (hmem.1 hq))
    (fun p hp q hq => h'.inter_eq p (hmem.1 hp) q (hmem.1 hq))
  obtain ⟨k, hk, hk'⟩ := hJ.exists_homeomorph_of_cell hc hi him fun z hz => he hz
  refine ⟨k, fun z hz => hk' z (hin ▸ hz), fun p hp => ?_⟩
  rw [← hL p (hmem.2 hp)]
  refine image_congr fun z hz => hk ?_
  rcases h.subset p hp hz with hz | rfl
  exacts [Or.inl (hin ▸ hz), Or.inr (hv hp)]

/-- A homeomorphism which moves only inner points of the pair of pants is a symmetry of it. -/
theorem isModelMap_of_forall_notMem_open {k : ℂ ≃ₜ ℂ}
    (hk : ∀ z ∉ openHoledDisc 2 pantsHoles, k z = z) : IsModelMap k 2 pantsHoles := by
  have hopen : ∀ z, k z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles := fun z => by
    by_cases hz : z ∈ openHoledDisc 2 pantsHoles
    · refine iff_of_true (by_contra fun h => ?_) hz
      exact h ((k.injective (hk _ h)).symm ▸ hz)
    · rw [hk z hz]
  have hbij : ∀ {A : Set ℂ}, openHoledDisc 2 pantsHoles ⊆ A → BijOn k A A := fun {A} hA => by
    have hiff : ∀ z, k z ∈ A ↔ z ∈ A := fun z => by
      by_cases hz : z ∈ openHoledDisc 2 pantsHoles
      · exact iff_of_true (hA ((hopen z).2 hz)) (hA hz)
      · rw [hk z hz]
    refine ⟨fun z hz => (hiff z).2 hz, k.injective.injOn, fun z hz => ?_⟩
    exact ⟨k.symm z, (hiff _).1 (by rwa [k.apply_symm_apply]), k.apply_symm_apply z⟩
  refine ⟨k.continuous.continuousOn, hbij (openHoledDisc_subset _ _), hbij Subset.rfl,
    fun z _ => isOrientationPreservingAt_of_eventuallyEq_id k (p := 3) ?_ z, fun C hC => ?_,
    fun z hz => ?_⟩
  · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show (3 : ℂ) ∈ (closedBall (0 : ℂ) 2)ᶜ by norm_num)] with z hz
    exact hk z fun h => hz (ball_subset_closedBall h.1)
  · rwa [(show EqOn k id C from fun z hz => hk z (notMem_open_of_mem_circle hC hz)).image_eq,
      image_id]
  · rwa [hk z fun h => (PantsModel.vertices_subset hz).2 (PantsModel.inner_eq ▸ h)]

/-- So is one which moves only points of the open lower half. -/
theorem isModelMap_of_forall_notMem {k : ℂ ≃ₜ ℂ} (hk : ∀ z ∉ lowerPants, k z = z) :
    IsModelMap k 2 pantsHoles :=
  isModelMap_of_forall_notMem_open fun z hz => hk z fun h => hz h.1

variable {R : ℝ} {a : Finset ℂ} {v p q : ℂ}

/-- Two legs of a star meet in its vertex only. -/
theorem segment_inter_segment (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) (hp : p ∈ vertices R a) (hq : q ∈ vertices R a) (hne : p ≠ q) :
    segment ℝ v p ∩ segment ℝ v q = {v} := by
  -- the longer of two legs in one direction would run through the end of the shorter one
  have key : ∀ {p q : ℂ}, p ∈ vertices R a → q ∈ vertices R a → p ≠ q → ∀ s t : ℝ, 0 < s → s ≤ t →
      t ≤ 1 → v + s • (p - v) ≠ v + t • (q - v) := by
    intro p q hp hq hne s t hs hst ht e
    have ht0 : 0 < t := hs.trans_le hst
    refine (FurtherTheory.vertex_bounds ha (FurtherTheory.half_lt_of_vertex hv hv') hq).2.2
      (FurtherTheory.segment_sdiff_subset ha hv hv' hp ⟨?_, hne.symm⟩)
    rw [segment_eq_image']
    refine ⟨s / t, ⟨by positivity, (div_le_one ht0).2 hst⟩, ?_⟩
    have e' : s • (p - v) = t • (q - v) := add_left_cancel e
    beta_reduce
    rw [div_eq_inv_mul, mul_smul, e', inv_smul_smul₀ ht0.ne', add_sub_cancel]
  refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨left_mem_segment ℝ v p,
    left_mem_segment ℝ v q⟩)
  rw [segment_eq_image', segment_eq_image']
  rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa using e.symm
  rcases le_total s t with h | h
  · exact (key hp hq hne s t hs0 h ht.2 e.symm).elim
  · exact (key hq hp hne.symm t s ht0 h hs.2 e).elim

/-- A map of the pair of pants to a disc with holes which keeps the lower half plane pulls a star
back to a tripod. -/
theorem isTripod_image_symm (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R)
    (hv' : v.im < -1 / 2) {T : ℂ ≃ₜ ℂ} (hT : IsModelMap T R a)
    (him : ∀ z, (T z).im < 0 ↔ z.im < 0) :
    IsTripod (fun p => T.symm '' segment ℝ v (T p)) (T.symm v) where
  isArc p hp := by
    have h := FurtherTheory.vertex_bounds ha (FurtherTheory.half_lt_of_vertex hv hv')
      (hT.mapsTo_vertices hp)
    have hne : v ≠ T p := fun e => h.2.2 (e ▸ FurtherTheory.vertex_mem ha hv hv')
    simpa using (isArc_segment hne).image T.symm.continuous.continuousOn T.symm.injective.injOn
  subset p hp := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases e : z = T p
    · exact Or.inr (by simp [e])
    refine Or.inl ⟨?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hT.bijOn_open.surjOn
        (FurtherTheory.segment_sdiff_subset ha hv hv' (hT.mapsTo_vertices hp) ⟨hz, e⟩)
      rwa [T.symm_apply_apply]
    · have h := FurtherTheory.vertex_bounds ha (FurtherTheory.half_lt_of_vertex hv hv')
        (hT.mapsTo_vertices hp)
      have hconv : Convex ℝ {z : ℂ | z.im < 0} := convex_halfSpace_im_lt 0
      refine (him _).1 ?_
      rw [T.apply_symm_apply]
      exact hconv.segment_subset (show v.im < 0 by linarith) (show (T p).im < 0 by linarith) hz
  inter_eq p hp q hq hne := by
    rw [← image_inter T.symm.injective, segment_inter_segment ha hv hv' (hT.mapsTo_vertices hp)
      (hT.mapsTo_vertices hq) (T.injective.ne hne), image_singleton]

/-- The segments from `-i` to the lowest points form a tripod. -/
theorem isTripod_segment : IsTripod (segment ℝ (-Complex.I)) (-Complex.I) := by
  simpa using isTripod_image_symm (v := -Complex.I) pantsHoles_spec (by simp) (by norm_num)
    (isModelMap_of_forall_notMem (k := Homeomorph.refl ℂ) fun _ _ => rfl) fun _ => Iff.rfl

end FurtherNotions.LegoGraph
