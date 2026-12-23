/-
A triangle in a pair of pants which bounds a disc is the straight triangle in other coordinates.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.FurtherTheory.PantsTriangle.NormalForm
import Canon.Lemmas.Jordan.TouchingTriangle
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.ModelMap
import Canon.Lemmas.Surface.GenusTwoPants

/-!
# Triangles which bound a disc

Three arcs join the lowest points of the boundary circles of the standard pair of pants pairwise and
meet only at their ends.  If no hole lies inside this triangle, then a homeomorphism of the pair of
pants carries the straight triangle onto it.  It preserves orientation, fixes the outer circle
pointwise and permutes the lowest points of the holes.

## Main results

* `FurtherTheory.PantsTriangle.exists_isModelMap`.
-/

open Metric Set Surface Surface.Planar FurtherNotions.LegoGraph

noncomputable section

namespace FurtherTheory.PantsTriangle

/-- The centres of the two holes. -/
def centre : Fin 2 → ℂ := ![-1, 1]

/-- The lowest points of the two holes, `leftPoint` and `rightPoint`. -/
def corner (i : Fin 2) : ℂ := centre i - Complex.I / 2

/-- The corners lie on the circles. -/
theorem corner_mem (i : Fin 2) : corner i ∈ sphere (centre i) (1 / 2) := by
  simp [corner]

/-- A closed disc without one point of its circle is connected. -/
theorem isPreconnected_closedBall_diff {c x : ℂ} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere c r) :
    IsPreconnected (closedBall c r \ {x}) := by
  refine (convex_ball c r).isPreconnected.subset_closure (fun z hz => ⟨ball_subset_closedBall hz,
    fun h => ?_⟩) (sdiff_subset.trans (closure_ball c hr.ne').ge)
  exact (mem_ball.1 hz).ne (mem_singleton_iff.1 h ▸ mem_sphere.1 hx)

/-- The closed cell of a round circle. -/
theorem cell_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) : Jordan.cell (sphere c r) = closedBall c r := by
  rw [Jordan.cell, GenusTwo.inside_sphere_center c hr, ball_union_sphere]

/-- The holes lie inside the outer circle. -/
theorem closedBall_subset (i : Fin 2) : closedBall (centre i) (1 / 2) ⊆ ball 0 2 := by
  refine closedBall_subset_ball' ?_
  fin_cases i <;> norm_num [centre, dist_eq_norm]

section Triangle

variable {A B C : Set ℂ} (hA : IsPantsArc A leftPoint rightPoint)
  (hB : IsPantsArc B leftPoint outerPoint) (hC : IsPantsArc C rightPoint outerPoint)
  (hAB : A ∩ B = {leftPoint}) (hAC : A ∩ C = {rightPoint}) (hBC : B ∩ C = {outerPoint})
  (hin : ∀ z ∈ pantsHoles, z ∉ Jordan.inside (A ∪ B ∪ C))

omit hin in
include hA hB hC in
/-- The points of a triangle are interior points of the pair of pants and the corners. -/
theorem mem_cases {z : ℂ} (hz : z ∈ A ∪ B ∪ C) :
    z ∈ openHoledDisc 2 pantsHoles ∨ (∃ i, z = corner i) ∨ z = outerPoint := by
  by_cases h₁ : z = leftPoint
  · exact Or.inr (Or.inl ⟨0, h₁⟩)
  by_cases h₂ : z = rightPoint
  · exact Or.inr (Or.inl ⟨1, h₂⟩)
  by_cases h₃ : z = outerPoint
  · exact Or.inr (Or.inr h₃)
  rcases hz with (hz | hz) | hz
  exacts [Or.inl (mem_of_isPantsArc hA hz h₁ h₂), Or.inl (mem_of_isPantsArc hB hz h₁ h₃),
    Or.inl (mem_of_isPantsArc hC hz h₂ h₃)]

include hA hB hC hAB hAC hBC hin

/-- A closed hole touches the cell of the triangle in its corner only. -/
theorem closedBall_inter_cell (i : Fin 2) :
    closedBall (centre i) (1 / 2) ∩ Jordan.cell (A ∪ B ∪ C) ⊆ {corner i} := by
  have hJ := isJordanCurve hA hB hC hAB hAC hBC
  have hT : closedBall (centre i) (1 / 2) ∩ (A ∪ B ∪ C) ⊆ {corner i} := by
    rintro z ⟨hz, hzT⟩
    have hre := (Complex.abs_re_le_norm (z - centre i)).trans (mem_closedBall_iff_norm.1 hz)
    rcases mem_cases hA hB hC hzT with h | ⟨j, rfl⟩ | rfl
    · exact absurd (mem_iUnion₂.2 ⟨centre i, by fin_cases i <;> simp [centre, pantsHoles], hz⟩) h.2
    · fin_cases i <;> fin_cases j <;> first | rfl | norm_num [corner, centre] at hre
    · fin_cases i <;> norm_num [outerPoint, centre] at hre
  rintro z ⟨hz, hzT⟩
  by_contra hne
  have hd : Disjoint (closedBall (centre i) (1 / 2) \ {corner i}) (A ∪ B ∪ C) :=
    disjoint_left.2 fun w hw hwT => hw.2 (hT ⟨hw.1, hwT⟩)
  have hc : centre i ∈ closedBall (centre i) (1 / 2) \ {corner i} :=
    ⟨mem_closedBall_self (by norm_num), fun h => by
      have h := (mem_singleton_iff.1 h).symm
      simp [corner] at h⟩
  have hci : centre i ∉ Jordan.inside (A ∪ B ∪ C) := hin _ (by
    fin_cases i <;> simp [centre, pantsHoles])
  have hout := Jordan.subset_outside_of_isPreconnected
    (isPreconnected_closedBall_diff (by norm_num) (corner_mem i)) hd hc
    ((Jordan.mem_inside_or_mem_outside fun h => disjoint_left.1 hd hc h).resolve_left hci)
  exact disjoint_left.1 (Jordan.disjoint_cell_outside _) hzT (hout ⟨hz, hne⟩)

/-- A triangle without holes inside is cut into two halves by a crosscut of the outer circle between
two given points. -/
theorem exists_isCutTriangle {a : Fin 2 → Set ℂ} {t : ℂ} (ha : ∀ i, Jordan.IsArc (a i) outerPoint t)
    (hau : a 0 ∪ a 1 = sphere 0 2) (hai : a 0 ∩ a 1 = {outerPoint, t}) :
    ∃ (σ : Equiv.Perm (Fin 2)) (G : Fin 2 → Set ℂ) (S D : Set ℂ) (m : ℂ), G 0 ∪ G 1 = A ∧
      Jordan.IsCutTriangle (sphere 0 2) a (![B, C] ∘ σ) (G ∘ σ)
        ((fun i => sphere (centre i) (1 / 2)) ∘ σ) S D outerPoint t m (corner ∘ σ) := by
  have hu : B ∪ C ∪ A = A ∪ B ∪ C := by rw [union_comm, union_assoc]
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine Jordan.exists_isCutTriangle (Jordan.isJordanCurve_sphere two_pos) ha hau hai
    (Fin.forall_fin_two.2 ⟨(isArc_of_isPantsArc hB).symm, (isArc_of_isPantsArc hC).symm⟩)
    (isArc_of_isPantsArc hA) hBC (Fin.forall_fin_two.2 ⟨inter_comm B A ▸ hAB, inter_comm C A ▸ hAC⟩)
    ?_ (fun i => GenusTwo.isJordanCurve_sphere_center _ hr) corner_mem (fun i => ?_) ?_ fun i => ?_
  · rw [Jordan.inside_sphere two_pos]
    intro z hz
    rcases mem_cases hA hB hC (hu.le hz) with h | ⟨i, rfl⟩ | h
    exacts [Or.inl h.1, Or.inl (closedBall_subset i (sphere_subset_closedBall (corner_mem i))),
      Or.inr h]
  · rw [cell_sphere _ hr, Jordan.inside_sphere two_pos]
    exact closedBall_subset i
  · rw [cell_sphere _ hr, cell_sphere _ hr]
    exact closedBall_disjoint_closedBall (by norm_num [centre, dist_eq_norm])
  · rw [cell_sphere _ hr]
    exact hu ▸ closedBall_inter_cell hA hB hC hAB hAC hBC hin i

end Triangle

/-- The holes of the pair of pants, numbered. -/
theorem holedDisc_eq : holedDisc 2 pantsHoles = closedBall 0 2 \ ⋃ i, ball (centre i) (1 / 2) ∧
    openHoledDisc 2 pantsHoles = ball 0 2 \ ⋃ i, closedBall (centre i) (1 / 2) := by
  have h : ∀ f : ℂ → Set ℂ, ⋃ z ∈ pantsHoles, f z = ⋃ i, f (centre i) := fun f => by
    ext z
    simp [pantsHoles, centre, Fin.exists_fin_two]
  exact ⟨congrArg _ (h _), congrArg _ (h _)⟩

/-- A homeomorphism of the plane which fixes the points outside of the outer circle and permutes the
holes and their lowest points is a symmetry of the pair of pants. -/
theorem isModelMap_of_perm {g : ℂ ≃ₜ ℂ} {τ : Equiv.Perm (Fin 2)}
    (hg : ∀ z, z ∉ ball (0 : ℂ) 2 → g z = z)
    (hK : ∀ i, g '' sphere (centre i) (1 / 2) = sphere (centre (τ i)) (1 / 2))
    (hc : ∀ i, g (corner i) = corner (τ i)) : IsModelMap g 2 pantsHoles := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : ∀ {z}, g z ∈ ball (0 : ℂ) 2 ↔ z ∈ ball (0 : ℂ) 2 := fun {z} => by
    by_cases hz : z ∈ ball (0 : ℂ) 2
    · exact iff_of_true (by_contra fun h => h (by rwa [g.injective (hg _ h)])) hz
    · rw [hg z hz]
  have hball : g '' ball 0 2 = ball 0 2 := by
    ext z
    refine ⟨?_, fun h => ⟨g.symm z, hb.1 (by simpa using h), g.apply_symm_apply z⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact hb.2 hw
  have hcball : g '' closedBall 0 2 = closedBall 0 2 := by
    rw [← closure_ball (0 : ℂ) two_ne_zero, g.image_closure, hball]
  have hcl : ∀ i, g '' closedBall (centre i) (1 / 2) = closedBall (centre (τ i)) (1 / 2) := by
    intro i
    rw [← cell_sphere _ hr, ← cell_sphere _ hr, ← Jordan.cell_image, hK]
  have hop : ∀ i, g '' ball (centre i) (1 / 2) = ball (centre (τ i)) (1 / 2) := fun i => by
    rw [← interior_closedBall _ hr.ne', ← interior_closedBall _ hr.ne', g.image_interior, hcl]
  have h₁ : g '' holedDisc 2 pantsHoles = holedDisc 2 pantsHoles := by
    rw [holedDisc_eq.1, image_sdiff g.injective, hcball, image_iUnion]
    simp_rw [hop]
    rw [τ.surjective.iUnion_comp fun i => ball (centre i) (1 / 2)]
  have h₂ : g '' openHoledDisc 2 pantsHoles = openHoledDisc 2 pantsHoles := by
    rw [holedDisc_eq.2, image_sdiff g.injective, hball, image_iUnion]
    simp_rw [hcl]
    rw [τ.surjective.iUnion_comp fun i => closedBall (centre i) (1 / 2)]
  refine ⟨g.continuous.continuousOn, ?_, ?_, fun z _ => ?_, fun D hD => ?_, fun z hz => ?_⟩
  · have := g.injective.injOn.bijOn_image (s := holedDisc 2 pantsHoles)
    rwa [h₁] at this
  · have := g.injective.injOn.bijOn_image (s := openHoledDisc 2 pantsHoles)
    rwa [h₂] at this
  · refine BordismPresentation.GenusZero.isOrientationPreservingAt_of_eventuallyEq_id g (p := 3)
      ?_ z
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show (3 : ℂ) ∈ (closedBall (0 : ℂ) 2)ᶜ by norm_num)] with w hw
    exact hg w fun h => hw (ball_subset_closedBall h)
  · have hcirc : ∀ i, sphere (centre i) (1 / 2) ∈ circles 2 pantsHoles := fun i =>
      BordismPresentation.GenusZero.mem_pantsCircles.2 (by fin_cases i <;> simp [centre])
    obtain rfl | ⟨i, rfl⟩ : D = sphere 0 2 ∨ ∃ i, D = sphere (centre i) (1 / 2) := by
      simpa [Fin.exists_fin_two, centre] using BordismPresentation.GenusZero.mem_pantsCircles.1 hD
    · have hs : g '' sphere 0 2 = sphere 0 2 := (image_congr fun z hz => hg z fun h =>
        (mem_ball.1 h).ne (mem_sphere.1 hz)).trans (image_id' _)
      rwa [hs]
    · exact hK i ▸ hcirc _
  · have hv : ∀ i, corner i ∈ vertices 2 pantsHoles := fun i => by
      fin_cases i <;> simp [vertices, pantsHoles, corner, centre]
    obtain rfl | ⟨i, rfl⟩ : z = outerPoint ∨ ∃ i, z = corner i := by
      simpa [vertices, pantsHoles, Fin.exists_fin_two, corner, centre, outerPoint,
        eq_comm (a := z)] using hz
    · rwa [hg outerPoint (by simp [outerPoint])]
    · exact hc i ▸ hv _

/-- **Triangles without holes inside are alike.**  A symmetry of the pair of pants which fixes the
points outside of the outer circle carries one onto the other. -/
theorem exists_isModelMap {G G' : Set (Set ℂ)} (h : IsPantsSeams G) (h' : IsPantsSeams G')
    (hin : ∀ z ∈ pantsHoles, z ∉ Jordan.inside (⋃₀ G))
    (hin' : ∀ z ∈ pantsHoles, z ∉ Jordan.inside (⋃₀ G')) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 2 → g z = z) ∧ IsModelMap g 2 pantsHoles ∧
      (fun s => g '' s) '' G = G' := by
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, rfl⟩ := h
  obtain ⟨A', B', C', hA', hB', hC', hAB', hAC', hBC', rfl⟩ := h'
  have hu : ∀ A B C : Set ℂ, ⋃₀ {A, B, C} = A ∪ B ∪ C := fun A B C => by simp [union_assoc]
  rw [hu] at hin hin'
  obtain ⟨a₀, a₁, h₀, h₁, hau, hai⟩ := (Jordan.isJordanCurve_sphere two_pos).exists_arcs
    (p := outerPoint) (q := -outerPoint) (by simp [outerPoint]) (by simp [outerPoint])
    (fun h => by
      have := congrArg Complex.im h
      norm_num [outerPoint] at this)
  obtain ⟨σ, F, S, D, m, rfl, hc⟩ := exists_isCutTriangle hA hB hC hAB hAC hBC hin (a := ![a₀, a₁])
    (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) hau hai
  obtain ⟨σ', F', S', D', m', rfl, hc'⟩ := exists_isCutTriangle hA' hB' hC' hAB' hAC' hBC' hin'
    (a := ![a₀, a₁]) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) hau hai
  obtain ⟨g, hg, hgi⟩ := hc.exists_homeomorph hc'
  rw [Jordan.inside_sphere two_pos] at hg
  let τ : Equiv.Perm (Fin 2) := σ.symm.trans σ'
  have hτ : (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0) := by
    generalize τ = ρ
    revert ρ
    decide
  have key : ∀ i, g '' ![B, C] i = ![B', C'] (τ i) ∧ g '' F i = F' (τ i) ∧
      g '' sphere (centre i) (1 / 2) = sphere (centre (τ i)) (1 / 2) := fun i => by
    have := hgi (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this
  have hF : g '' (F 0 ∪ F 1) = F' 0 ∪ F' 1 := by
    rw [image_union, (key 0).2.1, (key 1).2.1]
    rcases hτ with h | h <;> rw [h.1, h.2]
    exact union_comm _ _
  have hcor : ∀ i, ![B, C] i ∩ (F 0 ∪ F 1) = {corner i} :=
    Fin.forall_fin_two.2 ⟨inter_comm B _ ▸ hAB, inter_comm C _ ▸ hAC⟩
  have hcor' : ∀ i, ![B', C'] i ∩ (F' 0 ∪ F' 1) = {corner i} :=
    Fin.forall_fin_two.2 ⟨inter_comm B' _ ▸ hAB', inter_comm C' _ ▸ hAC'⟩
  refine ⟨g, hg, isModelMap_of_perm hg (fun i => (key i).2.2) fun i => ?_, ?_⟩
  · have := congrArg (fun s => g '' s) (hcor i)
    simpa only [image_inter g.injective, (key i).1, hF, hcor', image_singleton,
      singleton_eq_singleton_iff, eq_comm] using this
  · simp only [image_insert_eq, image_singleton, hF]
    rcases hτ with h | h
    · have h₀ : g '' B = B' := (key 0).1.trans (congrArg _ h.1)
      have h₁ : g '' C = C' := (key 1).1.trans (congrArg _ h.2)
      rw [h₀, h₁]
    · have h₀ : g '' B = C' := (key 0).1.trans (congrArg _ h.1)
      have h₁ : g '' C = B' := (key 1).1.trans (congrArg _ h.2)
      rw [h₀, h₁, pair_comm C']

end FurtherTheory.PantsTriangle
