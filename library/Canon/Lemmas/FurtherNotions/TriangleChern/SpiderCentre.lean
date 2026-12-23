/-
Representatives of a class of triangles with a general centre.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.IND.PairDegree

/-!
# Triangles with a general centre

Every class of Whitney triangles has a representative that carries the centre of the disc to a tuple
of points of a given dense set, for instance of the complement of the attaching circles.

## Main results

* `FurtherNotions.TriangleChern.exists_representative_centre`: the representative.
-/

noncomputable section

open Set Metric Filter HeegaardFloer FloerAnalysis SymmetricProductSpace
open scoped Topology unitInterval

namespace FurtherNotions.TriangleChern

section Homotopy

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}

/-- A triangle stays one when it is changed off the boundary circle. -/
theorem isWhitneyTriangle_congr {u u' : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u z) :
    IsWhitneyTriangle Tα Tβ Tγ x y v u' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hu
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_,
    fun z hz hr hi => ?_, fun z hz hr hi => ?_⟩
  · rw [h z (by simp [hz]), h₁ z hz]
  · rw [h z (by simp [hz]), h₂ z hz]
  · rw [h z (by simp [hz]), h₃ z hz]
  · rw [h z hz]; exact h₄ z hz hr
  · rw [h z hz]; exact h₅ z hz hr hi
  · rw [h z hz]; exact h₆ z hz hr hi

/-- Homotopies that rest on the boundary circle do not change the class. -/
theorem mk_eq_mk_of_homotopy {u u' : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (H : ContinuousMap.Homotopy u u')
    (hH : ∀ t (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → H (t, z) = u z) :
    ∃ hu' : IsWhitneyTriangle Tα Tβ Tγ x y v u',
      (Quot.mk _ ⟨u', hu'⟩ : TriangleClass Tα Tβ Tγ x y v) = Quot.mk _ ⟨u, hu⟩ := by
  refine ⟨isWhitneyTriangle_congr hu fun z hz => ?_, (Quot.sound ⟨⟨H, fun t => ?_⟩⟩).symm⟩
  · rw [← H.apply_one, hH 1 z hz]
  · exact isWhitneyTriangle_congr hu fun z hz => hH t z hz

/-- **The centre of a triangle may be moved along a path** without a change of the class. -/
theorem exists_representative_of_path {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) {p : X}
    (γ : Path (u ⟨0, mem_closedBall_self zero_le_one⟩) p) :
    ∃ (u' : C(closedBall (0 : ℂ) 1, X)) (hu' : IsWhitneyTriangle Tα Tβ Tγ x y v u'),
      (Quot.mk _ ⟨u', hu'⟩ : TriangleClass Tα Tβ Tγ x y v) = Quot.mk _ ⟨u, hu⟩ ∧
        u' ⟨0, mem_closedBall_self zero_le_one⟩ = p := by
  set o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  -- first make the triangle constant about the centre
  let m : I × closedBall (0 : ℂ) 1 → ℝ := fun w =>
    1 - (w.1 : ℝ) + w.1 * max 0 (2 * ‖(w.2 : ℂ)‖ - 1)
  have hm : ∀ w, m w ∈ Icc (0 : ℝ) 1 := fun w => by
    have h₁ : ‖(w.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2.2
    have h₂ : max 0 (2 * ‖(w.2 : ℂ)‖ - 1) ≤ 1 := max_le zero_le_one (by linarith)
    have h₃ : 0 ≤ max 0 (2 * ‖(w.2 : ℂ)‖ - 1) := le_max_left _ _
    have h₄ := w.1.2.1
    have h₅ := w.1.2.2
    exact ⟨by simp only [m]; nlinarith, by simp only [m]; nlinarith⟩
  let r : I × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w =>
    ⟨m w • (w.2 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm w).1]
      exact mul_le_one₀ (hm w).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2.2))⟩
  have hr : Continuous r := Continuous.subtype_mk (by fun_prop) _
  let u₁ : C(closedBall (0 : ℂ) 1, X) := ⟨fun z => u (r (1, z)), by fun_prop⟩
  let H₁ : ContinuousMap.Homotopy u u₁ :=
    { toFun := fun w => u (r w)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => congrArg u (Subtype.ext (by simp [r, m]))
      map_one_left := fun z => rfl }
  obtain ⟨hu₁, e₁⟩ := mk_eq_mk_of_homotopy hu H₁ fun t z hz =>
    congrArg u (Subtype.ext (by simp [r, m, hz]; norm_num))
  -- then follow the path about the centre
  have hin : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → u₁ z = u o := fun z hz =>
    congrArg u (Subtype.ext (by
      have : max 0 (2 * ‖(z : ℂ)‖ - 1) = 0 := max_eq_left (by linarith)
      simp [r, m, this, o]))
  let G : I × closedBall (0 : ℂ) 1 → X := fun w =>
    if ‖(w.2 : ℂ)‖ ≤ 1 / 2 then γ.extend (w.1 * (1 - 2 * ‖(w.2 : ℂ)‖)) else u₁ w.2
  have hG : Continuous G := by
    refine Continuous.if_le (γ.continuous_extend.comp (by fun_prop)) (by fun_prop) (by fun_prop)
      continuous_const fun w hw => ?_
    rw [hin w.2 hw.le, hw]
    simp
  let u₂ : C(closedBall (0 : ℂ) 1, X) := ⟨fun z => G (1, z), by fun_prop⟩
  let H₂ : ContinuousMap.Homotopy u₁ u₂ :=
    { toFun := G
      continuous_toFun := hG
      map_zero_left := fun z => by
        by_cases hz : ‖(z : ℂ)‖ ≤ 1 / 2
        · simp [G, hin z hz]
        · simp only [G, if_neg hz]
      map_one_left := fun z => rfl }
  obtain ⟨hu₂, e₂⟩ := mk_eq_mk_of_homotopy hu₁ H₂ fun t z hz =>
    if_neg (by rw [hz]; norm_num)
  exact ⟨u₂, hu₂, e₂.trans e₁, by simp [u₂, G, o]⟩

end Homotopy

/-- **Every class of triangles has a general centre**: some representative carries the centre to a
tuple of points of a given dense set. -/
theorem exists_representative_centre {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {x y v : SymmetricProductSpace S d} {D : Set S}
    (hD : Dense D) (ψ : TriangleClass Tα Tβ Tγ x y v) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u), Quot.mk _ ⟨u, hu⟩ = ψ ∧
        ∀ p ∈ points (u ⟨0, mem_closedBall_self zero_le_one⟩), p ∈ D := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨q, hq⟩ := mk_surjective (u ⟨0, mem_closedBall_self zero_le_one⟩)
  have hp : ∀ k, ∃ p ∈ D, Joined (q k) p := fun k => by
    obtain ⟨p, hpD, hp⟩ := hD.exists_mem_open (IsOpen.pathComponent (q k))
      ⟨q k, mem_pathComponent_self _⟩
    exact ⟨p, hpD, hp⟩
  choose p hpD hp using hp
  obtain ⟨u', hu', e, hc⟩ := exists_representative_of_path hu
    (((Path.pi fun k => (hp k).somePath).map mk.continuous).cast hq.symm rfl)
  refine ⟨u', hu', e, fun r hr => ?_⟩
  rw [hc] at hr
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
  exact hpD k

end FurtherNotions.TriangleChern

end
