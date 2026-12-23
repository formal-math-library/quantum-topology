/-
A Jordan curve with a free complementary domain that does not hold two given points.
-/
import Canon.Lemmas.Jordan.InnermostCurve

/-!
# A free complementary domain and two marked points

Let `Γ` be a non-empty subset of the plane with finitely many connected components, all of them
Jordan curves, and let two points off `Γ` be marked.  An innermost curve has a free inside, but
its inside may hold both marked points: this happens for every innermost curve exactly when all
the curves are nested around the two points.  In that case the outermost curve has a free
outside, which holds neither marked point.  So one of the curves has a complementary domain that
does not meet `Γ` and is of one of two kinds: the inside, holding at most one of the marked
points, or the outside, holding none.

## Main statements

* `PlaneCurve.exists_free_inside_of_subset`: every curve of `Γ` has a curve with free inside in
  its closed cell.
* `PlaneCurve.exists_free_inside_or_outside`: the selection of the curve.
-/

open Set

namespace PlaneCurve

open Jordan

variable {Γ : Set ℂ}

/-- Let all connected components of the plane set `Γ` be Jordan curves, finitely many.  Then
inside or on each of them there is one whose inside does not meet `Γ`: an innermost curve. -/
theorem exists_free_inside_of_subset [Finite (ConnectedComponents ↥Γ)]
    (hJ : ∀ x ∈ Γ, ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn Γ x) {z : ℂ} (hz : z ∈ Γ) :
    ∃ y ∈ Γ, inside (connectedComponentIn Γ y) ⊆ inside (connectedComponentIn Γ z) ∧
      inside (connectedComponentIn Γ y) ∩ Γ = ∅ := by
  set K : ℂ → Set ℂ := fun x => connectedComponentIn Γ x with hK
  have hJc : ∀ x ∈ Γ, IsJordanCurve (K x) := fun x hx => hJ x hx
  have hmem : ∀ x ∈ Γ, x ∈ K x := fun x hx => mem_connectedComponentIn hx
  have hdisj : ∀ x y, y ∈ Γ → y ∉ K x → Disjoint (K y) (K x) := by
    intro x y hy hyx
    rw [Set.disjoint_left]
    intro w hwy hwx
    have h1 : K y = K w := connectedComponentIn_eq hwy
    have h2 : K x = K w := connectedComponentIn_eq hwx
    exact hyx (h2 ▸ h1 ▸ hmem y hy)
  have hfin : ∀ s : Set ℂ, ((fun x => inside (K x)) '' s).Finite := fun s =>
    ((finite_range_connectedComponentIn Γ).image inside).subset (by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨K x, ⟨x, rfl⟩, rfl⟩)
  obtain ⟨y, ⟨hyΓ, hyz⟩, hmin⟩ := Set.Finite.exists_minimalFor' (fun x => inside (K x))
    {y | y ∈ Γ ∧ inside (K y) ⊆ inside (K z)} (hfin _) ⟨z, hz, Subset.rfl⟩
  refine ⟨y, hyΓ, hyz, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hwI, hwΓ⟩
  have hwy : w ∉ K y := fun h => (disjoint_inside (K y)).le_bot ⟨hwI, h⟩
  have hcell : cell (K w) ⊆ inside (K y) :=
    (hJc y hyΓ).cell_subset_inside_of_mem (hJc w hwΓ) (hdisj y w hwΓ hwy) (hmem w hwΓ)
      (Or.inl hwI)
  have hle : inside (K w) ⊆ inside (K y) := (inside_subset_cell _).trans hcell
  have hge : inside (K y) ⊆ inside (K w) := hmin ⟨hwΓ, hle.trans hyz⟩ hle
  exact (disjoint_inside (K w)).le_bot ⟨hge (hcell (subset_cell _ (hmem w hwΓ))), hmem w hwΓ⟩

/-- **A free complementary domain and two marked points.**  Let the non-empty set `Γ` in the
plane have finitely many connected components, all of them Jordan curves, and let `z₀`, `z₁` be
two points.  Then some component of `Γ` either has an inside that does not meet `Γ` and does not
contain both points, or has an outside that does not meet `Γ` and contains neither point.  The
second case is only needed when every curve of `Γ` has both points inside. -/
theorem exists_free_inside_or_outside [Finite (ConnectedComponents ↥Γ)] (hne : Γ.Nonempty)
    (hJ : ∀ x ∈ Γ, ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn Γ x) (z₀ z₁ : ℂ) :
    ∃ x ∈ Γ,
      (inside (connectedComponentIn Γ x) ∩ Γ = ∅ ∧
        ¬ (z₀ ∈ inside (connectedComponentIn Γ x) ∧ z₁ ∈ inside (connectedComponentIn Γ x))) ∨
      (outside (connectedComponentIn Γ x) ∩ Γ = ∅ ∧
        z₀ ∈ inside (connectedComponentIn Γ x) ∧ z₁ ∈ inside (connectedComponentIn Γ x)) := by
  set K : ℂ → Set ℂ := fun x => connectedComponentIn Γ x with hK
  have hJc : ∀ x ∈ Γ, IsJordanCurve (K x) := fun x hx => hJ x hx
  have hmem : ∀ x ∈ Γ, x ∈ K x := fun x hx => mem_connectedComponentIn hx
  have hdisj : ∀ x y, y ∈ Γ → y ∉ K x → Disjoint (K y) (K x) := by
    intro x y hy hyx
    rw [Set.disjoint_left]
    intro w hwy hwx
    have h1 : K y = K w := connectedComponentIn_eq hwy
    have h2 : K x = K w := connectedComponentIn_eq hwx
    exact hyx (h2 ▸ h1 ▸ hmem y hy)
  have hfin : ∀ s : Set ℂ, ((fun x => inside (K x)) '' s).Finite := fun s =>
    ((finite_range_connectedComponentIn Γ).image inside).subset (by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨K x, ⟨x, rfl⟩, rfl⟩)
  by_cases hex : ∃ x ∈ Γ, inside (K x) ∩ Γ = ∅ ∧ ¬ (z₀ ∈ inside (K x) ∧ z₁ ∈ inside (K x))
  · obtain ⟨x, hx, h⟩ := hex
    exact ⟨x, hx, Or.inl h⟩
  · -- both points lie inside every curve: a curve with the largest inside has a free outside
    push Not at hex
    have hall : ∀ x ∈ Γ, z₀ ∈ inside (K x) ∧ z₁ ∈ inside (K x) := by
      intro x hx
      obtain ⟨y, hy, hyx, hfree⟩ := exists_free_inside_of_subset hJ hx
      exact ⟨hyx (hex y hy hfree).1, hyx (hex y hy hfree).2⟩
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y, hyΓ, hmax⟩ := Set.Finite.exists_maximalFor' (fun x => inside (K x)) Γ
      (hfin _) ⟨x₀, hx₀⟩
    refine ⟨y, hyΓ, Or.inr ⟨?_, hall y hyΓ⟩⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzO, hzΓ⟩
    have hzy : z ∉ K y := fun h => (disjoint_outside (K y)).le_bot ⟨hzO, h⟩
    have hd : Disjoint (K z) (K y) := hdisj y z hzΓ hzy
    have hzout : K z ⊆ outside (K y) :=
      subset_outside_of_isPreconnected (hJc z hzΓ).isPreconnected hd (hmem z hzΓ) hzO
    have hyy : y ∈ K y := hmem y hyΓ
    rcases subset_inside_or_subset_outside (hJc y hyΓ).isPreconnected hd.symm with h | h
    · -- the curve of `y` inside the curve of `z`: against the choice of `y`
      have hcell : cell (K y) ⊆ inside (K z) :=
        (hJc z hzΓ).cell_subset_inside_of_mem (hJc y hyΓ) hd.symm hyy (Or.inl (h hyy))
      have hge : inside (K z) ⊆ inside (K y) := hmax hzΓ ((inside_subset_cell _).trans hcell)
      exact (disjoint_inside (K y)).le_bot ⟨hge (h hyy), hyy⟩
    · -- the two curves outside each other: the point `z₀` is inside both
      have hcell : cell (K y) ⊆ outside (K z) := (hJc y hyΓ).cell_subset_outside h hzout
      exact (disjoint_inside_outside (K z)).le_bot
        ⟨(hall z hzΓ).1, hcell (inside_subset_cell _ (hall y hyΓ).1)⟩

end PlaneCurve
