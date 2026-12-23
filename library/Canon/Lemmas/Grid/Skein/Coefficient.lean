/-
Lemmas only: coefficients of the differential that counts rectangles avoiding a set of cells.
-/
import Canon.Lemmas.Grid.TileSurface.AvoidingComplex

/-!
# Coefficients of the rectangle differential

The coefficient at a state of the boundary of a chain depends only on the rectangles that start in
a set supporting the chain and end at that state.
-/

open Finsupp

namespace Grid

variable {n : ℕ} {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ}
  {Q Q' : Set (Fin n × Fin n)} {A : Set (Equiv.Perm (Fin n))} {x : Equiv.Perm (Fin n)}
  {z : Equiv.Perm (Fin n) →₀ k}

open Classical in
/-- Coefficients agree when the rectangles ending there do. -/
theorem avoidingBoundary_apply_congr (hz : z ∈ supported k k A)
    (h : ∀ r : EmptyRectB n, r.src ∈ A → r.tgt = x → (r.rect.Avoids Q ↔ r.rect.Avoids Q')) :
    avoidingBoundary k S Q z x = avoidingBoundary k S Q' z x := by
  rw [supported_eq_span_single] at hz
  refine Submodule.span_induction
    (p := fun z _ => avoidingBoundary k S Q z x = avoidingBoundary k S Q' z x) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, hy, rfl⟩
    simp only [avoidingBoundary_single, Finsupp.finsetSum_apply]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hs : r.src = y
    · by_cases ht : r.tgt = x
      · simp [h r (hs ▸ hy) ht]
      · simp [hs, ht]
    · simp [hs]
  · simp
  · intro a b _ _ ha hb
    simp [ha, hb]
  · intro a b _ hb
    simp [hb]

open Classical in
/-- A coefficient vanishes when no rectangle ends there. -/
theorem avoidingBoundary_apply_eq_zero (hz : z ∈ supported k k A)
    (h : ∀ r : EmptyRectB n, r.src ∈ A → r.tgt = x → ¬ r.rect.Avoids Q) :
    avoidingBoundary k S Q z x = 0 := by
  rw [supported_eq_span_single] at hz
  refine Submodule.span_induction
    (p := fun z _ => avoidingBoundary k S Q z x = 0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, hy, rfl⟩
    simp only [avoidingBoundary_single, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨-, hs, hQ⟩ := Finset.mem_filter.1 hr
    exact single_eq_of_ne fun ht => h r (hs ▸ hy) ht.symm hQ
  · simp
  · intro a b _ _ ha hb
    simp [ha, hb]
  · intro a b _ hb
    simp [hb]

/-- A closed set of states carries a subcomplex. -/
theorem avoidingBoundary_mem_supported (hA : IsClosedUnder Q A) (hz : z ∈ supported k k A) :
    avoidingBoundary k S Q z ∈ supported k k A :=
  (mem_supported k _).2 fun x hx => by
    by_contra hxA
    exact mem_support_iff.1 hx (avoidingBoundary_apply_eq_zero hz fun r hs ht hQ =>
      hxA (ht ▸ (hA r hQ).1 hs))

end Grid
