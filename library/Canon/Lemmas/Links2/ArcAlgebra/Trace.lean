/-
The trace of an arc algebra is symmetric and non-degenerate.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Pairing
import Canon.Published2.ArcAlgebra

/-!
# The trace of an arc algebra

The trace of a product is the sum of the pairings of the components, so the arc algebras of a
commutative Frobenius algebra are symmetric algebras.
-/

open scoped TensorProduct

noncomputable section

namespace Published2.ArcAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {P Q ι : Type*} [Finite P] [Fintype ι] (m : ι → (P ≃ Q))

/-- The trace of a product is the sum of the pairings of the components. -/
theorem trace_mul (x y : ArcAlgebra R A m) :
    ArcAlgebra.trace R A m (x * y) = ∑ b, ∑ a, pairing R A (m b) (m a) (x b a) (y a b) :=
  Finset.sum_congr rfl fun b _ => (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun a _ => counitPow_mulSummand R A (m b) (m a) (x b a) (y a b))

/-- The trace is symmetric. -/
theorem trace_mul_comm (x y : ArcAlgebra R A m) :
    ArcAlgebra.trace R A m (x * y) = ArcAlgebra.trace R A m (y * x) := by
  rw [trace_mul, trace_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => pairing_comm R A _ _ _ _

variable [DecidableEq ι]

/-- The element of an arc algebra with one component, in `F_A(W(b)a)`. -/
def single (b a : ι) (x : Summand R A (m b) (m a)) : ArcAlgebra R A m :=
  Pi.single b (Pi.single a x)

/-- The component of an element with one component. -/
theorem single_same (b a : ι) (x : Summand R A (m b) (m a)) : single R A m b a x b a = x := by
  rw [single, Pi.single_eq_same, Pi.single_eq_same]

/-- The other components of an element with one component vanish. -/
theorem single_of_ne {b a b' a' : ι} (x : Summand R A (m b) (m a)) (h : b' ≠ b ∨ a' ≠ a) :
    single R A m b a x b' a' = 0 := by
  rw [single]
  by_cases h1 : b' = b
  · subst h1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (h.resolve_left fun h => h rfl)]
  · rw [Pi.single_eq_of_ne h1, Pi.zero_apply]

/-- The product of two elements with one component each. -/
theorem single_mul_single (c b a : ι) (y : Summand R A (m c) (m b)) (x : Summand R A (m b) (m a)) :
    single R A m c b y * single R A m b a x =
      single R A m c a (mulSummand R A (m c) (m b) (m a) y x) := by
  funext c' a'
  refine (Fintype.sum_eq_single b fun d hd => ?_).trans ?_
  · rw [single_of_ne R A m x (.inl hd), map_zero]
  · by_cases h : c' = c ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := h
      rw [single_same, single_same, single_same]
    · rw [single_of_ne R A m _ (not_and_or.1 h)]
      rcases not_and_or.1 h with h | h
      · rw [single_of_ne R A m y (.inl h), LinearMap.map_zero₂]
      · rw [single_of_ne R A m x (.inr h), map_zero]

/-- The trace of a product with an element that has one component. -/
theorem trace_mul_single (x : ArcAlgebra R A m) (b a : ι) (y : Summand R A (m a) (m b)) :
    ArcAlgebra.trace R A m (x * single R A m a b y) = pairing R A (m b) (m a) (x b a) y := by
  rw [trace_mul, Fintype.sum_eq_single b fun c hc => ?_, Fintype.sum_eq_single a fun c hc => ?_,
    single_same]
  · rw [single_of_ne R A m y (.inl hc), map_zero]
  · exact Finset.sum_eq_zero fun d _ => by rw [single_of_ne R A m y (.inr hc), map_zero]

/-- The trace is non-degenerate. -/
theorem eq_zero_of_trace_mul_eq_zero (x : ArcAlgebra R A m)
    (h : ∀ y, ArcAlgebra.trace R A m (x * y) = 0) : x = 0 :=
  funext fun b => funext fun a => eq_zero_of_pairing_eq_zero R A (m b) (m a) (x b a) fun y =>
    (trace_mul_single R A m x b a y).symm.trans (h _)

end Published2.ArcAlgebra
