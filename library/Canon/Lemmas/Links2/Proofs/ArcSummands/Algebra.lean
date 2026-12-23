/-
The arc algebra of the crossingless matchings as one of a family of bijections.
-/
import Canon.Lemmas.Khovanov.FrobeniusLaw
import Canon.Lemmas.Links2.ArcAlgebra.Trace
import Canon.Lemmas.Links2.Proofs.ArcSummands.Product

/-!
# The arc algebra of the crossingless matchings

The proofs take the arc algebra of a commutative Frobenius algebra as the direct sum of its summands
over the pairs of crossingless matchings, with a bilinear product. It is the official arc algebra of
the family of bijections that the crossingless matchings give.

## Main results

* `Published2.Links.ArcSummands.algebraEquiv R A n`: the isomorphism of modules.
* `Published2.Links.ArcSummands.mul_algebraEquiv`, `algebraEquiv_one`, `trace_algebraEquiv`: the
  products, the units and the traces agree.
* `Published2.Links.ArcSummands.arcRingTrace_algebraEquiv`: the trace of Khovanov's arc algebra.
-/

open scoped TensorProduct DualNumber

noncomputable section

namespace Published2.Links.ArcSummands

instance (n : ℕ) : Fintype (CrossinglessMatching n) :=
  Fintype.ofInjective CrossinglessMatching.pair fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    subst h
    rfl

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {n : ℕ}

variable (n) in
open scoped Classical in
/-- **The modules.** The official arc algebra of the family of the crossingless matchings, whose
elements are the families of their components, is the direct sum `ArcAlgebra`. -/
def algebraEquiv : Published2.ArcAlgebra R A (arcs (n := n)) ≃ₗ[R] _root_.ArcAlgebra R A n where
  toFun x := (DirectSum.linearEquivFunOnFintype R _ _).symm fun p =>
    summandEquiv R A p.1 p.2 (x p.1 p.2)
  map_add' x y := by
    rw [← map_add]
    exact congrArg _ (funext fun p => map_add (summandEquiv R A p.1 p.2) _ _)
  map_smul' r x := by
    rw [← map_smul]
    exact congrArg _ (funext fun p => map_smul (summandEquiv R A p.1 p.2) r _)
  invFun y := fun b a => (summandEquiv R A b a).symm (y (b, a))
  left_inv x := funext fun b => funext fun a => (summandEquiv R A b a).symm_apply_apply (x b a)
  right_inv y := by
    refine (LinearEquiv.symm_apply_eq _).2 (funext fun p => ?_)
    exact (summandEquiv R A p.1 p.2).apply_symm_apply _

open scoped Classical in
/-- The isomorphism respects the inclusions of the summands. -/
theorem algebraEquiv_single (b a : CrossinglessMatching n)
    (x : Published2.ArcAlgebra.Summand R A (arcs b) (arcs a)) :
    algebraEquiv R A n (Published2.ArcAlgebra.single R A arcs b a x) =
      _root_.ArcAlgebra.single R A b a (summandEquiv R A b a x) := by
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans (funext fun p => ?_)
    (DirectSum.linearEquivFunOnFintype_lof R (b, a) _).symm)
  by_cases h : p = (b, a)
  · subst h
    rw [Pi.single_eq_same, Published2.ArcAlgebra.single_same]
  · rw [Pi.single_eq_of_ne h, Published2.ArcAlgebra.single_of_ne, map_zero]
    by_contra h'
    simp only [not_or, not_not] at h'
    exact h (Prod.ext h'.1 h'.2)

open scoped Classical in
/-- A property of elements of the arc algebra that is preserved by sums and holds on the summands
holds for all elements. -/
theorem single_induction {p : Published2.ArcAlgebra R A (arcs (n := n)) → Prop}
    (x : Published2.ArcAlgebra R A (arcs (n := n)))
    (single : ∀ b a x, p (Published2.ArcAlgebra.single R A arcs b a x))
    (add : ∀ x y, p x → p y → p (x + y)) (zero : p 0) : p x := by
  rw [← (algebraEquiv R A n).symm_apply_apply x]
  induction algebraEquiv R A n x using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add x y hx hy => exact map_add (algebraEquiv R A n).symm x y ▸ add _ _ hx hy
  | of i x =>
    have h := algebraEquiv_single R A i.1 i.2 ((summandEquiv R A i.1 i.2).symm x)
    rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply] at h
    exact h ▸ single _ _ _

open scoped Classical in
/-- The product of elements of two summands that do not fit together. -/
theorem single_mul_single_of_ne {a b b' c : CrossinglessMatching n} (h : b ≠ b')
    (x : Published2.ArcAlgebra.Summand R A (arcs c) (arcs b))
    (y : Published2.ArcAlgebra.Summand R A (arcs b') (arcs a)) :
    Published2.ArcAlgebra.single R A arcs c b x * Published2.ArcAlgebra.single R A arcs b' a y =
      0 :=
  funext fun c' => funext fun a' => Finset.sum_eq_zero fun d _ => by
    by_cases hd : d = b
    · subst hd
      rw [Published2.ArcAlgebra.single_of_ne R A arcs y (.inl h), map_zero]
    · rw [Published2.ArcAlgebra.single_of_ne R A arcs x (.inr hd), LinearMap.map_zero₂]

/-- **The products.** The product `ArcAlgebra.mul`, for the coproduct of `A`, is the official one.
-/
theorem mul_algebraEquiv (x y : Published2.ArcAlgebra R A (arcs (n := n))) :
    _root_.ArcAlgebra.mul Coalgebra.comul (algebraEquiv R A n x) (algebraEquiv R A n y) =
      algebraEquiv R A n (x * y) := by
  classical
  induction x using single_induction with
  | zero => rw [zero_mul, map_zero, map_zero, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single c b x =>
    induction y using single_induction with
    | zero => rw [mul_zero, map_zero, map_zero]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, map_add, h₁, h₂]
    | single b' a y =>
      by_cases h : b' = b
      · subst h
        rw [Published2.ArcAlgebra.single_mul_single, algebraEquiv_single, algebraEquiv_single,
          algebraEquiv_single, mul_single_single, mulSummand_summandEquiv]
      · rw [single_mul_single_of_ne R A (Ne.symm h), map_zero, algebraEquiv_single,
          algebraEquiv_single, _root_.ArcAlgebra.mul, _root_.ArcAlgebra.single,
          DirectSum.toModule_lof, LinearMap.flip_apply, _root_.ArcAlgebra.single,
          DirectSum.toModule_lof, if_neg h, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The units.** The unit of the official arc algebra is `ArcAlgebra.one`. -/
theorem algebraEquiv_one : algebraEquiv R A n 1 = _root_.ArcAlgebra.one R A n := by
  classical
  have h (x : Published2.ArcAlgebra R A (arcs (n := n))) :
      (∑ a, Published2.ArcAlgebra.single R A arcs a a 1) * x = x := by
    induction x using single_induction with
    | zero => exact mul_zero _
    | add x y hx hy => rw [mul_add, hx, hy]
    | single b a x =>
      rw [Finset.sum_mul, Fintype.sum_eq_single b fun d hd => single_mul_single_of_ne R A hd _ _,
        Published2.ArcAlgebra.single_mul_single, Published2.ArcAlgebra.one_mulSummand]
  rw [← h 1, mul_one, map_sum, _root_.ArcAlgebra.one, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => (algebraEquiv_single R A a a 1).trans
    (congrArg _ (PiTensorProduct.reindex_tprod ..))

/-- **The traces.** The trace `ArcAlgebra.trace`, for the counit of `A`, is the official one. -/
theorem trace_algebraEquiv (x : Published2.ArcAlgebra R A (arcs (n := n))) :
    _root_.ArcAlgebra.trace Coalgebra.counit (algebraEquiv R A n x) =
      Published2.ArcAlgebra.trace R A arcs x := by
  classical
  induction x using single_induction with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single b a x =>
    have h₀ (d : CrossinglessMatching n) (h : d ≠ b ∨ d ≠ a) : FrobeniusAlgebra.counitPow
        (Coalgebra.counit : A →ₗ[R] R) _ (Published2.ArcAlgebra.single R A arcs b a x d d) = 0 := by
      rw [Published2.ArcAlgebra.single_of_ne R A arcs x h, map_zero]
    rw [algebraEquiv_single]
    by_cases h : b = a
    · subst h
      rw [trace_single, summandEquiv, counitPow_reindex]
      refine Eq.trans ?_ (Fintype.sum_eq_single b fun d hd => h₀ d (.inl hd)).symm
      rw [Published2.ArcAlgebra.single_same]
    · rw [_root_.ArcAlgebra.trace, _root_.ArcAlgebra.single, DirectSum.toModule_lof, if_neg h,
        LinearMap.zero_apply]
      exact (Finset.sum_eq_zero fun d _ => h₀ d (not_and_or.1 fun hd => h (hd.1 ▸ hd.2))).symm

section Khovanov

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

/-- **The trace of Khovanov's arc algebra.** The trace `Khovanov.arcRingTrace` is the official one
for Khovanov's Frobenius algebra. -/
theorem arcRingTrace_algebraEquiv (x : Published2.ArcAlgebra ℤ ℤ[ε] (arcs (n := n))) :
    Khovanov.arcRingTrace n (algebraEquiv ℤ ℤ[ε] n x) = Published2.ArcAlgebra.trace ℤ ℤ[ε] arcs x :=
  trace_algebraEquiv ℤ ℤ[ε] x

end Khovanov

end Published2.Links.ArcSummands
