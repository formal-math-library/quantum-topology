/-
Dimensions of morphism spaces out of an object that is put together from pieces whose cohomology
vanishes in odd degrees.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Objects made of pieces with even cohomology

Let `B` be an object of a triangulated category that is linear over a field.  If an object is an
iterated extension of pieces `G` without morphisms `G ⟶ B⟦n⟧` for odd `n`, then the long exact
sequences split and the dimensions of the spaces of morphisms to `B⟦n⟧` add up.

* `ComparisonTheorems.GeometricCanonicalBasis.finrank_hom_eq_card`: if each piece has only one nonzero
  space of morphisms, of dimension one and in degree `2 c`, the dimension for the whole object is
  the number of pieces with `2 c = n`.
-/

open CategoryTheory Pretriangulated Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The morphisms `X⟦a⟧ ⟶ B⟦n⟧` are zero as soon as the morphisms `X ⟶ B⟦m⟧` with `m + a = n`
are. -/
theorem eq_zero_of_shift {X B : C} {a m n : ℤ} (h : m + a = n)
    (h0 : ∀ f : X ⟶ B⟦m⟧, f = 0) (f : X⟦a⟧ ⟶ B⟦n⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := (shiftFunctor C a).map_surjective
    (f ≫ (shiftFunctorAdd' C m a n h).hom.app B)
  rw [h0 g, Functor.map_zero] at hg
  rw [← cancel_mono ((shiftFunctorAdd' C m a n h).hom.app B), ← hg, zero_comp]

variable [HasZeroObject C] [Pretriangulated C] {k : Type*} [Field k] [Linear k C]

variable (k) in
/-- In a distinguished triangle whose outer objects have no morphisms to the odd shifts of `B`, the
same is true for the middle object, and the dimensions add up. -/
theorem finrank_hom_of_distinguished {T : Triangle C} (hT : T ∈ distTriang C) {B : C}
    (h₁ : ∀ n : ℤ, Odd n → ∀ f : T.obj₁ ⟶ B⟦n⟧, f = 0)
    (h₃ : ∀ n : ℤ, Odd n → ∀ f : T.obj₃ ⟶ B⟦n⟧, f = 0)
    (hf₁ : ∀ n : ℤ, FiniteDimensional k (T.obj₁ ⟶ B⟦n⟧))
    (hf₃ : ∀ n : ℤ, FiniteDimensional k (T.obj₃ ⟶ B⟦n⟧)) :
    (∀ n : ℤ, Odd n → ∀ f : T.obj₂ ⟶ B⟦n⟧, f = 0) ∧
      ∀ n : ℤ, FiniteDimensional k (T.obj₂ ⟶ B⟦n⟧) ∧
        Module.finrank k (T.obj₂ ⟶ B⟦n⟧) =
          Module.finrank k (T.obj₁ ⟶ B⟦n⟧) + Module.finrank k (T.obj₃ ⟶ B⟦n⟧) := by
  have h₂ : ∀ n : ℤ, Odd n → ∀ f : T.obj₂ ⟶ B⟦n⟧, f = 0 := fun n hn f => by
    obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f (h₁ n hn _)
    rw [h₃ n hn g, comp_zero]
  refine ⟨h₂, fun n => ?_⟩
  rcases Int.even_or_odd n with hn | hn
  · let p : (T.obj₂ ⟶ B⟦n⟧) →ₗ[k] (T.obj₁ ⟶ B⟦n⟧) := Linear.leftComp k _ T.mor₁
    let q : (T.obj₃ ⟶ B⟦n⟧) →ₗ[k] (T.obj₂ ⟶ B⟦n⟧) := Linear.leftComp k _ T.mor₂
    have hq : Function.Injective q := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      obtain ⟨g, rfl⟩ := T.yoneda_exact₃ hT f hf
      rw [eq_zero_of_shift (sub_add_cancel n 1) (h₁ _ (hn.sub_odd odd_one)) g, comp_zero]
    have hp : Function.Surjective p := fun f => by
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f
        (eq_zero_of_shift (by lia : n + 1 + -1 = n) (h₃ _ (hn.add_odd odd_one)) _)
      exact ⟨g, hg.symm⟩
    have hpq : Function.Exact q p := fun f => by
      refine ⟨fun hf => ?_, ?_⟩
      · obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT f hf
        exact ⟨g, hg.symm⟩
      · rintro ⟨g, rfl⟩
        change T.mor₁ ≫ T.mor₂ ≫ g = 0
        rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]
    have : FiniteDimensional k (T.obj₂ ⟶ B⟦n⟧) := Module.Finite.of_exact hpq hp
    refine ⟨this, ?_⟩
    rw [← p.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hp, finrank_top,
      hpq.linearMap_ker_eq, LinearMap.finrank_range_of_inj hq]
  · have h : ∀ X : C, (∀ f : X ⟶ B⟦n⟧, f = 0) → Subsingleton (X ⟶ B⟦n⟧) := fun X hX =>
      ⟨fun f g => (hX f).trans (hX g).symm⟩
    have := h _ (h₁ n hn)
    have := h _ (h₂ n hn)
    have := h _ (h₃ n hn)
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton,
      Module.finrank_zero_of_subsingleton]

variable (k) in
/-- An object is built in `r` steps from pieces `G 0, …, G (r - 1)`, which have no morphisms to the
odd shifts of `B`.  Then the same is true for the object, and the dimension of the space of
morphisms to `B⟦n⟧` is the sum of the dimensions for the pieces. -/
theorem finrank_hom_eq_sum {B : C} (r : ℕ) (Q G : ℕ → C) (h0 : IsZero (Q r))
    (hQ : ∀ i < r, ∃ (f : G i ⟶ Q i) (g : Q i ⟶ Q (i + 1)) (h : Q (i + 1) ⟶ (G i)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C)
    (hG : ∀ i < r, ∀ n : ℤ, Odd n → ∀ f : G i ⟶ B⟦n⟧, f = 0)
    (hf : ∀ i < r, ∀ n : ℤ, FiniteDimensional k (G i ⟶ B⟦n⟧)) :
    (∀ n : ℤ, Odd n → ∀ f : Q 0 ⟶ B⟦n⟧, f = 0) ∧
      ∀ n : ℤ, FiniteDimensional k (Q 0 ⟶ B⟦n⟧) ∧
        Module.finrank k (Q 0 ⟶ B⟦n⟧) =
          ∑ i ∈ Finset.range r, Module.finrank k (G i ⟶ B⟦n⟧) := by
  induction r generalizing Q G with
  | zero =>
    have (n : ℤ) : Subsingleton (Q 0 ⟶ B⟦n⟧) := ⟨h0.eq_of_src⟩
    exact ⟨fun n _ f => h0.eq_of_src _ _, fun n => ⟨inferInstance,
      Module.finrank_zero_of_subsingleton⟩⟩
  | succ r ih =>
    obtain ⟨h₃, h₃'⟩ := ih (fun i => Q (i + 1)) (fun i => G (i + 1)) h0
      (fun i hi => hQ _ (Nat.succ_lt_succ hi)) (fun i hi => hG _ (Nat.succ_lt_succ hi))
      fun i hi => hf _ (Nat.succ_lt_succ hi)
    obtain ⟨f, g, h, hT⟩ := hQ 0 r.succ_pos
    obtain ⟨h₂, h₂'⟩ := finrank_hom_of_distinguished k hT (hG 0 r.succ_pos) h₃ (hf 0 r.succ_pos)
      fun n => (h₃' n).1
    refine ⟨h₂, fun n => ⟨(h₂' n).1, (h₂' n).2.trans ?_⟩⟩
    rw [Finset.sum_range_succ', add_comm]
    exact congrArg (· + _) (h₃' n).2

variable (k) in
/-- An object is built in `r` steps from pieces, and the `i`-th piece has only one nonzero space of
morphisms to a shift of `B`, of dimension one and in degree `2 (c i)`.  Then the dimension of the
space of morphisms to `B⟦n⟧` is the number of pieces with `2 (c i) = n`. -/
theorem finrank_hom_eq_card {B : C} (r : ℕ) (Q G : ℕ → C) (c : ℕ → ℤ) (h0 : IsZero (Q r))
    (hQ : ∀ i < r, ∃ (f : G i ⟶ Q i) (g : Q i ⟶ Q (i + 1)) (h : Q (i + 1) ⟶ (G i)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C)
    (hG : ∀ i < r, ∀ n : ℤ, n ≠ 2 * c i → ∀ f : G i ⟶ B⟦n⟧, f = 0)
    (hc : ∀ i < r, Module.finrank k (G i ⟶ B⟦2 * c i⟧) = 1) :
    (∀ n : ℤ, Odd n → ∀ f : Q 0 ⟶ B⟦n⟧, f = 0) ∧
      ∀ n : ℤ, FiniteDimensional k (Q 0 ⟶ B⟦n⟧) ∧
        Module.finrank k (Q 0 ⟶ B⟦n⟧) = ((Finset.range r).filter fun i => 2 * c i = n).card := by
  have hsub (i) (hi : i < r) (n : ℤ) (hn : n ≠ 2 * c i) : Subsingleton (G i ⟶ B⟦n⟧) :=
    ⟨fun f g => (hG i hi n hn f).trans (hG i hi n hn g).symm⟩
  obtain ⟨h₁, h₂⟩ := finrank_hom_eq_sum k r Q G h0 hQ
    (fun i hi n hn => hG i hi n fun h => Int.not_even_iff_odd.2 hn (h ▸ even_two_mul _))
    fun i hi n => by
      by_cases hn : n = 2 * c i
      · subst hn
        exact Module.finite_of_finrank_eq_succ (hc i hi)
      · have := hsub i hi n hn
        infer_instance
  refine ⟨h₁, fun n => ⟨(h₂ n).1, (h₂ n).2.trans ?_⟩⟩
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  split_ifs with hn
  · subst hn
    exact hc i hi
  · have := hsub i hi n (Ne.symm hn)
    exact Module.finrank_zero_of_subsingleton

end ComparisonTheorems.GeometricCanonicalBasis
