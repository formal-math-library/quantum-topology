/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Linear independence by counting

A linear map on a filtered module is injective if the top parts of the images of generators of each
layer are linearly independent.  Independence of generators follows from that of any family of the
same size in their span, and products of independent families of functions in different variables
are independent.

## Main results

* `FurtherTheorems.SLnInjective.linearIndependent_of_mem_span`: independence by counting.
* `FurtherTheorems.SLnInjective.linearIndependent_pi_prod`: products in different variables.
* `FurtherTheorems.SLnInjective.mem_span_of_update`: spanning in one variable after the other.
* `FurtherTheorems.SLnInjective.eq_zero_of_filtration`: the criterion for injectivity.
-/

open Function

namespace FurtherTheorems.SLnInjective

variable {R : Type*} [CommRing R]

/-- **Independence by counting.**  If the span of finitely many vectors `g i` contains as many
linearly independent vectors, the vectors `g i` are linearly independent. -/
theorem linearIndependent_of_mem_span {ι A : Type*} [Finite ι] [AddCommGroup A] [Module R A]
    {s g : ι → A} (hs : LinearIndependent R s) (h : ∀ i, s i ∈ Submodule.span R (Set.range g)) :
    LinearIndependent R g := by
  have hinj : Injective (Finsupp.linearCombination R fun i => (⟨s i, h i⟩ :
      Submodule.span R (Set.range g))) := by
    refine (LinearIndependent.of_comp (Submodule.span R (Set.range g)).subtype ?_ :)
    exact hs
  have hsurj : Surjective ((Finsupp.linearCombination R g).codRestrict
      (Submodule.span R (Set.range g)) fun c => by
        rw [← Finsupp.range_linearCombination]; exact ⟨c, rfl⟩) := by
    rintro ⟨y, hy⟩
    rw [← Finsupp.range_linearCombination] at hy
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, Subtype.ext hc⟩
  have : Module.Finite R (Submodule.span R (Set.range g)) :=
    Module.Finite.span_of_finite R (Set.finite_range g)
  have key := OrzechProperty.injective_of_surjective_of_injective _ _ hinj hsurj
  exact fun a b hab => key (Subtype.ext hab)

/-- **Products in different variables.**  If for every `f` the functions `a f i` are linearly
independent, then so are their products over `f`, as functions of all the variables. -/
theorem linearIndependent_pi_prod {F : Type*} [Fintype F] {ι X : F → Type*}
    {a : ∀ f, ι f → X f → R} (ha : ∀ f, LinearIndependent R (a f)) :
    LinearIndependent R fun (i : ∀ f, ι f) (x : ∀ f, X f) => ∏ f, a f (i f) (x f) := by
  classical
  refine linearIndependent_iff'.2 fun S c hc j hj => ?_
  have key : ∀ s : Finset F, ∀ x : ∀ f, X f,
      ∑ i ∈ S with ∀ f ∈ s, i f = j f, c i * ∏ f ∈ sᶜ, a f (i f) (x f) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x
      simpa [Finset.sum_apply] using congrFun hc x
    | insert f s hf ih =>
      intro x
      have h := linearIndependent_iff'.1 (ha f)
        ((S.filter fun i => ∀ g ∈ s, i g = j g).image fun i => i f)
        (fun t => ∑ i ∈ S with (∀ g ∈ s, i g = j g) ∧ i f = t,
          c i * ∏ g ∈ (insert f s)ᶜ, a g (i g) (x g)) ?_
      · by_cases hjf : j f ∈ (S.filter fun i => ∀ g ∈ s, i g = j g).image fun i => i f
        · refine (Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl).trans
            (h (j f) hjf)
          simp [and_comm]
        · refine Finset.sum_eq_zero fun i hi => absurd (Finset.mem_image.2 ⟨i, ?_, ?_⟩) hjf
          · simp only [Finset.mem_filter, Finset.mem_insert] at hi ⊢
            exact ⟨hi.1, fun g hg => hi.2 g (.inr hg)⟩
          · exact (Finset.mem_filter.1 hi).2 f (Finset.mem_insert_self f s)
      · funext y
        have := ih (update x f y)
        rw [← Finset.sum_fiberwise_of_maps_to (t := (S.filter fun i => ∀ g ∈ s, i g = j g).image
          fun i => i f) (g := fun i => i f) fun i hi => Finset.mem_image_of_mem _ hi] at this
        rw [Finset.sum_apply, Pi.zero_apply, ← this]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.filter_filter, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hif : i f = t := (Finset.mem_filter.1 hi).2.2
        have hs : sᶜ = insert f (insert f s)ᶜ := by
          ext g
          by_cases hg : g = f <;> simp [hg, hf]
        rw [hs, Finset.prod_insert (by simp), update_self, hif, mul_assoc]
        congr 1
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun g hg => ?_
        rw [update_of_ne]
        rintro rfl
        simp at hg
  by_cases hX : Nonempty (∀ f, X f)
  · obtain ⟨x⟩ := hX
    have := key Finset.univ x
    rwa [Finset.sum_eq_single j, Finset.compl_univ, Finset.prod_empty, mul_one] at this
    · exact fun i hi hij => absurd (funext fun f => (Finset.mem_filter.1 hi).2 f
        (Finset.mem_univ f)) hij
    · exact fun h => absurd (Finset.mem_filter.2 ⟨hj, fun _ _ => rfl⟩) h
  · obtain ⟨f, hf⟩ : ∃ f, IsEmpty (X f) := by
      by_contra! h
      exact hX ⟨fun f => (h f).some⟩
    exact linearIndependent_iff'.1 (ha f) {j f} (fun _ => c j) (funext fun x => hf.elim x) (j f)
      (Finset.mem_singleton_self _)

/-- **Spanning in one variable after the other.**  If the values of a function of several variables
lie, for each variable, in the span of the values at the points `g f y` in this variable, they lie
in the span of the values at the points with all coordinates of this kind. -/
theorem mem_span_of_update {F : Type*} [Finite F] [DecidableEq F] {X Y : F → Type*} {Q : Type*}
    [AddCommGroup Q] [Module R Q] (L : (∀ f, X f) → Q) (g : ∀ f, Y f → X f)
    (h : ∀ x f, L x ∈ Submodule.span R (Set.range fun y => L (update x f (g f y))))
    (x : ∀ f, X f) :
    L x ∈ Submodule.span R (Set.range fun y : ∀ f, Y f => L fun f => g f (y f)) := by
  have key : ∀ s : Finset F, ∀ x : ∀ f, X f, (∀ f ∉ s, ∃ y, g f y = x f) →
      L x ∈ Submodule.span R (Set.range fun y : ∀ f, Y f => L fun f => g f (y f)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose y hy using fun f => hx f (Finset.notMem_empty f)
      exact Submodule.subset_span ⟨y, congrArg L (funext hy)⟩
    | insert f s _ ih =>
      intro x hx
      refine Submodule.span_le.2 ?_ (h x f)
      rintro _ ⟨y, rfl⟩
      refine ih _ fun f' hf' => ?_
      by_cases he : f' = f
      · subst he
        exact ⟨y, by rw [update_self]⟩
      · rw [update_of_ne he]
        exact hx f' (by simp [he, hf'])
  have := Fintype.ofFinite F
  exact key Finset.univ x fun f hf => absurd (Finset.mem_univ f) hf

/-- **The criterion for injectivity.**  Let every element of the submodule `N k` of `M` be a
combination of vectors `g k i`, up to an element of some `N l` with `l < k`, and let `π k` be linear
maps that vanish on the images under `T` of the `N l` with `l < k`.  If the vectors
`π k (T (g k i))` are linearly independent for every `k`, then `T` is injective on every `N k`. -/
theorem eq_zero_of_filtration {M A B : Type*} [AddCommGroup M] [Module R M] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (T : M →ₗ[R] A) {N : ℕ → Submodule R M}
    {ι : ℕ → Type*} {g : ∀ k, ι k → M} {π : ℕ → A →ₗ[R] B}
    (hN : ∀ k, ∀ x ∈ N k, ∃ y ∈ Submodule.span R (Set.range (g k)),
      x - y = 0 ∨ ∃ l < k, x - y ∈ N l)
    (hπ : ∀ k, ∀ l < k, ∀ x ∈ N l, π k (T x) = 0)
    (hg : ∀ k, LinearIndependent R fun i => π k (T (g k i))) {k : ℕ} {x : M} (hx : x ∈ N k)
    (h0 : T x = 0) : x = 0 := by
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    obtain ⟨y, hy, hxy⟩ := hN k x hx
    have hy0 : π k (T y) = 0 := by
      have hd : π k (T (x - y)) = 0 := by
        obtain h | ⟨l, hl, h⟩ := hxy
        · rw [h, map_zero, map_zero]
        · exact hπ k l hl _ h
      rwa [map_sub, h0, zero_sub, map_neg, neg_eq_zero] at hd
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
    have hc : c = 0 := by
      refine linearIndependent_iff.1 (hg k) c ?_
      rw [Finsupp.linearCombination_apply, ← hy0]
      simp [Finsupp.sum, map_sum]
    subst hc
    simp only [Finsupp.sum_zero_index, sub_zero] at hxy
    obtain h | ⟨l, hl, h⟩ := hxy
    · exact h
    · exact ih l hl h h0

end FurtherTheorems.SLnInjective
