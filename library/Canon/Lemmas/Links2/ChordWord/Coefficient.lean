/-
The values of different chord diagrams in free Lie algebras are different.
-/
import Canon.Lemmas.Links2.ChordWord.LieValue
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Lie.Free

/-!
# Chord diagrams are determined by their values

In the free Lie algebra on the letters `0, …, m - 1` let `t` be the sum of the `a ⊗ a` over all
letters. The value of a chord diagram with `m` chords at `t` has the coefficient one at its own
words and the coefficient zero at the words of all other diagrams.

## Main result

* `Published2.ChordWord.coeffAt_lieValue`: these coefficients.
-/

open scoped TensorProduct

namespace Published2.ChordWord

open UniversalEnvelopingAlgebra

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type u) [CommRing k] {n m : ℕ}

/-- The coefficient of a family of words in the letters `0, …, m - 1` in a tensor of elements of the
enveloping algebra of the free Lie algebra on these letters. -/
noncomputable def coeffAt (u : Fin n → List (Fin m)) :
    (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (FreeLieAlgebra k (Fin m))) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun l =>
    Finsupp.lapply (FreeMonoid.ofList (u l)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (lift k (FreeLieAlgebra.lift k fun a => MonoidAlgebra.of k (FreeMonoid (Fin m)) (.of a))
        ).toLinearMap)

/-- The coefficients of a tensor of words. -/
theorem coeffAt_tprod (u v : Fin n → List (Fin m)) :
    coeffAt k u (PiTensorProduct.tprod k fun l =>
      ((v l).map fun a => ι k (FreeLieAlgebra.of k a)).prod) = if v = u then 1 else 0 := by
  have h : ∀ l : List (Fin m), lift k (FreeLieAlgebra.lift k fun a =>
      MonoidAlgebra.of k (FreeMonoid (Fin m)) (.of a))
        (l.map fun a => ι k (FreeLieAlgebra.of k a)).prod =
      MonoidAlgebra.single (FreeMonoid.ofList l) 1 := fun l => by
    induction l with
    | nil => simp [MonoidAlgebra.one_def]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, lift_ι_apply, FreeLieAlgebra.lift_of_apply,
        MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]
      rfl
  have h1 : ∀ i, Finsupp.single (FreeMonoid.ofList (v i)) (1 : k) (FreeMonoid.ofList (u i)) =
      if v i = u i then 1 else 0 := fun i => by
    classical
    rw [Finsupp.single_apply]
    exact if_congr FreeMonoid.ofList.injective.eq_iff rfl rfl
  rw [coeffAt, PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h,
    MultilinearMap.mkPiAlgebra_apply]
  refine (Finset.prod_congr rfl fun i _ => h1 i).trans ?_
  split_ifs with e
  · simp [e]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- **The value of a chord diagram has the coefficient one at its own words and zero at the words of
every other diagram.** -/
theorem coeffAt_lieValue (w v : ChordWord (Fin n) (Fin 0) (Fin m)) [Decidable (v.Equivalent w)] :
    coeffAt k (w.word ∘ .inl)
      (v.lieValue (∑ a, FreeLieAlgebra.of k a ⊗ₜ[k] FreeLieAlgebra.of k a)) =
        if v.Equivalent w then 1 else 0 := by
  have h : ∀ σ : Fin m → Fin m, coeffAt k (w.word ∘ .inl) (PiTensorProduct.tprod k fun l =>
      ((v.word (.inl l)).map fun a => ι k (FreeLieAlgebra.of k (σ a))).prod) =
      if (fun l => (v.word (.inl l)).map σ) = w.word ∘ .inl then 1 else 0 := fun σ => by
    rw [← coeffAt_tprod]
    simp only [List.map_map]
    rfl
  have hw : ∀ (w : ChordWord (Fin n) (Fin 0) (Fin m)) a, ∃ l, a ∈ w.word (.inl l) := fun w a => by
    by_contra hn
    push Not at hn
    have := w.count_eq_two a
    simp [Fintype.sum_sum_type, List.count_eq_zero.2 (hn _)] at this
  rw [lieValue_sum_self, map_sum, Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_boole]
  split_ifs with hv
  · obtain ⟨σ, hσ, -⟩ := hv
    have h1 : (Finset.univ.filter fun σ : Fin m → Fin m =>
        (fun l => (v.word (.inl l)).map σ) = w.word ∘ .inl) = {⇑σ} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, funext hσ⟩, fun τ hτ => funext fun a => ?_⟩
      obtain ⟨l, hl⟩ := hw v a
      exact List.map_inj_left.1 ((congrFun (Finset.mem_filter.1 hτ).2 l).trans (hσ l).symm) a hl
    rw [h1, Finset.card_singleton, Nat.cast_one]
  · rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
    intro σ _ h1
    have hσ : σ.Surjective := fun a => by
      obtain ⟨l, hl⟩ := hw w a
      rw [← Function.comp_apply (f := w.word) (g := Sum.inl), ← h1] at hl
      exact (List.mem_map.1 hl).imp fun _ => And.right
    exact hv ⟨.ofBijective σ (Finite.surjective_iff_bijective.1 hσ), fun l => congrFun h1 l,
      fun c => c.elim0⟩

end Published2.ChordWord
