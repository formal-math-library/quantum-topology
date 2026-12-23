/-
Counting the solutions near finitely many models.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Solutions near finitely many models

For large `T` let the solutions at `T` be near one of finitely many models, and near each model let
there be exactly one.  When no solution is near two models, there are as many solutions as models.

## Main results

* `FloerAnalysis.eventually_ncard_eq_of_near`: the count.
-/

open Filter Set Topology

namespace FloerAnalysis

/-- **Solutions near finitely many models** are as many as the models. -/
theorem eventually_ncard_eq_of_near {ι X : Type*} [Finite ι] {A : ℝ → Set X} {R : ℝ → X → Prop}
    {near : ι → ℝ → ℝ → X → Prop}
    (mono : ∀ q T a ε ε', 0 < ε → ε ≤ ε' → near q ε T a → near q ε' T a)
    (exist : ∀ q, ∃ δ > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∃ a ∈ A T, R T a ∧ near q ε T a ∧ ∀ b ∈ A T, near q δ T b → b = a)
    (cover : ∀ ε > 0, ∀ᶠ T in atTop, ∀ a ∈ A T, ∃ q, near q ε T a)
    (sep : ∀ q q', q ≠ q' → ∃ ε > 0, ∀ᶠ T in atTop, ∀ a, near q ε T a → ¬ near q' ε T a) :
    ∀ᶠ T in atTop, (A T).ncard = Nat.card ι ∧ ∀ a ∈ A T, R T a := by
  choose δ hδ hex using exist
  choose s hs hsep using sep
  obtain ⟨ε, ⟨hεδ, hεs⟩, hε⟩ := (((eventually_all.2 fun q => Ioc_mem_nhdsGT (hδ q)).and
    (eventually_all.2 fun q => eventually_all.2 fun q' => eventually_all.2 fun h : q ≠ q' =>
      Ioc_mem_nhdsGT (hs q q' h))).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  filter_upwards [cover ε hε, eventually_all.2 fun q => hex q ε hε,
    eventually_all.2 fun q => eventually_all.2 fun q' => eventually_all.2 fun h : q ≠ q' =>
      hsep q q' h] with T hcover hT hsep
  choose a ha hR hnear huniq using hT
  have hA : A T = range a := by
    refine Subset.antisymm (fun b hb => ?_) (range_subset_iff.2 ha)
    obtain ⟨q, hq⟩ := hcover b hb
    exact ⟨q, (huniq q b hb (mono q T b ε _ hε (hεδ q).2 hq)).symm⟩
  have hinj : Function.Injective a := fun q q' h => by
    by_contra hne
    exact hsep q q' hne (a q) (mono q T _ ε _ hε (hεs q q' hne).2 (hnear q))
      (mono q' T _ ε _ hε (hεs q q' hne).2 (h ▸ hnear q'))
  refine ⟨?_, ?_⟩
  · rw [hA, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
  · rw [hA]
    rintro _ ⟨q, rfl⟩
    exact hR q

end FloerAnalysis
