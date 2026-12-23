/-
Weiss descent for series without coefficients of low weight.
-/
import Canon.Lemmas.FieldTheory.WeissDescentCriterion

/-!
# Descent on the steps of a filtration by weights

When the Čech complexes of a precosheaf of complexes of series are exact coefficient by coefficient,
so are those of the series without coefficients of low weight.  If the differential does not lower
the weight these series satisfy descent too.

* `satisfiesSeriesDescent_truncated`: the criterion.
-/

open TopologicalSpace

universe u v w

/-- **Descent on the steps of a filtration.**  In the situation of `satisfiesSeriesDescent_of_exact`
the series without coefficients of weight below `k` satisfy descent when the differential keeps
them. -/
theorem satisfiesSeriesDescent_truncated {X : Type w} [TopologicalSpace X] {α : Type u}
    {P : α → Type v} [∀ a, AddCommGroup (P a)] {S : Opens X → ℤ → Set (∀ a, P a)}
    {d : (∀ a, P a) → ∀ a, P a} {T : Opens X → ℤ → ∀ a, AddSubgroup (P a)}
    {dep : α → Finset α} (hT : Cech.IsLocallyFiniteComplex T dep d)
    (hS : ∀ U q x, x ∈ S U q ↔ ∀ a, x a ∈ T U q a)
    (hexact : ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X), U.IsWeissCover V → ∀ q a,
      (∀ (p : ℕ) (f : Cech.Chain ι (P a) (p + 1)), (∀ J, f J ∈ T (⨅ i, V (J i)) q a) →
        Cech.boundary ℤ p f = 0 → ∃ g : Cech.Chain ι (P a) (p + 2),
          (∀ J, g J ∈ T (⨅ i, V (J i)) q a) ∧ Cech.boundary ℤ (p + 1) g = f) ∧
      (∀ f : Cech.Chain ι (P a) 0, (∀ J, f J ∈ T (⨅ i, V (J i)) q a) →
        Cech.augmentation ℤ f = 0 → ∃ g : Cech.Chain ι (P a) 1,
          (∀ J, g J ∈ T (⨅ i, V (J i)) q a) ∧ Cech.boundary ℤ 0 g = f) ∧
      ∀ y ∈ T U q a, ∃ g : Cech.Chain ι (P a) 0,
        (∀ J, g J ∈ T (⨅ i, V (J i)) q a) ∧ Cech.augmentation ℤ g = y) {wt : α → ℕ} {k : ℕ}
    (hd : ∀ U q, ∀ x ∈ S U q, (∀ a, wt a < k → x a = 0) → ∀ a, wt a < k → d x a = 0) :
    SatisfiesSeriesDescent (fun U q => {x ∈ S U q | ∀ a, wt a < k → x a = 0}) d := by
  have hle : ∀ {U q a x}, x ∈ (if wt a < k then ⊥ else T U q a) → x ∈ T U q a := by
    intro U q a x hx
    split_ifs at hx with h
    · rw [(AddSubgroup.mem_bot.1 hx)]
      exact zero_mem _
    · exact hx
  have hiff : ∀ {U q} {x : ∀ a, P a}, (∀ a, x a ∈ (if wt a < k then ⊥ else T U q a)) ↔
      (∀ a, x a ∈ T U q a) ∧ ∀ a, wt a < k → x a = 0 := by
    refine fun {U q x} => ⟨fun h => ⟨fun a => hle (h a), fun a ha => ?_⟩, fun h a => ?_⟩
    · simpa [ha] using h a
    · split_ifs with ha
      · exact h.2 a ha
      · exact h.1 a
  refine satisfiesSeriesDescent_of_exact (T := fun U q a => if wt a < k then ⊥ else T U q a)
    (dep := dep)
    { mono := fun h q a => ?_
      bound := fun a => ?_
      d_mem := fun U q x hx => ?_
      d_add := fun U q x y hx hy => hT.d_add U q x y (fun a => hle (hx a)) fun a => hle (hy a)
      d_congr := fun U q x y hx hy =>
        hT.d_congr U q x y (fun a => hle (hx a)) fun a => hle (hy a)
      d_d := fun U q x hx => hT.d_d U q x fun a => hle (hx a) }
    (fun U q x => ?_) fun U ι V hV q a => ?_
  · split_ifs
    exacts [le_rfl, hT.mono h q a]
  · obtain ⟨N, hN⟩ := hT.bound a
    exact ⟨N, fun U q hq => by rw [hN U q hq, ite_self]⟩
  · rw [hiff] at hx ⊢
    exact ⟨hT.d_mem U q x hx.1, hd U q x ((hS U q x).2 hx.1) hx.2⟩
  · exact (and_congr_left' (hS U q x)).trans hiff.symm
  · by_cases ha : wt a < k
    · simpa only [if_pos ha] using Cech.exact_bot
    · simpa only [if_neg ha] using hexact U ι V hV q a
