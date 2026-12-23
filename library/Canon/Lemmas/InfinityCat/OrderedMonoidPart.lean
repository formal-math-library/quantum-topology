import Canon.Lemmas.InfinityCat.OrderedMonoidSteps

/-!
# Small numbers with the action of all numbers

In the extended natural numbers, as a module over themselves, the objects with a last entry `x ≤ 1`
are not closed under the action.

## Main results

* `InfinityCat.OrderedMonoidModule.not_isCommutativeModule_smallNumbers`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits

namespace InfinityCat

namespace OrderedMonoidModule

/-- The objects `(c₁, …, cₙ, x)` of the extended natural numbers with `x ≤ 1`. -/
noncomputable abbrev smallNumbers : (nerve (OrderedElements (actionFunctor ℕ∞))).Subcomplex :=
  fullSubcomplex _ {v | (nerveEquiv v).val (Fin.last _) ∈ Set.Iic 1}

/-- The objects with `x ≤ 1` are no module over the extended natural numbers, as `2 * 1` is not one
of them. -/
theorem not_isCommutativeModule_smallNumbers :
    ¬ IsCommutativeModule (proj ℕ∞) (smallNumbers.ι ≫ toBase ℕ∞)
      (smallNumbers.ι ≫ toAlgebra ℕ∞) := fun h => by
  let x : OrderedElements (actionFunctor ℕ∞) := ⟨MarkedFin.of 1, ![2, 1]⟩
  obtain ⟨⟨e, he⟩, h₁, h₂, -⟩ := h.isCoCartesianFibration.2
    ⟨nerveEquiv.symm x, (vertex_mem_fullSubcomplex_iff _).2 (le_refl (1 : ℕ∞))⟩
    (ComposableArrows.mk₁ (fun _ => MarkedPos.marked () :
      MarkedFin.of.{0} (ι := Unit) 1 ⟶ MarkedFin.of 0)) (ComposableArrows.ext₀ rfl)
  obtain ⟨x', y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : x' = x := congrArg nerveEquiv (congrArg Subtype.val h₁)
  obtain ⟨B, b⟩ := y
  obtain rfl : B = MarkedFin.of 0 :=
    congrArg (fun s : (NMarked.{0} Unit) _⦋1⦌ => nerveEquiv ((NMarked Unit).δ 0 s)) h₂
  have hf : f.1 = fun _ => MarkedPos.marked () :=
    eq_of_heq (congr_arg_heq (fun t : ComposableArrows (MarkedFin.{0} Unit) 1 => t.hom)
      ((nerveMap_app_mk₁ (OrderedElements.π _) f).symm.trans h₂))
  have hb : b (Fin.last 0) ≤ 1 :=
    (vertex_mem_fullSubcomplex_iff _).1 ((smallNumbers : SSet).δ 0 ⟨_, he⟩).2
  have h2 : (actionFunctor ℕ∞).map f.1 ![2, 1] (Fin.last 0) ≤ b (Fin.last 0) := f.2 _
  rw [hf] at h2
  have h3 : (2 : ℕ∞) ≤ b (Fin.last 0) := by
    refine le_trans (le_of_eq ?_) h2
    change (2 : ℕ∞) = ∏ j with MarkedPos.keepMap
      (fun _ : Fin 1 => (MarkedPos.marked () : MarkedPos Unit 0)) j = some (0 : Fin 1),
        (![2, 1] : Fin 2 → ℕ∞) j
    rw [Finset.filter_true_of_mem fun j _ => ?_, Fin.prod_univ_two]
    · rfl
    · fin_cases j <;> rfl
  exact absurd (h3.trans hb) (by decide)

end OrderedMonoidModule

end InfinityCat
