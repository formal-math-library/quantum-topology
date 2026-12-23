/-
Modules and type D structures without operations are not those of a diagram with a count.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.BoxTensor.PathSum
import Canon.Lemmas.BorderedFloer.CountModule.Constants

/-!
# Modules and structures without operations

Over the algebra of a pointed matched circle any finite set of generators, each in any idempotent,
carries the module whose only operation is the action of the idempotents and the type D structure
with `δ = 0`.  On the generators and idempotents of a diagram these are its invariants only if no
curves between distinct generators are counted and `δ¹` vanishes.

## Main results

* `FloerTheory.BorderedExamples.exists_aInfinityModule_diagonal_op`: the module without operations.
* `FloerTheory.BorderedExamples.exists_typeDStructure_δ_eq_zero`: the structure without operations.
* `FloerTheory.BorderedExamples.exists_not_isTypeAModule`: it is not `CFA` of a diagram with a
  non-zero operation between distinct generators.
* `FloerTheory.BorderedExamples.exists_not_isTypeDStructure`: likewise for `CFD`.
-/

noncomputable section

namespace FloerTheory.BorderedExamples

open BorderedFloer MatchedAlgebra AnalyticBorderedDiagram FurtherNotions

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The coefficient without chords of a product and of a differential. -/
theorem coeffAt_empty_mul (s : Finset (Fin (2 * k))) (a b : MatchedAlgebra Z) :
    (a * b).coeffAt s ∅ = a.coeffAt s ∅ * b.coeffAt s ∅ ∧
      (differential a).coeffAt s ∅ = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [coeffAt_mul, Finset.sum_eq_single ∅, Finset.sum_eq_single ∅]
    · rw [pairsAfter_empty, mulConstant_empty_left]
      change _ * _ * (1 : MatchedAlgebra Z).coeffAt s ∅ = _
      rw [coeffAt_one, if_pos rfl, mul_one]
    · intro σ _ hσ
      rw [mulConstant_empty_result (Or.inr (Finset.nonempty_iff_ne_empty.2 hσ)), mul_zero]
    · simp
    · intro ρ _ hρ
      exact Finset.sum_eq_zero fun σ _ => by
        rw [mulConstant_empty_result (Or.inl (Finset.nonempty_iff_ne_empty.2 hρ)), mul_zero]
    · simp
  · rw [coeffAt_differential]
    exact Finset.sum_eq_zero fun ρ _ => by rw [diffConstant_empty_result, mul_zero]

/-- Any generators in any idempotents carry a module with no operation between distinct
generators. -/
theorem exists_aInfinityModule_diagonal_op {G : Type} (p : G → Finset (Fin (2 * k))) :
    ∃ (M : AInfinityModule (borderedDGA Z)) (e : M.Gen ≃ G),
      (∀ a, M.idem a = p (e a)) ∧ ∀ as a b, a ≠ b → M.op as a b = 0 := by
  classical
  let op : List (MatchedAlgebra Z) → G → G →₀ ZMod 2 := fun as x =>
    Finsupp.single x (if h : as.length = 1 then (as[0]'(by omega)).coeffAt (p x) ∅ else 0)
  have hlong : ∀ as : List (MatchedAlgebra Z), as.length ≠ 1 → op as = 0 := fun as h =>
    funext fun x => by simp [op, h]
  refine ⟨{ Gen := G
            idem := p
            op := op
            balanced := ⟨fun pre a b post => ?_, fun pre a i b post => ?_,
              fun i a post x y => ?_, fun pre a i x y => ?_, fun x y h => ?_⟩
            op_one := fun x => ?_
            op_one_mem := ?_
            relation := fun as => ?_ }, Equiv.refl G, fun _ => rfl,
    fun as a b h => Finsupp.single_eq_of_ne h.symm⟩
  · match pre, post with
    | [], [] =>
      funext x
      simp [op, coeffAt_add]
    | [], _ :: _ => rw [hlong, hlong, hlong, add_zero] <;> simp
    | _ :: _, _ => rw [hlong, hlong, hlong, add_zero] <;> simp
  · rw [hlong _ (by simp; omega), hlong _ (by simp; omega)]
  · rcases post with _ | ⟨b, post⟩
    · simp [op, borderedDGA, coeffAt_idempotent_mul]
      split_ifs <;> simp_all
    · rw [hlong _ (by simp), hlong _ (by simp)]
      simp
  · rcases pre with _ | ⟨b, pre⟩
    · simp [op, Finsupp.single_apply, borderedDGA, coeffAt_mul_idempotent]
      split_ifs <;> simp_all
    · rw [hlong _ (by simp), hlong _ (by simp)]
      simp
  · exact absurd (DFunLike.congr_fun (congrFun (hlong [] (by simp)) x) y) h
  · simp [op, coeffAt_one]
  · exact fun as hl _ => hlong as (by omega)
  · match as with
    | [] => simp [splitSum_eq_sum, algebraTerms, hlong]
    | [a] =>
      simp [splitSum_eq_sum, algebraTerms, Finset.sum_range_succ, hlong]
      funext x
      simp [op, borderedDGA, (coeffAt_empty_mul Z (p x) a a).2]
    | [a, b] =>
      simp [splitSum_eq_sum, algebraTerms, Finset.sum_range_succ, hlong]
      funext x
      simp [op, rowMul, (coeffAt_empty_mul Z (p x) a b).1, ← Finsupp.single_add,
        CharTwo.add_self_eq_zero]
    | a :: b :: c :: rest =>
      rw [splitSum_eq_sum, algebraTerms, Finset.sum_eq_zero fun j hj => ?_,
        Finset.sum_eq_zero (fun l _ => ?_), Finset.sum_eq_zero (fun l _ => ?_)]
      · simp
      · have := l.2
        simp at this
        exact hlong _ (by simp; omega)
      · exact hlong _ (by simp)
      · simp only [Finset.mem_range, List.length_cons] at hj
        rcases eq_or_ne j 1 with rfl | h1
        · rw [hlong (List.drop 1 _) (by simp), rowMul_zero]
        · rw [hlong (List.take j _) (by simp; omega), zero_rowMul]

/-- Any generators in any idempotents carry a type D structure with `δ = 0`. -/
theorem exists_typeDStructure_δ_eq_zero {G : Type} [Finite G] (p : G → Finset (Fin (2 * k))) :
    ∃ (N : TypeDStructure (borderedDGA Z)) (e : N.Gen ≃ G),
      (∀ a, N.idem a = p (e a)) ∧ N.δ = 0 := by
  classical
  have := Fintype.ofFinite G
  exact ⟨{ Gen := G, idem := p, δ := 0, idem_mul_δ_mul_idem := fun _ _ => by simp,
           relation := by ext; simp }, Equiv.refl G, fun _ => rfl, rfl⟩

variable {Z} {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily}

/-- A module without operations on the generators and idempotents of a diagram is not its `CFA`,
as soon as some operation of the diagram between distinct generators is non-zero. -/
theorem exists_not_isTypeAModule {x y : H.Generator} (hxy : x ≠ y)
    {as : List (MatchedAlgebra Z)} (hne : H.typeAOperation J x as y ≠ 0) :
    ∃ M : AInfinityModule (borderedDGA Z),
      (∃ e : M.Gen ≃ H.Generator, ∀ a, M.idem a = H.occupied (e a)) ∧
        ¬ H.IsTypeAModule J M := by
  obtain ⟨M, e, hi, hop⟩ := exists_aInfinityModule_diagonal_op Z fun x => H.occupied x
  refine ⟨M, ⟨e, hi⟩, ?_⟩
  rintro ⟨-, e', -, hop'⟩
  refine hne ?_
  rw [← e'.apply_symm_apply x, ← e'.apply_symm_apply y, ← hop']
  exact hop as _ _ fun h => hxy (e'.symm.injective h)

/-- The structure with `δ = 0` on the generators and idempotents of a diagram is not its `CFD`,
as soon as some coefficient of the diagram is non-zero. -/
theorem exists_not_isTypeDStructure [Finite H.Generator] {x y : H.Generator}
    (hne : H.typeDCoefficient J x y ≠ 0) :
    ∃ N : TypeDStructure (borderedDGA Z.reverse),
      (∃ e : N.Gen ≃ H.Generator, ∀ a, N.idem a = (H.occupied (e a))ᶜ) ∧
        ¬ H.IsTypeDStructure J N := by
  obtain ⟨N, e, hi, hδ⟩ := exists_typeDStructure_δ_eq_zero Z.reverse fun x => (H.occupied x)ᶜ
  refine ⟨N, ⟨e, hi⟩, ?_⟩
  rintro ⟨-, e', -, hδ'⟩
  refine hne ?_
  rw [← e'.apply_symm_apply x, ← e'.apply_symm_apply y, ← hδ', hδ]
  rfl

end FloerTheory.BorderedExamples

end
