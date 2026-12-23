/-
Finitely many knots have a given crossing number.
-/
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.CircleDiagram
import Canon.Lemmas.Knot.FlatLink

/-!
# Knots with a given crossing number

There are finitely many codes of diagrams with a given number of crossings and of components, and
a code determines its knot.  So finitely many knots have a given crossing number, and those with a
further property can be listed, once each up to any equivalence relation.

## Main results

* `Diagram.PD.finite_setOf_numCrossings_eq`: finitely many oriented codes.
* `KnotType.finite_setOf_crossingNumber_eq`: finitely many knots.
* `KnotType.exists_row`: the list.
* `KnotType.eq_unknot_of_le_two`: a knot with crossing number at most two is trivial.
-/

open Set
open scoped Manifold

noncomputable section

/-- There are finitely many oriented codes with `c` crossings and at most one loop. -/
theorem Diagram.PD.finite_setOf_numCrossings_eq (c : ℕ) :
    {x : Σ P : PD, P.Orientation | x.1.numCrossings = c ∧ x.1.loops ≤ 1}.Finite := by
  let T := Σ ℓ : Fin 2, {q : ((Fin c × ZMod 4 → Fin c × ZMod 4) × (Fin c × ZMod 4 → Bool)) ×
    (Fin c × ZMod 4 → Bool) × (Fin ℓ → Bool) //
      ((∀ d, q.1.1 (q.1.1 d) = d) ∧ (∀ d, q.1.1 d ≠ d) ∧
        (∀ a i, q.1.2 (a, i + 1) = !q.1.2 (a, i)) ∧ IsPlanarPairing q.1.1) ∧
      (∀ d, q.2.1 (q.1.1 d) = !q.2.1 d) ∧ ∀ d : Fin c × ZMod 4, q.2.1 (d.1, d.2 + 2) = !q.2.1 d}
  let g : T → Σ P : PD, P.Orientation := fun ⟨ℓ, q, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ =>
    have := Fact.mk h₄
    ⟨⟨c, q.1.1, h₁, h₂, q.1.2, h₃, ℓ⟩, ⟨q.2.1, h₅, h₆, q.2.2⟩⟩
  have : Finite T := inferInstance
  refine (finite_range g).subset ?_
  rintro ⟨⟨n, e, h₁, h₂, ov, h₃, ℓ⟩, ⟨out, h₅, h₆, dir⟩⟩ ⟨rfl, hℓ⟩
  exact ⟨⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ((e, ov), out, dir), ⟨h₁, h₂, h₃, Fact.out⟩, h₅, h₆⟩, rfl⟩

namespace KnotType

/-- **Finitely many knots have a given crossing number.** -/
theorem finite_setOf_crossingNumber_eq (c : ℕ) :
    {K : KnotType | (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf K), D.over.encard) = c}.Finite := by
  classical
  let g : (Σ P : Diagram.PD, P.Orientation) → KnotType := fun x =>
    if h : ∃ f : ParametrizedKnot, x.1.IsDiagramOf x.2 f.toLink then mk h.choose else unknot
  refine ((Diagram.PD.finite_setOf_numCrossings_eq c).image g).subset fun K hK => ?_
  obtain ⟨f, rfl⟩ := mk_surjective K
  have hK := Nat.cast_injective ((iInf_encard_over f).symm.trans hK)
  obtain ⟨P, o, hP, hc⟩ := Diagram.PD.exists_isDiagramOf_numCrossings_eq f.toLink
  have hl : P.loops ≤ 1 := (Nat.le_add_left _ _).trans hP.numComponents_eq.le
  refine ⟨⟨P, o⟩, ⟨hc.trans hK, hl⟩, ?_⟩
  have h : ∃ f : ParametrizedKnot, P.IsDiagramOf o f.toLink := ⟨f, hP⟩
  rw [show g ⟨P, o⟩ = mk h.choose from dif_pos h, mk_eq_mk_iff,
    ← ParametrizedKnot.toLink_isotopicB_iff, ← Knot.Link.equivalent_iff_isotopic]
  exact h.choose_spec.equivalent hP

/-- The members of a finite set can be listed, once each up to an equivalence relation. -/
theorem exists_list (r : Setoid KnotType) {S : Set KnotType} (hS : S.Finite) :
    ∃ (n : ℕ) (k : ℕ → KnotType), (∀ i ∈ Icc 1 n, k i ∈ S) ∧ (∀ K ∈ S, ∃ i ∈ Icc 1 n, r K (k i)) ∧
      ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, r (k i) (k j) → i = j := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ => unknot, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨n, k, h₁, h₂, h₃⟩ := ih
    by_cases ha : ∃ i ∈ Icc 1 n, r a (k i)
    · exact ⟨n, k, fun i hi => .inr (h₁ i hi), forall_mem_insert.2 ⟨ha, h₂⟩, h₃⟩
    · have hk : ∀ i ∈ Icc 1 n, Function.update k (n + 1) a i = k i := fun i hi =>
        Function.update_of_ne (by have := hi.2; omega) _ _
      have hI : ∀ i, i ∈ Icc 1 (n + 1) ↔ i ∈ Icc 1 n ∨ i = n + 1 := fun i => by
        rw [mem_Icc, mem_Icc]
        omega
      refine ⟨n + 1, Function.update k (n + 1) a, fun i hi => ?_, forall_mem_insert.2 ⟨?_, ?_⟩, ?_⟩
      · obtain hi | rfl := (hI i).1 hi
        · exact .inr (hk i hi ▸ h₁ i hi)
        · exact .inl (Function.update_self ..)
      · exact ⟨n + 1, by simp, by rw [Function.update_self]⟩
      · intro K hK
        obtain ⟨i, hi, h⟩ := h₂ K hK
        exact ⟨i, (hI i).2 (.inl hi), by rwa [hk i hi]⟩
      · intro i hi j hj h
        obtain hi | rfl := (hI i).1 hi <;> obtain hj | rfl := (hI j).1 hj
        · exact h₃ i hi j hj (by rwa [hk i hi, hk j hj] at h)
        · rw [hk i hi, Function.update_self] at h
          exact (ha ⟨i, hi, r.symm h⟩).elim
        · rw [hk j hj, Function.update_self] at h
          exact (ha ⟨j, hj, h⟩).elim
        · rfl

/-- The knots with a given property and crossing number can be listed, once each up to an
equivalence relation. -/
theorem exists_row (r : Setoid KnotType) (p : KnotType → Prop) (c : ℕ) :
    ∃ (n : ℕ) (k : ℕ → KnotType),
      (∀ i ∈ Icc 1 n, (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf (k i)), D.over.encard) = c) ∧
      (∀ i ∈ Icc 1 n, p (k i)) ∧
      (∀ K, p K → (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf K), D.over.encard) = c →
        ∃ i ∈ Icc 1 n, r K (k i)) ∧
      ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, r (k i) (k j) → i = j := by
  obtain ⟨n, k, h₁, h₂, h₃⟩ := exists_list r
    ((finite_setOf_crossingNumber_eq c).inter_of_left {K | p K})
  exact ⟨n, k, fun i hi => (h₁ i hi).1, fun i hi => (h₁ i hi).2, fun K hK hc => h₂ K ⟨hc, hK⟩, h₃⟩

/-- The crossing number of the unknot is zero. -/
theorem iInf_encard_over_unknot :
    (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf unknot), D.over.encard) = (0 : ℕ) := by
  obtain ⟨P, hP, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  refine le_antisymm (iInf₂_le_of_le (KnotDiagram.ofPlane P) ?_ ?_) bot_le
  · refine KnotDiagram.isDiagramOf_ofPlane ?_
    rwa [← Knot.toParametrizedKnot_unknot, Knot.Link.toParametrizedKnot_toLink]
  · rw [KnotDiagram.encard_over_ofPlane, hc]

/-- A knot with crossing number at most two is trivial. -/
theorem eq_unknot_of_le_two {K : KnotType} {c : ℕ} (hc : c ≤ 2)
    (h : (⨅ (D : KnotDiagram) (_ : D.IsDiagramOf K), D.over.encard) = c) : K = unknot := by
  obtain ⟨f, rfl⟩ := mk_surjective K
  have h := Nat.cast_injective ((iInf_encard_over f).symm.trans h)
  obtain ⟨P, hP, hn⟩ := Nat.sInf_mem f.toLink.nonempty_setOf_crossingNumber
  rw [← Knot.Link.knotType_toLink, Knot.knotType_eq_unknot_iff]
  exact hP.isotopic_unknot_of_crossingNumber_le_two ((hn.trans h).trans_le hc)

end KnotType

end
