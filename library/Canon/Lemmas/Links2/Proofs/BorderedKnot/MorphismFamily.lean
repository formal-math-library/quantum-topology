import Canon.Lemmas.BorderedKnot.Duality.Cone
import Canon.Published2.DABimodule.Morphism

/-!
# Families of operations are morphisms of type DA bimodules

The proofs about type DA bimodules compute with families of operations on one set of generators,
their composition and their boundary. These are the families of maps of the official morphisms of a
bimodule to itself, with the same composition; the official differential is the boundary together
with the composites with the operations of the bimodule.

## Main results

* `Published2.Links.BorderedKnot.mem_morphisms_iff`: which families are morphisms.
* `Published2.Links.BorderedKnot.compose_eq`: the compositions agree.
* `Published2.Links.BorderedKnot.differential_eq`: the differential of a morphism.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot SliceAlgebra Published2.DABimodule

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The terms of an element that is fixed by two idempotents run from the one to the other. -/
theorem left_right_of_coeff_ne_zero {m k : ℕ} {S : Finset ℕ} {a : SliceAlgebra m k S}
    {x y : IdemState m k} (ha : idempotent x * a * idempotent y = a) {b : PureElement m k S}
    (hb : coeff a b ≠ 0) : b.left = x ∧ b.right = y := by
  rw [← ha] at hb
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_mul_of_coeff_ne_zero hb
  obtain ⟨p', r, hp', -, hpr⟩ := exists_mul_of_coeff_ne_zero hp
  obtain rfl := Duality.eq_of_coeff_idem hp'
  obtain rfl := Duality.eq_of_coeff_idem hq
  exact ⟨(PureElement.of_mul_eq_some hpq).2.2.1.trans (PureElement.of_mul_eq_some hpr).2.2.1,
    (PureElement.of_mul_eq_some hpq).2.2.2.1⟩

/-- **Families and morphisms.** A family of operations of the proof, on the generators of a bimodule
`X`, is an official morphism from `X` to `X` exactly when it satisfies the two conditions that are
asked of the operations of a bimodule: inputs with a non-zero value can be fed to the generator and
lead to the other one, and the outputs run between the idempotents of the two generators. -/
theorem mem_morphisms_iff (h : Duality.Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁) :
    h ∈ morphisms X X ↔
      (∀ x as y, h x as y ≠ 0 → DAOperations.Composable (X.right x) as (X.right y)) ∧
      ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (h x as y) b ≠ 0 →
        b.left = X.left x ∧ b.right = X.left y := by
  constructor
  · exact fun hh => ⟨fun x as y => (hh x as y).1, fun x as y b hb =>
      left_right_of_coeff_ne_zero (hh x as y).2 hb⟩
  · refine fun hh x as y => ⟨hh.1 x as y, ?_⟩
    rw [idempotent, idem_mul_of_left fun b hb => (hh.2 x as y b hb).1]
    exact mul_idem_of_right fun b hb => (hh.2 x as y b hb).2

/-- The composition of families is the composition of morphisms, in the other order. -/
theorem compose_eq (f g : Duality.Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁) :
    Duality.compose f g = comp (X := X) (Y := X) (Z := X) g f := by
  funext x as y
  exact Coefficients.splitSum_eq_sum _ _

/-- The boundary of a family is the part of the official differential that comes from the algebras.
-/
theorem boundary_eq (h : Duality.Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁) :
    Duality.boundary h = boundary (X := X) (Y := X) h := by
  have hext : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂) (a : SliceAlgebra m₁ k₁ S₁),
      toFinsupp (extend f a) = Coefficients.spread (fun b => toFinsupp (f b)) (toFinsupp a) :=
    fun f a => by
      induction a using SliceAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single p r =>
        simp [map_smul, Coefficients.spread, Finsupp.linearCombination_single]
  funext x as y
  refine toFinsupp.injective ?_
  simp only [boundary, Duality.boundary, map_add, Duality.evalAt_eq_spread, Coefficients.barD,
    Coefficients.spread_dList_eq_sum, Coefficients.spread_pList_eq_sum, hext, map_sum]
  simp only [diffCoef, mulCoef, mul_def, mulHom_basisElem]
  abel

/-- **The differential of a morphism** is the boundary of the family together with the composites
with the operations of the bimodule. -/
theorem differential_eq (h : Duality.Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁) :
    differential (X := X) (Y := X) h =
      Duality.boundary h + Duality.compose X.op h + Duality.compose h X.op := by
  rw [boundary_eq, compose_eq, compose_eq]
  rfl

end Published2.Links.BorderedKnot
