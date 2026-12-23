/-
Ising categories by their fusion rules and by their dimension.
-/
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.TensorCat.IsingModular

/-!
# Ising categories

An Ising category is a fusion category with three simple objects `𝟙`, `δ` and `X` and
`X ⊗ X ≅ 𝟙 ⊕ δ`. The property `TensorCat.IsIsing` consists of these fusion rules, for any monoidal
category. The property `CategoryTheory.IsIsingFusion` of a linear monoidal category over an
algebraically closed field says that it is a fusion category of Frobenius–Perron dimension `4` that
is not pointed.

## Main results

* `isIsing`: for fusion categories the two properties agree.
* `isIsingFusion_iff`: the second property is that of a fusion category with the first property.
-/

universe w v u

namespace Published.Links.IsIsing

open CategoryTheory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- **Ising categories.** A fusion category over an algebraically closed field has the fusion rules
`TensorCat.IsIsing` if and only if it is an Ising category in the sense of
`CategoryTheory.IsIsingFusion`. -/
theorem isIsing [h : IsFusion k C] : IsIsing C ↔ IsIsingFusion k C :=
  (isIsing_iff_FPdimCat_eq_four k).trans ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩

/-- A linear monoidal category over an algebraically closed field satisfies
`CategoryTheory.IsIsingFusion` if and only if it is a fusion category with the fusion rules
`TensorCat.IsIsing`. -/
theorem isIsingFusion_iff : IsIsingFusion k C ↔ IsFusion k C ∧ IsIsing C :=
  ⟨fun h => ⟨h.1, have := h.1; (isIsing k C).2 h⟩, fun ⟨_, h⟩ => (isIsing k C).1 h⟩

end Published.Links.IsIsing
