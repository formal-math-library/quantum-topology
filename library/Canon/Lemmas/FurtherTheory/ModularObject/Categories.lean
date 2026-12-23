/-
The modular objects in the finite semisimple linear categories are the modular categories.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Modular
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Assembly
import Canon.Lemmas.DelignePseudomonoid.BraidedEquivalence
import Canon.Lemmas.FurtherTheory.ModularObject.Bubbles
import Canon.Lemmas.TensorCat.Premodular

/-!
# Modular objects and modular categories

Over an algebraically closed field `k`, the balanced braided monoidal categories of the modular
objects in the finite semisimple `k`-linear categories are the modular categories.

* `FurtherTheory.ModularObject.balanced`: the balanced pseudomonoid in a ribbon object.
* `FurtherTheory.ModularObject.exists_ribbonObject_of_isPremodular`: every premodular category is
  the category of a ribbon object.
* `FurtherTheory.ModularObject.exists_modularObject`: every modular category is the category of a
  modular object, anomaly-free if the category is.
* `FurtherTheory.ModularObject.exists_modularCat`: the category of a modular object is modular, and
  anomaly-free if the object is.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory TensorCat

namespace FurtherTheory

namespace ModularObject

open BordismPresentation BordismPresentation.ModularObjectOfCategory
open FinSemisimpleLinCat DeligneSymMonBicat

/-- The balanced pseudomonoid in a ribbon object: its object with the multiplication `m`, the unit
`u` and the cells `α`, `λ`, `ρ`, `β` and `θ`. -/
def balanced {N : Bicategory.SymMonBicat.{w₁, v₁, u₁}} (D : Bicategory.ModularObjectData N)
    (h : D.IsRibbon) : Bicategory.BalancedPseudomonoid N where
  carrier := D.obj
  mul := D.mul
  one := D.unit
  assoc := D.assoc
  leftUnit := D.leftUnit
  rightUnit := D.rightUnit
  pentagon := pentagonLaw_of_isRibbon h
  triangle := triangleLaw_of_isRibbon h
  braid := D.braid
  twist := D.twist
  hexagon := hexagonLaw_of_isRibbon h
  hexagon' := hexagonLaw'_of_isRibbon h
  balance := balanceLaw_of_isRibbon h
  twist_one := twistUnit_of_isRibbon h

variable {k : Type w} [Field k] [IsAlgClosed k] (V : DeligneSymMonBicat.{w, v, u} k)

/-- Every premodular category, that is, every ribbon fusion category, is the category of a ribbon
object in the finite semisimple linear categories. -/
theorem exists_ribbonObject_of_isPremodular (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat) (hD : D.IsRibbon),
      V.IsBalancedCategoryOfImage (Bicategory.SymMonBicat.idHom V.toSymMonBicat) (balanced D hD)
        C θ := by
  obtain ⟨hC, hθ⟩ := h
  let A := ofMultifusion k C
  let _ : MonoidalCategory A.carrier := (inferInstance : MonoidalCategory C)
  let _ : BraidedCategory A.carrier := (inferInstance : BraidedCategory C)
  let _ : RightRigidCategory A.carrier := (inferInstance : RightRigidCategory C)
  have : IsFusion k A.carrier := hC
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := A.carrier)
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have := IsLocallyFinite.hasKernels k A.carrier
  have := UnitFactor.finite (C := A.carrier) (exists_bicone_simple k _)
  have := Fintype.ofFinite (UnitFactor A.carrier)
  let θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier := θ
  have hθ' : IsRibbon θ' := hθ
  have hw : ∀ i : TensorCat.SimpleClass A.carrier,
      RibbonWeights.weight k θ' (fun _ => 1) i.out ≠ 0 := fun i => by
    rw [weight_eq_mul_ribbonScalarDim, inv_one, one_mul]
    exact ribbonScalarDim_ne_zero k θ' i.out
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, -⟩ :=
    exists_isRibbon_bubble (A := A) K hθ' (fun _ => 1) hw
  exact ⟨_, hD, K.isBalancedCategoryOfImage_idHom hθ'.1⟩

/-- Over an algebraically closed field every modular category is the category of a modular object
in the finite semisimple linear categories, anomaly-free if the category is. -/
theorem exists_modularObject (C : ModularCat.{w, v, u} k) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat) (h : D.IsModular),
      V.IsBalancedCategoryOfImage (Bicategory.SymMonBicat.idHom V.toSymMonBicat)
        (balanced D h.1) C.carrier C.twist ∧
      (TensorCat.IsAnomalyFree k C.twist → D.IsAnomalyFree) := by
  let A := ofModularCat C
  let _ : MonoidalCategory A.carrier := C.monoidalCategory
  let _ : BraidedCategory A.carrier := C.braidedCategory
  let _ : RightRigidCategory A.carrier := C.rightRigidCategory
  have : IsMultifusion k A.carrier := C.isMultifusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := A.carrier)
  let θ : 𝟭 A.carrier ≅ 𝟭 A.carrier := C.twist
  have hC : IsMultimodular k θ := C.isMultimodular
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨ν, hν, hν'⟩ : ∃ ν : UnitFactor A.carrier → k,
      (∀ s, ν s ^ 2 = s.gaussSum k θ 1 * s.gaussSum k θ (-1)) ∧
        (TensorCat.IsAnomalyFree k θ → ∀ s, ν s = s.gaussSum k θ 1) := by
    by_cases h : TensorCat.IsAnomalyFree k θ
    · exact ⟨fun s => s.gaussSum k θ 1, fun s => by rw [← h.2 s, sq], fun _ _ => rfl⟩
    · choose ν hν using fun s : UnitFactor A.carrier => IsAlgClosed.exists_pow_nat_eq
        (s.gaussSum k θ 1 * s.gaussSum k θ (-1)) two_pos
      exact ⟨ν, hν, fun h' => absurd h' h⟩
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, -, -, hano⟩ :=
    exists_isModular_data (A := A) K hC ν hν
  exact ⟨_, hD, K.isBalancedCategoryOfImage_idHom hC.2.1.1, fun h => hano (hν' h)⟩

/-- The category of a modular object in the finite semisimple linear categories is modular, and
anomaly-free if the object is. -/
theorem exists_modularCat (D : Bicategory.ModularObjectData V.toSymMonBicat) (h : D.IsModular) :
    ∃ C : ModularCat.{w, v, u} k,
      V.IsBalancedCategoryOfImage (Bicategory.SymMonBicat.idHom V.toSymMonBicat)
        (balanced D h.1) C.carrier C.twist ∧
      (D.IsAnomalyFree → TensorCat.IsAnomalyFree k C.twist) := by
  obtain ⟨i, j, r, θ, hθ, hθD, hE, -, hs⟩ :=
    CategoryOfModularObject.exists_isMultimodular_category V D h (hexagonLaw'_of_isRibbon h.1)
  let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
  let K : V.BraidedCells A := CategoryOfModularObject.cells hE
  have hP : K.balancedPseudomonoid hθ.2.1.1 = balanced D h.1 := by
    unfold BraidedCells.balancedPseudomonoid balanced
    congr 1
  refine ⟨{ carrier := A.carrier, twist := θ, isMultimodular := hθ },
    hP ▸ K.isBalancedCategoryOfImage_idHom hθ.2.1.1, fun ha => ⟨hθ, fun s => ?_⟩⟩
  obtain ⟨-, -, -, -, h1⟩ := hs s
  exact h1 ha.2

end ModularObject

end FurtherTheory
