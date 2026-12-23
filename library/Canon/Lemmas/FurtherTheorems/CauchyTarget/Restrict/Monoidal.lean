/-
The symmetric monoidal structure on finite semisimple categories that one on Cauchy complete linear
categories gives.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Closed
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Polytopes
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Structure

/-!
# The restricted symmetric monoidal structure

The finite semisimple categories are closed under the completed tensor product, and they contain
its unit.  So a symmetric monoidal structure on `TwoVect k` by the completed tensor product
restricts to `FinSemisimpleLinCat k`.  Every cell of the restricted structure is the one of the
given structure at finite semisimple categories.

## Main definitions

* `resMonoidal V`, `resSymmetric V`: the restriction of `V : CompletedSymMonBicat k`.

## Main results

* `resTensorAssociator_rules`, `resTensorUnit_rules`, `mk_resPentagonatorApp` and so on: the
  inclusion of `FinSemisimpleLinCat k` in `TwoVect k` commutes with the two structures.
-/

universe u

open CategoryTheory Bicategory HandleCalculus.CompletedTensor

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

noncomputable section

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] {S : TensorAssociator (TwoVect.{u, u, u + 1} k)}
  (hS : IsClosedUnder S.tensor) {U : TensorUnit S}
  (hU : IsFiniteSemisimpleCategory (Ob U.unit) k)

/-! ### Tensor product, associator, unit and unitors -/

/-- The restricted tensor product with its associator. -/
def resTensorAssociator : TensorAssociator (SemisimpleLinCat k) where
  tensor := resTensor hS
  associator := AssocData.toEquivalence ((inclusion k).isLawful_of_associators
    (resTensor_rules hS) (resAssoc_rules hS S.data) (AssocData.isLawful_ofEquivalence _))

/-- The inclusion commutes with the tensor products and the associators. -/
theorem resTensorAssociator_rules : (inclusion k).Assoc (resTensorAssociator hS) S :=
  ⟨resTensor_rules hS, resAssoc_rules hS S.data⟩

variable (U) in
/-- The components of the left unitor, at the restricted unit. -/
abbrev leftData : LeftData S.tensor (incl (res U.unit hU)) := .ofEquivalence U.leftUnitor

variable (U) in
/-- The components of the right unitor, at the restricted unit. -/
abbrev rightData : RightData S.tensor (incl (res U.unit hU)) := .ofEquivalence U.rightUnitor

/-- The restricted unit with its unitors. -/
def resTensorUnit : TensorUnit (resTensorAssociator hS) where
  unit := res U.unit hU
  leftUnitor := LeftData.toEquivalence ((inclusion k).isLawful_of_leftUnitors (resTensor_rules hS)
    (resLeft_rules hS (leftData U hU)) (LeftData.isLawful_ofEquivalence _))
  rightUnitor := RightData.toEquivalence ((inclusion k).isLawful_of_rightUnitors
    (resTensor_rules hS) (resRight_rules hS (rightData U hU))
    (RightData.isLawful_ofEquivalence _))

/-- The inclusion commutes with the units and the unitors. -/
theorem resTensorUnit_rules : (inclusion k).Units (resTensorUnit hS hU) U :=
  ⟨rfl, (resLeft_rules hS (leftData U hU)).2.1, (resRight_rules hS (rightData U hU)).2.1,
    (resLeft_rules hS (leftData U hU)).2.2.2.1, (resRight_rules hS (rightData U hU)).2.2.2.1⟩

/-- The restricted tensor product of two categories is the given one. -/
theorem incl_tensorObj (A B : SemisimpleLinCat k) :
    incl ((resTensorAssociator hS).tensorObj A B) = S.tensorObj (incl A) (incl B) := rfl

/-- The restricted tensor product of two functors is the given one. -/
theorem inclHom_tensorHom {A A' B B' : SemisimpleLinCat k} (f : A ⟶ A') (g : B ⟶ B') :
    inclHom ((resTensorAssociator hS).tensorHom f g) = S.tensorHom (inclHom f) (inclHom g) := rfl

/-- The restricted associator is the given one. -/
theorem inclHom_assocApp (A B C : SemisimpleLinCat k) :
    inclHom ((resTensorAssociator hS).assocApp A B C) = S.assocApp (incl A) (incl B) (incl C) := rfl

/-- The inverse of the restricted associator is the given one. -/
theorem inclHom_assocInvApp (A B C : SemisimpleLinCat k) :
    inclHom ((resTensorAssociator hS).assocInvApp A B C) =
      S.assocInvApp (incl A) (incl B) (incl C) := rfl

/-- The restricted unit is the given one. -/
theorem incl_unit : incl (resTensorUnit hS hU).unit = U.unit := rfl

/-- The restricted left unitor is the given one. -/
theorem inclHom_lApp (A : SemisimpleLinCat k) :
    inclHom ((resTensorUnit hS hU).lApp A) = U.lApp (incl A) := rfl

/-- The restricted right unitor is the given one. -/
theorem inclHom_rApp (A : SemisimpleLinCat k) :
    inclHom ((resTensorUnit hS hU).rApp A) = U.rApp (incl A) := rfl

/-! ### Pentagonator and 2-unitors -/

section

variable (π : Pentagonator S)

/-- A component of the restricted pentagonator. -/
def resPentagonatorApp (A B C D : SemisimpleLinCat k) :
    (resTensorAssociator hS).tensorHom ((resTensorAssociator hS).assocApp A B C) (𝟙 D) ≫
        (resTensorAssociator hS).assocApp A ((resTensorAssociator hS).tensorObj B C) D ≫
          (resTensorAssociator hS).tensorHom (𝟙 A) ((resTensorAssociator hS).assocApp B C D) ≅
      (resTensorAssociator hS).assocApp ((resTensorAssociator hS).tensorObj A B) C D ≫
        (resTensorAssociator hS).assocApp A B ((resTensorAssociator hS).tensorObj C D) :=
  resIso (by
    dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj]
    exact π.app (incl A) (incl B) (incl C) (incl D))

/-- It is the component of the given pentagonator. -/
theorem mk_resPentagonatorApp (A B C D : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resPentagonatorApp hS π A B C D)) =
      π.total (incl A) (incl B) (incl C) (incl D) := by
  rw [resPentagonatorApp, mk_resIso]
  dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj]
  rfl

/-- The restricted pentagonator. -/
def resPentagonator : Pentagonator (resTensorAssociator hS) where
  app := resPentagonatorApp hS π
  naturality := StrictInclusion.pentagonator_naturality (resTensorAssociator_rules hS)
    (mk_resPentagonatorApp hS π)

end

section

variable (ν : TwoUnitors U)

/-- A component of the restricted 2-unitor `λ`. -/
def resLambda (A B : SemisimpleLinCat k) :
    (resTensorAssociator hS).tensorHom ((resTensorUnit hS hU).lApp A) (𝟙 B) ≅
      (resTensorAssociator hS).assocApp (resTensorUnit hS hU).unit A B ≫
        (resTensorUnit hS hU).lApp ((resTensorAssociator hS).tensorObj A B) :=
  resIso (by
    dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
      incl_unit, inclHom_lApp]
    exact ν.lambda (incl A) (incl B))

/-- It is the component of the given one. -/
theorem mk_resLambda (A B : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resLambda hS hU ν A B)) = ν.totalLambda (incl A) (incl B) := by
  rw [resLambda, mk_resIso]
  dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
    incl_unit, inclHom_lApp]
  rfl

/-- A component of the restricted 2-unitor `μ`. -/
def resMu (A B : SemisimpleLinCat k) :
    (resTensorAssociator hS).tensorHom ((resTensorUnit hS hU).rApp A) (𝟙 B) ≅
      (resTensorAssociator hS).assocApp A (resTensorUnit hS hU).unit B ≫
        (resTensorAssociator hS).tensorHom (𝟙 A) ((resTensorUnit hS hU).lApp B) :=
  resIso (by
    dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
      incl_unit, inclHom_lApp, inclHom_rApp]
    exact ν.mu (incl A) (incl B))

/-- It is the component of the given one. -/
theorem mk_resMu (A B : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resMu hS hU ν A B)) = ν.totalMu (incl A) (incl B) := by
  rw [resMu, mk_resIso]
  dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
    incl_unit, inclHom_lApp, inclHom_rApp]
  rfl

/-- A component of the restricted 2-unitor `ρ`. -/
def resRho (A B : SemisimpleLinCat k) :
    (resTensorUnit hS hU).rApp ((resTensorAssociator hS).tensorObj A B) ≅
      (resTensorAssociator hS).assocApp A B (resTensorUnit hS hU).unit ≫
        (resTensorAssociator hS).tensorHom (𝟙 A) ((resTensorUnit hS hU).rApp B) :=
  resIso (by
    dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
      incl_unit, inclHom_rApp]
    exact ν.rho (incl A) (incl B))

/-- It is the component of the given one. -/
theorem mk_resRho (A B : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resRho hS hU ν A B)) = ν.totalRho (incl A) (incl B) := by
  rw [resRho, mk_resIso]
  dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
    incl_unit, inclHom_rApp]
  rfl

/-- The restricted 2-unitors. -/
def resTwoUnitors : TwoUnitors (resTensorUnit hS hU) where
  lambda := resLambda hS hU ν
  lambda_naturality := StrictInclusion.lambda_naturality (resTensorAssociator_rules hS)
    (resTensorUnit_rules hS hU) (mk_resLambda hS hU ν)
  mu := resMu hS hU ν
  mu_naturality := StrictInclusion.mu_naturality (resTensorAssociator_rules hS)
    (resTensorUnit_rules hS hU) (mk_resMu hS hU ν)
  rho := resRho hS hU ν
  rho_naturality := StrictInclusion.rho_naturality (resTensorAssociator_rules hS)
    (resTensorUnit_rules hS hU) (mk_resRho hS hU ν)

/-- The inclusion commutes with the 2-unitors. -/
theorem resTwoUnitors_rules : (inclusion k).TwoUnits (resTwoUnitors hS hU ν) ν :=
  ⟨mk_resLambda hS hU ν, mk_resMu hS hU ν, mk_resRho hS hU ν⟩

end

/-! ### Braiding, hexagonators and syllepsis -/

variable (β : Braiding S)

/-- The restricted braiding. -/
def resBraiding : Braiding (resTensorAssociator hS) :=
  BraidData.toEquivalence ((inclusion k).isLawful_of_braidings (resTensor_rules hS)
    (resBraid_rules hS β.data) (BraidData.isLawful_ofEquivalence _))

/-- The inclusion commutes with the braidings. -/
theorem resBraiding_rules : (inclusion k).Braids (resBraiding hS β) β :=
  resBraid_rules hS β.data

/-- The restricted braiding is the given one. -/
theorem inclHom_bApp (A B : SemisimpleLinCat k) :
    inclHom ((resBraiding hS β).bApp A B) = β.bApp (incl A) (incl B) := rfl

variable {β} (H : Hexagonators β) (σ : Syllepsis β)

/-- A component of the restricted hexagonator `R`. -/
def resHexR (A B C : SemisimpleLinCat k) :
    (resTensorAssociator hS).assocApp A B C ≫
        (resBraiding hS β).bApp A ((resTensorAssociator hS).tensorObj B C) ≫
          (resTensorAssociator hS).assocApp B C A ≅
      (resTensorAssociator hS).tensorHom ((resBraiding hS β).bApp A B) (𝟙 C) ≫
        (resTensorAssociator hS).assocApp B A C ≫
          (resTensorAssociator hS).tensorHom (𝟙 B) ((resBraiding hS β).bApp A C) :=
  resIso (by
    dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
      inclHom_bApp]
    exact H.hexR (incl A) (incl B) (incl C))

/-- It is the component of the given one. -/
theorem mk_resHexR (A B C : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resHexR hS H A B C)) = H.totalHexR (incl A) (incl B) (incl C) := by
  rw [resHexR, mk_resIso]
  dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocApp, inclHom_id, incl_tensorObj,
    inclHom_bApp]
  rfl

/-- A component of the restricted hexagonator `S`. -/
def resHexS (A B C : SemisimpleLinCat k) :
    (resTensorAssociator hS).assocInvApp A B C ≫
        (resBraiding hS β).bApp ((resTensorAssociator hS).tensorObj A B) C ≫
          (resTensorAssociator hS).assocInvApp C A B ≅
      (resTensorAssociator hS).tensorHom (𝟙 A) ((resBraiding hS β).bApp B C) ≫
        (resTensorAssociator hS).assocInvApp A C B ≫
          (resTensorAssociator hS).tensorHom ((resBraiding hS β).bApp A C) (𝟙 B) :=
  resIso (by
    dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocInvApp, inclHom_id, incl_tensorObj,
      inclHom_bApp]
    exact H.hexS (incl A) (incl B) (incl C))

/-- It is the component of the given one. -/
theorem mk_resHexS (A B C : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resHexS hS H A B C)) = H.totalHexS (incl A) (incl B) (incl C) := by
  rw [resHexS, mk_resIso]
  dsimp only [inclHom_comp, inclHom_tensorHom, inclHom_assocInvApp, inclHom_id, incl_tensorObj,
    inclHom_bApp]
  rfl

/-- The restricted hexagonators. -/
def resHexagonators : Hexagonators (resBraiding hS β) where
  hexR := resHexR hS H
  hexR_naturality := StrictInclusion.hexR_naturality (resTensorAssociator_rules hS)
    (resBraiding_rules hS β) (mk_resHexR hS H)
  hexS := resHexS hS H
  hexS_naturality := StrictInclusion.hexS_naturality (resTensorAssociator_rules hS)
    (resBraiding_rules hS β) (mk_resHexS hS H)

/-- The inclusion commutes with the hexagonators. -/
theorem resHexagonators_rules : (inclusion k).Hexagons (resHexagonators hS H) H :=
  ⟨mk_resHexR hS H, mk_resHexS hS H⟩

/-- A component of the restricted syllepsis. -/
def resSyllepsisApp (A B : SemisimpleLinCat k) :
    (resBraiding hS β).bApp A B ≅ (resBraiding hS β).bInvApp B A :=
  resIso (σ.app (incl A) (incl B))

/-- It is the component of the given one. -/
theorem mk_resSyllepsisApp (A B : SemisimpleLinCat k) :
    TotalIso.mk (inclIso (resSyllepsisApp hS σ A B)) = σ.total (incl A) (incl B) := (rfl)

/-- The restricted syllepsis. -/
def resSyllepsis : Syllepsis (resBraiding hS β) where
  app := resSyllepsisApp hS σ
  naturality := StrictInclusion.syllepsis_naturality (resTensorAssociator_rules hS)
    (resBraiding_rules hS β) (mk_resSyllepsisApp hS σ)

/-! ### The restriction of a completed tensor product -/

variable [IsAlgClosed k] (V : CompletedSymMonBicat k)

/-- The finite semisimple categories are closed under the completed tensor product. -/
theorem isClosedUnder_tensor : IsClosedUnder V.monoidal.tensor := fun C D =>
  isFiniteSemisimpleCategory_tensorObj V (C := incl C) (D := incl D)
    (inferInstanceAs (IsFiniteSemisimpleCategory C.carrier k))
    (inferInstanceAs (IsFiniteSemisimpleCategory D.carrier k))

/-- The monoidal structure of `V`, restricted. -/
def resMonoidal : MonoidalBicategory (SemisimpleLinCat k) where
  toTensorAssociator := resTensorAssociator (isClosedUnder_tensor V)
  pentagonator := resPentagonator _ V.monoidal.pentagonator
  associahedron := StrictInclusion.associahedron (resTensorAssociator_rules _)
    (mk_resPentagonatorApp _ V.monoidal.pentagonator) V.monoidal.associahedron
  tensorUnit := resTensorUnit _ (isFiniteSemisimpleCategory_unit V)
  twoUnitors := resTwoUnitors _ _ V.monoidal.twoUnitors
  unitPrism₂ := StrictInclusion.unitPrism₂ (resTensorAssociator_rules _)
    (mk_resPentagonatorApp _ V.monoidal.pentagonator) (resTensorUnit_rules _ _)
    (resTwoUnitors_rules _ _ _) V.monoidal.unitPrism₂
  unitPrism₃ := StrictInclusion.unitPrism₃ (resTensorAssociator_rules _)
    (mk_resPentagonatorApp _ V.monoidal.pentagonator) (resTensorUnit_rules _ _)
    (resTwoUnitors_rules _ _ _) V.monoidal.unitPrism₃

/-- The symmetric structure of `V`, restricted. -/
def resSymmetric : SymmetricMonoidalBicategory (resMonoidal V).toTensorAssociator
    (resMonoidal V).pentagonator (resMonoidal V).associahedron (resMonoidal V).tensorUnit
    (resMonoidal V).twoUnitors where
  braiding := resBraiding _ V.symmetric.braiding
  hexagonators := resHexagonators _ V.symmetric.hexagonators
  shuffleOneThree := StrictInclusion.shuffleOneThree (resTensorAssociator_rules _)
    (mk_resPentagonatorApp _ V.monoidal.pentagonator) (resBraiding_rules _ _)
    (resHexagonators_rules _ _) V.symmetric.shuffleOneThree
  shuffleThreeOne := StrictInclusion.shuffleThreeOne (resTensorAssociator_rules _)
    (mk_resPentagonatorApp _ V.monoidal.pentagonator) (resBraiding_rules _ _)
    (resHexagonators_rules _ _) V.symmetric.shuffleThreeOne
  shuffleTwoTwo := StrictInclusion.shuffleTwoTwo (resTensorAssociator_rules _)
    (mk_resPentagonatorApp _ V.monoidal.pentagonator) (resBraiding_rules _ _)
    (resHexagonators_rules _ _) V.symmetric.shuffleTwoTwo
  breenPolytope := StrictInclusion.breenPolytope (resTensorAssociator_rules _)
    (resBraiding_rules _ _) (resHexagonators_rules _ _) V.symmetric.breenPolytope
  syllepsis := resSyllepsis _ V.symmetric.syllepsis
  compatR := StrictInclusion.compatR (resTensorAssociator_rules _) (resBraiding_rules _ _)
    (resHexagonators_rules _ _) (mk_resSyllepsisApp _ V.symmetric.syllepsis) V.symmetric.compatR
  compatS := StrictInclusion.compatS (resTensorAssociator_rules _) (resBraiding_rules _ _)
    (resHexagonators_rules _ _) (mk_resSyllepsisApp _ V.symmetric.syllepsis) V.symmetric.compatS
  symmetric := StrictInclusion.symmetric (resBraiding_rules _ _)
    (mk_resSyllepsisApp _ V.symmetric.syllepsis) V.symmetric.symmetric

end FurtherTheorems.CauchyTarget
