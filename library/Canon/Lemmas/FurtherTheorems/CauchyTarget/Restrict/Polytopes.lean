/-
The axioms of symmetric monoidal bicategories along strict inclusions.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Inclusion

/-!
# The axioms of symmetric monoidal bicategories along strict inclusions

Let `E` be a strict inclusion of a bicategory `N` in a bicategory `M`, and let the cells of a
symmetric monoidal structure on `N` be those of one on `M`.  Then each axiom holds in `N` when it
holds in `M`.

## Main definitions

* `StrictInclusion.Assoc`, `StrictInclusion.Units`, `StrictInclusion.TwoUnits`,
  `StrictInclusion.Braids`, `StrictInclusion.Hexagons`: the inclusion commutes with the cells of two
  symmetric monoidal structures.

## Main results

* `StrictInclusion.associahedron`, `StrictInclusion.unitPrism₂`, `StrictInclusion.unitPrism₃`: the
  axioms of a monoidal bicategory.
* `StrictInclusion.shuffleOneThree`, `StrictInclusion.shuffleThreeOne`,
  `StrictInclusion.shuffleTwoTwo`, `StrictInclusion.breenPolytope`, `StrictInclusion.compatR`,
  `StrictInclusion.compatS`, `StrictInclusion.symmetric`: those of a symmetric one.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

/-! ### The cells of a symmetric monoidal structure, with their boundaries -/

section

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

variable (M) in
/-- Conjugates and composites of adjunctions, written out. -/
theorem mate_rules :
    (∀ {a b : M} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₂ ≅ l₁),
      (conjugateIsoEquiv adj₁ adj₂ e).hom = (ρ_ r₁).inv ≫ r₁ ◁ adj₂.unit ≫ r₁ ◁ e.hom ▷ r₂ ≫
        (α_ r₁ l₁ r₂).inv ≫ adj₁.counit ▷ r₂ ≫ (λ_ r₂).hom) ∧
    (∀ {a b : M} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e : l₂ ≅ l₁),
      (conjugateIsoEquiv adj₁ adj₂ e).inv = (ρ_ r₂).inv ≫ r₂ ◁ adj₁.unit ≫ r₂ ◁ e.inv ▷ r₁ ≫
        (α_ r₂ l₂ r₁).inv ≫ adj₂.counit ▷ r₁ ≫ (λ_ r₁).hom) ∧
    (∀ {a b c : M} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁)
      (adj₂ : f₂ ⊣ g₂), (adj₁.comp adj₂).unit = adj₁.unit ⊗≫ f₁ ◁ adj₂.unit ▷ g₁ ⊗≫ 𝟙 _) ∧
    (∀ {a b c : M} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁)
      (adj₂ : f₂ ⊣ g₂), (adj₁.comp adj₂).counit = 𝟙 _ ⊗≫ g₂ ◁ adj₁.counit ▷ f₂ ⊗≫ adj₂.counit) ∧
    (∀ a : M, (Adjunction.id a).unit = (ρ_ (𝟙 a)).inv) ∧
    ∀ a : M, (Adjunction.id a).counit = (ρ_ (𝟙 a)).hom :=
  ⟨fun adj₁ adj₂ e => conjugateEquiv_apply' adj₁ adj₂ e.hom,
    fun adj₁ adj₂ e => conjugateEquiv_apply' adj₂ adj₁ e.inv, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

namespace TensorAssociator

variable (S)

/-- The components of the associator. -/
abbrev data : AssocData S.tensor := .ofEquivalence S.associator

/-- The associator, with boundaries. -/
theorem mk_rules :
    (∀ A B C : M, TotalHom.mk (S.assocApp A B C) = S.data.totalApp A B C) ∧
    (∀ A B C : M, TotalHom.mk (S.assocInvApp A B C) = S.data.totalInvApp A B C) ∧
    (∀ {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
      TotalIso.mk (S.assocNat f g h) = S.data.totalNat ⟨f⟩ ⟨g⟩ ⟨h⟩) ∧
    (∀ {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
      TotalIso.mk (S.assocInvNat f g h) = S.data.totalInvNat ⟨f⟩ ⟨g⟩ ⟨h⟩) ∧
    (∀ A B C : M, TotalIso.mk (S.assocUnitIso A B C) = S.data.totalUnit A B C) ∧
    ∀ A B C : M, TotalIso.mk (S.assocCounitIso A B C) = S.data.totalCounit A B C :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- The tensor product of invertible 2-morphisms, written out. -/
theorem tensorHomIso_rules :
    (∀ {X X' Y Y' : M} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f ≅ f') (e' : g ≅ g'),
      (S.tensorHomIso e e').hom = tensorCell S.tensor e.hom e'.hom) ∧
    ∀ {X X' Y Y' : M} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f ≅ f') (e' : g ≅ g'),
      (S.tensorHomIso e e').inv = tensorCell S.tensor e.inv e'.inv :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The units and counits of the adjunctions of `S`, written out. -/
theorem adjunction_rules :
    (∀ A B C : M, (S.assocAdjunction A B C).unit = (S.assocUnitIso A B C).hom) ∧
    (∀ A B C : M, (S.assocAdjunction A B C).counit = (S.assocCounitIso A B C).hom) ∧
    (∀ A B C : M, (S.assocInvAdjunction A B C).unit = (S.assocCounitIso A B C).inv) ∧
    (∀ A B C : M, (S.assocInvAdjunction A B C).counit = (S.assocUnitIso A B C).inv) ∧
    (∀ {X X' Y Y' : M} {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} (adj : f ⊣ g)
      (adj' : f' ⊣ g'), (S.tensorAdjunction adj adj').unit = (S.tensor.mapId (X, Y)).inv ≫
        tensorCell S.tensor adj.unit adj'.unit ≫ (S.tensor.mapComp (f ×ₘ f') (g ×ₘ g')).hom) ∧
    ∀ {X X' Y Y' : M} {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} (adj : f ⊣ g)
      (adj' : f' ⊣ g'), (S.tensorAdjunction adj adj').counit =
        (S.tensor.mapComp (g ×ₘ g') (f ×ₘ f')).inv ≫ tensorCell S.tensor adj.counit adj'.counit ≫
          (S.tensor.mapId (X', Y')).hom :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

end TensorAssociator

/-- The unitors, with boundaries. -/
theorem _root_.CategoryTheory.TensorUnit.mk_rules (U : TensorUnit S) :
    (∀ A : M, TotalHom.mk (U.lApp A) = (LeftData.ofEquivalence U.leftUnitor).totalApp A) ∧
    (∀ A : M, TotalHom.mk (U.rApp A) = (RightData.ofEquivalence U.rightUnitor).totalApp A) ∧
    (∀ {A A' : M} (f : A ⟶ A'),
      TotalIso.mk (U.lNat f) = (LeftData.ofEquivalence U.leftUnitor).totalNat ⟨f⟩) ∧
    ∀ {A A' : M} (f : A ⟶ A'),
      TotalIso.mk (U.rNat f) = (RightData.ofEquivalence U.rightUnitor).totalNat ⟨f⟩ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A component of a pentagonator, with its boundary. -/
def Pentagonator.total (π : Pentagonator S) (A B C D : M) : TotalIso M := ⟨π.app A B C D⟩

/-- The pentagonator, with boundaries. -/
theorem Pentagonator.mk_app (π : Pentagonator S) (A B C D : M) :
    TotalIso.mk (π.app A B C D) = π.total A B C D := rfl

namespace TwoUnitors

variable {U : TensorUnit S} (ν : TwoUnitors U)

/-- A component of `λ`, with its boundary. -/
def totalLambda (A B : M) : TotalIso M := ⟨ν.lambda A B⟩

/-- A component of `μ`, with its boundary. -/
def totalMu (A B : M) : TotalIso M := ⟨ν.mu A B⟩

/-- A component of `ρ`, with its boundary. -/
def totalRho (A B : M) : TotalIso M := ⟨ν.rho A B⟩

/-- The 2-unitors, with boundaries. -/
theorem mk_rules :
    (∀ A B : M, TotalIso.mk (ν.lambda A B) = ν.totalLambda A B) ∧
    (∀ A B : M, TotalIso.mk (ν.mu A B) = ν.totalMu A B) ∧
    ∀ A B : M, TotalIso.mk (ν.rho A B) = ν.totalRho A B :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end TwoUnitors

namespace Braiding

variable (β : Braiding S)

/-- The components of the braiding. -/
abbrev data : BraidData S.tensor := .ofEquivalence β

/-- The unit `𝟙 ≅ b ≫ b⁻¹` of the braiding at two objects. -/
def bUnitIso (A B : M) : 𝟙 (S.tensorObj A B) ≅ β.bApp A B ≫ β.bInvApp A B := β.data.unit A B

/-- The braiding, with boundaries. -/
theorem mk_rules :
    (∀ A B : M, TotalHom.mk (β.bApp A B) = β.data.totalApp A B) ∧
    (∀ A B : M, TotalHom.mk (β.bInvApp A B) = β.data.totalInvApp A B) ∧
    (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      TotalIso.mk (β.bNat f g) = β.data.totalNat ⟨f⟩ ⟨g⟩) ∧
    (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      TotalIso.mk (β.bInvNat f g) = β.data.totalInvNat ⟨f⟩ ⟨g⟩) ∧
    (∀ A B : M, TotalIso.mk (β.bUnitIso A B) = β.data.totalUnit A B) ∧
    ∀ A B : M, TotalIso.mk (β.bCounitIso A B) = β.data.totalCounit A B :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The unit and the counit of the adjunction of the braiding, written out. -/
theorem adjunction_rules :
    (∀ A B : M, (β.bAdjunction A B).unit = (β.bUnitIso A B).hom) ∧
    ∀ A B : M, (β.bAdjunction A B).counit = (β.bCounitIso A B).hom :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end Braiding

namespace Hexagonators

variable {β : Braiding S} (H : Hexagonators β)

/-- A component of the hexagonator `R`, with its boundary. -/
def totalHexR (A B C : M) : TotalIso M := ⟨H.hexR A B C⟩

/-- A component of the hexagonator `S`, with its boundary. -/
def totalHexS (A B C : M) : TotalIso M := ⟨H.hexS A B C⟩

/-- The hexagonators, with boundaries. -/
theorem mk_rules :
    (∀ A B C : M, TotalIso.mk (H.hexR A B C) = H.totalHexR A B C) ∧
    ∀ A B C : M, TotalIso.mk (H.hexS A B C) = H.totalHexS A B C :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Hexagonators

/-- A component of a syllepsis, with its boundary. -/
def Syllepsis.total {β : Braiding S} (σ : Syllepsis β) (A B : M) : TotalIso M := ⟨σ.app A B⟩

/-- The syllepsis, with boundaries. -/
theorem Syllepsis.mk_app {β : Braiding S} (σ : Syllepsis β) (A B : M) :
    TotalIso.mk (σ.app A B) = σ.total A B := rfl

end

namespace StrictInclusion

variable {N : Type u₁} [Bicategory.{w₁, v₁} N] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  (E : StrictInclusion N M)

/-! ### Monoidal bicategories -/

/-- The inclusion commutes with two tensor products and their associators. -/
abbrev Assoc (S₀ : TensorAssociator N) (S : TensorAssociator M) : Prop :=
  E.Tensors S₀.tensor S.tensor ∧
  (∀ A B C : N, TotalHom.mk (E.hom (S₀.assocApp A B C)) =
    S.data.totalApp (E.obj A) (E.obj B) (E.obj C)) ∧
  (∀ A B C : N, TotalHom.mk (E.hom (S₀.assocInvApp A B C)) =
    S.data.totalInvApp (E.obj A) (E.obj B) (E.obj C)) ∧
  (∀ {A B C A' B' C' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    TotalIso.mk (E.iso (S₀.assocNat f g h)) = S.data.totalNat ⟨E.hom f⟩ ⟨E.hom g⟩ ⟨E.hom h⟩) ∧
  (∀ {A B C A' B' C' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    TotalIso.mk (E.iso (S₀.assocInvNat f g h)) =
      S.data.totalInvNat ⟨E.hom f⟩ ⟨E.hom g⟩ ⟨E.hom h⟩) ∧
  (∀ A B C : N, TotalIso.mk (E.iso (S₀.assocUnitIso A B C)) =
    S.data.totalUnit (E.obj A) (E.obj B) (E.obj C)) ∧
  ∀ A B C : N, TotalIso.mk (E.iso (S₀.assocCounitIso A B C)) =
    S.data.totalCounit (E.obj A) (E.obj B) (E.obj C)

variable {E} {S₀ : TensorAssociator N} {S : TensorAssociator M} {U₀ : TensorUnit S₀}
  {U : TensorUnit S}

variable (E U₀ U) in
/-- The inclusion commutes with two units and their unitors. -/
abbrev Units : Prop :=
  E.obj U₀.unit = U.unit ∧
  (∀ A : N, TotalHom.mk (E.hom (U₀.lApp A)) =
    (LeftData.ofEquivalence U.leftUnitor).totalApp (E.obj A)) ∧
  (∀ A : N, TotalHom.mk (E.hom (U₀.rApp A)) =
    (RightData.ofEquivalence U.rightUnitor).totalApp (E.obj A)) ∧
  (∀ {A A' : N} (f : A ⟶ A'), TotalIso.mk (E.iso (U₀.lNat f)) =
    (LeftData.ofEquivalence U.leftUnitor).totalNat ⟨E.hom f⟩) ∧
  ∀ {A A' : N} (f : A ⟶ A'), TotalIso.mk (E.iso (U₀.rNat f)) =
    (RightData.ofEquivalence U.rightUnitor).totalNat ⟨E.hom f⟩

variable (E) in
/-- The inclusion commutes with two families of 2-unitors. -/
abbrev TwoUnits (ν₀ : TwoUnitors U₀) (ν : TwoUnitors U) : Prop :=
  (∀ A B : N, TotalIso.mk (E.iso (ν₀.lambda A B)) = ν.totalLambda (E.obj A) (E.obj B)) ∧
  (∀ A B : N, TotalIso.mk (E.iso (ν₀.mu A B)) = ν.totalMu (E.obj A) (E.obj B)) ∧
  ∀ A B : N, TotalIso.mk (E.iso (ν₀.rho A B)) = ν.totalRho (E.obj A) (E.obj B)

variable (hS : E.Assoc S₀ S) {p₀ : Pentagonator S₀} {p : Pentagonator S}
  (hp : ∀ A B C D : N,
    TotalIso.mk (E.iso (p₀.app A B C D)) = p.total (E.obj A) (E.obj B) (E.obj C) (E.obj D))

include hS in
open TensorAssociator in
/-- Components that are those of a pentagonator of `M` satisfy the modification law. -/
theorem pentagonator_naturality
    {app : ∀ A B C D : N,
      S₀.tensorHom (S₀.assocApp A B C) (𝟙 D) ≫ S₀.assocApp A (S₀.tensorObj B C) D ≫
          S₀.tensorHom (𝟙 A) (S₀.assocApp B C D) ≅
        S₀.assocApp (S₀.tensorObj A B) C D ≫ S₀.assocApp A B (S₀.tensorObj C D)}
    (happ : ∀ A B C D : N,
      TotalIso.mk (E.iso (app A B C D)) = p.total (E.obj A) (E.obj B) (E.obj C) (E.obj D))
    {A B C D A' B' C' D' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (l : D ⟶ D') :
    S₀.tensorHom (S₀.tensorHom (S₀.tensorHom f g) h) l ◁ (app A' B' C' D').hom ≫
        (S₀.pentagonTargetNat f g h l).hom =
      (S₀.pentagonSourceNat f g h l).hom ≫
        (app A B C D).hom ▷ S₀.tensorHom f (S₀.tensorHom g (S₀.tensorHom h l)) :=
  E.eq_of_mk_eq <| by
    simpa only [pentagonTargetNat, pentagonSourceNat, tensorNat, tensorator, pasteNat, idNat,
      tensorHomIso_rules, pasting_rules, TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, p.mk_app,
      E.rules, hS, happ]
      using congrArg TotalCell.mk (p.naturality (E.hom f) (E.hom g) (E.hom h) (E.hom l))

include hS hp in
open TensorAssociator in
/-- The associahedron axiom. -/
theorem associahedron (h : p.Associahedron) : p₀.Associahedron := fun A B C D F =>
  E.eq_of_mk_eq <| by
    simpa only [tensorIso3, tensorIdIso, tensorator, tensorHomIso_rules, pasting_rules,
      coherence_rules, TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, p.mk_app, E.rules, hS, hp]
      using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C) (E.obj D) (E.obj F))

variable (hU : E.Units U₀ U) {ν₀ : TwoUnitors U₀} {ν : TwoUnitors U} (hν : E.TwoUnits ν₀ ν)

include hS hU in
open TensorAssociator in
/-- Components that are those of a 2-unitor `λ` of `M` satisfy the modification law. -/
theorem lambda_naturality
    {app : ∀ A B : N, S₀.tensorHom (U₀.lApp A) (𝟙 B) ≅
      S₀.assocApp U₀.unit A B ≫ U₀.lApp (S₀.tensorObj A B)}
    (happ : ∀ A B : N, TotalIso.mk (E.iso (app A B)) = ν.totalLambda (E.obj A) (E.obj B))
    {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B') :
    S₀.tensorHom (S₀.tensorHom (𝟙 U₀.unit) f) g ◁ (app A' B').hom ≫
        (pasteNat (S₀.assocNat (𝟙 U₀.unit) f g) (U₀.lNat (S₀.tensorHom f g))).hom =
      (S₀.tensorNat (U₀.lNat f) (idNat g)).hom ≫ (app A B).hom ▷ S₀.tensorHom f g :=
  E.eq_of_mk_eq <| by
    simpa only [tensorNat, tensorator, pasteNat, idNat, tensorHomIso_rules, pasting_rules,
      TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, U.mk_rules, ν.mk_rules, E.rules, hS, hU,
      happ] using congrArg TotalCell.mk (ν.lambda_naturality (E.hom f) (E.hom g))

include hS hU in
open TensorAssociator in
/-- Components that are those of a 2-unitor `μ` of `M` satisfy the modification law. -/
theorem mu_naturality
    {app : ∀ A B : N, S₀.tensorHom (U₀.rApp A) (𝟙 B) ≅
      S₀.assocApp A U₀.unit B ≫ S₀.tensorHom (𝟙 A) (U₀.lApp B)}
    (happ : ∀ A B : N, TotalIso.mk (E.iso (app A B)) = ν.totalMu (E.obj A) (E.obj B))
    {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B') :
    S₀.tensorHom (S₀.tensorHom f (𝟙 U₀.unit)) g ◁ (app A' B').hom ≫
        (pasteNat (S₀.assocNat f (𝟙 U₀.unit) g) (S₀.tensorNat (idNat f) (U₀.lNat g))).hom =
      (S₀.tensorNat (U₀.rNat f) (idNat g)).hom ≫ (app A B).hom ▷ S₀.tensorHom f g :=
  E.eq_of_mk_eq <| by
    simpa only [tensorNat, tensorator, pasteNat, idNat, tensorHomIso_rules, pasting_rules,
      TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, U.mk_rules, ν.mk_rules, E.rules, hS, hU,
      happ] using congrArg TotalCell.mk (ν.mu_naturality (E.hom f) (E.hom g))

include hS hU in
open TensorAssociator in
/-- Components that are those of a 2-unitor `ρ` of `M` satisfy the modification law. -/
theorem rho_naturality
    {app : ∀ A B : N, U₀.rApp (S₀.tensorObj A B) ≅
      S₀.assocApp A B U₀.unit ≫ S₀.tensorHom (𝟙 A) (U₀.rApp B)}
    (happ : ∀ A B : N, TotalIso.mk (E.iso (app A B)) = ν.totalRho (E.obj A) (E.obj B))
    {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B') :
    S₀.tensorHom (S₀.tensorHom f g) (𝟙 U₀.unit) ◁ (app A' B').hom ≫
        (pasteNat (S₀.assocNat f g (𝟙 U₀.unit)) (S₀.tensorNat (idNat f) (U₀.rNat g))).hom =
      (U₀.rNat (S₀.tensorHom f g)).hom ≫ (app A B).hom ▷ S₀.tensorHom f g :=
  E.eq_of_mk_eq <| by
    simpa only [tensorNat, tensorator, pasteNat, idNat, tensorHomIso_rules, pasting_rules,
      TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, U.mk_rules, ν.mk_rules, E.rules, hS, hU,
      happ] using congrArg TotalCell.mk (ν.rho_naturality (E.hom f) (E.hom g))

include hS hp hU hν in
open TensorAssociator TwoUnitors in
/-- The first unit axiom. -/
theorem unitPrism₂ (h : ν.UnitPrism₂ p) : ν₀.UnitPrism₂ p₀ := fun A C D => E.eq_of_mk_eq <| by
  simpa only [leftApp, middleApp, tensorIdIso, tensorator, tensorHomIso_rules, pasting_rules,
    coherence_rules, TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, U.mk_rules, ν.mk_rules,
    p.mk_app, E.rules, hS, hU, hν, hp]
    using congrArg TotalCell.mk (h (E.obj A) (E.obj C) (E.obj D))

include hS hp hU hν in
open TensorAssociator TwoUnitors in
/-- The second unit axiom. -/
theorem unitPrism₃ (h : ν.UnitPrism₃ p) : ν₀.UnitPrism₃ p₀ := fun A C D => E.eq_of_mk_eq <| by
  simpa only [rightApp, middleApp, tensorIdIso, tensorator, tensorHomIso_rules, pasting_rules,
    coherence_rules, TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, U.mk_rules, ν.mk_rules,
    p.mk_app, E.rules, hS, hU, hν, hp]
    using congrArg TotalCell.mk (h (E.obj A) (E.obj C) (E.obj D))

/-! ### Symmetric monoidal bicategories -/

variable {β₀ : Braiding S₀} {β : Braiding S}

variable (E β₀ β) in
/-- The inclusion commutes with two braidings. -/
abbrev Braids : Prop :=
  (∀ A B : N, TotalHom.mk (E.hom (β₀.bApp A B)) = β.data.totalApp (E.obj A) (E.obj B)) ∧
  (∀ A B : N, TotalHom.mk (E.hom (β₀.bInvApp A B)) = β.data.totalInvApp (E.obj A) (E.obj B)) ∧
  (∀ {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B'),
    TotalIso.mk (E.iso (β₀.bNat f g)) = β.data.totalNat ⟨E.hom f⟩ ⟨E.hom g⟩) ∧
  (∀ {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B'),
    TotalIso.mk (E.iso (β₀.bInvNat f g)) = β.data.totalInvNat ⟨E.hom f⟩ ⟨E.hom g⟩) ∧
  (∀ A B : N, TotalIso.mk (E.iso (β₀.bUnitIso A B)) = β.data.totalUnit (E.obj A) (E.obj B)) ∧
  ∀ A B : N, TotalIso.mk (E.iso (β₀.bCounitIso A B)) = β.data.totalCounit (E.obj A) (E.obj B)

variable (E) in
/-- The inclusion commutes with two pairs of hexagonators. -/
abbrev Hexagons (H₀ : Hexagonators β₀) (H : Hexagonators β) : Prop :=
  (∀ A B C : N, TotalIso.mk (E.iso (H₀.hexR A B C)) = H.totalHexR (E.obj A) (E.obj B) (E.obj C)) ∧
  ∀ A B C : N, TotalIso.mk (E.iso (H₀.hexS A B C)) = H.totalHexS (E.obj A) (E.obj B) (E.obj C)

variable (hβ : E.Braids β₀ β) {H₀ : Hexagonators β₀} {H : Hexagonators β} (hH : E.Hexagons H₀ H)

include hS hβ in
open TensorAssociator in
/-- Components that are those of a hexagonator `R` of `M` satisfy the modification law. -/
theorem hexR_naturality
    {app : ∀ A B C : N, S₀.assocApp A B C ≫ β₀.bApp A (S₀.tensorObj B C) ≫ S₀.assocApp B C A ≅
      S₀.tensorHom (β₀.bApp A B) (𝟙 C) ≫ S₀.assocApp B A C ≫ S₀.tensorHom (𝟙 B) (β₀.bApp A C)}
    (happ : ∀ A B C : N,
      TotalIso.mk (E.iso (app A B C)) = H.totalHexR (E.obj A) (E.obj B) (E.obj C))
    {A B C A' B' C' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S₀.tensorHom (S₀.tensorHom f g) h ◁ (app A' B' C').hom ≫
        (pasteNat (S₀.tensorNat (β₀.bNat f g) (idNat h))
          (pasteNat (S₀.assocNat g f h) (S₀.tensorNat (idNat g) (β₀.bNat f h)))).hom =
      (pasteNat (S₀.assocNat f g h)
          (pasteNat (β₀.bNat f (S₀.tensorHom g h)) (S₀.assocNat g h f))).hom ≫
        (app A B C).hom ▷ S₀.tensorHom g (S₀.tensorHom h f) :=
  E.eq_of_mk_eq <| by
    simpa only [tensorNat, tensorator, pasteNat, idNat, tensorHomIso_rules, pasting_rules,
      TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, E.rules, hS, hβ,
      happ] using congrArg TotalCell.mk (H.hexR_naturality (E.hom f) (E.hom g) (E.hom h))

include hS hβ in
open TensorAssociator in
/-- Components that are those of a hexagonator `S` of `M` satisfy the modification law. -/
theorem hexS_naturality
    {app : ∀ A B C : N,
      S₀.assocInvApp A B C ≫ β₀.bApp (S₀.tensorObj A B) C ≫ S₀.assocInvApp C A B ≅
        S₀.tensorHom (𝟙 A) (β₀.bApp B C) ≫ S₀.assocInvApp A C B ≫
          S₀.tensorHom (β₀.bApp A C) (𝟙 B)}
    (happ : ∀ A B C : N,
      TotalIso.mk (E.iso (app A B C)) = H.totalHexS (E.obj A) (E.obj B) (E.obj C))
    {A B C A' B' C' : N} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S₀.tensorHom f (S₀.tensorHom g h) ◁ (app A' B' C').hom ≫
        (pasteNat (S₀.tensorNat (idNat f) (β₀.bNat g h))
          (pasteNat (S₀.assocInvNat f h g) (S₀.tensorNat (β₀.bNat f h) (idNat g)))).hom =
      (pasteNat (S₀.assocInvNat f g h)
          (pasteNat (β₀.bNat (S₀.tensorHom f g) h) (S₀.assocInvNat h f g))).hom ≫
        (app A B C).hom ▷ S₀.tensorHom (S₀.tensorHom h f) g :=
  E.eq_of_mk_eq <| by
    simpa only [tensorNat, tensorator, pasteNat, idNat, tensorHomIso_rules, pasting_rules,
      TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, E.rules, hS, hβ,
      happ] using congrArg TotalCell.mk (H.hexS_naturality (E.hom f) (E.hom g) (E.hom h))

include hS hβ hH in
open Hexagonators in
/-- The Breen polytope. -/
theorem breenPolytope (h : H.BreenPolytope) : H₀.BreenPolytope := fun A B C => E.eq_of_mk_eq <| by
  simpa only [breenA, breenB, hexR₁, pasting_rules, coherence_rules, TotalCell.mk_rules,
    tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, E.rules, hS, hβ, hH]
    using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C))

include hS hp hβ hH in
open TensorAssociator Hexagonators in
/-- The first shuffle axiom. -/
theorem shuffleOneThree (h : H.ShuffleOneThree p) : H₀.ShuffleOneThree p₀ := fun A B C D =>
  E.eq_of_mk_eq <| by
    simpa only [shuffleOneThreeA, shuffleOneThreeB, tensorIdIso, tensorRightIso3, tensorLeftIso3,
      tensorator, tensorHomIso_rules, pasting_rules, coherence_rules, TotalCell.mk_rules,
      tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, p.mk_app, E.rules, hS, hβ, hH, hp]
      using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C) (E.obj D))

include hS hp hβ hH in
open TensorAssociator Hexagonators Pentagonator in
/-- The second shuffle axiom. -/
theorem shuffleThreeOne (h : H.ShuffleThreeOne p) : H₀.ShuffleThreeOne p₀ := fun A B C D =>
  E.eq_of_mk_eq <| by
    simpa only [shuffleThreeOneA, shuffleThreeOneB, conjApp, tensorIdIso, tensorRightIso3,
      tensorLeftIso3, tensorator, tensorHomIso_rules, pasting_rules, coherence_rules, mate_rules,
      adjunction_rules, TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules,
      p.mk_app, E.rules, hS, hβ, hH, hp]
      using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C) (E.obj D))

-- The two sides of the third shuffle axiom are pasted from about twenty 2-morphisms each.
set_option maxHeartbeats 1000000 in
include hS hp hβ hH in
open TensorAssociator Hexagonators Pentagonator in
/-- The third shuffle axiom. -/
theorem shuffleTwoTwo (h : H.ShuffleTwoTwo p) : H₀.ShuffleTwoTwo p₀ := fun A B C D =>
  E.eq_of_mk_eq <| by
    simpa only [shuffleTwoTwoA, shuffleTwoTwoB, leftMate, rightMate, conjApp, tensorIdIso,
      tensorRightIso3, tensorLeftIso3, whiskerTensorLeft, whiskerTensorRight, tensorInterchange,
      tensorator, tensorHomIso_rules, pasting_rules, coherence_rules, mate_rules, adjunction_rules,
      TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, p.mk_app, E.rules,
      hS, hβ, hH, hp]
      using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C) (E.obj D))

variable {σ₀ : Syllepsis β₀} {σ : Syllepsis β}
  (hσ : ∀ A B : N, TotalIso.mk (E.iso (σ₀.app A B)) = σ.total (E.obj A) (E.obj B))

include hS hβ in
/-- Components that are those of a syllepsis of `M` satisfy the modification law. -/
theorem syllepsis_naturality {app : ∀ A B : N, β₀.bApp A B ≅ β₀.bInvApp B A}
    (happ : ∀ A B : N, TotalIso.mk (E.iso (app A B)) = σ.total (E.obj A) (E.obj B))
    {A B A' B' : N} (f : A ⟶ A') (g : B ⟶ B') :
    S₀.tensorHom f g ◁ (app A' B').hom ≫ (β₀.bInvNat g f).hom =
      (β₀.bNat f g).hom ≫ (app A B).hom ▷ S₀.tensorHom g f :=
  E.eq_of_mk_eq <| by
    simpa only [TotalCell.mk_rules, tensor_mk_rules, β.mk_rules, σ.mk_app, E.rules, hS, hβ, happ]
      using congrArg TotalCell.mk (σ.naturality (E.hom f) (E.hom g))

include hβ hσ in
open Syllepsis in
/-- The triangle identity of the full twists. -/
theorem symmetric (h : σ.Symmetric) : σ₀.Symmetric := fun A B => E.eq_of_mk_eq <| by
  simpa only [fullTwistIso, leftZigzag, pasting_rules, coherence_rules, TotalCell.mk_rules,
    β.mk_rules, σ.mk_app, E.rules, hβ, hσ]
    using congrArg TotalCell.mk (h (E.obj A) (E.obj B))

include hS hβ hH hσ in
open Syllepsis Hexagonators TensorAssociator in
/-- The syllepsis is compatible with the hexagonator `R`. -/
theorem compatR (h : σ.CompatR H) : σ₀.CompatR H₀ := fun A B C => E.eq_of_mk_eq <| by
  simpa only [compatRSide, hexSConj, tensorHomIso_rules, mate_rules,
    TensorAssociator.adjunction_rules, Braiding.adjunction_rules, pasting_rules, coherence_rules,
    TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, σ.mk_app, E.rules, hS,
    hβ, hσ, hH] using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C))

include hS hβ hH hσ in
open Syllepsis Hexagonators TensorAssociator in
/-- The syllepsis is compatible with the hexagonator `S`. -/
theorem compatS (h : σ.CompatS H) : σ₀.CompatS H₀ := fun A B C => E.eq_of_mk_eq <| by
  simpa only [compatSSide, hexRConj, tensorHomIso_rules, mate_rules,
    TensorAssociator.adjunction_rules, Braiding.adjunction_rules, pasting_rules, coherence_rules,
    TotalCell.mk_rules, tensor_mk_rules, S.mk_rules, β.mk_rules, H.mk_rules, σ.mk_app, E.rules, hS,
    hβ, hσ, hH] using congrArg TotalCell.mk (h (E.obj A) (E.obj B) (E.obj C))

end StrictInclusion

end CategoryTheory.Bicategory
