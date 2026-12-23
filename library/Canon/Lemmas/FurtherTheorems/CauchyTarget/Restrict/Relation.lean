/-
Homomorphisms to the Cauchy complete linear categories with finite semisimple values.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Deligne
import Canon.Lemmas.FurtherTheorems.CellRelation.SymmetricHomomorphism

/-!
# Homomorphisms with finite semisimple values

Let `V` be a symmetric monoidal structure on the Cauchy complete linear categories by the completed
tensor product.  A finite semisimple category is related to the same category as an object of
`TwoVect k`, and so are functors and natural transformations.  This relation is full, and it
respects the restriction of `V` to the finite semisimple categories.  So a symmetric monoidal
homomorphism to `V` with finite semisimple values is related to one to the restriction, and
conversely, and related homomorphisms are equivalent to each other together.

## Main definitions and results

* `FurtherTheorems.CauchyTarget.sameCells V`: the relation.
* `FurtherTheorems.CauchyTarget.exists_restriction`, `FurtherTheorems.CauchyTarget.exists_extension`: the
  related homomorphisms.
-/

universe w v u₁ u

open CategoryTheory Bicategory HandleCalculus.CompletedTensor

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k]

/-- A finite semisimple category and the same category as an object of `TwoVect k`. -/
inductive SameObj : SemisimpleLinCat k → TwoVect.{u, u, u + 1} k → Prop
  | of (C : SemisimpleLinCat k) : SameObj C (incl C)

/-- A linear functor and the same functor as a 1-morphism of `TwoVect k`. -/
inductive SameHom : {C D : SemisimpleLinCat k} → {C' D' : TwoVect.{u, u, u + 1} k} → (C ⟶ D) →
    (C' ⟶ D') → Prop
  | of {C D : SemisimpleLinCat k} (F : C ⟶ D) : SameHom F (inclHom F)

/-- A natural transformation and the same one as a 2-morphism of `TwoVect k`. -/
inductive SameCell : {C D : SemisimpleLinCat k} → {F G : C ⟶ D} →
    {C' D' : TwoVect.{u, u, u + 1} k} → {F' G' : C' ⟶ D'} → (F ⟶ G) → (F' ⟶ G') → Prop
  | of {C D : SemisimpleLinCat k} {F G : C ⟶ D} (η : F ⟶ G) : SameCell η (inclCell η)

variable (k) in
/-- The relation between finite semisimple categories, their functors and natural transformations,
and the same categories, functors and transformations in `TwoVect k`. -/
def same : CellRelation (SemisimpleLinCat k) (TwoVect.{u, u, u + 1} k) where
  obj := SameObj
  hom := SameHom
  cell := SameCell
  id₁ := by rintro C _ ⟨⟩; exact .of (𝟙 C)
  comp₁ := by rintro _ _ _ F G _ _ _ _ _ ⟨⟩ ⟨⟩; exact .of (F ≫ G)
  id₂ := by rintro _ _ F _ _ _ ⟨⟩; exact .of (𝟙 F)
  comp₂ := by rintro _ _ _ _ _ η θ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩; exact .of (η ≫ θ)
  whiskerLeft := by rintro _ _ _ F _ _ η _ _ _ _ _ _ _ ⟨⟩ ⟨⟩; exact .of (F ◁ η)
  whiskerRight := by rintro _ _ _ _ _ η H _ _ _ _ _ _ _ ⟨⟩ ⟨⟩; exact .of (η ▷ H)
  associator_hom := by
    rintro _ _ _ _ F G H _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩
    exact .of (α_ F G H).hom
  associator_inv := by
    rintro _ _ _ _ F G H _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩
    exact .of (α_ F G H).inv
  leftUnitor_hom := by rintro _ _ F _ _ _ ⟨⟩; exact .of (λ_ F).hom
  leftUnitor_inv := by rintro _ _ F _ _ _ ⟨⟩; exact .of (λ_ F).inv
  rightUnitor_hom := by rintro _ _ F _ _ _ ⟨⟩; exact .of (ρ_ F).hom
  rightUnitor_inv := by rintro _ _ F _ _ _ ⟨⟩; exact .of (ρ_ F).inv
  eq_iff := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩
    exact ⟨congrArg inclCell, inclCell_injective⟩

instance : (same k).Full where
  exists_hom := by rintro _ _ _ _ ⟨⟩ ⟨⟩ F; exact ⟨resHom F, .of (resHom F)⟩
  exists_cell := by rintro _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ η; exact ⟨resCell η, .of (resCell η)⟩

instance : (same k).symm.Full where
  exists_hom := by rintro _ _ _ _ ⟨⟩ ⟨⟩ F; exact ⟨inclHom F, .of F⟩
  exists_cell := by rintro _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ η; exact ⟨inclCell η, .of η⟩

/-- Invertible 2-morphisms are related if they are equal with their boundaries. -/
theorem same_iso {C D : SemisimpleLinCat k} {F G : C ⟶ D} {e : F ≅ G}
    {C' D' : TwoVect.{u, u, u + 1} k} {F' G' : C' ⟶ D'} {e' : F' ≅ G'}
    (h : TotalIso.mk (inclIso e) = .mk e') : (same k).Iso e e' := by
  cases h
  exact ⟨.of e.hom, .of e.inv⟩

section

variable {C D : SemisimpleLinCat k} {F G : C ⟶ D}

/-- The related 1-morphism is the given functor. -/
theorem SameHom.eq {F' : incl C ⟶ incl D} (h : SameHom F F') : F' = inclHom F := by
  cases h
  rfl

/-- The related 2-morphism is the given transformation. -/
theorem SameCell.eq {η : F ⟶ G} {η' : inclHom F ⟶ inclHom G} (h : SameCell η η') :
    η' = inclCell η := by
  cases h
  rfl

/-- The related invertible 2-morphism is the given transformation. -/
theorem eq_inclIso {e : F ≅ G} {e' : inclHom F ≅ inclHom G} (h : (same k).Iso e e') :
    e' = inclIso e :=
  Iso.ext h.hom.eq

end

variable {S : TensorAssociator (TwoVect.{u, u, u + 1} k)} (hS : IsClosedUnder S.tensor)

/-- The restricted tensor product and its associator are related to the given ones. -/
theorem same_tensor : (same k).Tensor (resTensorAssociator hS) S where
  obj := by rintro _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩; exact ⟨.of _⟩
  hom := by
    rintro _ _ _ _ F G _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact ⟨.of ((resTensorAssociator hS).tensorHom F G)⟩
  cell := by rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩; exact ⟨.of _⟩
  idIso := by rintro _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩; exact same_iso rfl
  tensorator := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso rfl
  assocApp := by rintro _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩; exact ⟨.of _⟩
  assocNat := by
    rintro _ _ _ _ _ _ F G H _ _ _ _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso ((resTensorAssociator_rules hS).2.2.2.1 F G H)
  assocInvApp := by rintro _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩; exact ⟨.of _⟩
  assocUnitIso := by
    rintro A B C _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso ((resTensorAssociator_rules hS).2.2.2.2.2.1 A B C)
  assocCounitIso := by
    rintro A B C _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso ((resTensorAssociator_rules hS).2.2.2.2.2.2 A B C)

/-- The restricted pentagonator is related to the given one. -/
theorem same_pentagonator (π : Pentagonator S) :
    (same k).Pentagonator (resPentagonator hS π) π where
  app := by
    rintro A B C D _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso (mk_resPentagonatorApp hS π A B C D)

variable {U : TensorUnit S} (hU : IsFiniteSemisimpleCategory (Ob U.unit) k)

/-- The restricted unit and its unitors are related to the given ones. -/
theorem same_unit : (same k).Unit (resTensorUnit hS hU) U where
  unit := ⟨.of _⟩
  lApp := by rintro _ _ ⟨⟨⟩⟩; exact ⟨.of _⟩
  lNat := by
    rintro _ _ F _ _ _ ⟨⟨⟩⟩
    exact same_iso ((resTensorUnit_rules hS hU).2.2.2.1 F)
  rApp := by rintro _ _ ⟨⟨⟩⟩; exact ⟨.of _⟩
  rNat := by
    rintro _ _ F _ _ _ ⟨⟨⟩⟩
    exact same_iso ((resTensorUnit_rules hS hU).2.2.2.2 F)
  rInvApp := by rintro _ _ ⟨⟨⟩⟩; exact ⟨.of _⟩
  rCounitIso := by
    rintro A _ ⟨⟨⟩⟩
    exact same_iso ((resRight_rules hS (I := res U.unit hU)
      (RightData.ofEquivalence U.rightUnitor)).2.2.2.2.2.2 A)

/-- The restricted 2-unitors are related to the given ones. -/
theorem same_twoUnitors (ν : TwoUnitors U) : (same k).TwoUnitors (resTwoUnitors hS hU ν) ν where
  middleApp := by
    rintro A B _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    have := same_iso (mk_resMu hS hU ν A B)
    exact inferInstanceAs ((same k).Iso (resMu hS hU ν A B).symm (ν.mu (incl A) (incl B)).symm)

variable [IsAlgClosed k] (V : CompletedSymMonBicat k)

/-- The restricted braiding and hexagonators are related to the given ones. -/
theorem same_braided : (same k).Braided (resSymmetric V).toBraidedMonoidalBicategory
    V.symmetric.toBraidedMonoidalBicategory where
  bApp := by rintro _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩; exact ⟨.of _⟩
  bNat := by
    rintro _ _ _ _ F G _ _ _ _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso ((resBraiding_rules _ V.symmetric.braiding).2.2.1 F G)
  hexR := by
    rintro A B C _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso (mk_resHexR _ V.symmetric.hexagonators A B C)
  hexS := by
    rintro A B C _ _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    exact same_iso (mk_resHexS _ V.symmetric.hexagonators A B C)

/-- The full twists of the restricted syllepsis are related to the given ones. -/
theorem same_syllepsis : (same k).Syllepsis (resSymmetric V).syllepsis V.symmetric.syllepsis where
  fullTwistIso := by
    rintro A B _ _ ⟨⟨⟩⟩ ⟨⟨⟩⟩
    let β := resBraiding (isClosedUnder_tensor V) V.symmetric.braiding
    let σ := resSyllepsisApp (isClosedUnder_tensor V) V.symmetric.syllepsis A B
    have : (same k).Iso σ (V.symmetric.syllepsis.app (incl A) (incl B)) :=
      same_iso (mk_resSyllepsisApp _ V.symmetric.syllepsis A B)
    have : (same k).Iso (β.bCounitIso B A) (V.symmetric.braiding.bCounitIso (incl B) (incl A)) :=
      same_iso ((resBraiding_rules _ V.symmetric.braiding).2.2.2.2.2 B A)
    have : (same k).Hom (β.bApp B A) (V.symmetric.braiding.bApp (incl B) (incl A)) := ⟨.of _⟩
    exact inferInstanceAs ((same k).Iso (whiskerRightIso σ (β.bApp B A) ≪≫ β.bCounitIso B A)
      (whiskerRightIso (V.symmetric.syllepsis.app (incl A) (incl B))
        (V.symmetric.braiding.bApp (incl B) (incl A)) ≪≫
          V.symmetric.braiding.bCounitIso (incl B) (incl A)))

/-- The relation between the cells of the restriction of `V` and those of `V`. -/
def sameCells : CellRelation (restriction V).toSymMonBicat.carrier V.toSymMonBicat.carrier :=
  same k

instance : (sameCells V).Full :=
  inferInstanceAs (same k).Full

instance : (sameCells V).symm.Full :=
  inferInstanceAs (same k).symm.Full

instance : (sameCells V).Symmetric where
  toTensor := same_tensor (isClosedUnder_tensor V)
  toPentagonator := same_pentagonator _ V.monoidal.pentagonator
  toUnit := same_unit (isClosedUnder_tensor V) (isFiniteSemisimpleCategory_unit V)
  toTwoUnitors := same_twoUnitors _ _ V.monoidal.twoUnitors
  toBraided := same_braided V
  toSyllepsis := same_syllepsis V

variable {M : SymMonBicat.{w, v, u₁}}

/-- A homomorphism to `TwoVect k` with finite semisimple values is one to the finite semisimple
categories. -/
theorem exists_restriction (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (h : ∀ a, IsFiniteSemisimpleCategory (Ob (Z.obj a)) k) :
    ∃ Z₀ : SymmetricMonoidalHomomorphism M (restriction V).toSymMonBicat,
      (sameCells V).Homomorphism Z₀ Z :=
  have _ a : (sameCells V).Obj (res (Z.obj a) (h a)) (Z.obj a) := ⟨.of (res (Z.obj a) (h a))⟩
  (sameCells V).exists_homomorphism Z fun a => res (Z.obj a) (h a)

/-- A homomorphism to the finite semisimple categories is one to `TwoVect k`. -/
theorem exists_extension (Z₀ : SymmetricMonoidalHomomorphism M (restriction V).toSymMonBicat) :
    ∃ Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat, (sameCells V).Homomorphism Z₀ Z := by
  have _ a : (sameCells V).symm.Obj (incl (Z₀.obj a)) (Z₀.obj a) := ⟨.of (Z₀.obj a)⟩
  obtain ⟨Z, h⟩ := (sameCells V).symm.exists_homomorphism Z₀ fun a => incl (Z₀.obj a)
  exact ⟨Z, inferInstanceAs ((sameCells V).symm.symm.Homomorphism Z₀ Z)⟩

end FurtherTheorems.CauchyTarget
