import Canon.Lemmas.FurtherNotions.GrayMonoidal.EqualityImage

/-!
# Pseudofunctors that preserve strict tensor products

A pseudofunctor between bicategories with strict tensor products may preserve the tensor product
and the unit up to equality.  Then the comparisons of tensor products and of units are equalities,
and the comparisons of associators and of unitors are the comparisons of the markings, which are
modifications.

## Main definitions

* `CategoryTheory.Bicategory.StrictTensorHom`: such pseudofunctors.
* `CategoryTheory.Bicategory.StrictTensorHom.χ`, `ι`: the comparisons of tensor products and units.
* `CategoryTheory.Bicategory.StrictTensorHom.ω`, `γ`, `δ`: the comparisons of associators and
  unitors.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']

/-- The equivalence of equal objects. -/
@[simps]
def equivalenceOfEq {a b : B} (h : a = b) : Bicategory.Equivalence a b where
  hom := eqToHom h
  inv := eqToHom h.symm
  unit := eqToHomTransIso h h.symm
  counit := (eqToHomTransIso h.symm h).symm
  left_triangle := by
    subst h
    ext
    simp [bicategoricalIsoComp]

/-- The unit constraint of a transformation at an equality of objects is a square. -/
theorem isSquare_unit {a b : B} (h : a = b) {m : b ⟶ b} (e : m = 𝟙 b) :
    (equalityCompanionSystem B).IsSquare (x := eqToHom h) (x' := eqToHom h)
      (mx := ⟨⟨h⟩, Iso.refl _⟩) (mx' := ⟨⟨h⟩, Iso.refl _⟩)
      (λ_ (eqToHom h) ≪≫ (ρ_ (eqToHom h)).symm ≪≫
        whiskerLeftIso (eqToHom h) (eqToIso e).symm) ⟨⟩ := by
  subst h e
  refine ⟨HEq.rfl, ?_⟩
  change ((λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ 𝟙 _) ≫ 𝟙 _ ▷ 𝟙 a =
    𝟙 a ◁ 𝟙 _ ≫ (ρ_ (𝟙 a)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙 a)).inv
  simp

/-- A pseudofunctor between bicategories with strict tensor products that preserves the tensor
product and the unit up to equality. -/
structure StrictTensorHom (S : StrictTensor B) (S' : StrictTensor B') extends
    Pseudofunctor B B' where
  map_tensor : (toPseudofunctor.prod toPseudofunctor).comp S'.tensor = S.tensor.comp toPseudofunctor
  map_unit : S'.unit = obj S.unit
  mapId_unit : ∃ h, mapId S.unit = eqToIso h

namespace StrictTensorHom

variable {S : StrictTensor B} {S' : StrictTensor B'} (H : StrictTensorHom S S')

/-- The image of a marked 1-morphism is marked. -/
instance markedMap {a b : B} (f : a ⟶ b) [m : S.companions.toCompanions.Marked f] :
    S'.companions.toCompanions.Marked (H.map f) :=
  markedImage H.toPseudofunctor f (m := m)

/-- The image of a canonical 2-morphism is canonical. -/
instance isCanonical_map₂ {a b : B} {f g : a ⟶ b} [mf : S.companions.toCompanions.Marked f]
    [mg : S.companions.toCompanions.Marked g] (η : f ⟶ g)
    [hη : S.companions.toCompanions.IsCanonical η] :
    S'.companions.toCompanions.IsCanonical (H.map₂ η) :=
  isCanonical_map₂_image H.toPseudofunctor η (mf := mf) (mg := mg) (hη := hη)

/-- The image of a canonical isomorphism is canonical. -/
instance isCanonical_map₂Iso {a b : B} {f g : a ⟶ b} [S.companions.toCompanions.Marked f]
    [S.companions.toCompanions.Marked g] (e : f ≅ g)
    [S.companions.toCompanions.IsCanonical e.hom] :
    S'.companions.toCompanions.IsCanonical (H.map₂Iso e).hom :=
  H.isCanonical_map₂ e.hom

/-- The comparison at an identity is canonical. -/
instance isCanonical_mapId (a : B) : S'.companions.toCompanions.IsCanonical (H.mapId a).hom :=
  @isCanonical_mapId_image _ _ _ _ H.toPseudofunctor a

/-- The comparison at a composite of marked 1-morphisms is canonical. -/
instance isCanonical_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    [mf : S.companions.toCompanions.Marked f] [mg : S.companions.toCompanions.Marked g] :
    S'.companions.toCompanions.IsCanonical (H.mapComp f g).hom :=
  isCanonical_mapComp_image H.toPseudofunctor f g (mf := mf) (mg := mg)

/-- The image of a square is a square. -/
theorem isSquare_map {a b c d : B} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    [mx : S.companions.toCompanions.Marked x] [mx' : S.companions.toCompanions.Marked x']
    {n : p ≫ x' ≅ x ≫ q} (hn : S.companions.toCompanions.IsSquare n ⟨⟩) :
    S'.companions.toCompanions.IsSquare (H.mapSquare n) ⟨⟩ :=
  isSquare_mapSquare H.toPseudofunctor (mx := mx) (mx' := mx') hn

/-- The comparison of tensor products. -/
def χ : Bicategory.Equivalence
    ((H.toPseudofunctor.prod H.toPseudofunctor).comp S'.companions.tensor)
    (S.companions.tensor.comp H.toPseudofunctor) :=
  (naturalEquivOfEq H.map_tensor).toEquivalence

open TensorComparison

/-- A component of the comparison of tensor products. -/
abbrev χApp (a b : B) :
    S'.companions.tensor.obj (H.obj a, H.obj b) ⟶ H.obj (S.companions.tensor.obj (a, b)) :=
  TensorComparison.χApp (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom a b

/-- A component of the comparison of tensor products is marked. -/
instance markedχ (a b : B) : S'.companions.toCompanions.Marked (H.χApp a b) :=
  ⟨⟨congrArg (fun G : B × B ⥤ᵖ B' => G.obj (a, b)) H.map_tensor⟩, Iso.refl _⟩

/-- The square of the comparison of tensor products at two 1-morphisms. -/
abbrev χNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    S'.companions.tensor.map (H.map f ×ₘ H.map g) ≫ H.χApp a' b' ≅
      H.χApp a b ≫ H.map (S.companions.tensor.map (f ×ₘ g)) :=
  TensorComparison.χNat (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom f g

/-- The comparison of tensor products at two 1-morphisms is a square. -/
theorem isSquare_χNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    S'.companions.toCompanions.IsSquare (H.χNat f g) ⟨⟩ :=
  S'.companions.toCompanions.isSquare_cell ((naturalOfEq H.map_tensor).isOver (f ×ₘ g))

/-- The comparison of tensor products is canonical at identities. -/
theorem isCanonical_χNat_id (a b : B) :
    S'.companions.toCompanions.IsCanonical (H.χNat (𝟙 a) (𝟙 b)).hom := by
  have h₁ : @Companions.IsCanonical _ _ S'.companions.toCompanions _ _
      (((H.toPseudofunctor.prod H.toPseudofunctor).comp S'.companions.tensor).map (𝟙 (a, b))) (𝟙 _)
      (markedTensor S'.companions (H.map (𝟙 a)) (H.map (𝟙 b))) _
      (((H.toPseudofunctor.prod H.toPseudofunctor).comp
        S'.companions.tensor).mapId (a, b)).hom := by
    have h := @Companions.isCanonical_comp _ _ S'.companions.toCompanions _ _ _ _ _ _ _ _ _ _
      (TensorCompanions.isCanonical_map₂ S'.companions (H.mapId a).hom (H.mapId b).hom)
      (TensorCompanions.isCanonical_mapId S'.companions (H.obj a) (H.obj b))
    exact h
  have h₂ : @Companions.IsCanonical _ _ S'.companions.toCompanions _ _
      ((S.companions.tensor.comp H.toPseudofunctor).map (𝟙 (a, b))) (𝟙 _)
      (H.markedMap (S.companions.tensor.map (𝟙 a ×ₘ 𝟙 b))) _
      ((S.companions.tensor.comp H.toPseudofunctor).mapId (a, b)).hom := by
    have h₃ := TensorCompanions.isCanonical_mapId S.companions a b
    have h := @Companions.isCanonical_comp _ _ S'.companions.toCompanions _ _ _ _ _ _ _ _ _ _
      (H.isCanonical_map₂ (S.companions.tensor.mapId (a, b)).hom)
      (H.isCanonical_mapId (S.companions.tensor.obj (a, b)))
    exact h
  exact @Companions.Natural.isCanonical_id _ _ _ _ _ _ _ (naturalOfEq H.map_tensor) (a, b)
    (markedTensor S'.companions (H.map (𝟙 a)) (H.map (𝟙 b)))
    (H.markedMap (S.companions.tensor.map (𝟙 a ×ₘ 𝟙 b))) h₁ h₂

/-- The comparison of tensor products is canonical at marked 1-morphisms. -/
instance isCanonical_χNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b')
    [mf : S.companions.toCompanions.Marked f] [mg : S.companions.toCompanions.Marked g] :
    S'.companions.toCompanions.IsCanonical (H.χNat f g).hom := by
  have h : ∀ (φ : S.companions.Tight a a') (ψ : S.companions.Tight b b'),
      S'.companions.toCompanions.IsCanonical
        (H.χNat (S.companions.companion φ) (S.companions.companion ψ)).hom := by
    rintro ⟨rfl⟩ ⟨rfl⟩
    exact H.isCanonical_χNat_id a b
  let e : (f ×ₘ g : (a, b) ⟶ (a', b')) ≅
      (S.companions.companion mf.tight ×ₘ S.companions.companion mg.tight) :=
    Iso.prod mf.iso mg.iso
  exact @Companions.Natural.isCanonical_of_iso _ _ _ _ _ _ _ (naturalOfEq H.map_tensor) _ _ _ _ e
    (markedTensor S'.companions (H.map f) (H.map g))
    (markedTensor S'.companions (H.map (S.companions.companion mf.tight))
      (H.map (S.companions.companion mg.tight)))
    (H.markedMap (S.companions.tensor.map (f ×ₘ g)))
    (H.markedMap (S.companions.tensor.map
      (S.companions.companion mf.tight ×ₘ S.companions.companion mg.tight)))
    (TensorCompanions.isCanonical_map₂ S'.companions (H.map₂ mf.iso.hom) (H.map₂ mg.iso.hom))
    (H.isCanonical_map₂ (S.companions.tensor.map₂
      (f := S.companions.companion mf.tight ×ₘ S.companions.companion mg.tight) (g := f ×ₘ g)
      (mf.iso.inv ×ₘ mg.iso.inv)))
    (h _ _)

/-- The comparison of associators. -/
def ω (a b c : B) : AssocCell (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom a b c :=
  S'.companions.toCompanions.comparison
    (S'.companions.tensor.map (H.χApp a b ×ₘ 𝟙 (H.obj c)) ≫
      H.χApp (S.companions.tensor.obj (a, b)) c ≫
        H.map (S.monoidalCompanions.tensorAssociator.assocApp a b c))
    (S'.monoidalCompanions.tensorAssociator.assocApp (H.obj a) (H.obj b) (H.obj c) ≫
      S'.companions.tensor.map (𝟙 (H.obj a) ×ₘ H.χApp b c) ≫
        H.χApp a (S.companions.tensor.obj (b, c))) rfl

/-- The comparison of associators is canonical. -/
instance isCanonical_ω (a b c : B) : S'.companions.toCompanions.IsCanonical
    (f := S'.companions.tensor.map (H.χApp a b ×ₘ 𝟙 (H.obj c)) ≫
      H.χApp (S.companions.tensor.obj (a, b)) c ≫
        H.map (S.monoidalCompanions.tensorAssociator.assocApp a b c))
    (g := S'.monoidalCompanions.tensorAssociator.assocApp (H.obj a) (H.obj b) (H.obj c) ≫
      S'.companions.tensor.map (𝟙 (H.obj a) ×ₘ H.χApp b c) ≫
        H.χApp a (S.companions.tensor.obj (b, c))) (H.ω a b c).hom :=
  S'.companions.toCompanions.isCanonical_comparison _ _ _

/-- The comparison of associators is a modification. -/
theorem ω_naturality : AssocCellNatural (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) H.χ.hom H.ω := by
  intro a b c a' b' c' f g h
  have hs := (isSquare_tensor S'.companions (H.isSquare_χNat f g)
      (S'.companions.toCompanions.isSquare_idNat (H.map h))).paste
    ((H.isSquare_χNat (S.companions.tensor.map (f ×ₘ g)) h).paste
      (H.isSquare_map (mx := S.companions.toCompanions.markedCompanion _)
        (mx' := S.companions.toCompanions.markedCompanion _)
        (S.companions.toCompanions.isSquare_cell
          (S.monoidalCompanions.assoc.hom.isOver ((f ×ₘ g) ×ₘ h)))))
  have ht := (S'.companions.toCompanions.isSquare_cell
      (S'.monoidalCompanions.assoc.hom.isOver ((H.map f ×ₘ H.map g) ×ₘ H.map h))).paste
    ((isSquare_tensor S'.companions (S'.companions.toCompanions.isSquare_idNat (H.map f))
      (H.isSquare_χNat g h)).paste (H.isSquare_χNat f (S.companions.tensor.map (g ×ₘ h))))
  exact hs.modification ht _ _ (hμ := H.isCanonical_ω a b c) (hμ' := H.isCanonical_ω a' b' c')

/-- The comparison of units. -/
def ι : Bicategory.Equivalence S'.monoidalCompanions.unit (H.obj S.monoidalCompanions.unit) :=
  equivalenceOfEq H.map_unit

/-- The comparison of units is marked. -/
instance markedι : S'.companions.toCompanions.Marked H.ι.hom :=
  ⟨⟨H.map_unit⟩, Iso.refl _⟩

/-- The comparison of units is a square. -/
theorem isSquare_ι : S'.companions.toCompanions.IsSquare
    (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
      whiskerLeftIso H.ι.hom (H.mapId S.monoidalCompanions.unit).symm) ⟨⟩ := by
  obtain ⟨h, e⟩ := H.mapId_unit
  have := isSquare_unit H.map_unit h
  rw [← e] at this
  exact this

/-- The comparison of left unitors. -/
def γ (a : B) : LeftUnitCell (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom a :=
  S'.companions.toCompanions.comparison (S'.monoidalCompanions.tensorUnit.lApp (H.obj a))
    (S'.companions.tensor.map (H.ι.hom ×ₘ 𝟙 (H.obj a)) ≫ H.χApp S.monoidalCompanions.unit a ≫
      H.map (S.monoidalCompanions.tensorUnit.lApp a)) rfl

/-- The comparison of left unitors is canonical. -/
instance isCanonical_γ (a : B) : S'.companions.toCompanions.IsCanonical
    (f := S'.monoidalCompanions.tensorUnit.lApp (H.obj a))
    (g := S'.companions.tensor.map (H.ι.hom ×ₘ 𝟙 (H.obj a)) ≫
      H.χApp S.monoidalCompanions.unit a ≫ H.map (S.monoidalCompanions.tensorUnit.lApp a))
    (H.γ a).hom :=
  S'.companions.toCompanions.isCanonical_comparison _ _ _

/-- The comparison of left unitors is a modification. -/
theorem γ_naturality : LeftUnitCellNatural (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom H.γ := by
  intro a a' f
  have ht := (isSquare_tensor S'.companions H.isSquare_ι
      (S'.companions.toCompanions.isSquare_idNat (H.map f))).paste
    ((H.isSquare_χNat (𝟙 S.monoidalCompanions.unit) f).paste
      (H.isSquare_map (mx := S.companions.toCompanions.markedCompanion _)
        (mx' := S.companions.toCompanions.markedCompanion _)
        (S.companions.toCompanions.isSquare_cell (S.monoidalCompanions.left.hom.isOver f))))
  exact (S'.companions.toCompanions.isSquare_cell
    (S'.monoidalCompanions.left.hom.isOver (H.map f))).modification ht _ _
    (hμ := H.isCanonical_γ a) (hμ' := H.isCanonical_γ a')

/-- The comparison of right unitors. -/
def δ (a : B) : RightUnitCell (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom a :=
  S'.companions.toCompanions.comparison
    (S'.companions.tensor.map (𝟙 (H.obj a) ×ₘ H.ι.hom) ≫ H.χApp a S.monoidalCompanions.unit ≫
      H.map (S.monoidalCompanions.tensorUnit.rApp a))
    (S'.monoidalCompanions.tensorUnit.rApp (H.obj a)) rfl

/-- The comparison of right unitors is canonical. -/
instance isCanonical_δ (a : B) : S'.companions.toCompanions.IsCanonical
    (f := S'.companions.tensor.map (𝟙 (H.obj a) ×ₘ H.ι.hom) ≫
      H.χApp a S.monoidalCompanions.unit ≫ H.map (S.monoidalCompanions.tensorUnit.rApp a))
    (g := S'.monoidalCompanions.tensorUnit.rApp (H.obj a)) (H.δ a).hom :=
  S'.companions.toCompanions.isCanonical_comparison _ _ _

/-- The comparison of right unitors is a modification. -/
theorem δ_naturality : RightUnitCellNatural (S := S.monoidalCompanions.tensorAssociator)
    (S' := S'.monoidalCompanions.tensorAssociator) (U := S.monoidalCompanions.tensorUnit)
    (U' := S'.monoidalCompanions.tensorUnit) H.χ.hom H.ι.hom H.δ := by
  intro a a' f
  have hs := (isSquare_tensor S'.companions
      (S'.companions.toCompanions.isSquare_idNat (H.map f)) H.isSquare_ι).paste
    ((H.isSquare_χNat f (𝟙 S.monoidalCompanions.unit)).paste
      (H.isSquare_map (mx := S.companions.toCompanions.markedCompanion _)
        (mx' := S.companions.toCompanions.markedCompanion _)
        (S.companions.toCompanions.isSquare_cell (S.monoidalCompanions.right.hom.isOver f))))
  exact hs.modification (S'.companions.toCompanions.isSquare_cell
    (S'.monoidalCompanions.right.hom.isOver (H.map f))) _ _
    (hμ := H.isCanonical_δ a) (hμ' := H.isCanonical_δ a')

end StrictTensorHom

end CategoryTheory.Bicategory
