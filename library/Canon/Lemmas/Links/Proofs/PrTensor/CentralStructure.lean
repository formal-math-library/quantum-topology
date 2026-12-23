import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.PrTensor.CentralStructure
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Central structures

Let `A` and `B` be braided tensor categories and `C` a tensor category, in the presentable setting.
A central structure `PrTensor.CentralStructure A B C` is one braided functor `F` from pairs to the
Drinfeld centre of `C`, cocontinuous and linear in each variable.  A central structure
`Canon.CentralStructure k A B C` consists of two cocontinuous linear functors to the Drinfeld
centre, a braided one from `A` and one from `B` with the reversed braiding, whose images centralize
each other.

The two notions agree.  The functor `F` restricts to `a ↦ F (a, 𝟙)` and `b ↦ F (𝟙, b)`, and two
functors `L` and `R` combine to `(a, b) ↦ L a ⊗ R b`.  With the monoidal natural transformations as
morphisms, the two passages are mutually inverse equivalences of categories.

## Main results

* `Published.Links.CentralStructure.centralStructureEquivalence`: the equivalence of categories
  between the two kinds of central structures.
* `Published.Links.CentralStructure.restrict`, `Published.Links.CentralStructure.combine`: the two
  passages on central structures.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Published.Links.CentralStructure

universe u v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

section Naturality

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z]

/-- The isomorphism `T (x, 𝟙) ⊗ T (𝟙, y) ≅ T (x, y)` is natural in the monoidal functor `T` of two
variables. -/
theorem prodSectIso_naturality {T T' : X × Y ⥤ Z} [T.Monoidal] [T'.Monoidal] (α : T ⟶ T')
    [NatTrans.IsMonoidal α] (p : X × Y) :
    (α.app (p.1, 𝟙_ Y) ⊗ₘ α.app (𝟙_ X, p.2)) ≫ (PrTensorLemmas.prodSectIso T').hom.app p =
      (PrTensorLemmas.prodSectIso T).hom.app p ≫ α.app p := by
  change _ ≫ μ T' _ _ ≫ T'.map _ = (μ T _ _ ≫ T.map _) ≫ _
  rw [← NatTrans.IsMonoidal.tensor_assoc, Category.assoc, α.naturality]

variable {F F' : X ⥤ Z} {G G' : Y ⥤ Z}

/-- A monoidal natural transformation is compatible with the counits of monoidal functors. -/
theorem app_unit_comp_η [G.Monoidal] [G'.Monoidal] (β : G ⟶ G') [NatTrans.IsMonoidal β] :
    β.app (𝟙_ Y) ≫ η G' = η G := by
  rw [← cancel_epi (ε G), NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η,
    Functor.Monoidal.ε_η]

variable (α : F ⟶ F') (β : G ⟶ G')

omit [MonoidalCategory X] in
/-- The isomorphism `F x ⊗ G 𝟙 ≅ F x` is natural in the functor `F` and in the monoidal functor
`G`. -/
theorem sectL_naturality [G.Monoidal] [G'.Monoidal] [NatTrans.IsMonoidal β] (x : X) :
    (α.app x ⊗ₘ β.app (𝟙_ Y)) ≫ (PrTensorLemmas.sectLCompProdCompTensorIso F' G').hom.app x =
      (PrTensorLemmas.sectLCompProdCompTensorIso F G).hom.app x ≫ α.app x := by
  change _ ≫ F'.obj x ◁ η G' ≫ (ρ_ (F'.obj x)).hom = (F.obj x ◁ η G ≫ (ρ_ (F.obj x)).hom) ≫ _
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, app_unit_comp_η,
    tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality]

omit [MonoidalCategory Y] in
/-- The isomorphism `F 𝟙 ⊗ G y ≅ G y` is natural in the monoidal functor `F` and in the functor
`G`. -/
theorem sectR_naturality [F.Monoidal] [F'.Monoidal] [NatTrans.IsMonoidal α] (y : Y) :
    (α.app (𝟙_ X) ⊗ₘ β.app y) ≫ (PrTensorLemmas.sectRCompProdCompTensorIso F' G').hom.app y =
      (PrTensorLemmas.sectRCompProdCompTensorIso F G).hom.app y ≫ β.app y := by
  change _ ≫ η F' ▷ G'.obj y ≫ (λ_ (G'.obj y)).hom = (η F ▷ G.obj y ≫ (λ_ (G.obj y)).hom) ≫ _
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, app_unit_comp_η,
    tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]

/-- The tensor product of two monoidal natural transformations into a braided category is
monoidal. -/
theorem tensor_isMonoidal [BraidedCategory Z] [F.Monoidal] [F'.Monoidal] [G.Monoidal]
    [G'.Monoidal] [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β] :
    NatTrans.IsMonoidal (Functor.whiskerRight (NatTrans.prod α β) (tensor Z)) :=
  have : NatTrans.IsMonoidal (NatTrans.prod α β) :=
    { unit := Prod.ext (NatTrans.IsMonoidal.unit (τ := α)) (NatTrans.IsMonoidal.unit (τ := β))
      tensor := fun p q => Prod.ext (NatTrans.IsMonoidal.tensor (τ := α) p.1 q.1)
        (NatTrans.IsMonoidal.tensor (τ := β) p.2 q.2) }
  inferInstance

end Naturality

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C : PrTensor.TensCat k}

local instance monoidalPreadditive : MonoidalPreadditive C.carrier :=
  C.isPrTensor.monoidalPreadditiveB

local instance monoidalLinear : MonoidalLinear k C.carrier :=
  C.isPrTensor.monoidalLinear

/-- The two restrictions `a ↦ F (a, 𝟙)` and `b ↦ F (𝟙, b)` of a central structure `F` on pairs. -/
def restrict (s : PrTensor.CentralStructure A B C) :
    Canon.CentralStructure k A.carrier B.carrier C.carrier :=
  (Canon.Bridge.PrTensorCells.alg
    { toTensCat := C
      functor := s.functor
      monoidal := s.monoidal
      isProdBraided := s.isProdBraided
      isCocontinuousBilinear := s.isCocontinuousBilinear }).central

/-- The central structure `(a, b) ↦ L a ⊗ R b` on pairs, for two functors `L` and `R` whose images
centralize each other. -/
def combine (z : Canon.CentralStructure k A.carrier B.carrier C.carrier) :
    PrTensor.CentralStructure A B C :=
  let Z := @Canon.Bridge.PrTensorCells.ofPair k _ A B C z.left z.leftBraided
    z.right z.rightMonoidal z.right_braided z.centralize
    ⟨z.left_additive, z.left_linear, z.left_preservesColimits⟩
    ⟨z.right_additive, z.right_linear, z.right_preservesColimits⟩
  { functor := Z.functor
    monoidal := Z.monoidal
    isProdBraided := Z.isProdBraided
    isCocontinuousBilinear := Z.isCocontinuousBilinear }

/-- The first functor of `restrict s` is `a ↦ F (a, 𝟙)`. -/
theorem restrict_left (s : PrTensor.CentralStructure A B C) :
    (restrict s).left = Prod.sectL A.carrier (𝟙_ B.bop.carrier) ⋙ s.functor :=
  rfl

/-- The second functor of `restrict s` is `b ↦ F (𝟙, b)`. -/
theorem restrict_right (s : PrTensor.CentralStructure A B C) :
    (restrict s).right = Prod.sectR (𝟙_ A.carrier) B.bop.carrier ⋙ s.functor :=
  rfl

/-- The functor of `combine z` is `(a, b) ↦ L a ⊗ R b`. -/
theorem combine_functor (z : Canon.CentralStructure k A.carrier B.carrier C.carrier) :
    (combine z).functor = z.left.prod z.right ⋙ tensor (Canon.DrinfeldCenter C.carrier) :=
  rfl

variable (A B C)

/-- The category of central structures `PrTensor.CentralStructure A B C`; a morphism is a monoidal
natural transformation of the functors on pairs. -/
abbrev OnPairs :=
  InducedCategory (LaxMonoidalFunctor (A.carrier × B.bop.carrier) (Center C.carrier))
    fun s : PrTensor.CentralStructure A B C => LaxMonoidalFunctor.of s.functor

/-- The category of central structures `Canon.CentralStructure`; a morphism is a pair of monoidal
natural transformations of the two functors. -/
abbrev TwoFunctors :=
  InducedCategory (LaxMonoidalFunctor A.carrier (Canon.DrinfeldCenter C.carrier) ×
      LaxMonoidalFunctor B.carrier (Canon.DrinfeldCenter C.carrier))
    fun z : Canon.CentralStructure k A.carrier B.carrier C.carrier =>
      (LaxMonoidalFunctor.of z.left, LaxMonoidalFunctor.of z.right)

/-- The passage `restrict` as a functor. -/
def restrictFunctor : OnPairs A B C ⥤ TwoFunctors A B C where
  obj s := restrict s
  map α := InducedCategory.homMk
    (⟨Functor.whiskerLeft (Prod.sectL A.carrier (𝟙_ B.bop.carrier)) α.hom.hom,
        NatTrans.IsMonoidal.whiskerLeft α.hom.hom⟩,
      ⟨Functor.whiskerLeft (Prod.sectR (𝟙_ A.carrier) B.bop.carrier) α.hom.hom,
        NatTrans.IsMonoidal.whiskerLeft α.hom.hom⟩)

/-- The passage `combine` as a functor. -/
def combineFunctor : TwoFunctors A B C ⥤ OnPairs A B C where
  obj z := combine z
  map {z w} α := InducedCategory.homMk
    ⟨Functor.whiskerRight (NatTrans.prod α.hom.1.hom α.hom.2.hom) (tensor (Center C.carrier)),
      @tensor_isMonoidal A.carrier _ _ B.carrier _ _ (Center C.carrier) _ _ z.left w.left z.right
        w.right α.hom.1.hom α.hom.2.hom _ z.leftBraided.toMonoidal w.leftBraided.toMonoidal
        z.rightMonoidal w.rightMonoidal α.hom.1.isMonoidal α.hom.2.isMonoidal⟩
  map_id z := InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun p =>
    id_tensorHom_id (C := Center C.carrier) (z.left.obj p.1) (z.right.obj p.2))))
  map_comp α β := InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun p =>
    (tensorHom_comp_tensorHom (C := Center C.carrier) (α.hom.1.hom.app p.1) (α.hom.2.hom.app p.2)
      (β.hom.1.hom.app p.1) (β.hom.2.hom.app p.2)).symm)))

/-- Central structures on pairs are the tensor products of their restrictions:
`F (a, 𝟙) ⊗ F (𝟙, b) ≅ F (a, b)`. -/
def restrictCombineIso : restrictFunctor A B C ⋙ combineFunctor A B C ≅ 𝟭 (OnPairs A B C) :=
  NatIso.ofComponents
    (fun s => InducedCategory.isoMk
      (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (PrTensorLemmas.prodSectIso s.functor)
        (PrTensorLemmas.isMonoidal_prodSectIso s.functor rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
          s.isProdBraided)))
    fun {s t} α =>
      InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun p =>
        @prodSectIso_naturality _ _ _ _ _ _ _ _ _ s.functor t.functor _ _ α.hom.hom
          α.hom.isMonoidal p)))

/-- The restrictions of `(a, b) ↦ L a ⊗ R b` are `L` and `R`: `L a ⊗ R 𝟙 ≅ L a` and
`L 𝟙 ⊗ R b ≅ R b`. -/
def combineRestrictIso : combineFunctor A B C ⋙ restrictFunctor A B C ≅ 𝟭 (TwoFunctors A B C) :=
  NatIso.ofComponents
    (fun z => InducedCategory.isoMk (Iso.prod
      (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _
        (PrTensorLemmas.sectLCompProdCompTensorIso z.left z.right)
        (PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso z.left z.right rfl fun _ _ => rfl))
      (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _
        (PrTensorLemmas.sectRCompProdCompTensorIso z.left z.right)
        (PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso z.left z.right rfl fun _ _ => rfl))))
    fun {z w} α => InducedCategory.hom_ext (Prod.ext
      (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun a =>
        @sectL_naturality _ _ _ _ _ _ _ _ z.left w.left z.right w.right α.hom.1.hom α.hom.2.hom
          _ _ α.hom.2.isMonoidal a)))
      (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun b =>
        @sectR_naturality _ _ _ _ _ _ _ _ z.left w.left z.right w.right α.hom.1.hom α.hom.2.hom
          _ _ α.hom.1.isMonoidal b))))

/-- **The two notions of central structure agree.** For braided tensor categories `A` and `B` and a
tensor category `C` in the presentable setting, the category of central structures
`PrTensor.CentralStructure A B C` is equivalent to the category of central structures
`Canon.CentralStructure k A B C`.  A functor `F` on pairs goes to its two restrictions, and two
functors `L` and `R` go to `(a, b) ↦ L a ⊗ R b`. -/
def centralStructureEquivalence : OnPairs A B C ≌ TwoFunctors A B C :=
  CategoryTheory.Equivalence.mk (restrictFunctor A B C) (combineFunctor A B C)
    (restrictCombineIso A B C).symm (combineRestrictIso A B C)

end Published.Links.CentralStructure
