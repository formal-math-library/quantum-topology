import Canon.Lemmas.Bicategory.TransformedUnits
import Canon.Lemmas.HigherFusion.FusionTwo.Pointed
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# Weak compatible monoidal equivalences along equivalent monoidal 2-functors

A monoidal transformation whose components are equivalences carries the compatibilities of a weak
compatible monoidal equivalence to the other monoidal 2-functor.

## Main definitions

* `HigherFusion.IdentifiedMultifusion.WeakHom.transport`: the compatibilities on an equivalent
  monoidal 2-functor.
* `HigherFusion.IdentifiedMultifusion.WeakHom.transportEquivalence`: the equivalence between the
  two.

## Main results

* `HigherFusion.IsLinearBiequivalence.of_strongTrans`: equivalences of linear 2-categories.
* `HigherFusion.cellsOver_iff_transform`: cells of half-braidings over one another.
* `HigherFusion.LinearGrayCat.carries_iff`: images of central endomorphisms.
-/

universe w w₁ w₂ v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Linear

variable {k : Type w} [Field k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)] [LocallyLinear k B']

/-- A pseudofunctor that is equivalent to an equivalence of linear 2-categories is one. -/
theorem IsLinearBiequivalence.of_strongTrans {F G : B ⥤ᵖ B'} (h : IsLinearBiequivalence k G)
    (θ : F ⟶ G) (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) : IsLinearBiequivalence k F where
  isLinear := by
    obtain ⟨h₁, h₂⟩ := h.isLinear
    have e {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : F.map₂ η ▷ θ.app b =
        (θ.naturality f).hom ≫ θ.app a ◁ G.map₂ η ≫ (θ.naturality g).inv := by
      rw [← Category.assoc, ← θ.naturality_naturality, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    refine ⟨fun a b => ⟨fun {f g η ζ} => (hθ b).whiskerRight_injective ?_⟩,
      fun a b => ⟨fun {f g} η r => (hθ b).whiskerRight_injective ?_⟩⟩
    · have h' : G.map₂ (η + ζ) = G.map₂ η + G.map₂ ζ := (G.mapFunctor a b).map_add
      change F.map₂ (η + ζ) ▷ θ.app b = (F.map₂ η + F.map₂ ζ) ▷ θ.app b
      rw [LocallyLinear.add_whiskerRight (k := k), e, e, e, h',
        LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add]
    · have h' : G.map₂ (r • η) = r • G.map₂ η := (G.mapFunctor a b).map_smul r η
      change F.map₂ (r • η) ▷ θ.app b = (r • F.map₂ η) ▷ θ.app b
      rw [LocallyLinear.smul_whiskerRight, e, e, h', LocallyLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul]
  isEquivalence := by
    obtain ⟨K, h₁, h₂⟩ := h.isEquivalence
    exact ⟨K, equivalent_trans h₁ (equivalent_symm (Pseudofunctor.StrongTrans.equivalent_of_app
      (.preWhisker K θ) fun a => hθ _)), equivalent_trans h₂ (equivalent_symm
        (Pseudofunctor.StrongTrans.equivalent_of_app (.postWhisker θ K) fun a =>
          isEquivalence_map K (hθ a)))⟩

end Linear

section Cells

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H H' : MonoidalHomomorphismData U U'} {θ : MonoidalTransformationData H H'} {P P' : M'}
  {X X' : M} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'} {e₁ : P ⟶ H'.obj X} {e₁' : P' ⟶ H'.obj X'}
  {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'} {hD' : BraidFamily S' P'}
  {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'} {sq₁ : BraidSquares H' e₁ hA hD}
  {sq₁' : BraidSquares H' e₁' hA' hD'} {c : e ≫ θ.app X ≅ e₁} {c' : e' ≫ θ.app X' ≅ e₁'}
  {f : P ⟶ P'} {p : X ⟶ X'} {nf : f ≫ e' ≅ e ≫ H.map p} {nf₁ : f ≫ e₁' ≅ e₁ ≫ H'.map p}
  (hs : SquaresAlong θ c sq sq₁) (hs' : SquaresAlong θ c' sq' sq₁')
  (hn : SquareComm (pasteNat nf (θ.naturality p)) nf₁ c.hom c'.hom)

include hs hs' hn

/-- Cells that lie over one another along a homomorphism do so along a transformed one. -/
theorem cellAtOver_transform {z : M'} {x : M} {i : z ⟶ H.obj x} {i₁ : z ⟶ H'.obj x}
    (hi : Bicategory.IsEquivalence i) (d : i ≫ θ.app x ≅ i₁) {δ : CellAt hD hD' f z}
    {γ : CellAt hA hA' p x} (h : CellAtOver sq sq' nf i δ γ) : CellAtOver sq₁ sq₁' nf₁ i₁ δ γ :=
  θ.overCell_map
    (θ.compOver_squareComm (θ.tensorSquare_squareComm hn (θ.idOver_squareComm d)) (hs' d hi))
    (θ.compOver_squareComm (hs d hi) (θ.tensorSquare_squareComm (θ.idOver_squareComm d) hn)) h

/-- Cells lie over one another along equivalent homomorphisms at the same time. -/
theorem cellsOver_iff_transform (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))
    (he' : Bicategory.IsEquivalence e') (he₁' : Bicategory.IsEquivalence e₁')
    {γ : CellOver S hA hA' p} {δ : CellOver S' hD hD' f} :
    CellsOver sq sq' nf γ δ ↔ CellsOver sq₁ sq₁' nf₁ γ δ := by
  constructor
  · intro h z x i hi
    obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hθ x
    exact cellAtOver_transform hs hs' hn (hi.comp ⟨θ.app x, ⟨ε.symm⟩, ⟨η.symm⟩⟩)
      (α_ _ _ _ ≪≫ whiskerLeftIso i ε ≪≫ ρ_ i) (h (i ≫ r) (hi.comp ⟨θ.app x, ⟨ε.symm⟩, ⟨η.symm⟩⟩))
  · intro h z x i hi
    obtain ⟨d, hd⟩ := exists_cellAtOver sq sq' nf he' hi (γ x)
    have h₁ := cellAtOver_transform hs hs' hn hi (Iso.refl (i ≫ θ.app x)) hd
    have hi₁ := hi.comp (hθ x)
    have h₂ : d = δ z := Iso.ext <|
      Pseudofunctor.OverCell.unique_under (isEquivalence_tensorEnd hi₁ he₁') h₁ (h _ hi₁) rfl
    exact h₂ ▸ hd

end Cells

section Unit

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} {H K : MonoidalHomomorphism MB MB'}
  (θ : MonoidalTransformation H K)

/-- The squares of the half-braiding of the unit correspond along a monoidal transformation. -/
theorem squaresAlong_unitBraidSquares :
    SquaresAlong θ.toMonoidalTransformationData θ.unitMod
      (Supplements.unitBraidSquares H.toMonoidalHomomorphismData)
      (Supplements.unitBraidSquares K.toMonoidalHomomorphismData) := fun _ _ _ _ c _ =>
  let t := θ.toMonoidalTransformationData
  t.compOver_squareComm
    (t.γSquareAt_squareComm (t.mbta2_iff_leftUnitCube.1 θ.mbta2) c)
    (t.δSquareAt_squareComm (t.rightUnitCube_iff_mate.1 (t.mbta3_iff_rightUnitCube.1 θ.mbta3)) c)

end Unit

namespace LinearGrayCat

variable {k : Type w} [Field k] {C D : LinearGrayCat.{w, u} k (Fin 1)}
  {H K : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0)}

/-- Equivalent monoidal 2-functors carry the same central endomorphisms to one another. -/
theorem carries_iff (θ : MonoidalTransformation H K)
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) {z : C.CentralEnd} {z' : D.CentralEnd}
    (i : (weakEndMap K).obj (z.app 0) ≅ z'.app 0) :
    Carries H z z' ((weakEndIso θ).app (z.app 0) ≪≫ i) ↔ Carries K z z' i :=
  cellsOver_iff_transform (θ := θ.toMonoidalTransformationData) (squaresAlong_unitBraidSquares θ)
    (squaresAlong_unitBraidSquares θ) (H.ι.conjSquare_squareComm K.ι θ.unitMod _ i) hθ
    ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩

end LinearGrayCat

namespace IdentifiedMultifusion.WeakHom

open LinearGrayCat

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y : IdentifiedMultifusion.{w, u} (k := k) π} (H : WeakHom X Y)
  {K : MonoidalHomomorphism (X.toCentralCat.toGrayCat.monoidalBicategory 0)
    (Y.toCentralCat.toGrayCat.monoidalBicategory 0)}
  (θ : MonoidalTransformation K H.hom) (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))

/-- The compatibilities of a weak compatible monoidal equivalence, on an equivalent monoidal
2-functor. -/
def transport : WeakHom X Y where
  hom := K
  isLinearBiequivalence := H.isLinearBiequivalence.of_strongTrans θ.toStrongTrans hθ
  centralIso := Functor.isoWhiskerLeft _ (weakEndIso θ) ≪≫ H.centralIso
  centralIso_isMonoidal := by
    have := H.centralIso_isMonoidal
    dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  carries e := (carries_iff (z := X.toCentralCat.central.obj e)
    (z' := Y.toCentralCat.central.obj e) θ hθ (H.centralIso.app e)).2 (H.carries e)
  centreIso := Functor.isoWhiskerLeft _ (weakEndIso θ) ≪≫ H.centreIso
  centreIso_isMonoidal := by
    have := H.centreIso_isMonoidal
    dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  square e := by
    simp [← H.square e]

/-- The equivalence between the two weak compatible monoidal equivalences. -/
def transportEquivalence : Equivalence (H.transport θ hθ) H where
  trans := θ
  isEquivalence := hθ
  central _ := rfl
  centre _ := rfl

end IdentifiedMultifusion.WeakHom

end HigherFusion
