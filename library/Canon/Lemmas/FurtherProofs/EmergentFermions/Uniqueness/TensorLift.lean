/-
Comparisons of tensor products over others along a local equivalence.
-/
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.Bicategory.SymBicatTri
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.NatOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PentagonOver

/-!
# Tensor comparisons over others

Let `K` and `P` be monoidal homomorphisms to one monoidal bicategory, `P` a local equivalence, and
let `K` be equivalent to the composite of a pseudofunctor `J` with `P`. Then `J` has a comparison of
tensor products over that of `K`, every such comparison has associativity cells over those of `K`,
and they satisfy the axiom (HTA1). So `J` is monoidal as well.

## Main results

* `FurtherProofs.EmergentFermions.exists_liftedComparison`: the comparison of tensor products.
* `FurtherProofs.EmergentFermions.exists_changedSquare`: the comparisons change along equivalences
  of `J`.
* `FurtherProofs.EmergentFermions.exists_liftedAssoc`: the associativity cells.
* `FurtherProofs.EmergentFermions.TensorOver.hta1`: the axiom.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open CategoryTheory.Pseudofunctor (OverCell overCell_naturality_map₂ overCell_naturality_id
  overCell_naturality_comp)
open CategoryTheory.Pseudofunctor.StrongTrans (postWhisker)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

section Comparison

variable {SA : TensorAssociator A} {SM : TensorAssociator M} {SD : TensorAssociator D}
  {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {K : MonoidalHomomorphismData UA UD} {P : MonoidalHomomorphismData UM UD}

section Lift

variable [∀ a b : M, (P.toPseudofunctor.mapFunctor a b).IsEquivalence] {J : A ⥤ᵖ M}
  (τ : K.toPseudofunctor ⟶ J.comp P.toPseudofunctor)
  (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) {p : ∀ a b, SM.tensorObj (J.obj a) (J.obj b) ⟶
    J.obj (SA.tensorObj a b)} (s : ∀ a b : A, K.χApp a b ≫ τ.app (SA.tensorObj a b) ≅
      P.tensorEnd (τ.app a) (τ.app b) ≫ P.map (p a b))

/-- The naturality of a comparison of tensor products over another one. -/
def liftedNat {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    SM.tensorHom (J.map f) (J.map g) ≫ p a' b' ≅ p a b ≫ J.map (SA.tensorHom f g) :=
  P.toPseudofunctor.reflect₂Iso (isEquivalence_tensorEnd (hτ a) (hτ b))
    (P.toPseudofunctor.compOver (P.tensorSquare (τ.naturality f) (τ.naturality g)) (s a' b'))
    (P.toPseudofunctor.compOver (s a b) (τ.naturality (SA.tensorHom f g)))
    (tensorComparisonNat K.χ.hom f g)

theorem overCell_liftedNat {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.tensorSquare (τ.naturality f) (τ.naturality g)) (s a' b'))
      (P.toPseudofunctor.compOver (s a b) (τ.naturality (SA.tensorHom f g)))
      (tensorComparisonNat K.χ.hom f g).hom (liftedNat τ hτ s f g).hom :=
  P.toPseudofunctor.overCell_reflect₂ (isEquivalence_tensorEnd (hτ a) (hτ b)) _ _ _

/-- A comparison of tensor products over another one. -/
def liftedTrans : (J.prod J).comp SM.tensor ⟶ SA.tensor.comp J where
  app X := p X.1 X.2
  naturality f := liftedNat τ hτ s f.1 f.2
  naturality_naturality η := OverCell.unique (isEquivalence_tensorEnd (hτ _) (hτ _))
    (((overCell_tensor (overCell_naturality_map₂ τ η.1)
      (overCell_naturality_map₂ τ η.2)).whiskerRight _).comp (overCell_liftedNat τ hτ s _ _))
    ((overCell_liftedNat τ hτ s _ _).comp
      ((overCell_naturality_map₂ τ (SA.tensor.map₂ η)).whiskerLeft _))
    (K.χ.hom.naturality_naturality η)
  naturality_id X := by
    have h₀ := (overCell_naturality_map₂ τ (SA.tensorIdIso X.1 X.2).hom).comp
      (overCell_naturality_id τ (SA.tensorObj X.1 X.2))
    have h₁ := h₀.whiskerLeft (s X.1 X.2)
    have h₂ := (overCell_liftedNat τ hτ s (𝟙 X.1) (𝟙 X.2)).comp h₁
    exact OverCell.unique (isEquivalence_tensorEnd (hτ _) (hτ _)) h₂
      ((((overCell_tensor (overCell_naturality_id τ X.1) (overCell_naturality_id τ X.2)).comp
        overCell_tensorIdIso).whiskerRight (s X.1 X.2)).comp <|
          (OverCell.leftUnitor_hom _).comp (OverCell.rightUnitor_inv _))
      (K.χ.hom.naturality_id X)
  naturality_comp {X Y Z} f g := by
    have h₀ := (overCell_naturality_map₂ τ (tensorator SA.tensor f.1 g.1 f.2 g.2).inv).comp
      (overCell_naturality_comp τ (SA.tensorHom f.1 f.2) (SA.tensorHom g.1 g.2))
    have h₁ := h₀.whiskerLeft (s X.1 X.2)
    have h₂ := (overCell_liftedNat τ hτ s (f.1 ≫ g.1) (f.2 ≫ g.2)).comp h₁
    exact OverCell.unique (isEquivalence_tensorEnd (hτ _) (hτ _)) h₂
      ((((overCell_tensor (overCell_naturality_comp τ f.1 g.1)
        (overCell_naturality_comp τ f.2 g.2)).comp
          (overCell_tensorator_inv _ _ _ _)).whiskerRight _).comp <|
        (OverCell.associator_hom _ _ _).comp <|
        ((overCell_liftedNat τ hτ s g.1 g.2).whiskerLeft _).comp <|
        (OverCell.associator_inv _ _ _).comp <|
        ((overCell_liftedNat τ hτ s f.1 f.2).whiskerRight _).comp (OverCell.associator_hom _ _ _))
      (K.χ.hom.naturality_comp f g)

/-- **Comparisons of tensor products lift along a local equivalence.** -/
theorem exists_liftedComparison (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) :
    ∃ (χ : Bicategory.Equivalence ((J.prod J).comp SM.tensor) (SA.tensor.comp J))
      (s : ∀ a b : A, K.χApp a b ≫ τ.app (SA.tensorObj a b) ≅
        P.tensorEnd (τ.app a) (τ.app b) ≫ P.map (χApp χ.hom a b)),
      ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'), P.toPseudofunctor.OverCell
        (P.toPseudofunctor.compOver (P.tensorSquare (τ.naturality f) (τ.naturality g)) (s a' b'))
        (P.toPseudofunctor.compOver (s a b) (τ.naturality (SA.tensorHom f g)))
        (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat χ.hom f g).hom := by
  choose p hp using fun a b : A => P.toPseudofunctor.exists_over
    (isEquivalence_tensorEnd (hτ a) (hτ b)) (K.χApp a b) (τ.app (SA.tensorObj a b))
  let s (a b : A) := (hp a b).some
  obtain ⟨χ', ⟨u⟩, ⟨v⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app (liftedTrans τ hτ s)
    fun X => P.toPseudofunctor.isEquivalence_of_over (isEquivalence_tensorEnd (hτ _) (hτ _)) (hτ _)
      (isEquivalence_χApp X.1 X.2) (s X.1 X.2)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v, s, overCell_liftedNat τ hτ s⟩

end Lift

/-- **Comparisons of tensor products over another one change along equivalences.** -/
theorem exists_changedSquare {J J' : A ⥤ᵖ M} (τ : K.toPseudofunctor ⟶ J.comp P.toPseudofunctor)
    (σ : J ⟶ J') {Λ : (J.prod J).comp SM.tensor ⟶ SA.tensor.comp J}
    {Λ' : (J'.prod J').comp SM.tensor ⟶ SA.tensor.comp J'}
    (s : ∀ a b : A, K.χApp a b ≫ τ.app (SA.tensorObj a b) ≅
      P.tensorEnd (τ.app a) (τ.app b) ≫ P.map (χApp Λ a b))
    (hs : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'), P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.tensorSquare (τ.naturality f) (τ.naturality g)) (s a' b'))
      (P.toPseudofunctor.compOver (s a b) (τ.naturality (SA.tensorHom f g)))
      (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat Λ f g).hom)
    (m : ∀ a b : A, χApp Λ a b ≫ σ.app (SA.tensorObj a b) ≅
      SM.tensorHom (σ.app a) (σ.app b) ≫ χApp Λ' a b)
    (hm : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
      SquareComm (pasteNat (tensorComparisonNat Λ f g) (σ.naturality (SA.tensorHom f g)))
        (pasteNat (SM.tensorNat (σ.naturality f) (σ.naturality g)) (tensorComparisonNat Λ' f g))
        (m a b).hom (m a' b').hom) :
    let τ' : K.toPseudofunctor ⟶ J'.comp P.toPseudofunctor := τ ≫ postWhisker σ P.toPseudofunctor
    ∃ s' : ∀ a b : A, K.χApp a b ≫ τ'.app (SA.tensorObj a b) ≅
        P.tensorEnd (τ'.app a) (τ'.app b) ≫ P.map (χApp Λ' a b),
      ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'), P.toPseudofunctor.OverCell
        (P.toPseudofunctor.compOver (P.tensorSquare (τ'.naturality f) (τ'.naturality g)) (s' a' b'))
        (P.toPseudofunctor.compOver (s' a b) (τ'.naturality (SA.tensorHom f g)))
        (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat Λ' f g).hom := by
  intro τ'
  let m₁ (a b : A) := (α_ _ _ _).symm ≪≫ (s a b).symm
  let m₂ (a b : A) := (m a b).symm
  let m₃ (a b : A) : SD.tensorHom (τ'.app a) (τ'.app b) ≫
      P.χApp (J'.obj a) (J'.obj b) ≫ P.map (χApp Λ' a b) ≅
        K.χApp a b ≫ τ'.app (SA.tensorObj a b) :=
    whiskerRightIso (tensorator SD.tensor _ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pasteNat (tensorComparisonNat P.χ.hom (σ.app a) (σ.app b))
        (P.mapSquare (m₂ a b))) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (m₁ a b) _ ≪≫ α_ _ _ _
  have h₁ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      SquareComm _ _ (m₁ a b).hom (m₁ a' b').hom :=
    (SquareComm.associator_inv _ _ _).comp (SquareComm.inv _ _ (squareComm_of_overCell (hs f g)))
  have h₂ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      SquareComm _ _ (m₂ a b).hom (m₂ a' b').hom :=
    SquareComm.inv _ _ (hm f g)
  have h₃ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      SquareComm _ _ (m₃ a b).hom (m₃ a' b').hom :=
    SymBicatGeneral.aux2_core (h₁ f g)
      (SymBicatComp.core_grid (SymBicatComp.aux2_chiMove P (σ.naturality f) (σ.naturality g))
        (SymBicatComp.core_mapSquare_law P.toPseudofunctor (h₂ f g)))
      (SymBicatGeneral.aux2_tensorNat_paste SD (τ.naturality f) (P.mapSquare (σ.naturality f))
        (τ.naturality g) (P.mapSquare (σ.naturality g)))
  exact ⟨fun a b => (m₃ a b).symm ≪≫ (α_ _ _ _).symm, fun f g =>
    FarTopology.Fusion.overCell_of_squareComm _
      ((SquareComm.inv _ _ (h₃ f g)).comp (SquareComm.associator_inv _ _ _))⟩

end Comparison

section Associativity

variable {MA : MonoidalBicategory A} {MM : MonoidalBicategory M} {MD : MonoidalBicategory D}
  {K : MonoidalHomomorphismData MA.tensorUnit MD.tensorUnit}
  {P : MonoidalHomomorphismData MM.tensorUnit MD.tensorUnit}
  [∀ a b : M, (P.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- **A comparison of tensor products over one with associativity cells has associativity
cells.** -/
theorem exists_liftedAssoc {J : A ⥤ᵖ M} {τ : K.toPseudofunctor ⟶ J.comp P.toPseudofunctor}
    {χ : Bicategory.Equivalence ((J.prod J).comp MM.tensor) (MA.tensor.comp J)}
    {s : ∀ a b : A, K.χApp a b ≫ τ.app (MA.tensorObj a b) ≅
      P.tensorEnd (τ.app a) (τ.app b) ≫ P.map (χApp χ.hom a b)}
    (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hs : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'), P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.tensorSquare (τ.naturality f) (τ.naturality g)) (s a' b'))
      (P.toPseudofunctor.compOver (s a b) (τ.naturality (MA.tensorHom f g)))
      (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat χ.hom f g).hom)
    (e : Bicategory.Equivalence MM.tensorUnit.unit (J.obj MA.tensorUnit.unit)) :
    ∃ (ω : ∀ a b c, AssocCell (S := MA.toTensorAssociator) (S' := MM.toTensorAssociator) χ.hom
      a b c) (hω : AssocCellNatural χ.hom ω),
        Nonempty (TensorOver (tensorData χ e ω hω) K P τ) := by
  let S (a b c : A) := P.toPseudofunctor.compOver
    (P.tensorSquare (s a b) (P.toPseudofunctor.idOver (τ.app c)))
    (P.toPseudofunctor.compOver (s (MA.tensorObj a b) c) (τ.naturality (MA.assocApp a b c)))
  let S' (a b c : A) := P.toPseudofunctor.compOver (P.ωSquareAt (τ.app a) (τ.app b) (τ.app c))
    (P.toPseudofunctor.compOver (P.tensorSquare (P.toPseudofunctor.idOver (τ.app a)) (s b c))
      (s a (MA.tensorObj b c)))
  have he (a b c : A) : Bicategory.IsEquivalence
      (P.tensorEnd (P.tensorEnd (τ.app a) (τ.app b)) (τ.app c)) :=
    isEquivalence_tensorEnd (isEquivalence_tensorEnd (hτ a) (hτ b)) (hτ c)
  let ω (a b c : A) :
      AssocCell (S := MA.toTensorAssociator) (S' := MM.toTensorAssociator) χ.hom a b c :=
    P.toPseudofunctor.reflect₂Iso (he a b c) (S a b c) (S' a b c) (K.ω a b c)
  have hω (a b c : A) : P.toPseudofunctor.OverCell (S a b c) (S' a b c) (K.ω a b c).hom
      (ω a b c).hom :=
    P.toPseudofunctor.overCell_reflect₂ (he a b c) _ _ _
  refine ⟨ω, fun {a b c a' b' c'} f g h => ?_, ⟨⟨s, hs, hω⟩⟩⟩
  have h₁ := ((hω a' b' c').whiskerLeft _).comp
    (OverCell.pasteNat (overCell_assocNat (τ.naturality f) (τ.naturality g) (τ.naturality h))
      (OverCell.pasteNat
        (overCell_tensorNat (OverCell.idNat (F := P.toPseudofunctor) (τ.naturality f)) (hs g h))
        (hs f (MA.tensorHom g h))))
  have h₂ := OverCell.pasteNat (hs (MA.tensorHom f g) h)
    (Pseudofunctor.overCell_naturality_mapSquare τ (MA.assocNat f g h))
  have h₃ := (OverCell.pasteNat (overCell_tensorNat (hs f g)
    (OverCell.idNat (F := P.toPseudofunctor) (τ.naturality h))) h₂).comp ((hω a b c).whiskerRight _)
  exact OverCell.unique (he a b c) h₁ h₃ (K.ω_naturality f g h)

/-- **The axiom (HTA1) lifts along a local equivalence.** -/
theorem TensorOver.hta1 {H : MonoidalHomomorphismData MA.tensorUnit MM.tensorUnit}
    {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor} (T : TensorOver H K P τ)
    (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) (hK : K.HTA1 MA MD) (hP : P.HTA1 MM MD) :
    H.HTA1 MA MM := by
  refine (hta1_iff _).2 fun a b c d => ?_
  have h₁ := OverCell.sqVPaste
    (T.overCell_tensorSquare (T.overCell_ωSquare a b c) (TensorOver.overCell_idSquare τ d))
    (OverCell.sqVPaste
      (T.overCell_ωSquareAt (P.toPseudofunctor.idOver (τ.app a)) (T.square b c)
        (P.toPseudofunctor.idOver (τ.app d)))
      (T.overCell_tensorSquare (TensorOver.overCell_idSquare τ a) (T.overCell_ωSquare b c d)))
  have h₂ := (T.overCell_pentagonSecond a b c d).sqVPaste (T.overCell_pentagonFourth a b c d)
  have h₃ := ((overCell_naturality_comp τ _ _).comp
    ((overCell_naturality_comp τ _ _).whiskerLeft _)).inv (t := K.mapComp₃ _ _ _)
      (s := H.mapComp₃ _ _ _) |>.comp <|
    (overCell_naturality_map₂ τ (MA.pentagonator.app a b c d).hom).comp
      (overCell_naturality_comp τ _ _)
  exact OverCell.legsComm
    (isEquivalence_tensorEnd (isEquivalence_tensorEnd (isEquivalence_tensorEnd (hτ a) (hτ b))
      (hτ c)) (hτ d)) h₁ h₂ (MonoidalHomomorphismData.overCell_pentagonator hP _ _ _ _) h₃
    ((hta1_iff K).1 hK a b c d)

end Associativity

end FurtherProofs.EmergentFermions

end
