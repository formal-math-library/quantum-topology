/-
The exchange of a half-braided endofunctor with the other endofunctors of a module 2-category.
-/
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.Bicategory.OverTransformation
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.BraidLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FamilyNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAction
import Canon.Lemmas.FurtherProofs.EmergentFermions.OverBraiding

/-!
# The exchange of a half-braided endofunctor with the endofunctors

Let `F` be a linear endofunctor of a module 2-category `M` with a half-braiding, whose components
are `G (F m) ⟶ F (G m)`. They are natural in the object `m` and in the endofunctor `G`, and so form
a transformation of two variables that exchanges `F` with the evaluation action of the
endofunctors on `M`.

* `FurtherProofs.EmergentFermions.swapSquare`: the naturality of such 1-morphisms in `G`, at an
  object, and criteria for its laws.
* `FurtherProofs.EmergentFermions.sharpSquare`: the naturality of the half-braiding.
* `FurtherProofs.EmergentFermions.sharpTrans`: the exchange.
* `FurtherProofs.EmergentFermions.isPseudonaturalEquivalence_sharpTrans`: its components are
  equivalences.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_compOver_iff overCell_idOver_iff
  overCell_naturality_comp overCell_naturality_id)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p q o' p' q' : Q}

/-- Comparing composites by exchanging their middle factors, written out. -/
theorem core_evalComp {h : o ⟶ p} {f : o ⟶ q} {g : q ⟶ p} {r : p ⟶ o'} {r' : q ⟶ p'} {g' : p' ⟶ o'}
    {s : o' ⟶ q'} (μ : h ≅ f ≫ g) (n : g ≫ r ≅ r' ≫ g') :
    μ.hom ▷ (r ≫ s) ≫ (α_ f g (r ≫ s)).hom ≫ f ◁ (((α_ g r s).inv ≫ n.hom ▷ s) ≫
        (α_ r' g' s).hom) ≫ (α_ f r' (g' ≫ s)).inv =
      (whiskerRightIso μ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso n _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm).hom := by
  simp

/-- Whiskering two comparisons in succession. -/
theorem core_whiskerComparison {h h' h'' : o ⟶ p} {r : p ⟶ q} {z : o ⟶ q} (a : h ≅ h')
    (b : h' ≅ h'') (c : h'' ≫ r ≅ z) :
    (whiskerRightIso (a ≪≫ b) r ≪≫ c).hom =
      (a.hom ▷ r ≫ h' ◁ 𝟙 r) ≫ (whiskerRightIso b r ≪≫ c).hom := by
  simp

/-- A comparison with an identity next to an identity. -/
theorem core_evalId {h h' : o ⟶ p} {z : o ⟶ p} (a : h ⟶ h') (b : h' ⟶ z) :
    (ρ_ h).hom ≫ a ≫ b = (a ▷ 𝟙 p ≫ h' ◁ 𝟙 (𝟙 p)) ≫ (ρ_ h').hom ≫ b := by
  simp

/-- 2-cells between legs commute with squares if and only if their readings do. -/
theorem legsComm_reads_iff {x : p ⟶ q} {x' : p' ⟶ q'} {u u₂ v v₂ : p ⟶ p'}
    {u' u₂' v' v₂' : q ⟶ q'} {n : u ≫ x' ≅ x ≫ u'} {m : v ≫ x' ≅ x ≫ v'}
    {n₂ : u₂ ≫ x' ≅ x ≫ u₂'} {m₂ : v₂ ≫ x' ≅ x ≫ v₂'} {s : u ⟶ v} {s' : u' ⟶ v'}
    {t : u₂ ⟶ v₂} {t' : u₂' ⟶ v₂'} (e : u ≅ u₂) (e' : u' ≅ u₂') (d : v ≅ v₂) (d' : v' ≅ v₂')
    (hn : LegsComm n n₂ e.hom e'.hom) (hm : LegsComm m m₂ d.hom d'.hom) (hs : Reads s e d t)
    (hs' : Reads s' e' d' t') : LegsComm n m s s' ↔ LegsComm n₂ m₂ t t' :=
  ⟨fun h ↦ legsComm_of_reads e e' d d' h hn hm hs hs', fun h ↦ ((hn.comp h).comp
    (hm.inv _ _)).of_eq ((Iso.comp_inv_eq _).2 hs.symm) ((Iso.comp_inv_eq _).2 hs'.symm)⟩

/-- Squares with identities between their legs are equal. -/
theorem eq_of_legsComm {x : p ⟶ q} {x' : p' ⟶ q'} {u : p ⟶ p'} {v : q ⟶ q'}
    {n m : u ≫ x' ≅ x ≫ v} (h : LegsComm n m (𝟙 u) (𝟙 v)) : n = m := by
  ext
  simpa [LegsComm] using h.symm

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)
open FarTopology.Fusion.OppEnd (core_legsConj)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- 2-morphisms of endofunctors are equal if their components are. -/
theorem eq_of_cellApp {G G' : LinearModuleEnd k A} {f g : G ⟶ G'} {η θ : f ⟶ g}
    (e : ∀ m, cellApp k A η m = cellApp k A θ m) : η = θ :=
  InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext e))

section Family

variable {P : LinearModuleEnd k A}
  {h : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator P}
  (n : FamilySquares (LinearModuleEnd.monoidal k A).toTensorAssociator h)
  {G G' G'' : LinearModuleEnd k A}

/-- The naturality of 1-morphisms `G (P m) ⟶ P (G m)` at a transformation `θ`, at an object. -/
def swapSquare (θ : G ⟶ G') (m : M) :
    θ.hom.trans.app (P.1.obj m) ≫ (h G').hom.trans.app m ≅
      (h G).hom.trans.app m ≫ P.1.map (θ.hom.trans.app m) :=
  whiskerRightIso (OppEnd.readRight k A θ P m).symm _ ≪≫ cellIso k A (n θ) m ≪≫
    whiskerLeftIso _ (OppEnd.readLeft k A P θ m)

/-- The square commutes with the readings of its legs. -/
theorem legsComm_swapSquare (θ : G ⟶ G') (m : M) :
    LegsComm (cellIso k A (n θ) m) (swapSquare n θ m) (OppEnd.readRight k A θ P m).hom
      (OppEnd.readLeft k A P θ m).hom :=
  core_legsConj _ _ _

/-- The naturality is compatible with a 2-morphism if and only if the squares at the objects are. -/
theorem swapSquare_map₂_iff {θ θ' : G ⟶ G'} (η : θ ⟶ θ') :
    (tensorLeftBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).map₂ η ▷ h G' ≫ (n θ').hom =
        (n θ).hom ≫
          h G ◁ (tensorRightBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).map₂ η ↔
      ∀ m, P.1.toPseudofunctor.OverCell (swapSquare n θ m) (swapSquare n θ' m)
        (cellApp k A η (P.1.obj m)) (cellApp k A η m) :=
  have e (m : M) := legsComm_reads_iff (Q := M) (OppEnd.readRight k A θ P m)
    (OppEnd.readLeft k A P θ m) (OppEnd.readRight k A θ' P m) (OppEnd.readLeft k A P θ' m)
    (legsComm_swapSquare n θ m) (legsComm_swapSquare n θ' m) (OppEnd.reads_rightMap₂ k A η P m)
    (OppEnd.reads_leftMap₂ k A η P m)
  ⟨fun H m ↦ (e m).1 (congrArg (fun z ↦ cellApp k A z m) H),
    fun H ↦ eq_of_cellApp fun m ↦ (e m).2 (H m)⟩

/-- Tensoring with `F` on the left is, for the opposite product, doing so on the right. -/
theorem tensorLeftBy_mapComp (F : LinearModuleEnd k A) (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    (tensorLeftBy (LinearModuleEnd.monoidal k A).toTensorAssociator F).mapComp θ θ' =
      rightComp (S := (OppEnd.monoidal k A).toTensorAssociator) θ θ' F :=
  congrArg (fun i => (OppEnd.monoidal k A).tensorHomIso (Iso.refl (θ ≫ θ')) i ≪≫
    (OppEnd.monoidal k A).tensor.mapComp (θ ×ₘ 𝟙 F) (θ' ×ₘ 𝟙 F))
    (Iso.ext unitors_inv_equal.symm : (ρ_ (𝟙 F)).symm = (λ_ (𝟙 F)).symm)

/-- Tensoring with `F` on the right is, for the opposite product, doing so on the left. -/
theorem tensorRightBy_mapComp (F : LinearModuleEnd k A) (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    (tensorRightBy (LinearModuleEnd.monoidal k A).toTensorAssociator F).mapComp θ θ' =
      leftComp (S := (OppEnd.monoidal k A).toTensorAssociator) F θ θ' :=
  congrArg (fun i => (OppEnd.monoidal k A).tensorHomIso i (Iso.refl (θ ≫ θ')) ≪≫
    (OppEnd.monoidal k A).tensor.mapComp (𝟙 F ×ₘ θ) (𝟙 F ×ₘ θ'))
    (Iso.ext unitors_inv_equal : (λ_ (𝟙 F)).symm = (ρ_ (𝟙 F)).symm)

/-- The naturality at a composite is a composite if and only if the squares at the objects are. -/
theorem swapSquare_comp_iff (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    (n (θ ≫ θ')).hom ≫ h G ◁
          ((tensorRightBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).mapComp θ θ').hom =
        ((tensorLeftBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).mapComp θ θ').hom ▷
            h G'' ≫ (α_ _ _ _).hom ≫
          (tensorLeftBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).map θ ◁ (n θ').hom ≫
            (α_ _ _ _).inv ≫ (n θ).hom ▷
              (tensorRightBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).map θ' ≫
                (α_ _ _ _).hom ↔
      ∀ m, swapSquare n (θ ≫ θ') m =
        P.1.toPseudofunctor.compOver (swapSquare n θ m) (swapSquare n θ' m) := by
  rw [tensorLeftBy_mapComp, tensorRightBy_mapComp]
  have e (m : M) := legsComm_reads_iff (Q := M) (OppEnd.readRight k A (θ ≫ θ') P m)
    (OppEnd.readLeft k A P (θ ≫ θ') m)
    (readComp (OppEnd.readRight k A θ P m) (OppEnd.readRight k A θ' P m))
    (readComp (OppEnd.readLeft k A P θ m) (OppEnd.readLeft k A P θ' m))
    (n := cellIso k A (n (θ ≫ θ')) m)
    (m := sqVPaste (cellIso k A (n θ) m) (cellIso k A (n θ') m)) (legsComm_swapSquare n (θ ≫ θ') m)
    ((legsComm_swapSquare n θ m).sqVPaste (legsComm_swapSquare n θ' m))
    (OppEnd.reads_rightComp k A θ θ' P m) (OppEnd.reads_leftComp k A P θ θ' m)
  have hc (m : M) := OverCell.compOver_legsComm (F := P.1.toPseudofunctor) (swapSquare n θ m)
    (swapSquare n θ' m)
  refine ⟨fun H m ↦ ?_, fun H ↦ eq_of_cellApp fun m ↦ ((e m).2 ?_).symm⟩
  · exact eq_of_legsComm (Q := M) ((((e m).1 (congrArg (fun z ↦ cellApp k A z m) H.symm)).comp
      (hc m)).of_eq (Category.comp_id _) (Iso.hom_inv_id _))
  · rw [H m]
    exact LegsComm.inv (Iso.refl _) (P.1.mapComp _ _).symm (hc m)

/-- The naturality at an identity is one if and only if the squares at the objects are. -/
theorem swapSquare_id_iff (G : LinearModuleEnd k A) :
    (n (𝟙 G)).hom ≫ h G ◁
          ((tensorRightBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).mapId G).hom =
        ((tensorLeftBy (LinearModuleEnd.monoidal k A).toTensorAssociator P).mapId G).hom ▷ h G ≫
          (λ_ _).hom ≫ (ρ_ _).inv ↔
      ∀ m, swapSquare n (𝟙 G) m = P.1.toPseudofunctor.idOver ((h G).hom.trans.app m) := by
  have hi (m : M) := OverCell.idOver_legsComm (F := P.1.toPseudofunctor) ((h G).hom.trans.app m)
  refine ⟨fun H m ↦ ?_, fun H ↦ eq_of_cellApp fun m ↦ ?_⟩
  · have h₀ : LegsComm (cellIso k A (n (𝟙 G)) m) (unitSquare ((h G).hom.trans.app m))
        (OppEnd.readRight k A (𝟙 G) P m).hom
        ((OppEnd.readLeft k A P (𝟙 G) m).hom ≫ (P.1.mapId (G.1.obj m)).hom) :=
      LegsComm.of_eq (congrArg (fun z ↦ cellApp k A z m) H.symm) (algTensorIdCell' k A P G m)
        (algTensorIdCell k A P G m)
    exact eq_of_legsComm (Q := M) (((((legsComm_swapSquare n (𝟙 G) m).inv _ _).comp h₀).comp
      (hi m)).of_eq ((Category.comp_id _).trans (Iso.inv_hom_id _))
        ((congrArg (· ≫ _) (Iso.inv_hom_id_assoc _ _)).trans (Iso.hom_inv_id _)))
  · have h₀ := legsComm_swapSquare n (𝟙 G) m
    rw [H m] at h₀
    exact (LegsComm.of_eq (h₀.comp (LegsComm.inv (Iso.refl _) (P.1.mapId _).symm (hi m)))
      ((Category.comp_id _).trans (algTensorIdCell' k A P G m).symm)
      (algTensorIdCell k A P G m).symm).symm

end Family

variable (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The half-braiding of an endofunctor at an object: `G (F m) ⟶ F (G m)`. -/
abbrev sharpApp (G : LinearModuleEnd k A) (m : M) :
    G.1.obj (X.obj.1.obj m) ⟶ X.obj.1.obj (G.1.obj m) :=
  (X.braiding.app G).hom.trans.app m

variable {G G' G'' : LinearModuleEnd k A}

/-- The naturality of a half-braiding at a transformation `θ`, at an object. -/
abbrev sharpSquare (θ : G ⟶ G') (m : M) :
    θ.hom.trans.app (X.obj.1.obj m) ≫ sharpApp X G' m ≅
      sharpApp X G m ≫ X.obj.1.map (θ.hom.trans.app m) :=
  swapSquare X.braiding.squares θ m

/-- The square commutes with the readings of its legs. -/
theorem legsComm_sharpSquare (θ : G ⟶ G') (m : M) :
    LegsComm (cellIso k A (X.braiding.squares θ) m) (sharpSquare X θ m)
      (OppEnd.readRight k A θ X.obj m).hom (OppEnd.readLeft k A X.obj θ m).hom :=
  legsComm_swapSquare _ _ _

/-- The squares are natural in the transformation. -/
theorem sharpSquare_map₂ {θ θ' : G ⟶ G'} (η : θ ⟶ θ') (m : M) :
    X.obj.1.toPseudofunctor.OverCell (sharpSquare X θ m) (sharpSquare X θ' m)
      (cellApp k A η (X.obj.1.obj m)) (cellApp k A η m) :=
  (swapSquare_map₂_iff X.braiding.squares η).1 (X.braiding.braid.naturality_naturality η) m

/-- The square at a composite. -/
theorem sharpSquare_comp (θ : G ⟶ G') (θ' : G' ⟶ G'') (m : M) :
    sharpSquare X (θ ≫ θ') m =
      X.obj.1.toPseudofunctor.compOver (sharpSquare X θ m) (sharpSquare X θ' m) :=
  (swapSquare_comp_iff X.braiding.squares θ θ').1 (X.braiding.braid.naturality_comp θ θ') m

/-- The square at an identity. -/
theorem sharpSquare_id (m : M) :
    sharpSquare X (𝟙 G) m = X.obj.1.toPseudofunctor.idOver (sharpApp X G m) :=
  (swapSquare_id_iff X.braiding.squares G).1 (X.braiding.braid.naturality_id G) m

/-- The squares are natural in the object. -/
theorem sharpSquare_naturality (θ : G ⟶ G') {m m' : M} (x : m ⟶ m') :
    X.obj.1.toPseudofunctor.OverCell
      (X.obj.1.toPseudofunctor.compOver ((X.braiding.app G).hom.trans.naturality x)
        (sharpSquare X θ m'))
      (X.obj.1.toPseudofunctor.compOver (sharpSquare X θ m)
        ((X.braiding.app G').hom.trans.naturality x))
      (θ.hom.trans.naturality (X.obj.1.map x)).hom (θ.hom.trans.naturality x).hom := by
  have h : SquareComm
      (pasteNat (θ.hom.trans.naturality (X.obj.1.map x))
        ((X.braiding.app G').hom.trans.naturality x))
      (pasteNat ((X.braiding.app G).hom.trans.naturality x)
        (X.obj.1.toPseudofunctor.mapSquare (θ.hom.trans.naturality x)))
      (sharpSquare X θ m).hom (sharpSquare X θ m').hom :=
    (((squareComm_readRight k A θ X.obj x).inv _ _).whiskerRight _).comp
      (SquareComm.comp (C := M) ((X.braiding.squares θ).hom.hom.1.as.naturality x)
        ((squareComm_readLeft k A X.obj θ x).whiskerLeft _))
  exact OverCell.of_legsComm (LegsComm.of_transpose (sharpSquare X θ m)
    (sharpSquare X θ m') (h.inv _ _)) rfl

/-- The naturality of a half-braiding at a transformation and a 1-morphism. -/
def sharpNat (θ : G ⟶ G') {m m' : M} (x : m ⟶ m') :
    (G.1.map (X.obj.1.map x) ≫ θ.hom.trans.app (X.obj.1.obj m')) ≫ sharpApp X G' m' ≅
      sharpApp X G m ≫ X.obj.1.map (G.1.map x ≫ θ.hom.trans.app m') :=
  X.obj.1.toPseudofunctor.compOver ((X.braiding.app G).hom.trans.naturality x)
    (sharpSquare X θ m')

/-- The naturality is compatible with 2-morphisms. -/
theorem sharpNat_map₂ {θ θ' : G ⟶ G'} (η : θ ⟶ θ') {m m' : M} {x x' : m ⟶ m'} (ξ : x ⟶ x') :
    X.obj.1.toPseudofunctor.OverCell (sharpNat X θ x) (sharpNat X θ' x')
      (G.1.map₂ (X.obj.1.map₂ ξ) ▷ θ.hom.trans.app (X.obj.1.obj m') ≫
        G.1.map (X.obj.1.map x') ◁ cellApp k A η (X.obj.1.obj m'))
      (G.1.map₂ ξ ▷ θ.hom.trans.app m' ≫ G.1.map x' ◁ cellApp k A η m') :=
  (OverCell.whiskerRight (F := X.obj.1.toPseudofunctor)
    ((X.braiding.app G).hom.trans.naturality_naturality ξ) _).comp
    (OverCell.whiskerLeft _ (sharpSquare_map₂ X η m'))

/-- The naturality at identities. -/
theorem sharpNat_id (G : LinearModuleEnd k A) (m : M) :
    X.obj.1.toPseudofunctor.OverCell (sharpNat X (𝟙 G) (𝟙 m))
      (X.obj.1.toPseudofunctor.idOver (sharpApp X G m))
      ((ρ_ _).hom ≫ G.1.map₂ (X.obj.1.mapId m).hom ≫ (G.1.mapId _).hom)
      ((ρ_ _).hom ≫ (G.1.mapId m).hom) := by
  rw [sharpNat, sharpSquare_id]
  exact (OverCell.rightUnitor_hom (F := X.obj.1.toPseudofunctor)
    ((X.braiding.app G).hom.trans.naturality (𝟙 m))).comp
    (overCell_naturality_id (F := X.obj.1.toPseudofunctor) (X.braiding.app G).hom.trans m)

/-- The naturality at composites. -/
theorem sharpNat_comp (θ : G ⟶ G') (θ' : G' ⟶ G'') {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    X.obj.1.toPseudofunctor.OverCell (sharpNat X (θ ≫ θ') (x ≫ y))
      (X.obj.1.toPseudofunctor.compOver (sharpNat X θ x) (sharpNat X θ' y))
      ((G.1.map₂ (X.obj.1.mapComp x y).hom ▷ _ ≫ _ ◁ 𝟙 _) ≫
        (evalComp k A (X := (G, _)) (Y := (G', _)) (Z := (G'', _)) (θ ×ₘ X.obj.1.map x)
          (θ' ×ₘ X.obj.1.map y)).hom)
      (evalComp k A (X := (G, _)) (Y := (G', _)) (Z := (G'', _)) (θ ×ₘ x) (θ' ×ₘ y)).hom := by
  rw [sharpNat, sharpSquare_comp]
  have h := ((overCell_naturality_comp (F := X.obj.1.toPseudofunctor)
      (X.braiding.app G).hom.trans x y).whiskerRight (X.obj.1.toPseudofunctor.compOver
        (sharpSquare X θ m'') (sharpSquare X θ' m''))).comp
    ((OverCell.associator_hom _ _ _).comp
      ((((OverCell.associator_inv _ _ _).comp
        ((sharpSquare_naturality X θ y).whiskerRight (sharpSquare X θ' m''))).comp
        (OverCell.associator_hom _ _ _)).whiskerLeft _ |>.comp
          (OverCell.associator_inv _ _ _)))
  exact h.of_eq ((core_evalComp (Q := M) (X.obj.1.toPseudofunctor.comp
    G.1.toPseudofunctor |>.mapComp x y) (θ.hom.trans.naturality (X.obj.1.map y))).trans
      (core_whiskerComparison (Q := M) _ _ _))
    (congrArg X.obj.1.map₂ (core_evalComp (Q := M) (G.1.mapComp x y) (θ.hom.trans.naturality y)))

/-- The half-braiding of an endofunctor as a transformation in two variables. -/
def sharpTrans : ((Pseudofunctor.id (LinearModuleEnd k A)).prod X.obj.1.toPseudofunctor).comp
    (evalAct k A) ⟶ (evalAct k A).comp X.obj.1.toPseudofunctor where
  app Y := sharpApp X Y.1 Y.2
  naturality f := sharpNat X f.1 f.2
  naturality_naturality η := sharpNat_map₂ X η.1 η.2
  naturality_id Y := overCell_idOver_iff.1 ((sharpNat_id X Y.1 Y.2).of_eq
    (core_evalId (Q := M) _ _) rfl)
  naturality_comp f g := overCell_compOver_iff.1 (sharpNat_comp X f.1 g.1 f.2 g.2)

/-- The components of a half-braiding at objects are equivalences. -/
theorem isPseudonaturalEquivalence_sharpTrans : (sharpTrans X).IsPseudonaturalEquivalence :=
  fun Y => by
    obtain ⟨e, he⟩ := X.braiding.isEquivalence Y.1
    exact ⟨.mkOfAdjointifyCounit (cellIso k A e.unit Y.2) (cellIso k A e.counit Y.2),
      congrArg (fun θ => θ.hom.trans.app Y.2) he⟩

end FurtherProofs.EmergentFermions

end
