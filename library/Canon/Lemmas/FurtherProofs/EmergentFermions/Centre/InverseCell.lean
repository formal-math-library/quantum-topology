/-
Inverses of the 1-morphisms of the centre of a monoidal bicategory.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Inverses in the centre of a monoidal bicategory

If the cells over a 1-morphism `f` and over a composite `f ≫ g` are natural and monoidal and `f` is
an equivalence, then so are the cells over `g`.  So an inverse of a 1-morphism of the centre is a
1-morphism of the centre.

* `FurtherProofs.EmergentFermions.exists_cell_of_inverse`: inverses in the centre.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C]

/-- Whiskering on the left with an equivalence is full on invertible 2-morphisms. -/
theorem exists_whiskerLeftIso_eq {a b c : C} {f : a ⟶ b} (hf : Bicategory.IsEquivalence f)
    {p q : b ⟶ c} (z : f ≫ p ≅ f ≫ q) : ∃ x : p ≅ q, whiskerLeftIso f x = z := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  let P := (Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence c
  exact ⟨P.functor.preimageIso z, Iso.ext (P.functor.map_preimage z.hom)⟩

section Cells

variable {S : TensorAssociator C} {a a' a'' : C} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {h'' : BraidFamily S a''} {f : a ⟶ a'} {g : a' ⟶ a''} {γ : CellOver S h h' f}

/-- Cells over a composite are composites of given cells over the first factor if this is an
equivalence. -/
theorem exists_compCell_eq (hf : ∀ x, Bicategory.IsEquivalence (S.tensorHom f (𝟙 x)))
    (γ : CellOver S h h' f) (κ : CellOver S h h'' (f ≫ g)) :
    ∃ δ : CellOver S h' h'' g, HigherFusion.compCell γ δ = κ := by
  choose δ hδ using fun x => exists_whiskerLeftIso_eq (hf x) ((α_ _ _ _).symm ≪≫
    (whiskerRightIso (rightComp f g x) (h'' x)).symm ≪≫ κ x ≪≫
      whiskerLeftIso (h x) (leftComp x f g) ≪≫ (α_ _ _ _).symm ≪≫
        (whiskerRightIso (γ x) (S.tensorHom (𝟙 x) g)).symm ≪≫ α_ _ _ _)
  refine ⟨δ, funext fun x => ?_⟩
  rw [HigherFusion.compCell, hδ]
  ext
  simp

variable {δ : CellOver S h' h'' g}

/-- Cells over an equivalence are natural if their composites with natural cells over an
equivalence are. -/
theorem cellNatural_of_compCell (hg : Bicategory.IsEquivalence g)
    (hfg : Bicategory.IsEquivalence (f ≫ g)) {n : FamilySquares S h} {n' : FamilySquares S h'}
    {n'' : FamilySquares S h''} (hγ : CellNatural n n' γ)
    (h : CellNatural n n'' (HigherFusion.compCell γ δ)) : CellNatural n' n'' δ := by
  have he {b b' : C} {k : b ⟶ b'} (hk : Bicategory.IsEquivalence k) (x : C) :
      Bicategory.IsEquivalence (S.tensorHom k (𝟙 x)) := hk.map' (tensorRightBy S x)
  choose T hT using fun (x x' : C) (k : x ⟶ x') => exists_whiskerLeftIso_eq (he hg x)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (S.tensorInterchange g k) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (δ x') ≪≫ pasteNat (n' k) (S.tensorInterchange k g) ≪≫
        (whiskerRightIso (δ x) _).symm ≪≫ α_ _ _ _)
  have hδ : CellNatural n' (fun {x x'} k => T x x' k) δ := fun {x x'} k => by
    simp only [pasteNat, Iso.trans_hom]
    rw [hT]
    simp [pasteNat]
  intro x x' k
  have e := (cancel_mono _).1 ((h k).symm.trans (CellNatural.compCell hγ hδ k))
  have e' : T x x' k = n'' k := Iso.ext <| (he hfg x).whiskerLeft_injective <| by
    simpa [pasteNat, cancel_epi, cancel_mono] using e.symm
  exact (hδ k).trans (congrArg (fun t => (pasteNat _ t).hom ≫ _) e')

/-- Cells over an equivalence are monoidal if their composites with monoidal cells over an
equivalence are. -/
theorem cellMonoidal_of_compCell (hg : Bicategory.IsEquivalence g)
    (hfg : Bicategory.IsEquivalence (f ≫ g)) {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} {R'' : ∀ x y, MonoidalityCell S h'' x y}
    (hγ : CellMonoidal R R' γ) (h : CellMonoidal R R'' (HigherFusion.compCell γ δ)) :
    CellMonoidal R' R'' δ := by
  have he {b b' : C} {k : b ⟶ b'} (hk : Bicategory.IsEquivalence k) (x y : C) :
      Bicategory.IsEquivalence (S.tensorHom (S.tensorHom k (𝟙 x)) (𝟙 y)) :=
    (hk.map' (tensorRightBy S x)).map' (tensorRightBy S y)
  choose T hT using fun x y => exists_whiskerLeftIso_eq (he hg x y)
    (pasteNat (S.assocNat g (𝟙 x) (𝟙 y))
        (pasteNat (cellAtTensor δ x y) (S.assocNat (𝟙 x) (𝟙 y) g)) ≪≫
      whiskerRightIso (R' x y) (S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) g)) ≪≫
      (pasteNat (S.tensorNat (δ x) (idNat (𝟙 y)))
        (pasteNat (S.assocNat (𝟙 x) g (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) (δ y)))).symm)
  have hδ : CellMonoidal R' T δ := fun x y => by
    rw [← whiskerLeftIso_hom, hT]
    simp
  have e (x y) : R'' x y = T x y := Iso.ext <| (he hfg x y).whiskerLeft_injective <|
    (cancel_mono _).1 ((h x y).trans (CellMonoidal.compCell hγ hδ x y).symm)
  exact funext₂ e ▸ hδ

end Cells

/-- Cells are determined by compatible ones along an invertible 2-morphism. -/
theorem eq_of_cellCompatible {S : TensorAssociator C} {a a' : C} {h : BraidFamily S a}
    {h' : BraidFamily S a'} {f f' : a ⟶ a'} {γ : CellOver S h h' f} {κ κ' : CellOver S h h' f'}
    (η : f ≅ f') (hκ : CellCompatible γ κ η.hom) (hκ' : CellCompatible γ κ' η.hom) : κ = κ' :=
  funext fun x => Iso.ext <| (cancel_epi (whiskerRightIso
    ((tensorRightBy S x).map₂Iso η) (h' x)).hom).1 ((hκ x).trans (hκ' x).symm)

/-- Cells over an inverse of a 1-morphism with natural cells are natural if the unit is compatible
with them. -/
theorem cellNatural_of_unit {S : TensorAssociator C} {a a' : C} {h : BraidFamily S a}
    {h' : BraidFamily S a'} {n : FamilySquares S h} {n' : FamilySquares S h'} {f : a ⟶ a'}
    {g : a' ⟶ a} {γ : CellOver S h h' f} {δ : CellOver S h' h g} (η : 𝟙 a ≅ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 a') (hγ : CellNatural n n' γ)
    (hη : CellCompatible (idCell h) (HigherFusion.compCell γ δ) η.hom) : CellNatural n' n δ := by
  have he : CellCompatible (idCell h) (idCell h) (η.hom ≫ η.inv) := by
    rw [η.hom_inv_id]
    exact CellCompatible.id _
  have hn : CellNatural n n (HigherFusion.compCell γ δ) := by
    rw [eq_of_cellCompatible η hη (cellCompatible_retraction η.inv_hom_id he)]
    exact CellNatural.retractCell η.inv_hom_id he (cellNatural_idCell n)
  exact fun {_ _} => cellNatural_of_compCell ⟨f, ⟨ε.symm⟩, ⟨η.symm⟩⟩
    ⟨𝟙 a, ⟨η ≪≫ (ρ_ _).symm⟩, ⟨λ_ _ ≪≫ η.symm⟩⟩ hγ hn

variable {MC : MonoidalBicategory C}

/-- An inverse of a 1-morphism of the centre is one of the centre, with its unit. -/
theorem exists_cell_of_inverse {a a' : C} {h : TwoHalfBraiding MC a} {h' : TwoHalfBraiding MC a'}
    (f : TwoHalfBraiding.Hom h h') {g : a' ⟶ a} (η : 𝟙 a ≅ f.hom ≫ g) (ε : g ≫ f.hom ≅ 𝟙 a') :
    ∃ γ : CellOver MC.toTensorAssociator h'.app h.app g,
      CellNatural h'.squares h.squares γ ∧ CellMonoidal h'.monoidality h.monoidality γ ∧
        CellCompatible (idCell h.app) (HigherFusion.compCell f.cell γ) η.hom := by
  have hf (x : C) : Bicategory.IsEquivalence (MC.tensorHom f.hom (𝟙 x)) :=
    Bicategory.IsEquivalence.map' (tensorRightBy MC.toTensorAssociator x) ⟨g, ⟨η⟩, ⟨ε⟩⟩
  have hg : Bicategory.IsEquivalence g := ⟨f.hom, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  have hfg : Bicategory.IsEquivalence (f.hom ≫ g) :=
    ⟨𝟙 a, ⟨η ≪≫ (ρ_ _).symm⟩, ⟨λ_ _ ≪≫ η.symm⟩⟩
  have he : CellCompatible (idCell h.app) (idCell h.app) (η.hom ≫ η.inv) := by
    rw [η.hom_inv_id]
    exact CellCompatible.id _
  obtain ⟨δ, hδ⟩ := exists_compCell_eq hf f.cell (retractCell (idCell h.app) η.inv_hom_id he)
  exact ⟨δ, cellNatural_of_compCell hg hfg f.natural (hδ ▸
      CellNatural.retractCell η.inv_hom_id he (cellNatural_idCell h.squares)),
    cellMonoidal_of_compCell hg hfg f.monoidal (hδ ▸
      CellMonoidal.retractCell η.inv_hom_id he (cellMonoidal_idCell h.monoidality)),
    hδ ▸ cellCompatible_retraction η.inv_hom_id he⟩

end FurtherProofs.EmergentFermions

end
