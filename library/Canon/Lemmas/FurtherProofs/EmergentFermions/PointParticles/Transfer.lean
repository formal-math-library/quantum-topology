/-
Objects with an action of a group over objects that cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Equivariantization

/-!
# Endomorphisms in the centre over objects that cover

Let `H` be a linear monoidal homomorphism that is an equivalence on every category of 1-morphisms,
and let the objects of the target be covered by its images. A half-braided object of the target that
is equivalent to an image pulls back along `H`. If the endomorphisms of the pulled back object are
the endomorphisms below with an action of a group, the same holds for those of the given object.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.overEndFunctor`: the endomorphisms of an object over those of an
  object equivalent to its image.
* `FurtherProofs.EmergentFermions.exists_equivariantization_of_cover`: the action of the group.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion MonoidalCategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : A ⥤ᵖ D) [∀ a b : A, (F.mapFunctor a b).IsEquivalence] {P : D} {X : A} {e : P ⟶ F.obj X}
  (he : Bicategory.IsEquivalence e)

omit [∀ a b : A, (F.mapFunctor a b).IsEquivalence] in
/-- An isomorphism lies over an identity between squares that differ by it. -/
theorem overCell_id_of_iso {Q : D} {Y : A} {e' : Q ⟶ F.obj Y} {f : P ⟶ Q} {p q : X ⟶ Y}
    (n : f ≫ e' ≅ e ≫ F.map p) (i : q ≅ p) :
    F.OverCell (n ≪≫ whiskerLeftIso e (F.map₂Iso i.symm)) n (𝟙 f) i.hom := by
  change 𝟙 f ▷ e' ≫ n.hom = (n.hom ≫ e ◁ F.map₂ i.inv) ≫ e ◁ F.map₂ i.hom
  rw [Category.assoc, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, i.inv_hom_id]
  simp

/-- The 1-morphism over an endomorphism of an object that is equivalent to an image. -/
def overEnd (f : P ⟶ P) : X ⟶ X := (F.exists_over he f e).choose

/-- The square of the 1-morphism over an endomorphism. -/
def overEndIso (f : P ⟶ P) : f ≫ e ≅ e ≫ F.map (F.overEnd he f) :=
  (F.exists_over he f e).choose_spec.some

/-- The endomorphisms of an object over those of an object that is equivalent to its image. -/
def overEndFunctor : (P ⟶ P) ⥤ (X ⟶ X) where
  obj := F.overEnd he
  map η := F.reflect₂ he (F.overEndIso he _) (F.overEndIso he _) η
  map_id _ := OverCell.unique he (F.overCell_reflect₂ he _ _ _) (OverCell.refl _) rfl
  map_comp _ _ := OverCell.unique he (F.overCell_reflect₂ he _ _ _)
    ((F.overCell_reflect₂ he _ _ _).comp (F.overCell_reflect₂ he _ _ _)) rfl

instance : (F.overEndFunctor he).IsEquivalence where
  faithful := ⟨fun {_ _ η θ} h =>
    OverCell.unique_under he (F.overCell_reflect₂ he _ _ η) (F.overCell_reflect₂ he _ _ θ) h⟩
  full := ⟨fun s => ⟨under₂ he _ _ s,
    OverCell.unique he (F.overCell_reflect₂ he _ _ _) (overCell_under₂ he _ _ s) rfl⟩⟩
  essSurj := ⟨fun p => by
    obtain ⟨f, ⟨n⟩⟩ := F.exists_under he e p
    exact ⟨f, ⟨F.reflect₂Iso he (F.overEndIso he f) n (Iso.refl f)⟩⟩⟩

end CategoryTheory.Pseudofunctor

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}
  {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {P : D} {X : B} {e : P ⟶ H.obj X}

section End

variable (he : Bicategory.IsEquivalence e) (h : TwoHalfBraiding MD P) (hH₁ : H.HTA1 MB MD)

/-- The endomorphism of the pulled back half-braided object over an endomorphism. -/
def overBraided (Y : (⟨P, h⟩ : HalfBraided MD) ⟶ ⟨P, h⟩) :
    (⟨X, pullHalfBraiding he h hH₁⟩ : HalfBraided MB) ⟶ ⟨X, pullHalfBraiding he h hH₁⟩ :=
  let Y' : TwoHalfBraiding.Hom h h := Y
  (⟨H.toPseudofunctor.overEnd he Y'.hom,
    pullCell he (pullSquare he h) (pullSquare he h) (H.toPseudofunctor.overEndIso he Y'.hom)
      Y'.cell,
    cellNatural_pullCell he _ Y'.cell (squaresNatural_pull he h) (squaresNatural_pull he h)
      Y'.natural,
    cellMonoidal_pullCell he _ Y'.cell (squaresNatural_pull he h) (squaresNatural_pull he h)
      Y'.natural (squaresMonoidal_pull he h) (squaresMonoidal_pull he h) Y'.monoidal⟩ :
    TwoHalfBraiding.Hom (pullHalfBraiding he h hH₁) (pullHalfBraiding he h hH₁))

/-- An endomorphism of the pulled back object under which the given one lies maps to the chosen
one. -/
def toOverBraided {Y : (⟨P, h⟩ : HalfBraided MD) ⟶ ⟨P, h⟩}
    {Z : (⟨X, pullHalfBraiding he h hH₁⟩ : HalfBraided MB) ⟶ ⟨X, pullHalfBraiding he h hH₁⟩}
    {m : TwoHalfBraiding.Hom.hom Y ≫ e ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom Z)}
    (hm : CellsOver (pullSquare he h) (pullSquare he h) m (TwoHalfBraiding.Hom.cell Z)
      (TwoHalfBraiding.Hom.cell Y)) : Z ⟶ overBraided he h hH₁ Y :=
  ⟨H.toPseudofunctor.reflect₂ he m (H.toPseudofunctor.overEndIso he _) (𝟙 _),
    cellCompatible_of_over he hm (cellsOver_pullCell he _ _ (squaresNatural_pull he h)
      (squaresNatural_pull he h) (TwoHalfBraiding.Hom.natural Y))
      (H.toPseudofunctor.overCell_reflect₂ he _ _ _) (CellCompatible.id _)⟩

variable {G : Type} [Group G] {u : G} {p : ∀ f : EndMonoidal X, f ⟶ f}
  (t : Equivariantization
    ((HalfBraided.forget MB).endFunctor ⟨X, pullHalfBraiding he h hH₁⟩) G u p)

/-- The action of a group on the endomorphisms of the given object. -/
def underAct (g : G) (Y : (⟨P, h⟩ : HalfBraided MD) ⟶ ⟨P, h⟩) :
    TwoHalfBraiding.Hom.hom Y ⟶ TwoHalfBraiding.Hom.hom Y :=
  Pseudofunctor.under₂ he (H.toPseudofunctor.overEndIso he _) (H.toPseudofunctor.overEndIso he _)
    (t.act g (overBraided he h hH₁ Y))

/-- The action lies under the given one on every endomorphism over the given one. -/
theorem overCell_underAct (g : G) {Y : (⟨P, h⟩ : HalfBraided MD) ⟶ ⟨P, h⟩}
    {Z : (⟨X, pullHalfBraiding he h hH₁⟩ : HalfBraided MB) ⟶ ⟨X, pullHalfBraiding he h hH₁⟩}
    {m : TwoHalfBraiding.Hom.hom Y ≫ e ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom Z)}
    (hm : CellsOver (pullSquare he h) (pullSquare he h) m (TwoHalfBraiding.Hom.cell Z)
      (TwoHalfBraiding.Hom.cell Y)) :
    H.toPseudofunctor.OverCell m m (underAct he h hH₁ t g Y) (t.act g Z) := by
  have h₀ := Pseudofunctor.overCell_under₂ (F := H.toPseudofunctor) he m m (t.act g Z)
  have h₁ := H.toPseudofunctor.overCell_reflect₂ he m (H.toPseudofunctor.overEndIso he _)
    (𝟙 (TwoHalfBraiding.Hom.hom Y))
  have h₂ := Pseudofunctor.OverCell.unique_under he (h₀.comp h₁) (h₁.comp
    (Pseudofunctor.overCell_under₂ he _ _ (t.act g (overBraided he h hH₁ Y))))
    (t.naturality g (toOverBraided he h hH₁ hm)).symm
  rw [Category.comp_id, Category.id_comp] at h₂
  rw [h₂] at h₀
  exact h₀

end End

variable [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k) (hH : ∀ z : D, ∃ c : ObjectCover H.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
  (he : Bicategory.IsEquivalence e) (h : TwoHalfBraiding MD P)
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  (hl : H.toPseudofunctor.IsLinear k)

omit [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
include hD hl in
/-- A negative identity lies over a negative identity. -/
theorem overCell_neg_id {Q : D} {Y : B} {i : P ⟶ H.obj X} {j : Q ⟶ H.obj Y} {f : P ⟶ Q} {q : X ⟶ Y}
    (n : f ≫ j ≅ i ≫ H.map q) : H.toPseudofunctor.OverCell n n (-𝟙 f) (-𝟙 q) := by
  have := hD.toLocallyLinear
  have := hl.additive X Y
  have h₁ : H.toPseudofunctor.map₂ (-𝟙 q) = -𝟙 _ :=
    ((H.toPseudofunctor.mapFunctor X Y).map_neg).trans (congrArg _ (H.toPseudofunctor.map₂_id q))
  have h₂ : (-𝟙 f) ▷ j = -𝟙 _ := by
    rw [← neg_one_smul k (𝟙 f), LocallyLinear.smul_whiskerRight, Bicategory.id_whiskerRight,
      neg_one_smul]
  have h₃ : i ◁ (-𝟙 (H.map q)) = -𝟙 _ := by
    rw [← neg_one_smul k (𝟙 (H.map q)), LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id,
      neg_one_smul]
  rw [Pseudofunctor.OverCell, LegsComm, h₁, h₂]
  erw [h₃]
  simp

include hD hl in
/-- The parity of the endomorphisms of the given object. -/
theorem isParity_under {p : ∀ f : EndMonoidal X, f ⟶ f} (hp : IsParity p) :
    IsParity fun f : EndMonoidal P => (Pseudofunctor.under₂ he (H.toPseudofunctor.overEndIso he f)
      (H.toPseudofunctor.overEndIso he f) (p (H.toPseudofunctor.overEnd he f)) : f ⟶ f) where
  natural {V V'} f := Pseudofunctor.OverCell.unique_under he
    ((H.toPseudofunctor.overCell_reflect₂ he _ _ f).comp (Pseudofunctor.overCell_under₂ he _ _ _))
    ((Pseudofunctor.overCell_under₂ he _ _ _).comp (H.toPseudofunctor.overCell_reflect₂ he _ _ f))
    (hp.natural _)
  unit := by
    let s := H.toPseudofunctor.reflect₂Iso he (H.toPseudofunctor.idOver e)
      (H.toPseudofunctor.overEndIso he (𝟙 P)) (Iso.refl (𝟙 P))
    have h₁ := hp.natural (V := 𝟙 X) (V' := H.toPseudofunctor.overEnd he (𝟙 P)) s.hom
    have h₂ : p (𝟙 X) = 𝟙 _ := hp.unit
    rw [h₂] at h₁
    have h₃ : p (H.toPseudofunctor.overEnd he (𝟙 P)) = 𝟙 _ :=
      (cancel_epi s.hom).1 (h₁.trans ((Category.id_comp _).trans (Category.comp_id _).symm))
    exact Pseudofunctor.OverCell.unique_under he (Pseudofunctor.overCell_under₂ he _ _ _)
      (Pseudofunctor.OverCell.refl _) h₃
  simple V hV hV' := by
    let F := H.toPseudofunctor.overEndFunctor he
    let s : 𝟙 X ≅ F.obj (𝟙 P) := H.toPseudofunctor.reflect₂Iso he (H.toPseudofunctor.idOver e)
      (H.toPseudofunctor.overEndIso he (𝟙 P)) (Iso.refl (𝟙 P))
    exact Pseudofunctor.OverCell.unique_under he (Pseudofunctor.overCell_under₂ he _ _ _)
      (overCell_neg_id k hD hl _)
      (hp.simple (F.obj V) (simple_obj F V) ⟨fun i => hV'.false (F.preimageIso (i ≪≫ s))⟩)

include hD hH hl in
/-- **The endomorphisms in the centre are those with an action**, if this holds over the objects
that cover. -/
theorem exists_equivariantization_of_cover (hH₁ : H.HTA1 MB MD) {G : Type} [Group G] {u : G}
    (hB : ∃ p : ∀ f : EndMonoidal X, f ⟶ f,
      IsParity p ∧
      Nonempty (Equivariantization
        ((HalfBraided.forget MB).endFunctor ⟨X, pullHalfBraiding he h hH₁⟩) G u p)) :
    ∃ p : ∀ f : EndMonoidal P, f ⟶ f,
      IsParity p ∧
      Nonempty (Equivariantization ((HalfBraided.forget MD).endFunctor ⟨P, h⟩) G u p) := by
  obtain ⟨p, hp, ⟨t⟩⟩ := hB
  let n (f : P ⟶ P) := H.toPseudofunctor.overEndIso he f
  have hn (Y : (⟨P, h⟩ : HalfBraided MD) ⟶ ⟨P, h⟩) :
      CellsOver (pullSquare he h) (pullSquare he h) (n (TwoHalfBraiding.Hom.hom Y))
        (TwoHalfBraiding.Hom.cell (overBraided he h hH₁ Y)) (TwoHalfBraiding.Hom.cell Y) :=
    cellsOver_pullCell he _ _ (squaresNatural_pull he h) (squaresNatural_pull he h)
      (TwoHalfBraiding.Hom.natural Y)
  refine ⟨_, isParity_under k hD he hl hp, ⟨{
    act := fun g Y => underAct he h hH₁ t g Y
    act_one := fun Y => Pseudofunctor.OverCell.unique_under he
      (Pseudofunctor.overCell_under₂ he _ _ _) (Pseudofunctor.OverCell.refl _) (t.act_one _)
    act_mul := fun g g' Y => Pseudofunctor.OverCell.unique_under he
      (Pseudofunctor.overCell_under₂ he _ _ _) ((Pseudofunctor.overCell_under₂ he _ _ _).comp
        (Pseudofunctor.overCell_under₂ he _ _ _)) (t.act_mul g g' _)
    act_parity := fun Y => Pseudofunctor.OverCell.unique_under he
      (Pseudofunctor.overCell_under₂ he _ _ _) (Pseudofunctor.overCell_under₂ he _ _ _)
      (t.act_parity _)
    naturality := fun g {Y Y'} f => ?_
    unit := fun g => ?_
    tensor := fun g Y Y' => ?_
    exists_map := fun {Y Y'} φ hφ => ?_
    exists_obj := fun V ρ h₁ h₂ h₀ => ?_ }⟩⟩
  · exact Pseudofunctor.OverCell.unique_under he
      ((H.toPseudofunctor.overCell_reflect₂ he (n _) (n _) f.1).comp
        (Pseudofunctor.overCell_under₂ he _ _ _))
      ((Pseudofunctor.overCell_under₂ he _ _ _).comp
        (H.toPseudofunctor.overCell_reflect₂ he (n _) (n _) f.1))
      (t.naturality g (X := overBraided he h hH₁ Y) (Y := overBraided he h hH₁ Y')
        ⟨H.toPseudofunctor.reflect₂ he (n _) (n _) f.1, cellCompatible_of_over he (hn Y) (hn Y')
          (H.toPseudofunctor.overCell_reflect₂ he (n _) (n _) f.1) f.2⟩)
  · have h₁ := overCell_underAct he h hH₁ t g (Y := HalfBraided.idHom _)
      (Z := HalfBraided.idHom _) (m := H.toPseudofunctor.idOver e) (cellsOver_idCell _)
    exact (Category.id_comp _).trans (Pseudofunctor.OverCell.unique_under he h₁
      (Pseudofunctor.OverCell.refl _) ((Category.id_comp _).symm.trans (t.unit g)))
  · have h₁ := overCell_underAct he h hH₁ t g (Y := HalfBraided.compHom Y Y')
      (Z := HalfBraided.compHom (overBraided he h hH₁ Y) (overBraided he h hH₁ Y'))
      (m := H.toPseudofunctor.compOver (n _) (n _)) ((hn Y).compCell (hn Y'))
    have h₂ := (Category.id_comp _).symm.trans
      ((t.tensor g (overBraided he h hH₁ Y) (overBraided he h hH₁ Y')).trans (Category.comp_id _))
    exact (Category.id_comp _).trans ((Pseudofunctor.OverCell.unique_under he h₁
      (((Pseudofunctor.overCell_under₂ he _ _ _).whiskerRight (n _)).comp
        ((Pseudofunctor.overCell_under₂ he _ _ _).whiskerLeft (n _))) h₂).trans
          (Category.comp_id _).symm)
  · obtain ⟨f, hf⟩ := t.exists_map (X := overBraided he h hH₁ Y) (Y := overBraided he h hH₁ Y')
      (H.toPseudofunctor.reflect₂ he (n _) (n _) φ) fun g => Pseudofunctor.OverCell.unique he
        ((H.toPseudofunctor.overCell_reflect₂ he (n _) (n _) φ).comp
          (Pseudofunctor.overCell_under₂ he _ _ _))
        ((Pseudofunctor.overCell_under₂ he _ _ _).comp
          (H.toPseudofunctor.overCell_reflect₂ he (n _) (n _) φ)) (hφ g)
    have hc : CellCompatible (TwoHalfBraiding.Hom.cell (overBraided he h hH₁ Y))
      (TwoHalfBraiding.Hom.cell (overBraided he h hH₁ Y')) _ := f.2
    exact ⟨⟨φ, cellCompatible_of_cover k hD hH he (hn Y) (hn Y') (TwoHalfBraiding.Hom.natural Y)
      (TwoHalfBraiding.Hom.natural Y') (H.toPseudofunctor.overCell_reflect₂ he (n _) (n _) φ)
      (hf ▸ hc)⟩, rfl⟩
  · obtain ⟨Z, i, hi⟩ := t.exists_obj (H.toPseudofunctor.overEnd he V)
      (fun g => H.toPseudofunctor.reflect₂ he (n V) (n V) (ρ g))
      (Pseudofunctor.OverCell.unique he (H.toPseudofunctor.overCell_reflect₂ he _ _ _)
        (Pseudofunctor.OverCell.refl _) h₁)
      (fun g g' => Pseudofunctor.OverCell.unique he (H.toPseudofunctor.overCell_reflect₂ he _ _ _)
        ((H.toPseudofunctor.overCell_reflect₂ he _ _ _).comp
          (H.toPseudofunctor.overCell_reflect₂ he _ _ _)) (h₂ g g'))
      (Pseudofunctor.OverCell.unique he (H.toPseudofunctor.overCell_reflect₂ he _ _ _)
        (Pseudofunctor.overCell_under₂ he _ _ _) h₀)
    let m : V ≫ e ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom Z) :=
      n V ≪≫ whiskerLeftIso e (H.toPseudofunctor.map₂Iso i.symm)
    have hm : H.toPseudofunctor.OverCell m (n V) (𝟙 V) i.hom :=
      H.toPseudofunctor.overCell_id_of_iso (n V) i
    have hn := squaresNatural_pull he h
    have hp := squaresMonoidal_pull he h
    obtain ⟨δ, hδ, hδ', hc⟩ := exists_cellsOver_of_cover k hD hH he hn hn m hp hp
      (TwoHalfBraiding.Hom.natural Z) (TwoHalfBraiding.Hom.monoidal Z)
    let Y : TwoHalfBraiding.Hom h h := ⟨V, δ, hδ, hδ'⟩
    exact ⟨Y, Iso.refl _, fun g => Pseudofunctor.OverCell.unique_under he
      ((overCell_underAct he h hH₁ t g (Y := Y) (Z := Z) hc).comp hm)
      (hm.comp (H.toPseudofunctor.overCell_reflect₂ he (n V) (n V) (ρ g))) (hi g)⟩

end FurtherProofs.EmergentFermions
