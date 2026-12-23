import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ModificationExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitConjugation

/-!
# Central 1-morphisms from one cell at the unit

Over a 2-category all of whose objects are retracts of the unit, a 1-morphism between half-braided
objects is a 1-morphism of the Drinfeld centre as soon as it has, at the unit, a cell that is
natural for the endomorphisms of the unit. The cell extends to a natural family of cells; the family
fails to be monoidal at the unit by an automorphism of the 1-morphism, which another automorphism
corrects; and a natural family that is monoidal at the unit is monoidal.

## Main results

* `FurtherProofs.EmergentFermions.exists_cellNatural`: extension of the cell.
* `FurtherProofs.EmergentFermions.exists_squareComm_twistCell`: correction at the unit.
* `FurtherProofs.EmergentFermions.cellMonoidal_of_unit`: monoidality from the unit.
* `FurtherProofs.EmergentFermions.exists_hom_of_unit_cell`: the 1-morphism of the centre.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {a a' : M}

/-- Two squares that fail the modification law by `ω` satisfy it after multiplication with 2-cells
`s` and `s'`, when `s' ≫ ω = s`. -/
private theorem squareComm_of_whiskerRight_eq {p q p' q' : M} {u : p ⟶ p'} {v : q ⟶ q'}
    {x y : p ⟶ q} {x' y' : p' ⟶ q'} {n₁ m₁ : u ≫ x' ≅ x ≫ v} {n₂ m₂ : u ≫ y' ≅ y ≫ v}
    {σ : x ≅ y} {σ' : x' ≅ y'} {s s' ω : u ⟶ u} (h₁ : LegsComm m₁ n₁ s (𝟙 v))
    (h₂ : LegsComm m₂ n₂ s' (𝟙 v))
    (hω : ω ▷ x' = (whiskerLeftIso u σ' ≪≫ n₂ ≪≫ (n₁ ≪≫ whiskerRightIso σ v).symm).hom)
    (h : s' ≫ ω = s) : SquareComm m₁ m₂ σ.hom σ'.hom := by
  unfold LegsComm SquareComm at *
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at h₁ h₂
  rw [← h₁, ← h₂, ← h, comp_whiskerRight, hω, whisker_exchange_assoc]
  simp

section Sections

/-- A 1-morphism as a transformation from `x ↦ (a, x)` to `x ↦ (a', x)`. -/
def sectRMap (f : a ⟶ a') :
    (Bicategory.Prod.sectR a M).toPseudofunctor ⟶
      (Bicategory.Prod.sectR a' M).toPseudofunctor where
  app x := f ×ₘ 𝟙 x
  naturality g := Iso.prod (idNat f).symm (idNat g)
  naturality_naturality {x y g g'} η := Prod.ext
    (show 𝟙 (𝟙 a) ▷ f ≫ (idNat f).inv = (idNat f).inv ≫ f ◁ 𝟙 (𝟙 a') by simp)
    (show η ▷ 𝟙 y ≫ (idNat g').hom = (idNat g).hom ≫ 𝟙 x ◁ η by simp [idNat])
  naturality_id x := Prod.ext
    (show (idNat f).inv ≫ f ◁ 𝟙 (𝟙 a') = 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv by simp [idNat])
    (show (idNat (𝟙 x)).hom ≫ 𝟙 x ◁ 𝟙 (𝟙 x) =
      𝟙 (𝟙 x) ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv by simp [idNat])
  naturality_comp {x y z} g k := Prod.ext
    (show (idNat f).inv ≫ f ◁ (ρ_ (𝟙 a')).inv = (ρ_ (𝟙 a)).inv ▷ f ≫ (α_ (𝟙 a) (𝟙 a) f).hom ≫
      𝟙 a ◁ (idNat f).inv ≫ (α_ (𝟙 a) f (𝟙 a')).inv ≫ (idNat f).inv ▷ 𝟙 a' ≫
        (α_ f (𝟙 a') (𝟙 a')).hom by simp only [idNat, Iso.trans_inv, Iso.symm_inv]; bicategory)
    (show (idNat (g ≫ k)).hom ≫ 𝟙 x ◁ 𝟙 (g ≫ k) = 𝟙 (g ≫ k) ▷ 𝟙 z ≫ (α_ g k (𝟙 z)).hom ≫
      g ◁ (idNat k).hom ≫ (α_ g (𝟙 y) k).inv ≫ (idNat g).hom ▷ k ≫ (α_ (𝟙 x) g k).hom by
        simp only [idNat, Iso.trans_hom, Iso.symm_hom]; bicategory)

/-- A 1-morphism as a transformation from `x ↦ (x, a)` to `x ↦ (x, a')`. -/
def sectLMap (f : a ⟶ a') :
    (Bicategory.Prod.sectL M a).toPseudofunctor ⟶
      (Bicategory.Prod.sectL M a').toPseudofunctor where
  app x := 𝟙 x ×ₘ f
  naturality g := Iso.prod (idNat g) (idNat f).symm
  naturality_naturality η :=
    Prod.ext (congrArg _root_.Prod.snd ((sectRMap f).naturality_naturality η))
      (congrArg _root_.Prod.fst ((sectRMap f).naturality_naturality η))
  naturality_id x := Prod.ext (congrArg _root_.Prod.snd ((sectRMap f).naturality_id x))
    (congrArg _root_.Prod.fst ((sectRMap f).naturality_id x))
  naturality_comp g k := Prod.ext (congrArg _root_.Prod.snd ((sectRMap f).naturality_comp g k))
    (show (idNat f).inv ≫ f ◁ (λ_ (𝟙 a')).inv = (λ_ (𝟙 a)).inv ▷ f ≫ (α_ (𝟙 a) (𝟙 a) f).hom ≫
      𝟙 a ◁ (idNat f).inv ≫ (α_ (𝟙 a) f (𝟙 a')).inv ≫ (idNat f).inv ▷ 𝟙 a' ≫
        (α_ f (𝟙 a') (𝟙 a')).hom by simp only [idNat, Iso.trans_inv, Iso.symm_inv]; bicategory)

end Sections

variable {C : MonoidalBicategory M} {h : TwoHalfBraiding C a} {h' : TwoHalfBraiding C a'}
  {f : a ⟶ a'}

/-- A cell at an object that everything is a retract of extends to a natural family of cells, when
it is natural for the endomorphisms of the object. -/
theorem exists_cellNatural {I : M} (r : ∀ x : M, PointRetraction I x)
    (γ : C.tensorHom f (𝟙 I) ≫ h'.app I ≅ h.app I ≫ C.tensorHom (𝟙 I) f)
    (hγ : ∀ g : I ⟶ I, C.tensorHom (𝟙 a) g ◁ γ.hom ≫
        (pasteNat (h.squares g) (C.tensorInterchange g f)).hom =
      (pasteNat (C.tensorInterchange f g).symm (h'.squares g)).hom ≫
        γ.hom ▷ C.tensorHom g (𝟙 a')) :
    ∃ δ : CellOver C.toTensorAssociator h.app h'.app f, CellNatural h.squares h'.squares δ := by
  obtain ⟨δ, hδ⟩ := Pseudofunctor.StrongTrans.exists_isoFamily_of_point
    (θ := Pseudofunctor.StrongTrans.postWhisker (sectRMap f) C.tensor ≫ h'.braid)
    (θ' := h.braid ≫ Pseudofunctor.StrongTrans.postWhisker (sectLMap f) C.tensor) r γ fun g => by
      have := hγ g
      rwa [tensorInterchange_symm_eq, tensorInterchange_eq] at this
  refine ⟨δ, fun g => ?_⟩
  rw [tensorInterchange_symm_eq, tensorInterchange_eq]
  exact hδ g

section Monoidal

variable {γ : CellOver C.toTensorAssociator h.app h'.app f}

/-- The side of the monoidality of cells that has the cell at `x ⊗ y`. -/
abbrev cellSource (γ : CellOver C.toTensorAssociator h.app h'.app f) (x y : M) :=
  pasteNat (C.assocNat f (𝟙 x) (𝟙 y)) (pasteNat (cellAtTensor γ x y) (C.assocNat (𝟙 x) (𝟙 y) f))

/-- The side of the monoidality of cells that has the cells at `x` and `y`. -/
abbrev cellTarget (γ : CellOver C.toTensorAssociator h.app h'.app f) (x y : M) :=
  pasteNat (C.tensorNat (γ x) (idNat (𝟙 y)))
    (pasteNat (C.assocNat (𝟙 x) f (𝟙 y)) (C.tensorNat (idNat (𝟙 x)) (γ y)))

/-- Identity squares close a cube. -/
private theorem idNat_id_cube {x y : M} (g : x ⟶ y) :
    SquareComm (pasteNat (idNat g) (idNat g)) (pasteNat (idNat g) (idNat g)) (idNat (𝟙 x)).hom
      (idNat (𝟙 y)).hom := by
  simp only [SquareComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Natural cells that are monoidal at `x` and `y` are so at `x'` and `y'`, if whiskering by a
tensor of 1-morphisms `x ⟶ x'` and `y ⟶ y'` is faithful. -/
theorem squareComm_cell_map (hγ : CellNatural h.squares h'.squares γ) {x y x' y' : M}
    (H : SquareComm (cellSource γ x y) (cellTarget γ x y) (h.monoidality x y).hom
      (h'.monoidality x y).hom) (g : x ⟶ x') (g' : y ⟶ y')
    (hg : ∀ {c : M} {p q : C.tensorObj (C.tensorObj a x') y' ⟶ c} {η θ : p ⟶ q},
      C.tensorHom (C.tensorHom (𝟙 a) g) g' ◁ η = C.tensorHom (C.tensorHom (𝟙 a) g) g' ◁ θ →
        η = θ) :
    SquareComm (cellSource γ x' y') (cellTarget γ x' y') (h.monoidality x' y').hom
      (h'.monoidality x' y').hom := by
  have hn {x x' : M} (t : x ⟶ x') :
      SquareComm (pasteNat (C.tensorNat (idNat f).symm (idNat t)) (h'.squares t))
        (pasteNat (h.squares t) (C.tensorNat (idNat t) (idNat f).symm)) (γ x).hom (γ x').hom := by
    have := hγ t
    rwa [tensorInterchange_symm_eq, tensorInterchange_eq] at this
  have hs : SquareComm
      (pasteNat (C.tensorNat (idNat f).symm (C.tensorNat (idNat g) (idNat g')))
        (h'.squares (C.tensorHom g g')))
      (pasteNat (h.squares (C.tensorHom g g'))
        (C.tensorNat (C.tensorNat (idNat g) (idNat g')) (idNat f).symm))
      (cellAtTensor γ x y).hom (cellAtTensor γ x' y').hom :=
    ((C.tensorHomIso_squareComm (SquareComm.refl _)
      C.tensorIdIso_squareComm).whiskerRight _).comp <| (hn _).comp
        ((C.tensorHomIso_squareComm C.tensorIdIso_inv_squareComm (SquareComm.refl _)).whiskerLeft _)
  have hP := (C.assocNat_squareComm (idNat f).symm (idNat g) (idNat g')).pasteNat_cube <|
    hs.pasteNat_cube (C.assocNat_squareComm (idNat g) (idNat g') (idNat f).symm)
  have hQ := (tensorNat_cube (hn g) (idNat_id_cube g')).pasteNat_cube <|
    (C.assocNat_squareComm (idNat g) (idNat f).symm (idNat g')).pasteNat_cube <|
      tensorNat_cube (idNat_id_cube g) (hn g')
  have hR : SquareComm _ _ (h.monoidality x y).hom (h.monoidality x' y').hom :=
    h.monoidality_naturality g g'
  have hR' : SquareComm _ _ (h'.monoidality x y).hom (h'.monoidality x' y').hom :=
    h'.monoidality_naturality g g'
  have h₁ := (hR'.whiskerLeft
    (C.tensorNat (C.tensorNat (idNat f).symm (idNat g)) (idNat g'))).comp hQ
  have h₂ := hP.comp
    (hR.whiskerRight (C.tensorNat (idNat g) (C.tensorNat (idNat g') (idNat f).symm)))
  unfold SquareComm at H
  rw [H] at h₁
  exact hg <| (Iso.cancel_iso_hom_right _ _ (pasteNat (pasteNat (C.tensorNat (h.squares g)
    (idNat g')) (pasteNat (C.assocNat g (𝟙 a) g') (C.tensorNat (idNat g) (h.squares g'))))
      (C.tensorNat (idNat g) (C.tensorNat (idNat g') (idNat f).symm)))).1 (h₁.trans h₂.symm)

/-- Natural cells are monoidal as soon as they are at an object that everything is a retract
of. -/
theorem cellMonoidal_of_unit {I : M} (r : ∀ x : M, PointRetraction I x)
    (hγ : CellNatural h.squares h'.squares γ)
    (H : SquareComm (cellSource γ I I) (cellTarget γ I I) (h.monoidality I I).hom
      (h'.monoidality I I).hom) :
    CellMonoidal h.monoidality h'.monoidality γ := fun x y =>
  squareComm_cell_map hγ H (r x).point (r y).point fun hη =>
    PointTrans.hom_ext_point
      (F := ((tensorLeftBy C.toTensorAssociator a).prod (Pseudofunctor.id M)).comp C.tensor)
      ((r x).prod (r y)) hη

end Monoidal

section Twist

variable {γ : CellOver C.toTensorAssociator h.app h'.app f}

/-- The cells multiplied with an automorphism of the 1-morphism. -/
def twistCell (γ : CellOver C.toTensorAssociator h.app h'.app f) (β : f ≅ f) :
    CellOver C.toTensorAssociator h.app h'.app f := fun x =>
  whiskerRightIso ((tensorRightBy C.toTensorAssociator x).map₂Iso β) _ ≪≫ γ x

/-- The automorphism carries the multiplied cells to the given ones. -/
theorem related_twistCell (β : f ≅ f) (x : M) : Related (twistCell γ β) γ x β.hom (𝟙 f) := by
  show rightMap₂ β.hom x ▷ h'.app x ≫ (γ x).hom =
    (rightMap₂ β.hom x ▷ h'.app x ≫ (γ x).hom) ≫ h.app x ◁ leftMap₂ x (𝟙 f)
  rw [leftMap₂_id, Bicategory.whiskerLeft_id, Category.comp_id]

/-- The multiplied cells are natural. -/
theorem cellNatural_twistCell (hγ : CellNatural h.squares h'.squares γ) (β : f ≅ f) :
    CellNatural h.squares h'.squares (twistCell γ β) := fun g =>
  SquareComm.comp ((tensorInterchange_squareComm g β.hom).whiskerRight (h'.squares g)) (hγ g)

/-- Conjugation at a tensor product, with the identity of `x ⊗ y` read as `1_x ⊗ 1_y`. -/
theorem legsComm_cellAtTensor_of_related {g : a ⟶ a'}
    {δ : CellOver C.toTensorAssociator h.app h'.app g} {x y : M} {η η' : f ⟶ g}
    (hη : Related γ δ (C.tensorObj x y) η η') :
    LegsComm (cellAtTensor γ x y) (cellAtTensor δ x y)
      (C.tensor.map₂ (η ×ₘ C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))))
      (C.tensor.map₂ (C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) ×ₘ η')) := by
  have e : C.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) = 𝟙 (C.tensorHom (𝟙 x) (𝟙 y)) :=
    C.tensor.map₂_id _
  have h₁ : C.tensor.map₂ (η ×ₘ 𝟙 (C.tensorHom (𝟙 x) (𝟙 y))) ≫
      C.tensor.map₂ (𝟙 g ×ₘ (C.tensorIdIso x y).hom) =
      C.tensor.map₂ (𝟙 f ×ₘ (C.tensorIdIso x y).hom) ≫ rightMap₂ η (C.tensorObj x y) :=
    (PrelaxFunctor.map₂_comp _ _ _).symm.trans ((congrArg C.tensor.map₂ (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (PrelaxFunctor.map₂_comp _ _ _))
  have h₂ : C.tensor.map₂ ((C.tensorIdIso x y).inv ×ₘ 𝟙 f) ≫
      C.tensor.map₂ (𝟙 (C.tensorHom (𝟙 x) (𝟙 y)) ×ₘ η') =
      leftMap₂ (C.tensorObj x y) η' ≫ C.tensor.map₂ ((C.tensorIdIso x y).inv ×ₘ 𝟙 g) :=
    (PrelaxFunctor.map₂_comp _ _ _).symm.trans ((congrArg C.tensor.map₂ (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (PrelaxFunctor.map₂_comp _ _ _))
  rw [e]
  show _ ▷ _ ≫ C.tensor.map₂ (𝟙 g ×ₘ (C.tensorIdIso x y).hom) ▷ _ ≫ (δ (C.tensorObj x y)).hom ≫
      _ ◁ C.tensor.map₂ ((C.tensorIdIso x y).inv ×ₘ 𝟙 g) =
    (C.tensor.map₂ (𝟙 f ×ₘ (C.tensorIdIso x y).hom) ▷ _ ≫ (γ (C.tensorObj x y)).hom ≫
      _ ◁ C.tensor.map₂ ((C.tensorIdIso x y).inv ×ₘ 𝟙 f)) ≫ _
  have h₃ : _ ▷ _ ≫ _ = _ ≫ _ ◁ _ := hη
  rw [← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc, reassoc_of% h₃, Category.assoc,
    Category.assoc, ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, h₂]

variable {I : M}

/-- An automorphism has a conjugate by `I`, when tensoring with `I` is an equivalence. -/
theorem exists_conjugate
    (hI : ((tensorLeftBy C.toTensorAssociator I).mapFunctor a a').IsEquivalence) (α : f ≅ f) :
    ∃ β : f ≅ f, Related γ γ I α.hom β.hom := by
  obtain ⟨e, he⟩ := h.isEquivalence I
  have h₁ : (precomp (C.tensorObj I a') (h.app I)).IsEquivalence := by
    show (precomp _ (h.braid.app I)).IsEquivalence
    rw [← he]
    exact (e.precompEquivalence _).isEquivalence_functor
  let G := (tensorLeftBy C.toTensorAssociator I).mapFunctor a a' ⋙
    precomp (C.tensorObj I a') (h.app I)
  have : G.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hI h₁
  let β : f ≅ f := G.preimageIso ((γ I).symm ≪≫
    whiskerRightIso ((tensorRightBy C.toTensorAssociator I).map₂Iso α) _ ≪≫ γ I)
  have hβ : G.map β.hom = (γ I).inv ≫ rightMap₂ α.hom I ▷ h'.app I ≫ (γ I).hom :=
    G.map_preimage _
  exact ⟨β, ((Iso.eq_inv_comp _).1 hβ).symm⟩

/-- An automorphism of `((f ⊗ 1) ⊗ 1) ≫ T` comes from one of `f`, when `T` is an equivalence and
tensoring with `I` is one. -/
theorem exists_map₂_whiskerRight_eq
    (hI : ∀ b c : M, ((tensorRightBy C.toTensorAssociator I).mapFunctor b c).IsEquivalence)
    {p : M} {T : C.tensorObj (C.tensorObj a' I) I ⟶ p} (hT : Bicategory.IsEquivalence T)
    (e : C.tensorHom (C.tensorHom f (𝟙 I)) (𝟙 I) ≫ T ≅
      C.tensorHom (C.tensorHom f (𝟙 I)) (𝟙 I) ≫ T) :
    ∃ ω : f ≅ f, C.tensor.map₂ (C.tensor.map₂ (ω.hom ×ₘ 𝟙 (𝟙 I)) ×ₘ 𝟙 (𝟙 I)) ▷ T = e.hom := by
  obtain ⟨g, ⟨u⟩, ⟨v⟩⟩ := hT
  have h₁ : (postcomp (C.tensorObj (C.tensorObj a I) I) T).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit u v).postcompEquivalence _).isEquivalence_functor
  let P := tensorRightBy C.toTensorAssociator I
  let G := P.mapFunctor a a' ⋙ P.mapFunctor (C.tensorObj a I) (C.tensorObj a' I) ⋙ postcomp _ T
  have : G.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (hI _ _)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (hI _ _) h₁)
  exact ⟨G.preimageIso e, G.map_preimage _⟩

/-- **Cells can be made monoidal at the unit**: at an object that can be cancelled from tensor
products, some multiple of the cells is monoidal. -/
theorem exists_squareComm_twistCell
    (hl : ((tensorLeftBy C.toTensorAssociator I).mapFunctor a a').IsEquivalence)
    (hr : ∀ b c : M, ((tensorRightBy C.toTensorAssociator I).mapFunctor b c).IsEquivalence)
    (γ : CellOver C.toTensorAssociator h.app h'.app f) :
    ∃ β : f ≅ f, SquareComm (cellSource (twistCell γ β) I I) (cellTarget (twistCell γ β) I I)
      (h.monoidality I I).hom (h'.monoidality I I).hom := by
  have hT : Bicategory.IsEquivalence
      (C.assocApp a' I I ≫ h'.app (C.tensorObj I I) ≫ C.assocApp I I a') := by
    obtain ⟨e, he⟩ := h'.isEquivalence (C.tensorObj I I)
    have h₁ (x y z : M) : Bicategory.IsEquivalence (C.assocApp x y z) :=
      ⟨C.assocInvApp x y z, ⟨C.assocUnitIso x y z⟩, ⟨C.assocCounitIso x y z⟩⟩
    have h₂ : Bicategory.IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    rw [he] at h₂
    exact IsEquivalence.comp (h₁ _ _ _) (IsEquivalence.comp h₂ (h₁ _ _ _))
  obtain ⟨ω, hω⟩ := exists_map₂_whiskerRight_eq hr hT
    (whiskerLeftIso (C.tensorHom (C.tensorHom f (𝟙 I)) (𝟙 I)) (h'.monoidality I I) ≪≫
      cellTarget γ I I ≪≫ (cellSource γ I I ≪≫ whiskerRightIso (h.monoidality I I)
        (C.tensorHom (𝟙 I) (C.tensorHom (𝟙 I) f))).symm)
  obtain ⟨β, hβ⟩ := exists_conjugate (γ := γ) hl ω.symm
  refine ⟨β, ?_⟩
  have hs := (C.assocNat_legsComm β.hom (𝟙 (𝟙 I)) (𝟙 (𝟙 I))).pasteNat
    ((legsComm_cellAtTensor_of_related (related_twistCell (γ := γ) β (C.tensorObj I I))).pasteNat
      (C.assocNat_legsComm (𝟙 (𝟙 I)) (𝟙 (𝟙 I)) (𝟙 f)))
  have hβ' : Related (twistCell γ β) γ I (β.hom ≫ ω.inv) β.hom := by
    simpa using (related_twistCell (γ := γ) β I).comp hβ
  have ht := LegsComm.pasteNat (C.tensorNat_legs hβ' (LegsComm.idNat (𝟙 (𝟙 I))))
    (LegsComm.pasteNat (C.assocNat_legsComm (𝟙 (𝟙 I)) β.hom (𝟙 (𝟙 I)))
      (C.tensorNat_legs (LegsComm.idNat (𝟙 (𝟙 I))) (related_twistCell (γ := γ) β I)))
  have e₀ : C.tensor.map₂ (𝟙 (𝟙 I) ×ₘ 𝟙 f) = 𝟙 (C.tensorHom (𝟙 I) f) := C.tensor.map₂_id _
  have e : C.tensor.map₂ (𝟙 (𝟙 I) ×ₘ C.tensor.map₂ (𝟙 (𝟙 I) ×ₘ 𝟙 f)) =
      𝟙 (C.tensorHom (𝟙 I) (C.tensorHom (𝟙 I) f)) := by
    rw [e₀]
    exact C.tensor.map₂_id _
  refine squareComm_of_whiskerRight_eq ((congrArg (LegsComm _ _ _) e).mp hs)
    ((congrArg (LegsComm _ _ _) e).mp ht) hω ?_
  have hω' : rightMap₂ (S := C.toTensorAssociator) (β.hom ≫ ω.inv) I ≫ rightMap₂ ω.hom I =
      rightMap₂ β.hom I := by
    rw [← rightMap₂_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (rightMap₂_comp (S := C.toTensorAssociator) _ _ I).symm.trans (congrArg (rightMap₂ · I) hω')

end Twist

/-- **A 1-morphism of the centre from one cell.** Over a 2-category generated by the unit, a
1-morphism between half-braided objects is a 1-morphism of the centre as soon as it has, at the
unit, a cell that is natural for the endomorphisms of the unit. -/
theorem exists_hom_of_unit_cell (r : ∀ x : M, PointRetraction C.tensorUnit.unit x)
    (h : TwoHalfBraiding C a) (h' : TwoHalfBraiding C a') (f : a ⟶ a')
    (γ : C.tensorHom f (𝟙 C.tensorUnit.unit) ≫ h'.app C.tensorUnit.unit ≅
      h.app C.tensorUnit.unit ≫ C.tensorHom (𝟙 C.tensorUnit.unit) f)
    (hγ : ∀ g : C.tensorUnit.unit ⟶ C.tensorUnit.unit, C.tensorHom (𝟙 a) g ◁ γ.hom ≫
        (pasteNat (h.squares g) (C.tensorInterchange g f)).hom =
      (pasteNat (C.tensorInterchange f g).symm (h'.squares g)).hom ≫
        γ.hom ▷ C.tensorHom g (𝟙 a')) :
    ∃ F : TwoHalfBraiding.Hom h h', F.hom = f := by
  have hid (b c : M) : ((Pseudofunctor.id M).mapFunctor b c).IsEquivalence :=
    inferInstanceAs (𝟭 (b ⟶ c)).IsEquivalence
  obtain ⟨δ, hδ⟩ := exists_cellNatural r γ hγ
  obtain ⟨β, hβ⟩ := exists_squareComm_twistCell
    (FurtherTheory.isEquivalence_mapFunctor_of_equivalence C.tensorUnit.leftUnitor a a')
    (fun b c =>
      FurtherTheory.isEquivalence_mapFunctor_of_equivalence C.tensorUnit.rightUnitor b c) δ
  exact ⟨⟨f, twistCell δ β, cellNatural_twistCell hδ β,
    cellMonoidal_of_unit r (cellNatural_twistCell hδ β) hβ⟩, rfl⟩

end FurtherProofs.EmergentFermions

end
