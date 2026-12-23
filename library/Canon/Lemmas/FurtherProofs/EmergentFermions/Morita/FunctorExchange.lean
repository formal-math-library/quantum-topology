/-
The exchange of a module 2-functor over the endofunctors with an endofunctor.
-/
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.Bicategory.OverTransformation
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationModule

/-!
# The exchange of a module 2-functor with the endofunctors

Let `Y` be an endofunctor of a module 2-category `M` that is a module 2-functor over the evaluation
action of the endofunctors of `M`. Its comparison has components `G (Y m) ⟶ Y (G m)` for the
endofunctors `G`. They are natural in the object `m`, so that they form a transformation, and
natural in `G`. The naturality in both variables together is pasted from these two.

* `FurtherProofs.EmergentFermions.exchange`: the transformation of an endofunctor.
* `FurtherProofs.EmergentFermions.exchangeSquare`: the naturality in the endofunctor, with its
  laws.
* `FurtherProofs.EmergentFermions.χNat_eq_compOver`: the naturality in both variables.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_compOver_iff overCell_idOver_iff
  overCell_naturality_comp overCell_naturality_id)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Over

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}
  {z w x : E} {X Y Z : D} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}

/-- A cell over a cell, read along isomorphisms that lie over isomorphisms. -/
theorem overCell_of_reads {u u₂ v v₂ : z ⟶ w} {p p₂ q q₂ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p}
    {m : v ≫ e' ≅ e ≫ F.map q} {n₂ : u₂ ≫ e' ≅ e ≫ F.map p₂} {m₂ : v₂ ≫ e' ≅ e ≫ F.map q₂}
    {s : u ⟶ v} {s' : p ⟶ q} {t : u₂ ⟶ v₂} {t' : p₂ ⟶ q₂} {r : u ≅ u₂} {r' : p ≅ p₂}
    {d : v ≅ v₂} {d' : q ≅ q₂} (h : F.OverCell n m s s') (hn : F.OverCell n n₂ r.hom r'.hom)
    (hm : F.OverCell m m₂ d.hom d'.hom) (hs : Reads s r d t) (hs' : Reads s' r' d' t') :
    F.OverCell n₂ m₂ t t' :=
  ((OverCell.inv hn).comp (h.comp hm)).of_eq ((Iso.inv_comp_eq _).2 hs)
    (congrArg F.map₂ ((Iso.inv_comp_eq _).2 hs'))

/-- Composites of cells lie over composites. -/
theorem overCell_readComp {u u' : z ⟶ w} {v v' : w ⟶ x} {p p' : X ⟶ Y} {q q' : Y ⟶ Z}
    {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'} {m : v ≫ e'' ≅ e' ≫ F.map q}
    {m' : v' ≫ e'' ≅ e' ≫ F.map q'} {t : u ≅ u'} {s : p ≅ p'} {t' : v ≅ v'} {s' : q ≅ q'}
    (h : F.OverCell n n' t.hom s.hom) (h' : F.OverCell m m' t'.hom s'.hom) :
    F.OverCell (F.compOver n m) (F.compOver n' m') (readComp t t').hom (readComp s s').hom :=
  (h.whiskerRight m).comp (h'.whiskerLeft n')

/-- Squares that lie over one another by identities are equal. -/
theorem eq_of_overCell {u : z ⟶ w} {p : X ⟶ Y} {n n' : u ≫ e' ≅ e ≫ F.map p}
    (h : F.OverCell n n' (𝟙 u) (𝟙 p)) : n = n' := by
  refine Iso.ext ?_
  have h' := h.symm
  simpa using h'

end Over

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]
  {F F' : D ⥤ᵖ E} {a b c : D} {d : E}

/-- A 2-morphism next to an identity. -/
theorem core_besideId {p p' : a ⟶ b} (η : p ⟶ p') :
    Reads (η ▷ 𝟙 b ≫ p' ◁ 𝟙 (𝟙 b)) (ρ_ p) (ρ_ p') η := by
  simp [Reads]

/-- A unit constraint next to an identity. -/
theorem core_besideId_id {p p' q : a ⟶ b} (η : p ⟶ p') (θ : p' ⟶ q) :
    Reads ((η ▷ 𝟙 b ≫ p' ◁ 𝟙 (𝟙 b)) ≫ (ρ_ p').hom ≫ θ) (ρ_ p) (Iso.refl q) (η ≫ θ) := by
  simp [Reads]

/-- Merging two identities. -/
theorem core_besideId_merge {p : a ⟶ b} {η : p ⟶ p} (h : η = 𝟙 p) :
    (η ▷ (𝟙 b ≫ 𝟙 b) ≫ p ◁ (λ_ (𝟙 b)).hom) ≫ (ρ_ p).hom =
      (whiskerLeftIso p (λ_ (𝟙 b)) ≪≫ ρ_ p).hom := by
  subst h
  simp

/-- A comparison of composites that exchanges the middle factors `F y` and `g'` along a square. -/
abbrev middleComp {x : a ⟶ b} {y : b ⟶ c} {g : F.obj b ⟶ F'.obj b} {g' : F.obj c ⟶ F'.obj c}
    (ν : F.map y ≫ g' ≅ g ≫ F'.map y) (ψ : F'.obj c ⟶ d) :
    F.map (x ≫ y) ≫ g' ≫ ψ ≅ (F.map x ≫ g) ≫ F'.map y ≫ ψ :=
  whiskerRightIso (F.mapComp x y) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ν _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm

/-- The comparison of composites next to identities. -/
theorem core_besideId_comp {x : a ⟶ b} {y : b ⟶ c} {z : a ⟶ c} (μ : z ≅ x ≫ y) :
    Reads ((F.map₂ μ.hom ▷ (𝟙 (F.obj c) ≫ 𝟙 _) ≫ F.map (x ≫ y) ◁ 𝟙 _) ≫
        (middleComp (F := F) (F' := F) (x := x) (ρ_ (F.map y) ≪≫ (λ_ _).symm) (𝟙 (F.obj c))).hom)
      (whiskerLeftIso _ (λ_ (𝟙 _)) ≪≫ ρ_ _) (readComp (ρ_ (F.map x)) (ρ_ (F.map y)))
      (F.map₂ μ.hom ≫ (F.mapComp x y).hom) := by
  simp only [Reads, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  bicategory

/-- The value at a trivialised 1-morphism may be dropped. -/
abbrev dropUnit {y : a ⟶ a} (i : y ≅ 𝟙 a) (ψ : F.obj a ⟶ d) : F.map y ≫ ψ ≅ ψ :=
  whiskerRightIso (F.map₂Iso i ≪≫ F.mapId a) ψ ≪≫ λ_ ψ

/-- Dropping a unit is natural. -/
theorem core_dropUnit_map₂ {y : a ⟶ a} (i : y ≅ 𝟙 a) {η : y ⟶ y} (h : η = 𝟙 y)
    {ψ ψ' : F.obj a ⟶ d} (δ : ψ ⟶ ψ') :
    Reads (F.map₂ η ▷ ψ ≫ F.map y ◁ δ) (dropUnit i ψ) (dropUnit i ψ') δ := by
  subst h
  simp [Reads, whisker_exchange_assoc]

/-- Dropping a unit next to an identity. -/
theorem core_dropUnit_id {y : a ⟶ a} (i : y ≅ 𝟙 a) :
    Reads ((F.map₂ i.hom ▷ 𝟙 (F.obj a) ≫ F.map (𝟙 a) ◁ 𝟙 (𝟙 _)) ≫ (ρ_ _).hom ≫ (F.mapId a).hom)
      (dropUnit i (𝟙 (F.obj a))) (Iso.refl _) (𝟙 _) := by
  simp [Reads, unitors_equal]

/-- The naturality of a transformation at a trivialised 1-morphism. -/
theorem core_naturality_trivial (t : F ⟶ F') {y : a ⟶ a} (i : y ≅ 𝟙 a) :
    (t.naturality y).hom ≫ t.app a ◁ (F'.map₂ i.hom ≫ (F'.mapId a).hom) =
      (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ t.app a ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [Bicategory.whiskerLeft_comp, ← t.naturality_naturality_assoc, t.naturality_id]
  simp

/-- Dropping both factors of a composite of units. -/
theorem core_dropUnit_comp (t : F ⟶ F') {y z : a ⟶ a} (i : y ≅ 𝟙 a) (μ : z ≅ y ≫ y)
    (j : z ≅ y) (h : μ.hom ≫ y ◁ i.hom ≫ (ρ_ y).hom = j.hom) (ψ : F'.obj a ⟶ d) :
    Reads ((F.map₂ μ.hom ▷ (t.app a ≫ ψ) ≫ F.map (y ≫ y) ◁ 𝟙 _) ≫
        (middleComp (x := y) (t.naturality y) ψ).hom)
      (readComp (F.map₂Iso j) (Iso.refl _) ≪≫ dropUnit i (t.app a ≫ ψ))
      (readComp (dropUnit i (t.app a)) (dropUnit i ψ)) (𝟙 _) := by
  have e : (F.mapComp y y).hom ≫ F.map y ◁ (F.map₂ i.hom ≫ (F.mapId a).hom) ≫ (ρ_ _).hom =
      F.map₂ (y ◁ i.hom ≫ (ρ_ y).hom) := by
    simp [Pseudofunctor.map₂_whisker_left]
  simp only [Reads, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, ← h]
  calc
    _ = 𝟙 _ ⊗≫ (F.map₂ μ.hom ≫ (F.mapComp y y).hom) ▷ (t.app a ≫ ψ) ⊗≫
        F.map y ◁ (t.naturality y).hom ▷ ψ ⊗≫
          ((F.map₂ i.hom ≫ (F.mapId a).hom) ▷ (t.app a ≫ F'.map y ≫ ψ) ≫
            𝟙 _ ◁ (t.app a ◁ (F'.map₂ i.hom ≫ (F'.mapId a).hom) ▷ ψ)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (F.map₂ μ.hom ≫ (F.mapComp y y).hom) ▷ (t.app a ≫ ψ) ⊗≫
        F.map y ◁ ((t.naturality y).hom ≫ t.app a ◁ (F'.map₂ i.hom ≫ (F'.mapId a).hom)) ▷ ψ ⊗≫
          (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ (t.app a ≫ ψ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (F.map₂ μ.hom ≫ (F.mapComp y y).hom ≫
          F.map y ◁ (F.map₂ i.hom ≫ (F.mapId a).hom) ≫ (ρ_ _).hom) ▷ (t.app a ≫ ψ) ⊗≫
          (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ (t.app a ≫ ψ) ⊗≫ 𝟙 _ := by
      rw [core_naturality_trivial]
      bicategory
    _ = _ := by
      rw [e]
      simp only [PrelaxFunctor.map₂_comp]
      bicategory

/-- Dropping the second factor of a composite. -/
theorem core_dropUnit_right {x z : a ⟶ b} {y : b ⟶ b} (i : y ≅ 𝟙 b) (μ : z ≅ x ≫ y)
    (j : z ≅ x) (h : μ.hom ≫ x ◁ i.hom ≫ (ρ_ x).hom = j.hom) (ψ : F.obj b ⟶ d) :
    Reads ((F.map₂ μ.hom ▷ (𝟙 _ ≫ ψ) ≫ F.map (x ≫ y) ◁ 𝟙 _) ≫
        (middleComp (F := F) (F' := F) (x := x) (ρ_ (F.map y) ≪≫ (λ_ _).symm) ψ).hom)
      (readComp (F.map₂Iso j) (λ_ ψ)) (readComp (ρ_ (F.map x)) (dropUnit i ψ)) (𝟙 _) := by
  have e : (F.mapComp x y).hom ≫ F.map x ◁ (F.map₂ i.hom ≫ (F.mapId b).hom) ≫ (ρ_ _).hom =
      F.map₂ (x ◁ i.hom ≫ (ρ_ x).hom) := by
    simp [Pseudofunctor.map₂_whisker_left]
  simp only [Reads, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, ← h]
  calc
    _ = 𝟙 _ ⊗≫ (F.map₂ μ.hom ≫ (F.mapComp x y).hom ≫
          F.map x ◁ (F.map₂ i.hom ≫ (F.mapId b).hom) ≫ (ρ_ _).hom) ▷ ψ := by bicategory
    _ = _ := by
      rw [e]
      simp only [PrelaxFunctor.map₂_comp]
      bicategory

/-- Dropping the first factor of a composite. -/
theorem core_dropUnit_left (t : F ⟶ F') {x z : a ⟶ b} {y : a ⟶ a} (i : y ≅ 𝟙 a) (μ : z ≅ y ≫ x)
    (j : z ≅ x) (h : μ.hom ≫ i.hom ▷ x ≫ (λ_ x).hom = j.hom) :
    Reads ((F.map₂ μ.hom ▷ (t.app b ≫ 𝟙 _) ≫ F.map (y ≫ x) ◁ 𝟙 _) ≫
        (middleComp (x := y) (t.naturality x) (𝟙 (F'.obj b))).hom)
      (readComp (F.map₂Iso j) (ρ_ (t.app b)))
      (readComp (dropUnit i (t.app a)) (ρ_ (F'.map x))) (t.naturality x).hom := by
  have e : (F.mapComp y x).hom ≫ (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ F.map x ≫ (λ_ _).hom =
      F.map₂ (i.hom ▷ x ≫ (λ_ x).hom) := by
    simp [Pseudofunctor.map₂_whisker_right]
  simp only [Reads, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, ← h]
  calc
    _ = 𝟙 _ ⊗≫ (F.map₂ μ.hom ≫ (F.mapComp y x).hom) ▷ t.app b ⊗≫
          (F.map y ◁ (t.naturality x).hom ≫ (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ _) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (F.map₂ μ.hom ≫ (F.mapComp y x).hom ≫
          (F.map₂ i.hom ≫ (F.mapId a).hom) ▷ F.map x ≫ (λ_ _).hom) ▷ t.app b ⊗≫
            (t.naturality x).hom := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [e]
      simp only [PrelaxFunctor.map₂_comp]
      bicategory

/-- An identity next to an identity. -/
theorem core_refl_comp {p : a ⟶ b} {ψ : F.obj b ⟶ d} {r : F.obj a ⟶ d} (t : F.map p ≫ ψ ⟶ r) :
    (F.map₂ (Iso.refl p).hom ▷ ψ ≫ F.map p ◁ 𝟙 ψ) ≫ t = t := by
  simp

end Plain

open HigherFusion.LinearModuleEnd (cellApp)
open FarTopology.Fusion.OppEnd (core_legsConj)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) {G G' G'' : LinearModuleEnd k A}

section Comparison

/-- The naturality of the comparison is compatible with 2-morphisms. -/
theorem overCell_χNat_map₂ {θ θ' : G ⟶ G'} (δ : θ ⟶ θ') {m m' : M} {x x' : m ⟶ m'} (η : x ⟶ x') :
    Y.toPseudofunctor.OverCell (Y.χNat θ x) (Y.χNat θ' x')
      (G.1.map₂ (Y.map₂ η) ▷ θ.hom.trans.app (Y.obj m') ≫
        G.1.map (Y.map x') ◁ cellApp k A δ (Y.obj m'))
      (G.1.map₂ η ▷ θ.hom.trans.app m' ≫ G.1.map x' ◁ cellApp k A δ m') :=
  Y.χ.naturality_naturality (f := θ ×ₘ x) (g := θ' ×ₘ x') (δ ×ₘ η)

/-- The naturality of the comparison at identities. -/
theorem overCell_χNat_id (G : LinearModuleEnd k A) (m : M) :
    Y.toPseudofunctor.OverCell (Y.χNat (𝟙 G) (𝟙 m)) (Y.toPseudofunctor.idOver (Y.χApp G m))
      ((G.1.map₂ (Y.mapId m).hom ▷ 𝟙 _ ≫ G.1.map (𝟙 _) ◁ 𝟙 (𝟙 _)) ≫ (ρ_ _).hom ≫ (G.1.mapId _).hom)
      ((ρ_ _).hom ≫ (G.1.mapId m).hom) :=
  overCell_naturality_id (F := Y.toPseudofunctor) (Q := (evalModule k A).act) Y.χ (G, m)

/-- The naturality of the comparison at composites. -/
theorem overCell_χNat_comp (θ : G ⟶ G') (θ' : G' ⟶ G'') {m m' m'' : M} (x : m ⟶ m')
    (x' : m' ⟶ m'') :
    Y.toPseudofunctor.OverCell (Y.χNat (θ ≫ θ') (x ≫ x'))
      (Y.toPseudofunctor.compOver (Y.χNat θ x) (Y.χNat θ' x'))
      ((G.1.map₂ (Y.mapComp x x').hom ▷ (θ.hom.trans.app _ ≫ θ'.hom.trans.app _) ≫
            G.1.map (Y.map x ≫ Y.map x') ◁ 𝟙 _) ≫
          (middleComp (F := G.1.toPseudofunctor) (x := Y.map x)
            (θ.hom.trans.naturality (Y.map x')) (θ'.hom.trans.app _)).hom)
      (middleComp (F := G.1.toPseudofunctor) (x := x) (θ.hom.trans.naturality x')
        (θ'.hom.trans.app _)).hom :=
  overCell_naturality_comp (F := Y.toPseudofunctor) (Q := (evalModule k A).act) Y.χ
    (θ ×ₘ x) (θ' ×ₘ x')

end Comparison

section Objects

variable (G) {m m' m'' : M}

/-- The exchange with an endofunctor is natural in the object. -/
def exchangeNat (x : m ⟶ m') :
    G.1.map (Y.map x) ≫ Y.χApp G m' ≅ Y.χApp G m ≫ Y.map (G.1.map x) :=
  whiskerRightIso (ρ_ _).symm _ ≪≫ Y.χNat (𝟙 G) x ≪≫ whiskerLeftIso _ (Y.map₂Iso (ρ_ _))

/-- The naturality of the comparison next to an identity. -/
theorem overCell_exchangeNat (x : m ⟶ m') :
    Y.toPseudofunctor.OverCell (Y.χNat (𝟙 G) x) (exchangeNat Y G x) (ρ_ _).hom (ρ_ _).hom :=
  core_legsConj (ρ_ _) (Y.map₂Iso (ρ_ _)) _

/-- The naturality in the object is compatible with 2-morphisms. -/
theorem exchangeNat_map₂ {x x' : m ⟶ m'} (η : x ⟶ x') :
    Y.toPseudofunctor.OverCell (exchangeNat Y G x) (exchangeNat Y G x') (G.1.map₂ (Y.map₂ η))
      (G.1.map₂ η) :=
  overCell_of_reads (F := Y.toPseudofunctor) (overCell_χNat_map₂ Y (𝟙 (𝟙 G)) η)
    (overCell_exchangeNat Y G x) (overCell_exchangeNat Y G x')
    (core_besideId (D := M) (G.1.map₂ (Y.map₂ η))) (core_besideId (D := M) (G.1.map₂ η))

/-- The naturality in the object at an identity. -/
theorem exchangeNat_id (m : M) :
    Y.toPseudofunctor.OverCell (exchangeNat Y G (𝟙 m)) (Y.toPseudofunctor.idOver (Y.χApp G m))
      (G.1.map₂ (Y.mapId m).hom ≫ (G.1.mapId _).hom) (G.1.mapId m).hom :=
  overCell_of_reads (F := Y.toPseudofunctor) (d := Iso.refl _) (d' := Iso.refl _)
    (overCell_χNat_id Y G m) (overCell_exchangeNat Y G (𝟙 m)) (OverCell.refl _)
    (core_besideId_id (D := M) _ _) (Category.comp_id _)

/-- The naturality in the object at a composite. -/
theorem exchangeNat_comp (x : m ⟶ m') (x' : m' ⟶ m'') :
    Y.toPseudofunctor.OverCell (exchangeNat Y G (x ≫ x'))
      (Y.toPseudofunctor.compOver (exchangeNat Y G x) (exchangeNat Y G x'))
      (G.1.map₂ (Y.mapComp x x').hom ≫ (G.1.mapComp _ _).hom) (G.1.mapComp x x').hom := by
  have h := core_besideId_comp (F := G.1.toPseudofunctor) (Iso.refl (x ≫ x'))
  rw [core_refl_comp, Iso.refl_hom, PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact overCell_of_reads (F := Y.toPseudofunctor) (overCell_χNat_comp Y (𝟙 G) (𝟙 G) x x')
    (((overCell_χNat_map₂ Y (λ_ (𝟙 G)).hom (𝟙 (x ≫ x'))).comp
      (overCell_exchangeNat Y G (x ≫ x'))).of_eq (core_besideId_merge (D := M) (by simp))
        (congrArg Y.map₂ (core_besideId_merge (D := M) (by simp))))
    (overCell_readComp (F := Y.toPseudofunctor) (overCell_exchangeNat Y G x)
      (overCell_exchangeNat Y G x'))
    (core_besideId_comp (F := G.1.toPseudofunctor) (Y.mapComp x x')) h

/-- **The exchange of a module 2-functor over the endofunctors with an endofunctor.** -/
def exchange : Y.toPseudofunctor.comp G.1.toPseudofunctor ⟶
    G.1.toPseudofunctor.comp Y.toPseudofunctor where
  app m := Y.χApp G m
  naturality x := exchangeNat Y G x
  naturality_naturality η := exchangeNat_map₂ Y G η
  naturality_id m := overCell_idOver_iff.1 (exchangeNat_id Y G m)
  naturality_comp x x' := overCell_compOver_iff.1 (exchangeNat_comp Y G x x')

end Objects

section Endofunctors

/-- The exchange is natural in the endofunctor. -/
def exchangeSquare (θ : G ⟶ G') (m : M) :
    θ.hom.trans.app (Y.obj m) ≫ Y.χApp G' m ≅ Y.χApp G m ≫ Y.map (θ.hom.trans.app m) :=
  whiskerRightIso (dropUnit (F := G.1.toPseudofunctor) (Y.mapId m)
      (θ.hom.trans.app (Y.obj m))).symm _ ≪≫
    Y.χNat θ (𝟙 m) ≪≫ whiskerLeftIso _ (Y.map₂Iso
      (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)))

/-- The naturality of the comparison at the identity of an object. -/
theorem overCell_exchangeSquare (θ : G ⟶ G') (m : M) :
    Y.toPseudofunctor.OverCell (Y.χNat θ (𝟙 m)) (exchangeSquare Y θ m)
      (dropUnit (F := G.1.toPseudofunctor) (Y.mapId m) (θ.hom.trans.app (Y.obj m))).hom
      (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)).hom :=
  core_legsConj _ (Y.map₂Iso _) _

/-- The naturality in the endofunctor is compatible with 2-morphisms. -/
theorem exchangeSquare_map₂ {θ θ' : G ⟶ G'} (δ : θ ⟶ θ') (m : M) :
    Y.toPseudofunctor.OverCell (exchangeSquare Y θ m) (exchangeSquare Y θ' m)
      (cellApp k A δ (Y.obj m)) (cellApp k A δ m) :=
  overCell_of_reads (F := Y.toPseudofunctor) (overCell_χNat_map₂ Y δ (𝟙 (𝟙 m)))
    (overCell_exchangeSquare Y θ m) (overCell_exchangeSquare Y θ' m)
    (core_dropUnit_map₂ (F := G.1.toPseudofunctor) (Y.mapId m) (by simp) _)
    (core_dropUnit_map₂ (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) rfl _)

/-- The naturality in the endofunctor at an identity. -/
theorem exchangeSquare_id (G : LinearModuleEnd k A) (m : M) :
    exchangeSquare Y (𝟙 G) m = Y.toPseudofunctor.idOver (Y.χApp G m) := by
  have h := core_dropUnit_id (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m))
  rw [core_refl_comp] at h
  exact eq_of_overCell (F := Y.toPseudofunctor) (overCell_of_reads (F := Y.toPseudofunctor)
    (d := Iso.refl _) (d' := Iso.refl _) (overCell_χNat_id Y G m)
    (overCell_exchangeSquare Y (𝟙 G) m) (OverCell.refl _)
    (core_dropUnit_id (F := G.1.toPseudofunctor) (Y.mapId m)) h)

/-- The naturality in the endofunctor at a composite. -/
theorem exchangeSquare_comp (θ : G ⟶ G') (θ' : G' ⟶ G'') (m : M) :
    exchangeSquare Y (θ ≫ θ') m =
      Y.toPseudofunctor.compOver (exchangeSquare Y θ m) (exchangeSquare Y θ' m) := by
  have h₁ : Y.toPseudofunctor.OverCell (Y.χNat (θ ≫ θ') (𝟙 m ≫ 𝟙 m))
      (exchangeSquare Y (θ ≫ θ') m)
      (readComp (G.1.map₂Iso (Y.map₂Iso (λ_ (𝟙 m)))) (Iso.refl ((θ ≫ θ').hom.trans.app (Y.obj m)))
        ≪≫ dropUnit (F := G.1.toPseudofunctor) (Y.mapId m)
          ((θ ≫ θ').hom.trans.app (Y.obj m))).hom
      (readComp (G.1.map₂Iso (λ_ (𝟙 m))) (Iso.refl ((θ ≫ θ').hom.trans.app m)) ≪≫
        dropUnit (F := G.1.toPseudofunctor) (Iso.refl _) ((θ ≫ θ').hom.trans.app m)).hom :=
    OverCell.comp (overCell_χNat_map₂ Y (𝟙 (θ ≫ θ')) (λ_ (𝟙 m)).hom)
      (overCell_exchangeSquare Y (θ ≫ θ') m)
  have h := core_dropUnit_comp (F := G.1.toPseudofunctor) θ.hom.trans (Iso.refl (𝟙 m))
    (Iso.refl (𝟙 m ≫ 𝟙 m)) (λ_ (𝟙 m)) (by simp [unitors_equal]) (θ'.hom.trans.app m)
  rw [core_refl_comp] at h
  exact eq_of_overCell (F := Y.toPseudofunctor) (overCell_of_reads (F := Y.toPseudofunctor)
    (overCell_χNat_comp Y θ θ' (𝟙 m) (𝟙 m)) h₁
    (overCell_readComp (F := Y.toPseudofunctor) (overCell_exchangeSquare Y θ m)
      (overCell_exchangeSquare Y θ' m))
    (core_dropUnit_comp (F := G.1.toPseudofunctor) θ.hom.trans (Y.mapId m)
      (Y.mapComp (𝟙 m) (𝟙 m)) (Y.map₂Iso (λ_ (𝟙 m))) (by simp [unitors_equal])
      (θ'.hom.trans.app (Y.obj m))) h)

variable {m m' : M}

/-- The naturality of the comparison is that in the object followed by that in the endofunctor. -/
theorem χNat_eq_compOver (θ : G ⟶ G') (x : m ⟶ m') :
    Y.χNat θ x = Y.toPseudofunctor.compOver (exchangeNat Y G x) (exchangeSquare Y θ m') := by
  have h₁ : Y.toPseudofunctor.OverCell (Y.χNat (𝟙 G ≫ θ) (x ≫ 𝟙 m')) (Y.χNat θ x)
      (readComp (G.1.map₂Iso (Y.map₂Iso (ρ_ x))) (λ_ (θ.hom.trans.app (Y.obj m')))).hom
      (readComp (G.1.map₂Iso (ρ_ x)) (λ_ (θ.hom.trans.app m'))).hom :=
    overCell_χNat_map₂ Y (λ_ θ).hom (ρ_ x).hom
  have h := core_dropUnit_right (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m'))
    (Iso.refl (x ≫ 𝟙 m')) (ρ_ x) (by simp) (θ.hom.trans.app m')
  rw [core_refl_comp] at h
  exact eq_of_overCell (F := Y.toPseudofunctor) (overCell_of_reads (F := Y.toPseudofunctor)
    (overCell_χNat_comp Y (𝟙 G) θ x (𝟙 m')) h₁
    (overCell_readComp (F := Y.toPseudofunctor) (overCell_exchangeNat Y G x)
      (overCell_exchangeSquare Y θ m'))
    (core_dropUnit_right (F := G.1.toPseudofunctor) (Y.mapId m') (Y.mapComp x (𝟙 m'))
      (Y.map₂Iso (ρ_ x)) (by simp) (θ.hom.trans.app (Y.obj m'))) h)

/-- The naturality in the endofunctor is natural in the object. -/
theorem exchangeSquare_naturality (θ : G ⟶ G') (x : m ⟶ m') :
    Y.toPseudofunctor.OverCell
      (Y.toPseudofunctor.compOver (exchangeNat Y G x) (exchangeSquare Y θ m'))
      (Y.toPseudofunctor.compOver (exchangeSquare Y θ m) (exchangeNat Y G' x))
      (θ.hom.trans.naturality (Y.map x)).hom (θ.hom.trans.naturality x).hom := by
  rw [← χNat_eq_compOver]
  have h₁ : Y.toPseudofunctor.OverCell (Y.χNat (θ ≫ 𝟙 G') (𝟙 m ≫ x)) (Y.χNat θ x)
      (readComp (G.1.map₂Iso (Y.map₂Iso (λ_ x))) (ρ_ (θ.hom.trans.app (Y.obj m')))).hom
      (readComp (G.1.map₂Iso (λ_ x)) (ρ_ (θ.hom.trans.app m'))).hom :=
    overCell_χNat_map₂ Y (ρ_ θ).hom (λ_ x).hom
  have h := core_dropUnit_left (F := G.1.toPseudofunctor) θ.hom.trans (Iso.refl (𝟙 m))
    (Iso.refl (𝟙 m ≫ x)) (λ_ x) (by simp)
  rw [core_refl_comp] at h
  exact overCell_of_reads (F := Y.toPseudofunctor) (overCell_χNat_comp Y θ (𝟙 G') (𝟙 m) x) h₁
    (overCell_readComp (F := Y.toPseudofunctor) (overCell_exchangeSquare Y θ m)
      (overCell_exchangeNat Y G' x))
    (core_dropUnit_left (F := G.1.toPseudofunctor) θ.hom.trans (Y.mapId m) (Y.mapComp (𝟙 m) x)
      (Y.map₂Iso (λ_ x)) (by simp)) h

end Endofunctors

end FurtherProofs.EmergentFermions

end
