/-
The idempotent cutting out the compatible part of a 1-morphism between augmented objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.Carries
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive

/-!
# Cutting out the compatible part

Let `a` be a monad on the unit of a monoidal bicategory with a Casimir element `c₀`. Every
1-morphism `f : m.obj ⟶ n.obj` between augmented objects has an idempotent `cut m n f`, natural in
`f`, trivial on compatible 1-morphisms, commuting with composition by compatible 1-morphisms on
either side and with the action of the monoidal bicategory.

## Main definitions and results

* `HigherFusion.Reduction.endCasimir`: the Casimir element at an object.
* `HigherFusion.Reduction.cut`: the idempotent, with `cut_idem`, `cut_natural`, `cut_of_mem`,
  `cut_comp_left`, `cut_comp_right`, `cut_tensorHom`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

/-- The projection after moving source and target. -/
theorem projection_conjSquare₂ {D : Type u} [Bicategory.{w, v} D] {X Y : D} {tX tX' : X ⟶ X}
    {tY tY' : Y ⟶ Y} {εX : tX ⟶ 𝟙 X} {εY : tY ⟶ 𝟙 Y} (φX : tX ≅ tX') (φY : tY ≅ tY')
    {F : X ⟶ Y} (σ : F ≫ tY ≅ tX ≫ F) (c : 𝟙 Y ⟶ tY ≫ tY) :
    projection (conjSquare φX φY σ) (φX.inv ≫ εX) (φY.inv ≫ εY)
        (c ≫ φY.hom ▷ tY ≫ tY' ◁ φY.hom) =
      projection σ εX εY c := by
  have hl : leftAct (conjSquare φX φY σ) (φX.inv ≫ εX) = F ◁ φY.inv ≫ leftAct σ εX := by
    simp [leftAct, conjSquare]
  unfold projection
  rw [hl]
  generalize leftAct σ εX = y
  calc _ = 𝟙 _ ⊗≫ F ◁ c ⊗≫ F ◁ φY.hom ▷ tY ⊗≫
        F ◁ (tY' ◁ φY.hom ≫ φY.inv ▷ tY') ⊗≫ (y ▷ tY' ≫ F ◁ φY.inv) ⊗≫
        F ◁ εY ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ c ⊗≫ F ◁ (φY.hom ≫ φY.inv) ▷ tY ⊗≫
        F ◁ tY ◁ (φY.hom ≫ φY.inv) ⊗≫ y ▷ tY ⊗≫ F ◁ εY ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (η := φY.inv), ← whisker_exchange (η := y)]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The composition constraint is natural in both 1-morphisms, forwards. -/
theorem mapComp_hom_natural {E : Type*} [Bicategory E] {D : Type*} [Bicategory D] (P : E ⥤ᵖ D)
    {A B C : E} {f f' : A ⟶ B} {g g' : B ⟶ C} (p : f ⟶ f') (q : g ⟶ g') :
    (P.mapComp f g).hom ≫ P.map₂ p ▷ P.map g ≫ P.map f' ◁ P.map₂ q =
      P.map₂ (p ▷ g ≫ f' ◁ q) ≫ (P.mapComp f' g').hom := by
  simp [P.map₂_whisker_left, P.map₂_whisker_right]

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M) {a : MC.tensorUnit.unit ⟶
  MC.tensorUnit.unit} (μ : a ≫ a ⟶ a) (η : 𝟙 MC.tensorUnit.unit ⟶ a)
  (c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a)

/-- The Casimir element of `𝟙 Y ⊗ a`. -/
def endCasimir (Y : M) :
    𝟙 (MC.tensorObj Y MC.tensorUnit.unit) ⟶ MC.tensorHom (𝟙 Y) a ≫ MC.tensorHom (𝟙 Y) a :=
  (MC.tensor.mapId (Y, MC.tensorUnit.unit)).inv ≫
    MC.tensor.map₂ (f := 𝟙 (Y, MC.tensorUnit.unit)) (g := (𝟙 Y ×ₘ a) ≫ (𝟙 Y ×ₘ a))
      ((λ_ (𝟙 Y)).inv ×ₘ c₀) ≫ (MC.tensor.mapComp (𝟙 Y ×ₘ a) (𝟙 Y ×ₘ a)).hom

variable {μ η c₀}

/-- It is a Casimir element. -/
theorem isCasimir_endCasimir (hc₀ : IsCasimir μ η c₀) (Y : M) :
    IsCasimir ((endMonad MC.toTensorAssociator μ η).mul Y)
      ((endMonad MC.toTensorAssociator μ η).one Y) (endCasimir MC c₀ Y) := by
  refine IsCasimir.map MC.tensor (t := (𝟙 Y ×ₘ a : (Y, MC.tensorUnit.unit) ⟶ _))
    (μ := ((λ_ (𝟙 Y)).hom ×ₘ μ)) (η := (𝟙 (𝟙 Y) ×ₘ η)) (c := ((λ_ (𝟙 Y)).inv ×ₘ c₀)) ⟨?_, ?_⟩
  · refine Prod.ext ?_ hc₀.comm
    simp [unitors_equal, unitors_inv_equal]
  · exact Prod.ext (Iso.inv_hom_id _) hc₀.mul

/-- The squares of the pointwise monad carry them. -/
theorem carries_endCasimir {X Y : M} (f : X ⟶ Y) :
    Carries ((endMonad MC.toTensorAssociator μ η).t.naturality f) (endCasimir MC c₀ X)
      (endCasimir MC c₀ Y) := by
  refine Carries.map MC.tensor (τ := prodSquare a f) ?_
  unfold Carries prodSquare
  refine Prod.ext ?_ ?_
  · simp [unitors_equal, unitors_inv_equal]
    bicategory
  · simp [unitors_inv_equal]

variable (c : M) (Y : M)

variable (c₀) in
/-- The Casimir element of the triple bracketed on the left. -/
def leftCasimir :
    𝟙 ((tensorLeftAssoc MC.tensor).obj ((c, Y), MC.tensorUnit.unit)) ⟶
      (tensorLeftAssoc MC.tensor).map (tripleEnd a c Y) ≫
        (tensorLeftAssoc MC.tensor).map (tripleEnd a c Y) :=
  ((tensorLeftAssoc MC.tensor).mapId ((c, Y), MC.tensorUnit.unit)).inv ≫
    (tensorLeftAssoc MC.tensor).map₂ (f := 𝟙 ((c, Y), MC.tensorUnit.unit))
      (g := tripleEnd a c Y ≫ tripleEnd a c Y) (((λ_ (𝟙 c)).inv ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ c₀) ≫
    ((tensorLeftAssoc MC.tensor).mapComp _ _).hom

variable (c₀) in
/-- The Casimir element of the triple bracketed on the right. -/
def rightCasimir :
    𝟙 ((tensorRightAssoc MC.tensor).obj ((c, Y), MC.tensorUnit.unit)) ⟶
      (tensorRightAssoc MC.tensor).map (tripleEnd a c Y) ≫
        (tensorRightAssoc MC.tensor).map (tripleEnd a c Y) :=
  (MC.tensor.mapId (c, MC.tensorObj Y MC.tensorUnit.unit)).inv ≫
    MC.tensor.map₂ (f := 𝟙 (c, MC.tensorObj Y MC.tensorUnit.unit))
      (g := (𝟙 c ×ₘ MC.tensorHom (𝟙 Y) a) ≫ (𝟙 c ×ₘ MC.tensorHom (𝟙 Y) a))
      ((λ_ (𝟙 c)).inv ×ₘ endCasimir MC c₀ Y) ≫
    (MC.tensor.mapComp _ _).hom

/-- The associator carries one triple element to the other. -/
theorem carries_assocSquare :
    Carries (assocSquare MC.toTensorAssociator a c Y) (leftCasimir MC c₀ c Y)
      (rightCasimir MC c₀ c Y) := by
  have h := carries_naturality MC.associator.hom (X := ((c, Y), MC.tensorUnit.unit))
    (b := tripleEnd a c Y)
    (((λ_ (𝟙 c)).inv ×ₘ (λ_ (𝟙 Y)).inv) ×ₘ c₀)
  refine Eq.mp (congrArg (Carries _ _) ?_) h
  unfold rightCasimir endCasimir
  rw [rightAssoc_mapId, rightAssoc_mapComp_hom]
  refine (map₂_inner_merge MC.tensor _ _ _ _ _).trans (congrArg (fun σ => _ ≫ σ ≫ _)
    (congrArg MC.tensor.map₂ ?_))
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _)) rfl

/-- Moved along the identity constraint the left element is that of `c ⊗ Y`. -/
theorem leftCasimir_conj :
    leftCasimir MC c₀ c Y ≫
        (leftTripleIso MC.toTensorAssociator a c Y).hom ▷
          (tensorLeftAssoc MC.tensor).map (tripleEnd a c Y) ≫
        MC.tensorHom (𝟙 (MC.tensorObj c Y)) a ◁
          (leftTripleIso MC.toTensorAssociator a c Y).hom =
      endCasimir MC c₀ (MC.tensorObj c Y) := by
  unfold leftCasimir endCasimir
  rw [leftAssoc_mapId, leftAssoc_mapComp_hom]
  have hμ := mapId_mul MC.tensor (c, Y)
  refine (congrArg (· ≫ _) (map₂_inner_merge MC.tensor _ _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (mapComp_hom_natural MC.tensor
    (f := (MC.tensor.map (𝟙 c ×ₘ 𝟙 Y) ×ₘ a :
      (MC.tensorObj c Y, MC.tensorUnit.unit) ⟶ (MC.tensorObj c Y, MC.tensorUnit.unit)))
    (f' := (𝟙 (MC.tensorObj c Y) ×ₘ a :
      (MC.tensorObj c Y, MC.tensorUnit.unit) ⟶ (MC.tensorObj c Y, MC.tensorUnit.unit)))
    (g := (MC.tensor.map (𝟙 c ×ₘ 𝟙 Y) ×ₘ a :
      (MC.tensorObj c Y, MC.tensorUnit.unit) ⟶ (MC.tensorObj c Y, MC.tensorUnit.unit)))
    (g' := (𝟙 (MC.tensorObj c Y) ×ₘ a :
      (MC.tensorObj c Y, MC.tensorUnit.unit) ⟶ (MC.tensorObj c Y, MC.tensorUnit.unit)))
    ((MC.tensor.mapId (c, Y)).hom ×ₘ 𝟙 a) ((MC.tensor.mapId (c, Y)).hom ×ₘ 𝟙 a))).trans ?_
  refine (MC.tensor.map₂_comp_assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (congrArg MC.tensor.map₂ ?_))
  refine Prod.ext ?_ ?_
  · change ((MC.tensor.mapId (c, Y)).inv ≫ MC.tensor.map₂ (λ_ (𝟙 (c, Y))).inv ≫
        (MC.tensor.mapComp (𝟙 (c, Y)) (𝟙 (c, Y))).hom) ≫
      (MC.tensor.mapId (c, Y)).hom ▷ MC.tensor.map (𝟙 (c, Y)) ≫
        𝟙 (MC.tensor.obj (c, Y)) ◁ (MC.tensor.mapId (c, Y)).hom =
      (λ_ (𝟙 (MC.tensor.obj (c, Y)))).inv
    rw [← cancel_mono (λ_ (𝟙 (MC.tensor.obj (c, Y)))).hom, Iso.inv_hom_id]
    simp only [Category.assoc]
    rw [← hμ]
    simp only [Iso.hom_inv_id_assoc, ← MC.tensor.map₂_comp_assoc, Iso.inv_hom_id]
    exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans
      (Category.id_comp _))).trans (Iso.inv_hom_id _)
  · change (𝟙 _ ≫ c₀ ≫ 𝟙 _) ≫ 𝟙 a ▷ a ≫ a ◁ 𝟙 a = c₀
    simp

variable {c Y}
variable (c₀) {m n p : (endMonad MC.toTensorAssociator μ η).Alg}

/-- The projection of a 1-morphism between augmented objects. -/
abbrev cutImage (m n : (endMonad MC.toTensorAssociator μ η).Alg) (f : m.obj ⟶ n.obj) :
    (partialObj MC.tensor MC.tensorUnit.unit).map f ⟶
      (partialObj MC.tensor MC.tensorUnit.unit).map f :=
  projection ((endMonad MC.toTensorAssociator μ η).t.naturality f) m.aug n.aug
    (endCasimir MC c₀ n.obj)

/-- The idempotent on `f` cutting out its compatible part. -/
def cut (m n : (endMonad MC.toTensorAssociator μ η).Alg) (f : m.obj ⟶ n.obj) : f ⟶ f :=
  haveI := isEquivalence_partialObj_mapFunctor MC m.obj n.obj
  ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor m.obj n.obj).preimage
    (cutImage MC c₀ m n f)

/-- Its image is the projection. -/
theorem map₂_cut (m n : (endMonad MC.toTensorAssociator μ η).Alg) (f : m.obj ⟶ n.obj) :
    (partialObj MC.tensor MC.tensorUnit.unit).map₂ (cut MC c₀ m n f) = cutImage MC c₀ m n f :=
  haveI := isEquivalence_partialObj_mapFunctor MC m.obj n.obj
  ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor m.obj n.obj).map_preimage _

/-- Tensoring with the unit is faithful on 2-morphisms. -/
theorem partialObj_map₂_injective {X X' : M} {f g : X ⟶ X'} {x y : f ⟶ g}
    (h : (partialObj MC.tensor MC.tensorUnit.unit).map₂ x =
      (partialObj MC.tensor MC.tensorUnit.unit).map₂ y) : x = y :=
  haveI := isEquivalence_partialObj_mapFunctor MC X X'
  ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor X X').map_injective h

/-- The idempotent is natural. -/
theorem cut_natural {f g : m.obj ⟶ n.obj} (x : f ⟶ g) :
    cut MC c₀ m n f ≫ x = x ≫ cut MC c₀ m n g := by
  refine partialObj_map₂_injective MC ?_
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, map₂_cut, map₂_cut]
  exact ((endMonad MC.toTensorAssociator μ η).isNatural_map₂ x).projection _

variable {c₀} (hc₀ : IsCasimir μ η c₀)

include hc₀ in
/-- It is idempotent. -/
theorem cut_idem (f : m.obj ⟶ n.obj) : cut MC c₀ m n f ≫ cut MC c₀ m n f = cut MC c₀ m n f := by
  refine partialObj_map₂_injective MC ?_
  rw [PrelaxFunctor.map₂_comp, map₂_cut]
  exact projection_idem _ m.isAlgebra n.isAlgebra
    ((endMonad MC.toTensorAssociator μ η).natural f) (isCasimir_endCasimir MC hc₀ n.obj)

include hc₀ in
/-- It fixes compatible 1-morphisms. -/
theorem cut_of_mem {f : m.obj ⟶ n.obj} (hf : (endMonad MC.toTensorAssociator μ η).Mem m n f) :
    cut MC c₀ m n f = 𝟙 f := by
  refine partialObj_map₂_injective MC ?_
  rw [map₂_cut, PrelaxFunctor.map₂_id]
  exact projection_eq_id hf n.isAlgebra (isCasimir_endCasimir MC hc₀ n.obj)

include hc₀ in
/-- A retract onto which it retracts is compatible. -/
theorem mem_of_cut {f H : m.obj ⟶ n.obj} (i : H ⟶ f) (q : f ⟶ H) (hiq : i ≫ q = 𝟙 H)
    (hqi : q ≫ i = cut MC c₀ m n f) : (endMonad MC.toTensorAssociator μ η).Mem m n H := by
  let P := partialObj MC.tensor MC.tensorUnit.unit
  refine Compat.of_image _ m.isAlgebra n.isAlgebra
    ((endMonad MC.toTensorAssociator μ η).natural f) (isCasimir_endCasimir MC hc₀ n.obj)
    (P.map₂ i) (P.map₂ q) ?_ ?_ ((endMonad MC.toTensorAssociator μ η).isNatural_map₂ i)
  · rw [← P.map₂_comp, hiq, P.map₂_id]
  · rw [← P.map₂_comp, hqi, map₂_cut]

variable (c₀)

/-- It commutes with a compatible first factor. -/
theorem cut_comp_left {f : m.obj ⟶ n.obj} (hf : (endMonad MC.toTensorAssociator μ η).Mem m n f)
    (g : n.obj ⟶ p.obj) : cut MC c₀ m p (f ≫ g) = f ◁ cut MC c₀ n p g := by
  let P := partialObj MC.tensor MC.tensorUnit.unit
  refine partialObj_map₂_injective MC ((cancel_epi (P.mapComp f g).inv).1 ?_)
  rw [map₂_cut, P.map₂_whisker_left, map₂_cut, Iso.inv_hom_id_assoc]
  refine ((IsNatural.inv ((endMonad MC.toTensorAssociator μ η).isNatural_mapComp f g)).projection
    (εZ := m.aug) (εW := p.aug) (endCasimir MC c₀ p.obj)).symm.trans ?_
  exact congrArg (· ≫ _) (projection_pasteSquare _ hf _)

/-- It commutes with a compatible second factor. -/
theorem cut_comp_right (f : m.obj ⟶ n.obj) {g : n.obj ⟶ p.obj}
    (hg : (endMonad MC.toTensorAssociator μ η).Mem n p g) :
    cut MC c₀ m p (f ≫ g) = cut MC c₀ m n f ▷ g := by
  let P := partialObj MC.tensor MC.tensorUnit.unit
  refine partialObj_map₂_injective MC ((cancel_epi (P.mapComp f g).inv).1 ?_)
  rw [map₂_cut, P.map₂_whisker_right, map₂_cut, Iso.inv_hom_id_assoc]
  refine ((IsNatural.inv ((endMonad MC.toTensorAssociator μ η).isNatural_mapComp f g)).projection
    (εZ := m.aug) (εW := p.aug) (endCasimir MC c₀ p.obj)).symm.trans ?_
  exact congrArg (· ≫ _) (projection_pasteSquare_right _ hg (carries_endCasimir MC g))

/-- The projection of the triple bracketed on the right is the image of the idempotent. -/
theorem projection_rightTriple {c c' : M} (f : c ⟶ c') (g : m.obj ⟶ n.obj) :
    projection (mapSquare (tensorRightAssoc MC.tensor) (tripleSquare a f g))
        (rightAug MC.toTensorAssociator μ η c m) (rightAug MC.toTensorAssociator μ η c' n)
        (rightCasimir MC c₀ c' n.obj) =
      (tensorRightAssoc MC.tensor).map₂
        (f := ((f ×ₘ g) ×ₘ 𝟙 MC.tensorUnit.unit :
          ((c, m.obj), MC.tensorUnit.unit) ⟶ ((c', n.obj), MC.tensorUnit.unit)))
        (g := ((f ×ₘ g) ×ₘ 𝟙 MC.tensorUnit.unit :
          ((c, m.obj), MC.tensorUnit.unit) ⟶ ((c', n.obj), MC.tensorUnit.unit)))
        ((𝟙 f ×ₘ cut MC c₀ m n g) ×ₘ 𝟙 (𝟙 MC.tensorUnit.unit)) := by
  rw [mapSquare_rightTriple MC.toTensorAssociator a μ η f g]
  have h := projection_mapSquare MC.tensor
    (G := (f ×ₘ MC.tensorHom g (𝟙 MC.tensorUnit.unit) :
      (c, MC.tensorObj m.obj MC.tensorUnit.unit) ⟶ (c', MC.tensorObj n.obj MC.tensorUnit.unit)))
    (pairAug MC.toTensorAssociator μ η c m) (pairAug MC.toTensorAssociator μ η c' n)
    (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) ((endMonad MC.toTensorAssociator μ η).t.naturality g))
    ((λ_ (𝟙 c')).inv ×ₘ endCasimir MC c₀ n.obj)
  refine h.trans ?_
  refine congrArg MC.tensor.map₂ (Prod.ext ?_ (map₂_cut MC c₀ m n g).symm)
  change (ρ_ f).inv ≫ f ◁ (λ_ (𝟙 c')).inv ≫ (α_ f (𝟙 c') (𝟙 c')).inv ≫
    (((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 (𝟙 c) ▷ f ≫ (λ_ f).hom) ▷ 𝟙 c' ≫ f ◁ 𝟙 (𝟙 c') ≫
      (ρ_ f).hom = 𝟙 f
  simp

/-- It commutes with the action. -/
theorem cut_tensorHom {c c' : M} (f : c ⟶ c') (g : m.obj ⟶ n.obj) :
    cut MC c₀ (tensorAlg MC.toTensorAssociator μ η c m) (tensorAlg MC.toTensorAssociator μ η c' n)
        (MC.tensorHom f g) =
      MC.tensor.map₂ (f := f ×ₘ g) (g := f ×ₘ g) (𝟙 f ×ₘ cut MC c₀ m n g) := by
  let E' := assocEquiv MC.toTensorAssociator c' n.obj MC.tensorUnit.unit
  let F₃ : ((c, m.obj), MC.tensorUnit.unit) ⟶ ((c', n.obj), MC.tensorUnit.unit) :=
    (f ×ₘ g) ×ₘ 𝟙 MC.tensorUnit.unit
  let x : F₃ ⟶ F₃ := (𝟙 f ×ₘ cut MC c₀ m n g) ×ₘ 𝟙 (𝟙 MC.tensorUnit.unit)
  let σL := mapSquare (tensorLeftAssoc MC.tensor) (tripleSquare a f g)
  let σR := mapSquare (tensorRightAssoc MC.tensor) (tripleSquare a f g)
  refine partialObj_map₂_injective MC ?_
  refine (map₂_cut MC c₀ (tensorAlg MC.toTensorAssociator μ η c m) (tensorAlg MC.toTensorAssociator μ η c' n) (MC.tensorHom f g)).trans ?_
  have h₁ : cutImage MC c₀ (tensorAlg MC.toTensorAssociator μ η c m) (tensorAlg MC.toTensorAssociator μ η c' n) (MC.tensorHom f g) =
      projection σL (leftAug MC.toTensorAssociator μ η c m) (leftAug MC.toTensorAssociator μ η c' n) (leftCasimir MC c₀ c' n.obj) := by
    refine Eq.trans ?_ (projection_conjSquare₂ (leftTripleIso MC.toTensorAssociator a c m.obj)
      (leftTripleIso MC.toTensorAssociator a c' n.obj) σL (leftCasimir MC c₀ c' n.obj))
    exact congrArg₂ (fun σ c₂ => projection σ _ _ c₂)
      (naturality_tensorHom MC.toTensorAssociator a μ η f g)
      (leftCasimir_conj MC (c₀ := c₀) c' n.obj).symm
  have hR : projection σR (rightAug MC.toTensorAssociator μ η c m)
      (rightAug MC.toTensorAssociator μ η c' n)
      (rightCasimir MC c₀ c' n.obj) = (tensorRightAssoc MC.tensor).map₂ x :=
    projection_rightTriple MC c₀ f g
  have hn : (tensorLeftAssoc MC.tensor).map₂ x ▷ E'.hom ≫
      (MC.associator.hom.naturality F₃).hom =
      (MC.associator.hom.naturality F₃).hom ≫
        (assocEquiv MC.toTensorAssociator c m.obj MC.tensorUnit.unit).hom ◁ (tensorRightAssoc MC.tensor).map₂ x :=
    MC.associator.hom.naturality_naturality x
  have key : projection σL (leftAug MC.toTensorAssociator μ η c m) (leftAug MC.toTensorAssociator μ η c' n)
      (leftCasimir MC c₀ c' n.obj) = (tensorLeftAssoc MC.tensor).map₂ x := by
    refine eq_of_whiskerRight_equivalence E' ((cancel_mono
      (MC.associator.hom.naturality F₃).hom).1 ?_)
    refine Eq.trans ?_ hn.symm
    refine (congrArg (· ≫ _) (projection_pasteSquare_right σL (compat_assocSquare MC.toTensorAssociator μ η c' n)
      (carries_assocSquare MC c' n.obj)).symm).trans ?_
    refine ((isNatural_naturality MC.associator.hom (tripleSquare a f g)).projection _).trans ?_
    exact congrArg (_ ≫ ·) ((projection_pasteSquare σR (compat_assocSquare MC.toTensorAssociator μ η c m) _).trans
      (congrArg (_ ◁ ·) hR))
  exact h₁.trans key

end HigherFusion.Reduction
