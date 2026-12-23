/-
A bent mirrored vertex of selected curves in the objects of signed points.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.BentMirror
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.NetVertex

/-!
# A bent fusion vertex of a net in the objects of signed points

The realisation carries the family of a fusion vertex of selected curves, the mirror of an open
vertex, to a mirrored vertex in the objects of signed points beside the old coupon. Bent up on the
left, each leg ends in the lanes of a head followed by the same end map as the root of a splitting
vertex, and the root ends in the same map as a leg.

## Main definitions

* `LatticeConjectures.Skein.Splittings.Vacuum.mirrorRowWord`: the word of a bent mirrored vertex
  in the objects of signed points.
* `LatticeConjectures.Skein.Splittings.Vacuum.rowCap`,
  `LatticeConjectures.Skein.Splittings.Vacuum.rowCup`: caps and cups of a pair of words.

## Main results

* `LatticeConjectures.Skein.mirroredVertex_naturality`: naturality in the root.
* `LatticeConjectures.Skein.Splittings.Vacuum.fusionBend_mirrorFamily`,
  `LatticeConjectures.Skein.Splittings.Vacuum.fusionBend_netFamily`: a bent mirrored vertex of
  words, and of selected curves.
-/

universe w v u t

open CategoryTheory MonoidalCategory BraidedCategory Limits Functor.LaxMonoidal
  Functor.OplaxMonoidal FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

open Modular

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- The caps of a sheeted object beside an object, read through morphisms on their right legs. -/
theorem besideEval_map {q' q r : C × C} (g : r ⟶ q) (e : q' ⊗ q ⟶ 𝟙_ (C × C)) {a' a x : C}
    (f : x ⟶ a) (ea : a' ⊗ a ⟶ 𝟙_ C) :
    besideEval (q' ◁ g ≫ e) (a' ◁ f ≫ ea) =
      _ ◁ ((tensor C).map g ⊗ₘ f) ≫ besideEval e ea := by
  rw [besideEval, besideEval, whisker_exchange_assoc]
  refine congrArg (_ ≫ ·) ?_
  have hs : mapCap (tensor C) (q' ◁ g ≫ e) = (tensor C).obj q' ◁ (tensor C).map g ≫
      mapCap (tensor C) e := by
    rw [mapCap, mapCap, Functor.map_comp, Category.assoc, μ_natural_right_assoc]
  rw [hs]
  generalize mapCap (tensor C) e = E
  generalize (tensor C).map g = G
  simp only [nestEval, tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ a' ◁ (((tensor C).obj q' ◁ G ≫ E) ▷ x ≫ 𝟙_ C ◁ f) ⊗≫ ea := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [RightRigidCategory C] [BraidedCategory C] in
/-- Nested cups read through morphisms on their right legs. -/
theorem nestCups_comp {X X' X'' Y Y' Y'' : C} (cY : 𝟙_ C ⟶ Y' ⊗ Y) (cX : 𝟙_ C ⟶ X' ⊗ X)
    (q : Y ⟶ Y'') (p : X ⟶ X'') :
    nestCups (cY ≫ Y' ◁ q) (cX ≫ X' ◁ p) = nestCups cY cX ≫ _ ◁ (p ⊗ₘ q) := by
  simp only [nestCups, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ cY ⊗≫ Y' ◁ (𝟙_ C ◁ q ≫ (cX ≫ X' ◁ p) ▷ Y'') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ cY ⊗≫ Y' ◁ cX ▷ Y ⊗≫ Y' ◁ X' ◁ (p ▷ Y ≫ X'' ◁ q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by monoidal

omit [RightRigidCategory C] in
/-- The lanes of a mirrored vertex are natural in the root and the object of the root. -/
@[reassoc]
theorem passFirst_tensorHom_right (q : C × C) {Z Z' : C × C} (g : Z ⟶ Z') (M : C) {c c' : C}
    (h : c ⟶ c') :
    ((tensor C).map (q ◁ g) ⊗ₘ M ◁ h) ≫ passFirst q Z' M c' =
      passFirst q Z M c ≫ (_ ◁ ((tensor C).map g ⊗ₘ h)) := by
  rw [← id_tensorHom M h, ← id_tensorHom q g, tensorHom_def, Category.assoc, passFirst_naturality,
    passFirst_map_assoc, tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← tensorHom_def, id_tensorHom]

omit [RightRigidCategory C] in
/-- **A mirrored vertex with a morphism on its root.** -/
theorem mirroredVertex_naturality {Z Z' K₀ A K₁ B K₂ : C × C}
    (n : 𝟙_ (C × C) ⟶ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ Z)
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a b c c' : C} (k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c) (g : Z ⟶ Z')
    (h : c ⟶ c') :
    mirroredVertex n κ₀ κ₁ κ₂ k ≫ (_ ◁ (_ ◁ ((tensor C).map g ⊗ₘ h))) =
      mirroredVertex (n ≫ _ ◁ g) κ₀ κ₁ κ₂ (k ≫ _ ◁ h) := by
  simp only [mirroredVertex, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc]
  conv_rhs => rw [create_naturality_assoc, create_map, Category.assoc, ← tensorHom_def_assoc,
    passFirst_tensorHom_right_assoc]

omit [RightRigidCategory C] in
/-- A mirrored vertex with its ends, and a morphism on its root, in other objects. -/
theorem mirroredVertex_ends {Z Z' K₀ A K₁ B K₂ : C × C}
    (n : 𝟙_ (C × C) ⟶ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ Z)
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) {a b c c' PA PB PR QA QB QR : C}
    {k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c} {k' : 𝟙_ C ⟶ (a ⊗ b) ⊗ c'} {g : Z ⟶ Z'} {h : c ⟶ c'}
    {p : (tensor C).obj A ⊗ a ⟶ PA} {p' : PA ⟶ QA} {u : (tensor C).obj A ⊗ a ⟶ QA}
    {q : (tensor C).obj B ⊗ b ⟶ PB} {q' : PB ⟶ QB} {v : (tensor C).obj B ⊗ b ⟶ QB}
    {r : (tensor C).obj Z ⊗ c ⟶ PR} {r' : PR ⟶ QR} {w : (tensor C).obj Z' ⊗ c' ⟶ QR}
    (hk : k ≫ _ ◁ h = k') (hp : p ≫ p' = u) (hq : q ≫ q' = v)
    (hr : r ≫ r' = ((tensor C).map g ⊗ₘ h) ≫ w) :
    (mirroredVertex n κ₀ κ₁ κ₂ k ≫ (p ⊗ₘ (q ⊗ₘ r))) ≫ (p' ⊗ₘ (q' ⊗ₘ r')) =
      mirroredVertex (n ≫ _ ◁ g) κ₀ κ₁ κ₂ k' ≫ (u ⊗ₘ (v ⊗ₘ w)) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp, hq, hr, ← hk,
    ← mirroredVertex_naturality, Category.assoc, ← MonoidalCategory.id_tensorHom,
    ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.id_comp]

end Generic

/-- The partners of a pair of words, in the opposite order. -/
abbrev partnerPair {α : Type t} (τ : α → α) (w : Bool → List α) : Bool → List α :=
  fun top => ((w top).map τ).reverse

namespace Splittings.Vacuum

section Words

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  {α : Type t} {pt : α → M × Bool} {τ : α → α} (hτ : ∀ x, pt (τ x) = opposite (pt x))
  (cap : ∀ w : List α, wordObj (fun x => pointColour S (pt x)) (w.map τ).reverse ⊗
    wordObj (fun x => pointColour S (pt x)) w ⟶ 𝟙_ C)
  (cup : ∀ w : List α, 𝟙_ C ⟶ wordObj (fun x => pointColour S (pt x)) (w.map τ).reverse ⊗
    wordObj (fun x => pointColour S (pt x)) w)

/-- The cups of a pair of words, sheet by sheet, read in the realisations. -/
def rowCup (w : Bool → List α) :
    𝟙_ (C × C) ⟶ wordPair (fun x => pointColour S (pt x)) (partnerPair τ w) ⊗
      ((realFunctor T S).prod (realFunctor T S)).obj (wordPair (fun x => pointObj T (pt x)) w) :=
  letI := ν.realMonoidal
  (cup (w false), cup (w true)) ≫ _ ◁ (pairRowIso (realFunctor T S) (fun x => e (pt x)) w).inv

/-- The caps of a pair of words, sheet by sheet, read in the realisations. -/
def rowCap (w : Bool → List α) :
    wordPair (fun x => pointColour S (pt x)) (partnerPair τ w) ⊗
      ((realFunctor T S).prod (realFunctor T S)).obj (wordPair (fun x => pointObj T (pt x)) w) ⟶
        𝟙_ (C × C) :=
  letI := ν.realMonoidal
  _ ◁ (pairRowIso (realFunctor T S) (fun x => e (pt x)) w).hom ≫ (cap (w false), cap (w true))

/-- The word of a bent mirrored vertex, in the objects of signed points. -/
def mirrorRowWord {wR K₀ wA K₁ wB K₂ : Bool → List α}
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ wordPair (fun x => pointObj T (pt x)) (partnerPair τ wR) ⊗
      (wordPair (fun x => pointObj T (pt x)) K₀ ⊗ (wordPair (fun x => pointObj T (pt x)) wA ⊗
        (wordPair (fun x => pointObj T (pt x)) K₁ ⊗ (wordPair (fun x => pointObj T (pt x)) wB ⊗
          wordPair (fun x => pointObj T (pt x)) K₂))))) :
    𝟙_ (C × C) ⟶
      (wordPair (fun x => pointColour S (pt x)) (partnerPair τ K₂) ⊗
        (wordPair (fun x => pointColour S (pt x)) (partnerPair τ wB) ⊗
          (wordPair (fun x => pointColour S (pt x)) (partnerPair τ K₁) ⊗
            (wordPair (fun x => pointColour S (pt x)) (partnerPair τ wA) ⊗
              wordPair (fun x => pointColour S (pt x)) (partnerPair τ K₀))))) ⊗
        wordPair (fun x => pointColour S (pt x)) wR :=
  letI := ν.realMonoidal
  ((nestCups (nestCups (nestCups (nestCups (ν.rowCup e cup K₂) (ν.rowCup e cup wB))
        (ν.rowCup e cup K₁)) (ν.rowCup e cup wA)) (ν.rowCup e cup K₀) ≫
      _ ◁ ((vertexTailIso (realFunctor T S) _ _ _ _ _).hom ≫
        ((realFunctor T S).prod (realFunctor T S)).map
          (rootWord (pairAdjoint (p := wordPair (fun x => pointObj T (pt x)) wR ⊗
              wordPair (fun x => pointObj T (pt x)) (partnerPair τ wR)) (q := 𝟙_ (T.Obj × T.Obj))
            (nestedCap hτ (wR false) [], nestedCap hτ (wR true) [])) (pairAdjoint n)))) ≫
    ((α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ▷ _) ≫
      _ ◁ (pairRowIso (realFunctor T S) (fun x => e (pt x)) wR).hom

/-- The adjoint of the folds of a corner, realised. -/
def rimCupImage (w : List α) :
    𝟙_ C ⟶ (tensor C).obj (((realFunctor T S).prod (realFunctor T S)).obj
      (wordPair (fun x => pointObj T (pt x)) fun top => bif top then w.map τ else w)) :=
  letI := B.braidedCategory
  letI := ν.realMonoidal
  letI := ν.realBraided
  cupImage (realFunctor T S) (adjointHom (rimCap hτ B w))

/-- **The caps of a leg at its head are the end map.** -/
theorem evalTranspose_rowCap
    (hturn : ∀ w, evalTranspose (cap w) = capTranspose θ (nestedEval (pointCap θ S) hτ w []))
    (w : Bool → List α) {x x' : M}
    (j : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) w) ⊗
      simpleObj T x).carrier x') :
    letI := ν.realMonoidal
    (evalTranspose (besideEval (ν.rowCap e cap w)
        ((S x)ᘁ ◁ (realSimpleIso T S x).hom ≫ ε_ (S x) (S x)ᘁ)) ≫
          ((besideIso (realFunctor T S) (wordPair (fun x => pointObj T (pt x)) w)
            (simpleObj T x)).inv)ᘁ) ≫
        (realIncl S j)ᘁ = headLanes _ _ ≫ ν.rootEnd e hτ w j := by
  let _ := B.braidedCategory
  let _ := ν.realMonoidal
  let _ := ν.realBraided
  let F := realFunctor T S
  rw [Category.assoc, rowCap, besideEval_map, evalTranspose_comp_right,
    evalTranspose_besideEval, Category.assoc, Category.assoc, rootEnd,
    MonoidalCategory.id_tensorHom]
  erw [← hturn, ← hturn]
  refine congrArg (_ ≫ ·) ?_
  erw [← comp_rightAdjointMate_assoc]
  have hw := evalTranspose_windowIso
    (bundleRowIso F (fun x => e (pt x)) w (realSimpleIso T S x)).symm
    (cap (w false)) (cap (w true)) (ε_ (S x) (S x)ᘁ)
  have hε : evalTranspose (ε_ (S x) (S x)ᘁ) = 𝟙 (HasRightDual.rightDual (S x)) := by
    refine Eq.trans ?_ (evalTranspose_whiskerRight_evaluation _)
    rw [id_whiskerRight, Category.id_comp]
  rw [hε, MonoidalCategory.id_tensorHom] at hw
  refine Eq.trans ?_ ((congrArg (· ≫ (realIncl S j)ᘁ) hw).trans (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).symm

/-- The adjoint of a cap of bundles is the nested cap of each sheet, as a cup. -/
theorem adjointHom_bundleCap (w : Bool → List α) :
    letI := B.braidedCategory
    adjointHom (bundleCap hτ B w) = mapCup (tensor T.Obj) (pairAdjoint
      (p := wordPair (fun x => pointObj T (pt x)) w ⊗
        wordPair (fun x => pointObj T (pt x)) (partnerPair τ w)) (q := 𝟙_ (T.Obj × T.Obj))
      (nestedCap hτ (w false) [], nestedCap hτ (w true) [])) := by
  let _ := B.braidedCategory
  simp only [bundleCap, mapCup, adjointHom_comp, adjointHom_η B, adjointHom_μ B,
    adjointHom_tensor_map, Category.assoc]
  rfl

/-- The adjoint of a splitting on bent cups of simple objects is the bent fusion. -/
theorem nestCups_realSimple_splitting {a b c : M} (ψ : T.V a b c) :
    letI := B.braidedCategory
    letI := ν.realMonoidal
    (nestCups (leftCup θ (S b) ≫ (S b)ᘁ ◁ (realSimpleIso T S b).inv)
      (leftCup θ (S a) ≫ (S a)ᘁ ◁ (realSimpleIso T S a).inv) ≫
        _ ◁ (μ (realFunctor T S) _ _ ≫ (realFunctor T S).map (adjointHom (splitting ψ)))) ≫
          _ ◁ (realSimpleIso T S c).hom =
      fusionBend θ (σ.fuse ψ) ≫ (α_ _ _ _).inv := by
  let _ := B.braidedCategory
  let _ := ν.realMonoidal
  let _ := ν.realBraided
  rw [fusionBend_eq_nestCups]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [nestCups_comp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm).trans ?_
  refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·) ?_)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (σ.realFuse_realMap_adjoint ψ)

/-- **A bent mirrored vertex of words of points.** -/
theorem fusionBend_mirrorFamily (hθ : TensorCat.IsRibbon θ)
    (hpair : ∀ w, IsSwappedPair θ (cap w) (cup w))
    (hturn : ∀ w, evalTranspose (cap w) = capTranspose θ (nestedEval (pointCap θ S) hτ w []))
    {wR wA wB : Bool → List α} {w₀ w₁ w₂ : List α}
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ wordPair (fun x => pointObj T (pt x)) (partnerPair τ wR) ⊗
      (wordPair (fun x => pointObj T (pt x)) (fun top => bif top then w₀.map τ else w₀) ⊗
        (wordPair (fun x => pointObj T (pt x)) wA ⊗
          (wordPair (fun x => pointObj T (pt x)) (fun top => bif top then w₁.map τ else w₁) ⊗
            (wordPair (fun x => pointObj T (pt x)) wB ⊗
              wordPair (fun x => pointObj T (pt x)) (fun top => bif top then w₂.map τ else w₂))))))
    {a b c a' b' u : M} (ψ : T.V a b c)
    (jr : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) wR) ⊗
      simpleObj T c).carrier u)
    (j₁ : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) wA) ⊗
      simpleObj T a).carrier a')
    (j₂ : ((tensor T.Obj).obj (wordPair (fun x => pointObj T (pt x)) wB) ⊗
      simpleObj T b).carrier b') :
    letI := B.braidedCategory
    letI := ν.realMonoidal
    fusionBend θ (fusionWeight T a b c • (σ.realFuse _ _ ≫ realMap S
        ((openFamily B _ (bundleCap hτ B wR) n (rimCap hτ B w₀) (rimCap hτ B w₁)
          (rimCap hτ B w₂)).mirror.app (simpleObj T a) (simpleObj T b) ≫
            (tensor T.Obj).obj _ ◁ adjointHom (splitting ψ)))) ≫
        ((realIncl S j₂)ᘁ ⊗ₘ ((realIncl S j₁)ᘁ ⊗ₘ realProj S jr)) =
      mirroredVertex (ν.mirrorRowWord e hτ cup n)
          (cornerCap (ν.rowCap e cap _) (ν.rimCupImage hτ w₂))
          (cornerCap (ν.rowCap e cap _) (ν.rimCupImage hτ w₁))
          (cornerCap (ν.rowCap e cap _) (ν.rimCupImage hτ w₀))
          (σ.fusionCoupon a b c ψ ≫ (α_ _ _ _).inv) ≫
        ((headLanes _ _ ≫ ν.rootEnd e hτ wB j₂) ⊗ₘ
          ((headLanes _ _ ≫ ν.rootEnd e hτ wA j₁) ⊗ₘ ν.legEnd e wR jr)) := by
  let _ := B.braidedCategory
  let _ := ν.realMonoidal
  let _ := ν.realBraided
  let F := realFunctor T S
  let P := fun w => pairRowIso F (fun x => e (pt x)) w
  have hp : ∀ w : Bool → List α,
      IsSwappedPair θ (ν.rowCap e cap w).1 (ν.rowCup e cup w).1 ∧
        IsSwappedPair θ (ν.rowCap e cap w).2 (ν.rowCup e cup w).2 := fun w =>
    ⟨(hpair (w false)).congrRight (mapWordIso F (fun x => e (pt x)) (w false)),
      (hpair (w true)).congrRight (mapWordIso F (fun x => e (pt x)) (w true))⟩
  have hs : ∀ x : M, IsSwappedPair θ ((S x)ᘁ ◁ (realSimpleIso T S x).hom ≫ ε_ (S x) (S x)ᘁ)
      (leftCup θ (S x) ≫ (S x)ᘁ ◁ (realSimpleIso T S x).inv) := fun x =>
    (isSwappedPair_evaluation (S x)).congrRight (realSimpleIso T S x)
  have h := fusionBend_map_mirrorVertex F hθ.1 (m := pairAdjoint n)
    (adjointHom (rimCap hτ B w₀)) (adjointHom (rimCap hτ B w₁)) (adjointHom (rimCap hτ B w₂))
    (adjointHom (splitting ψ))
    (cR := pairAdjoint
      (p := wordPair (fun x => pointObj T (pt x)) wR ⊗
        wordPair (fun x => pointObj T (pt x)) (partnerPair τ wR)) (q := 𝟙_ (T.Obj × T.Obj))
      (nestedCap hτ (wR false) [], nestedCap hτ (wR true) []))
    (hp _) (hp _) (hp _) (hp _) (hp _) (hs a) (hs b)
  have hf : ∀ {X Y Z : C} (r : ℂ) (f : X ⊗ Y ⟶ Z),
      fusionBend θ (r • f) = r • fusionBend θ f := fun r f =>
    (fusionBendEquiv θ _ _ _).map_smul r f
  have h' := congrArg (fun g => fusionWeight T a b c • (g ≫
    ((realIncl S j₂)ᘁ ⊗ₘ ((realIncl S j₁)ᘁ ⊗ₘ realProj S jr)))) h
  refine Eq.trans ?_ (h'.trans ?_)
  · rw [hf, mirrorFamily_app, adjointHom_bundleCap, Linear.smul_comp]
    rfl
  · have hr : (besideIso F (wordPair (fun x => pointObj T (pt x)) wR) (simpleObj T c)).hom ≫
        realProj S jr =
          ((tensor C).map (P wR).hom ⊗ₘ (realSimpleIso T S c).hom) ≫ ν.legEnd e wR jr := by
      have key : ∀ {X X' Y Y' W V : C} (g : X ≅ X') (h : Y ≅ Y') (f : X ⊗ Y ⟶ W) (z : W ⟶ V),
          f ≫ z = (g.hom ⊗ₘ h.hom) ≫ ((g.inv ⊗ₘ h.inv) ≫ f) ≫ z := by simp
      exact key ((tensor C).mapIso (P wR)) (realSimpleIso T S c) _ _
    refine (congrArg (fusionWeight T a b c • ·)
      (mirroredVertex_ends _ _ _ _ (ν.nestCups_realSimple_splitting ψ)
        (ν.evalTranspose_rowCap e hτ cap hturn wB j₂)
        (ν.evalTranspose_rowCap e hτ cap hturn wA j₁) hr)).trans ?_
    rw [σ.fusionCoupon_apply, hf]
    simp only [mirroredVertex, mirrorRowWord, rimCupImage, Linear.smul_comp, Category.assoc]
    rfl

end Words

section Net

open CombinatorialMapB

variable {M D : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {σ : Splittings B θ S}
  (ν : Vacuum σ) (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p)
  {V E F P : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D) (lab : P → M)

/-- **A bent fusion vertex of selected curves.** -/
theorem fusionBend_netFamily (hθ : TensorCat.IsRibbon θ)
    {cap : ∀ w : List (Γ.SidePoint L.mid L.corner),
      wordObj (fun x => pointColour S (pointLabel L lab x)) (w.map joinPoint).reverse ⊗
        wordObj (fun x => pointColour S (pointLabel L lab x)) w ⟶ 𝟙_ C}
    {cup : ∀ w : List (Γ.SidePoint L.mid L.corner),
      𝟙_ C ⟶ wordObj (fun x => pointColour S (pointLabel L lab x)) (w.map joinPoint).reverse ⊗
        wordObj (fun x => pointColour S (pointLabel L lab x)) w}
    (hpair : ∀ w, IsSwappedPair θ (cap w) (cup w))
    (hturn : ∀ w, evalTranspose (cap w) =
      capTranspose θ (nestedEval (pointCap θ S) (pointLabel_joinPoint lab) w []))
    (r : D) {a b c a' b' u : M} (ψ : T.V a b c)
    (jr : (netBundle L act dir T lab (Γ.edge r) ⊗ simpleObj T c).carrier u)
    (j₁ : (netBundle L act dir T lab (Γ.edge (Γ.firstLeg dir r)) ⊗ simpleObj T a).carrier a')
    (j₂ : (netBundle L act dir T lab (Γ.edge (Γ.secondLeg dir r)) ⊗ simpleObj T b).carrier b') :
    fusionBend θ (fusionWeight T a b c • (σ.realFuse _ _ ≫ realMap S
        ((netFamily L act dir lab B r true).mirror.app (simpleObj T a) (simpleObj T b) ≫
          netBundle L act dir T lab (Γ.edge r) ◁ adjointHom (splitting ψ)))) ≫
        ((realIncl S j₂)ᘁ ⊗ₘ ((realIncl S j₁)ᘁ ⊗ₘ realProj S jr)) =
      mirroredVertex
          (ν.mirrorRowWord e (pointLabel_joinPoint lab) cup (vertexCups L act dir lab r true))
          (cornerCap (ν.rowCap e cap _)
            (ν.rimCupImage (pointLabel_joinPoint lab) (cornerWord L act r true 2)))
          (cornerCap (ν.rowCap e cap _)
            (ν.rimCupImage (pointLabel_joinPoint lab) (cornerWord L act r true 1)))
          (cornerCap (ν.rowCap e cap _)
            (ν.rimCupImage (pointLabel_joinPoint lab) (cornerWord L act r true 0)))
          (σ.fusionCoupon a b c ψ ≫ (α_ _ _ _).inv) ≫
        ((headLanes _ _ ≫ ν.rootEnd e (pointLabel_joinPoint lab)
            (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))) j₂) ⊗ₘ
          ((headLanes _ _ ≫ ν.rootEnd e (pointLabel_joinPoint lab)
              (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r))) j₁) ⊗ₘ
            ν.legEnd e (bundleWord L act dir (Γ.edge r)) jr)) :=
  ν.fusionBend_mirrorFamily e (pointLabel_joinPoint lab) cap cup hθ hpair hturn
    (vertexCups L act dir lab r true) ψ jr j₁ j₂

end Net

end Splittings.Vacuum

end LatticeConjectures.Skein
