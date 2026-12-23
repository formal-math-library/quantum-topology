/-
The half-braiding of the coend of `b ⊗ b*`.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.Center.ConjCoend
import Canon.Lemmas.TensorCat.DualCoendTensor
import Canon.Published3.Category.DualCoendSlide

/-!
# The half-braiding of the coend of `b ⊗ b*`

Let `L` be the coend of `b ⊗ b*` in a rigid monoidal category, with the components `i_b`.

* `Published3.DualCoend.slide_dinatural`, `slide_naturality`, `slide_unit`, `slide_evaluation`:
  properties of the morphisms `Published3.dualCoendSlide`.
* `Published3.DualCoend.conjCoend`: the universal property of `L` in the form of a conjugation coend
  of the unit object; the half-braiding comes from it.
* `Published3.DualCoend.existsUnique_halfBraiding`: there is exactly one half-braiding of `L` whose
  inverse is `Published3.dualCoendSlide` on the components.
* `Published3.DualCoend.whiskerRight_comp_β`: the half-braiding itself on the components.
-/

noncomputable section

namespace Published3.DualCoend

open CategoryTheory MonoidalCategory ExactPairing TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C] {L : C}

omit [LeftRigidCategory C] in
/-- Mates are exchanged by the coevaluations. -/
private theorem coevaluation_comp {a' a b' b : C} [ExactPairing a' a] [ExactPairing b' b]
    {f : a' ⟶ b'} {g : b ⟶ a} (h : AreMates f g) : η_ a' a ≫ f ▷ a = η_ b' b ≫ b' ◁ g := by
  let _ : HasLeftDual a := ⟨a'⟩
  let _ : HasLeftDual b := ⟨b'⟩
  rw [h.ext (areMates_leftAdjointMate g) rfl]
  exact coevaluation_comp_leftAdjointMate g

/-- The component at `b` of a family `b ⊗ b* ⟶ L`, for an arbitrary left dual `b'` of `b`. -/
def leg (i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L) (b' b : C) [p : ExactPairing b' b] : b ⊗ b' ⟶ L :=
  b ◁ (leftDualIso p HasLeftDual.exact).hom ≫ i b

variable {i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L}

/-- For the chosen dual the component is the given one. -/
theorem leg_leftDual (b : C) : leg i (ᘁb : C) b = i b := by
  simp [leg]

/-- The components are dinatural for arbitrary duals. -/
theorem leg_mates (hi : IsDinaturalDual (𝟭 C) i) {b' b c' c : C} [ExactPairing b' b]
    [ExactPairing c' c] {f : c' ⟶ b'} {g : b ⟶ c} (h : AreMates f g) :
    g ▷ c' ≫ leg i c' c = b ◁ f ≫ leg i b' b := by
  have hi' : g ▷ (ᘁc : C) ≫ i c = b ◁ (ᘁg) ≫ i b := hi g
  have e : (leftDualIso ‹ExactPairing c' c› HasLeftDual.exact).hom ≫ (ᘁg) =
      f ≫ (leftDualIso ‹ExactPairing b' b› HasLeftDual.exact).hom :=
    ((areMates_leftDualIso_hom _ _).comp (areMates_leftAdjointMate g)).ext
      (h.comp (areMates_leftDualIso_hom _ _)) (by simp)
  dsimp only [leg]
  rw [← whisker_exchange_assoc, hi', ← MonoidalCategory.whiskerLeft_comp_assoc, e,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The component at `b` as a morphism `b' ⟶ b' ⊗ L`. -/
def coaction (i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L) (b' b : C) [ExactPairing b' b] : b' ⟶ b' ⊗ L :=
  (λ_ b').inv ≫ η_ b' b ▷ b' ≫ (α_ _ _ _).hom ≫ b' ◁ leg i b' b

/-- The morphisms `b' ⟶ b' ⊗ L` are natural. -/
theorem coaction_mates (hi : IsDinaturalDual (𝟭 C) i) {b' b c' c : C} [ExactPairing b' b]
    [ExactPairing c' c] {f : c' ⟶ b'} {g : b ⟶ c} (h : AreMates f g) :
    f ≫ coaction i b' b = coaction i c' c ≫ f ▷ L := by
  have h1 := coevaluation_comp h
  have h2 := leg_mates hi h
  dsimp only [coaction]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ b' b ▷ b') ⊗≫ b' ◁ leg i b' b := by monoidal
    _ = 𝟙 _ ⊗≫ η_ b' b ▷ c' ⊗≫ b' ◁ (b ◁ f ≫ leg i b' b) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ b' b ≫ b' ◁ g) ▷ c' ⊗≫ b' ◁ leg i c' c := by
      rw [← h2]; monoidal
    _ = 𝟙 _ ⊗≫ η_ c' c ▷ c' ⊗≫ (f ▷ (c ⊗ c') ≫ b' ◁ leg i c' c) := by
      rw [← h1]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- The morphism `b' ⟶ b' ⊗ L` depends only on `b'`. -/
theorem coaction_congr (hi : IsDinaturalDual (𝟭 C) i) (b' b c : C) [p : ExactPairing b' b]
    [q : ExactPairing b' c] : coaction i b' b = coaction i b' c := by
  have h : @AreMates C _ _ b' c b' b q p (𝟙 b') (rightDualIso p q).hom :=
    (@rightAdjointMate_comp_evaluation C _ _ b' b' ⟨c⟩ ⟨b⟩ (𝟙 b')).symm
  simpa using coaction_mates hi h

/-- The component at `b` in terms of the morphism `b' ⟶ b' ⊗ L`. -/
theorem leg_eq (b' b : C) [ExactPairing b' b] :
    leg i b' b = b ◁ coaction i b' b ≫ (α_ _ _ _).inv ≫ ε_ b' b ▷ L ≫ (λ_ L).hom := by
  dsimp only [coaction]
  symm
  calc _ = 𝟙 _ ⊗≫ b ◁ η_ b' b ▷ b' ⊗≫ ((b ⊗ b') ◁ leg i b' b ≫ ε_ b' b ▷ L) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (b ◁ η_ b' b ⊗≫ ε_ b' b ▷ b) ▷ b' ⊗≫ leg i b' b := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']; monoidal

/-- The morphisms `x ⊗ i_b` are jointly epimorphic. -/
theorem whiskerLeft_hom_ext (h : IsDualCoend (𝟭 C) L i) (x : C) {Z : C} {f g : x ⊗ L ⟶ Z}
    (hfg : ∀ b, x ◁ i b ≫ f = x ◁ i b ≫ g) : f = g :=
  (h.existsUnique_whiskerLeft_comp (ᘁx : C) x (fun b => x ◁ i b ≫ g) fun a b t => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun t => x ◁ t ≫ g) (h.1 t)).unique hfg fun _ => rfl

/-- The universal property of the coend in the form of a conjugation coend of the unit object. -/
def conjCoend [RightRigidCategory C] (h : IsDualCoend (𝟭 C) L i) : ConjCoend (𝟙_ C) where
  T := L
  u Z := (λ_ Z).hom ≫ coaction i Z Zᘁ
  u_natural f := by
    have hm : AreMates f (fᘁ) := (rightAdjointMate_comp_evaluation f).symm
    rw [leftUnitor_naturality_assoc, coaction_mates h.1 hm, Category.assoc]
  hom_ext {A W} g g' hg := by
    refine h.whiskerRight_hom_ext A Aᘁ fun b => ?_
    have e : ∀ g : L ⊗ A ⟶ W, i b ▷ A ≫ g = 𝟙 _ ⊗≫ b ◁ ((((λ_ (ᘁb : C)).hom ≫
        coaction i (ᘁb : C) b) ▷ A) ≫ (α_ (ᘁb : C) L A).hom ≫ (ᘁb : C) ◁ g) ⊗≫
          ε_ (ᘁb : C) b ▷ W ⊗≫ 𝟙 _ := fun g => by
      rw [← leg_leftDual (i := i) b, leg_eq]
      symm
      calc _ = 𝟙 _ ⊗≫ b ◁ coaction i (ᘁb : C) b ▷ A ⊗≫
            ((b ⊗ (ᘁb : C)) ◁ g ≫ ε_ (ᘁb : C) b ▷ W) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    have hg' := hg (ᘁb : C)
    rw [coaction_congr h.1 (ᘁb : C) _ b] at hg'
    exact (e g).trans (by rw [hg', ← e g'])
  exists_desc {A W} ν hν := by
    let G : ∀ (b' b : C) [ExactPairing b' b], (b ⊗ b') ⊗ A ⟶ W := fun b' b _ =>
      𝟙 _ ⊗≫ b ◁ ν b' ⊗≫ ε_ b' b ▷ W ⊗≫ 𝟙 _
    have hG : ∀ {b' b c' c : C} [ExactPairing b' b] [ExactPairing c' c] {f : c' ⟶ b'} {g : b ⟶ c}
        (_ : AreMates f g), (g ▷ c') ▷ A ≫ G c' c = (b ◁ f) ▷ A ≫ G b' b := by
      intro b' b c' c _ _ f g hfg
      dsimp only [G]
      calc _ = 𝟙 _ ⊗≫ (g ▷ ((𝟙_ C ⊗ c') ⊗ A) ≫ c ◁ ν c') ⊗≫ ε_ c' c ▷ W ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ b ◁ ν c' ⊗≫ (g ▷ c' ≫ ε_ c' c) ▷ W ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ b ◁ (ν c' ≫ f ▷ W) ⊗≫ ε_ b' b ▷ W ⊗≫ 𝟙 _ := by
          rw [← hfg]; monoidal
        _ = _ := by
          rw [← hν]; monoidal
    obtain ⟨g, hg, -⟩ := h.existsUnique_whiskerRight_comp A Aᘁ (fun b => G (ᘁb : C) b)
      fun a b f => hG (areMates_leftAdjointMate f)
    have hl : ∀ (b' b : C) [ExactPairing b' b], leg i b' b ▷ A ≫ g = G b' b := fun b' b p => by
      have hm := areMates_leftDualIso_hom p HasLeftDual.exact
      have h1 := hG hm
      dsimp only [leg]
      rw [comp_whiskerRight, Category.assoc, hg b, ← h1]
      simp
    refine ⟨g, fun Z => ?_⟩
    dsimp only [coaction]
    calc _ = 𝟙 _ ⊗≫ η_ Z Zᘁ ▷ Z ▷ A ⊗≫ Z ◁ (leg i Z Zᘁ ▷ A ≫ g) := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ Z Zᘁ ▷ ((𝟙_ C ⊗ Z) ⊗ A) ≫ (Z ⊗ Zᘁ) ◁ ν Z) ⊗≫ Z ◁ ε_ Z Zᘁ ▷ W ⊗≫ 𝟙 _ := by
        rw [hl]; monoidal
      _ = ν Z ⊗≫ (η_ Z Zᘁ ▷ Z ⊗≫ Z ◁ ε_ Z Zᘁ) ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [evaluation_coevaluation'']; monoidal

/-- The morphism that moves `x`, up to associators and unitors. -/
theorem slide_eq (x b : C) : dualCoendSlide i x b =
    𝟙 _ ⊗≫ ((x ⊗ b) ⊗ (ᘁb : C)) ◁ η_ (ᘁx : C) x ⊗≫
      leg i ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) ▷ x := by
  have e : (x ⊗ b) ◁ (leftDualTensorIso x b).inv ≫ i (x ⊗ b) =
      leg i ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) := rfl
  dsimp only [dualCoendSlide]
  rw [e]
  monoidal

/-- The morphisms are dinatural in `b`. -/
theorem slide_dinatural (hi : IsDinaturalDual (𝟭 C) i) (x : C) {a b : C} (f : a ⟶ b) :
    x ◁ (f ▷ (ᘁb : C)) ≫ dualCoendSlide i x b = x ◁ (a ◁ (ᘁf)) ≫ dualCoendSlide i x a := by
  have h := leg_mates hi (b' := (ᘁa : C) ⊗ (ᘁx : C)) (b := x ⊗ a) (c' := (ᘁb : C) ⊗ (ᘁx : C))
    (c := x ⊗ b) (areMates_leftAdjointMate f).whiskerRight
  rw [slide_eq, slide_eq]
  calc _ = 𝟙 _ ⊗≫ ((x ◁ f) ▷ ((ᘁb : C) ⊗ 𝟙_ C) ≫ (x ⊗ b) ◁ ((ᘁb : C) ◁ η_ (ᘁx : C) x)) ⊗≫
        leg i ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) ▷ x := by monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ a) ⊗ (ᘁb : C)) ◁ η_ (ᘁx : C) x ⊗≫
        ((x ◁ f) ▷ ((ᘁb : C) ⊗ (ᘁx : C)) ≫ leg i ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b)) ▷ x := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ a) ◁ ((ᘁb : C) ◁ η_ (ᘁx : C) x ≫ (ᘁf) ▷ ((ᘁx : C) ⊗ x)) ⊗≫
        leg i ((ᘁa : C) ⊗ (ᘁx : C)) (x ⊗ a) ▷ x := by
      rw [h]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The morphisms are natural in `x`. -/
theorem slide_naturality (hi : IsDinaturalDual (𝟭 C) i) {x y : C} (f : x ⟶ y) (b : C) :
    f ▷ (b ⊗ (ᘁb : C)) ≫ dualCoendSlide i y b = dualCoendSlide i x b ≫ L ◁ f := by
  have h := leg_mates hi (b' := (ᘁb : C) ⊗ (ᘁx : C)) (b := x ⊗ b) (c' := (ᘁb : C) ⊗ (ᘁy : C))
    (c := y ⊗ b) (areMates_leftAdjointMate f).whiskerLeft
  have hc := coevaluation_comp (areMates_leftAdjointMate f)
  rw [slide_eq, slide_eq]
  calc _ = 𝟙 _ ⊗≫ ((f ▷ b) ▷ ((ᘁb : C) ⊗ 𝟙_ C) ≫ (y ⊗ b) ◁ ((ᘁb : C) ◁ η_ (ᘁy : C) y)) ⊗≫
        leg i ((ᘁb : C) ⊗ (ᘁy : C)) (y ⊗ b) ▷ y := by monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ⊗ (ᘁb : C)) ◁ η_ (ᘁy : C) y ⊗≫
        ((f ▷ b) ▷ ((ᘁb : C) ⊗ (ᘁy : C)) ≫ leg i ((ᘁb : C) ⊗ (ᘁy : C)) (y ⊗ b)) ▷ y := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ⊗ (ᘁb : C)) ◁ (η_ (ᘁy : C) y ≫ (ᘁf) ▷ y) ⊗≫
        leg i ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) ▷ y := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ⊗ (ᘁb : C)) ◁ η_ (ᘁx : C) x ⊗≫
        (((x ⊗ b) ⊗ (ᘁb : C) ⊗ (ᘁx : C)) ◁ f ≫ leg i ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) ▷ y) := by
      rw [hc]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The unit object passes by the unit isomorphisms, for arbitrary duals. -/
theorem slide_unit_aux (hi : IsDinaturalDual (𝟭 C) i) (x' b' b : C) [ExactPairing x' (𝟙_ C)]
    [ExactPairing b' b] :
    (α_ (𝟙_ C) b b').inv ≫ (ρ_ _).inv ≫ ((𝟙_ C ⊗ b) ⊗ b') ◁ η_ x' (𝟙_ C) ≫
      (α_ _ x' (𝟙_ C)).inv ≫ ((α_ (𝟙_ C ⊗ b) b' x').hom ≫
        leg i (b' ⊗ x') (𝟙_ C ⊗ b)) ▷ 𝟙_ C = (λ_ _).hom ≫ leg i b' b ≫ (ρ_ L).inv := by
  let f : b' ⟶ b' ⊗ x' := (ρ_ _).inv ≫ b' ◁ (η_ x' (𝟙_ C) ≫ (ρ_ _).hom)
  have hm : AreMates f (λ_ b).hom := by
    unfold AreMates
    rw [ExactPairing.tensor_evaluation]
    calc _ = 𝟙 _ ⊗≫ ((b ⊗ b') ◁ η_ x' (𝟙_ C) ≫ ε_ b' b ▷ (x' ⊗ 𝟙_ C)) ⊗≫
            ε_ x' (𝟙_ C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ε_ b' b ⊗≫ (𝟙_ C ◁ η_ x' (𝟙_ C) ≫ (α_ _ _ _).inv ≫ ε_ x' (𝟙_ C) ▷ 𝟙_ C) ⊗≫
            𝟙 (𝟙_ C) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [coevaluation_evaluation]; monoidal
  have h := leg_mates hi hm
  calc _ = (α_ _ _ _).inv ≫ ((𝟙_ C ⊗ b) ◁ f ≫ leg i (b' ⊗ x') (𝟙_ C ⊗ b)) ≫ (ρ_ L).inv := by
        monoidal
    _ = _ := by
        rw [← h]; monoidal

/-- The unit object passes by the unit isomorphisms. -/
theorem slide_unit (hi : IsDinaturalDual (𝟭 C) i) (b : C) :
    dualCoendSlide i (𝟙_ C) b = (λ_ _).hom ≫ i b ≫ (ρ_ L).inv := by
  rw [← leg_leftDual (i := i) b]
  let _ := (LeftRigidCategory.leftDual (𝟙_ C)).exact
  exact slide_unit_aux hi (LeftRigidCategory.leftDual (𝟙_ C)).leftDual (ᘁb : C) b

/-- The morphism for the evaluations `b ⊗ b* ⟶ 𝟙`. -/
theorem slide_evaluation (x b : C) :
    dualCoendSlide (fun b : C => ε_ (ᘁb : C) b) x b = x ◁ ε_ (ᘁb : C) b ≫ (ρ_ x).hom ≫ (λ_ x).inv := by
  have h : leg (fun b : C => ε_ (ᘁb : C) b) ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) =
      ε_ ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b) :=
    (areMates_leftDualTensorIso_inv x b).trans (by simp)
  rw [slide_eq, h, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ x ◁ ((b ⊗ (ᘁb : C)) ◁ η_ (ᘁx : C) x ≫ ε_ (ᘁb : C) b ▷ ((ᘁx : C) ⊗ x)) ⊗≫
        ε_ (ᘁx : C) x ▷ x := by monoidal
    _ = 𝟙 _ ⊗≫ x ◁ ε_ (ᘁb : C) b ⊗≫ (x ◁ η_ (ᘁx : C) x ⊗≫ ε_ (ᘁx : C) x ▷ x) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']; monoidal

variable [RightRigidCategory C] (h : IsDualCoend (𝟭 C) L i)

/-- The universal family of the conjugation coend. -/
theorem conjCoend_u (b' b : C) [ExactPairing b' b] :
    (conjCoend h).u b' = (λ_ b').hom ≫ coaction i b' b := by
  rw [← coaction_congr h.1 b' b'ᘁ b]
  rfl

omit [RightRigidCategory C] in
/-- The step of `slide_comp_β` for arbitrary duals. -/
theorem slide_comp_aux (x' x b' b : C) [ExactPairing x' x] [ExactPairing b' b] (β : L ⊗ x ⟶ x ⊗ L)
    (u : 𝟙_ C ⊗ (b' ⊗ x') ⊗ x ⟶ ((b' ⊗ x') ⊗ x) ⊗ L)
    (hu : ((λ_ _).hom ≫ coaction i (b' ⊗ x') (x ⊗ b)) ▷ x ≫ (α_ _ _ _).hom ≫ (b' ⊗ x') ◁ β =
      (α_ _ _ _).hom ≫ u ≫ (α_ _ _ _).hom)
    (hn : 𝟙_ C ◁ ((ρ_ b').inv ≫ b' ◁ η_ x' x ≫ (α_ _ _ _).inv) ≫ u =
      ((λ_ _).hom ≫ coaction i b' b) ≫ ((ρ_ b').inv ≫ b' ◁ η_ x' x ≫ (α_ _ _ _).inv) ▷ L) :
    (𝟙 _ ⊗≫ ((x ⊗ b) ⊗ b') ◁ η_ x' x ⊗≫ leg i (b' ⊗ x') (x ⊗ b) ▷ x) ≫ β = x ◁ leg i b' b := by
  have hz : (x ⊗ b) ◁ ((ρ_ b').inv ≫ b' ◁ η_ x' x ≫ (α_ _ _ _).inv) ⊗≫
      ε_ (b' ⊗ x') (x ⊗ b) ▷ x = 𝟙 _ ⊗≫ x ◁ ε_ b' b ⊗≫ 𝟙 _ := by
    rw [ExactPairing.tensor_evaluation]
    calc _ = 𝟙 _ ⊗≫ x ◁ ((b ⊗ b') ◁ η_ x' x ≫ ε_ b' b ▷ (x' ⊗ x)) ⊗≫ ε_ x' x ▷ x ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ x ◁ ε_ b' b ⊗≫ (x ◁ η_ x' x ⊗≫ ε_ x' x ▷ x) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [coevaluation_evaluation'']; monoidal
  rw [leg_eq (b' ⊗ x')]
  calc _ = 𝟙 _ ⊗≫ ((x ⊗ b) ⊗ b') ◁ η_ x' x ⊗≫ (x ⊗ b) ◁ coaction i (b' ⊗ x') (x ⊗ b) ▷ x ⊗≫
          (ε_ (b' ⊗ x') (x ⊗ b) ▷ (L ⊗ x) ≫ 𝟙_ C ◁ β) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ⊗ b') ◁ η_ x' x ⊗≫
        (x ⊗ b) ◁ (((λ_ _).hom ≫ coaction i (b' ⊗ x') (x ⊗ b)) ▷ x ≫ (α_ _ _ _).hom ≫
          (b' ⊗ x') ◁ β) ⊗≫ ε_ (b' ⊗ x') (x ⊗ b) ▷ (x ⊗ L) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ b) ◁ (𝟙_ C ◁ ((ρ_ b').inv ≫ b' ◁ η_ x' x ≫ (α_ _ _ _).inv) ≫ u) ⊗≫
          ε_ (b' ⊗ x') (x ⊗ b) ▷ (x ⊗ L) ⊗≫ 𝟙 _ := by
        rw [hu]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ b) ◁ coaction i b' b ⊗≫ ((x ⊗ b) ◁ ((ρ_ b').inv ≫ b' ◁ η_ x' x ≫
          (α_ _ _ _).inv) ⊗≫ ε_ (b' ⊗ x') (x ⊗ b) ▷ x) ▷ L ⊗≫ 𝟙 _ := by
        rw [hn]; monoidal
    _ = x ◁ (b ◁ coaction i b' b ≫ (α_ _ _ _).inv ≫ ε_ b' b ▷ L ≫ (λ_ L).hom) := by
        rw [hz]; monoidal
    _ = _ := by rw [← leg_eq]

/-- The half-braiding undoes the morphism that moves `x`. -/
theorem slide_comp_β (x b : C) : dualCoendSlide i x b ≫ (conjCoend h).β x = x ◁ i b := by
  have hu := (conjCoend h).u_β ((ᘁb : C) ⊗ (ᘁx : C)) x
  have hn := (conjCoend h).u_natural ((ρ_ (ᘁb : C)).inv ≫ (ᘁb : C) ◁ η_ (ᘁx : C) x ≫ (α_ _ _ _).inv)
  rw [conjCoend_u h (ᘁb : C) b] at hn
  rw [conjCoend_u h ((ᘁb : C) ⊗ (ᘁx : C)) (x ⊗ b)] at hu
  rw [slide_eq, ← leg_leftDual (i := i) b]
  exact slide_comp_aux _ x _ b _ _ hu hn

omit [RightRigidCategory C] in
/-- The step of `whiskerRight_comp_β` for arbitrary duals. -/
theorem leg_comp_aux (x x' b' b : C) [ExactPairing x x'] [ExactPairing b' b] (β : L ⊗ x ⟶ x ⊗ L)
    (hu : ((λ_ _).hom ≫ coaction i b' b) ▷ x ≫ (α_ _ _ _).hom ≫ b' ◁ β =
      (α_ _ _ _).hom ≫ ((λ_ _).hom ≫ coaction i (b' ⊗ x) (x' ⊗ b)) ≫ (α_ _ _ _).hom) :
    leg i b' b ▷ x ≫ β =
      𝟙 _ ⊗≫ η_ x x' ▷ ((b ⊗ b') ⊗ x) ⊗≫ x ◁ leg i (b' ⊗ x) (x' ⊗ b) := by
  rw [leg_eq b' b]
  calc _ = 𝟙 _ ⊗≫ b ◁ coaction i b' b ▷ x ⊗≫ (ε_ b' b ▷ (L ⊗ x) ≫ 𝟙_ C ◁ β) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ b ◁ (((λ_ _).hom ≫ coaction i b' b) ▷ x ≫ (α_ _ _ _).hom ≫ b' ◁ β) ⊗≫
          ε_ b' b ▷ (x ⊗ L) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ b ◁ η_ (b' ⊗ x) (x' ⊗ b) ▷ (b' ⊗ x) ⊗≫
          ((b ⊗ b' ⊗ x) ◁ leg i (b' ⊗ x) (x' ⊗ b) ≫
            ((α_ b b' x).inv ≫ ε_ b' b ▷ x ≫ (λ_ x).hom) ▷ L) ⊗≫ 𝟙 _ := by
        rw [hu]; dsimp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ (b ◁ η_ b' b ⊗≫ (b ⊗ b') ◁ η_ x x' ▷ b ⊗≫ ε_ b' b ▷ (x ⊗ x' ⊗ b)) ▷ (b' ⊗ x) ⊗≫
          x ◁ leg i (b' ⊗ x) (x' ⊗ b) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ExactPairing.tensor_coevaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ (b ◁ η_ b' b ⊗≫ ((b ⊗ b') ◁ (η_ x x' ▷ b) ≫ ε_ b' b ▷ ((x ⊗ x') ⊗ b))) ▷
          (b' ⊗ x) ⊗≫ x ◁ leg i (b' ⊗ x) (x' ⊗ b) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((b ◁ η_ b' b ⊗≫ ε_ b' b ▷ b) ⊗≫ η_ x x' ▷ b) ▷ (b' ⊗ x) ⊗≫
          x ◁ leg i (b' ⊗ x) (x' ⊗ b) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [coevaluation_evaluation'']; monoidal

/-- The half-braiding on the component at `b`: `x` leaves on the left. -/
theorem whiskerRight_comp_β (x b : C) : i b ▷ x ≫ (conjCoend h).β x =
    𝟙 _ ⊗≫ η_ x xᘁ ▷ ((b ⊗ (ᘁb : C)) ⊗ x) ⊗≫ x ◁ leg i ((ᘁb : C) ⊗ x) (xᘁ ⊗ b) := by
  have hu := (conjCoend h).u_β (ᘁb : C) x
  rw [conjCoend_u h (ᘁb : C) b, conjCoend_u h ((ᘁb : C) ⊗ x) (xᘁ ⊗ b)] at hu
  rw [← leg_leftDual (i := i) b]
  exact leg_comp_aux x xᘁ (ᘁb : C) b _ hu

/-- The half-braiding of the coend. -/
def halfBraiding : HalfBraiding L :=
  (conjCoend h).halfBraiding

/-- The inverse of the half-braiding on the component at `b`. -/
theorem whiskerLeft_comp_halfBraiding_inv (x b : C) :
    x ◁ i b ≫ ((halfBraiding h).β x).inv = dualCoendSlide i x b := by
  rw [Iso.comp_inv_eq]
  exact (slide_comp_β h x b).symm

/-- An isomorphism whose inverse moves `x` is the half-braiding. -/
theorem hom_eq_β {x : C} (e : L ⊗ x ≅ x ⊗ L) (he : ∀ b, x ◁ i b ≫ e.inv = dualCoendSlide i x b) :
    e.hom = (conjCoend h).β x := by
  have h1 : e.inv = ((halfBraiding h).β x).inv := whiskerLeft_hom_ext h x fun b => by
    rw [he, whiskerLeft_comp_halfBraiding_inv]
  exact congrArg Iso.hom (Iso.ext_inv h1)

/-- There is exactly one half-braiding whose inverses move the objects `x` on the components. -/
theorem existsUnique_halfBraiding (h : IsDualCoend (𝟭 C) L i) :
    ∃! β : HalfBraiding L, ∀ x b : C, x ◁ i b ≫ (β.β x).inv = dualCoendSlide i x b := by
  refine ⟨halfBraiding h, whiskerLeft_comp_halfBraiding_inv h, fun β hβ => ?_⟩
  have e : ∀ x, β.β x = (halfBraiding h).β x := fun x => Iso.ext_inv <|
    (h.existsUnique_whiskerLeft_comp (ᘁx : C) x _ fun _ _ f => slide_dinatural h.1 x f).unique
      (hβ x) (whiskerLeft_comp_halfBraiding_inv h x)
  cases β
  congr
  exact funext e

end Published3.DualCoend

end