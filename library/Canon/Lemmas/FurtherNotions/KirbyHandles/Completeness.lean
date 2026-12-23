/-
Normal forms of the same Kirby tangle are joined by steps.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Passing
import Canon.Lemmas.FurtherNotions.KirbyHandles.Recovery

/-!
# Completeness of the steps between normal forms

Two normal forms have the same Kirby tangle exactly when they are joined by steps.  The steps change
the last handles of a row.  Since handles change places, the same moves are possible for all
handles, also below further handles and tangles.

## Main definitions

* `FurtherNotions.KirbyHandles.NormalForm.Joined`: two forms are joined by steps below everything else.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.toHom_eq_iff`: the steps generate all 2-deformations.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles.NormalForm

open AdjoinedStates Undotted

/-- Two forms are joined by steps, whatever follows them. -/
def Joined {A B : Undotted} (x y : Form legs A B) : Prop :=
  ∀ (D : Undotted) (z : Form legs B D),
    Relation.EqvGen (Step (a := A.rank) (b := D.rank)) (x.comp z) (y.comp z)

namespace Joined

variable {A B D X Z : Undotted}

/-- Every form is joined to itself. -/
theorem refl (x : Form legs A B) : Joined x x :=
  fun _ _ => .refl _

/-- Forms are joined in both directions. -/
theorem symm {x y : Form legs A B} (h : Joined x y) : Joined y x :=
  fun D z => (h D z).symm

/-- Two forms joined to a third one are joined to each other. -/
theorem trans {x y z : Form legs A B} (h : Joined x y) (h' : Joined y z) : Joined x z :=
  fun D w => (h D w).trans _ _ _ (h' D w)

/-- Joined forms stay joined when a further form follows. -/
theorem comp {x y : Form legs A B} (h : Joined x y) (z : Form legs B D) :
    Joined (x.comp z) (y.comp z) := by
  intro E w
  rw [Form.comp_assoc, Form.comp_assoc]
  exact h E _

/-- Joined forms stay joined when an undotted tangle follows. -/
theorem post {x y : Form legs A B} (h : Joined x y) (f : B ⟶ D) :
    Joined (x.post f) (y.post f) :=
  h.comp (Form.ofHom f)

/-- Joined forms stay joined when a handle is added. -/
theorem state {x y : Form legs A B} (h : Joined x y) (n : ℕ) :
    Joined (x.state n) (y.state n) := by
  have e (x : Form legs A B) : x.state n = x.comp ((Form.ofHom (𝟙 B)).state n) := by
    rw [Form.comp_state, Form.comp_ofHom, Form.post_id]
  rw [e x, e y]
  exact h.comp _

/-- A form consists of its handles, followed by its undotted tangle. -/
theorem eq_post (x : Form legs A B) :
    x = Form.post (⟨x.states, 𝟙 _⟩ : Form legs A (withStates legs A x.states)) x.hom := by
  rw [Form.post, Category.id_comp]

/-- The exchange of two bundles commutes with undotted tangles on their left. -/
theorem exchange_naturality {W W' : Undotted} (h : W ⟶ W') (X Y : Undotted) :
    (h ▷ X) ▷ Y ≫ (exchange W' X Y).hom = (exchange W X Y).hom ≫ (h ▷ Y) ▷ X := by
  simp only [exchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp

/-- Two handles change places. -/
theorem exchange (x : Form legs A B) (m n : ℕ) :
    Joined (((x.state m).state n).post (exchange B (legs m) (legs n)).hom)
      ((x.state n).state m) := by
  intro D z
  rw [eq_post x]
  simp only [Form.state_post, Form.post_post, exchange_naturality]
  rw [← Form.post_post, ← Form.comp_ofHom, ← Form.comp_ofHom _ ((x.hom ▷ legs n) ▷ legs m),
    Form.comp_assoc _ _ z, Form.comp_assoc _ _ z]
  exact .rel _ _ (Step.exchange (a := A.rank) (b := D.rank) x.states _ m n _)

/-- The exchange of two bundles is natural in the second one. -/
theorem exchange_whiskerLeft (B W : Undotted) {X Y : Undotted} (f : X ⟶ Y) :
    (B ⊗ W) ◁ f ≫ (AdjoinedStates.exchange B W Y).hom =
      (AdjoinedStates.exchange B W X).hom ≫ (B ◁ f) ▷ W := by
  calc _ = (α_ B W X).hom ≫ B ◁ (W ◁ f ≫ (β_ W Y).hom) ≫ (α_ B Y W).inv := by
        rw [exchange_hom]
        monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_naturality_right, exchange_hom]
        monoidal

/-- A handle changes places with further handles and the tangle above them. -/
theorem state_attach (x : Form legs A B) (s : Form legs (𝟙_ Undotted) X) (n : ℕ) :
    Joined ((x.attach s).state n)
      (((x.state n).attach s).post (AdjoinedStates.exchange B (legs n) X).hom) := by
  induction s using Form.induction with
  | id =>
    rw [Form.attach_ofHom, Form.attach_ofHom, Form.state_post, Form.post_post, exchange_hom,
      braiding_tensorUnit_right]
    have e : ((ρ_ B).inv ≫ B ◁ 𝟙 (𝟙_ Undotted)) ▷ legs n =
        ((ρ_ (B ⊗ legs n)).inv ≫ (B ⊗ legs n) ◁ 𝟙 (𝟙_ Undotted)) ≫
          (α_ B (legs n) (𝟙_ Undotted)).hom ≫
            B ◁ ((ρ_ (legs n)).hom ≫ (λ_ (legs n)).inv) ≫ (α_ B (𝟙_ Undotted) (legs n)).inv := by
      monoidal
    rw [e]
    exact refl _
  | @state X s m ih =>
    rw [Form.attach_state, Form.attach_state, Form.state_post, Form.post_post]
    have h := ((exchange (x.attach s) n m).symm.trans ((ih.state m).post _)).post
      ((α_ B X (legs m)).hom ▷ legs n)
    rw [Form.state_post, Form.post_post, Form.post_post, Extended.exchange_tensor] at h
    exact h
  | @post X Y s f ih =>
    rw [Form.attach_post, Form.attach_post, Form.state_post, Form.post_post, exchange_whiskerLeft,
      ← Form.post_post]
    exact ih.post _

/-- Further handles and tangles may be placed beside a form that starts from nothing. -/
theorem exists_attach_comp (x : Form legs A B) (z : Form legs (B ⊗ X) D) :
    ∃ (E : Undotted) (y : Form legs A E) (T : E ⊗ X ⟶ D), ∀ s : Form legs (𝟙_ Undotted) X,
      Joined ((x.attach s).comp z) ((y.attach s).post T) := by
  induction z using Form.induction with
  | id =>
    refine ⟨B, x, 𝟙 _, fun s => ?_⟩
    exact refl _
  | state z n ih =>
    obtain ⟨E, y, T, h⟩ := ih
    refine ⟨_, y.state n, (AdjoinedStates.exchange E (legs n) X).hom ≫ T ▷ legs n, fun s => ?_⟩
    rw [Form.comp_state, ← Form.post_post]
    refine ((h s).state n).trans ?_
    rw [Form.state_post]
    exact (state_attach y s n).post _
  | post z f ih =>
    obtain ⟨E, y, T, h⟩ := ih
    refine ⟨E, y, T ≫ f, fun s => ?_⟩
    rw [Form.comp_post, ← Form.post_post]
    exact (h s).post f

/-- Joined forms are joined by steps. -/
theorem eqvGen {x y : Form legs A B} (h : Joined x y) :
    Relation.EqvGen (Step (a := A.rank) (b := B.rank)) x y := by
  have h' := h B (Form.ofHom (𝟙 B))
  rwa [Form.comp_ofHom, Form.comp_ofHom, Form.post_id, Form.post_id] at h'

/-- The moves of the last handles are possible everywhere. -/
theorem move (x : Form legs A B) {s t : Form legs (𝟙_ Undotted) X} (h : Move X s t) :
    Joined (x.attach s) (x.attach t) := by
  intro D z
  obtain ⟨E, y, T, h'⟩ := exists_attach_comp x z
  refine ((h' s).eqvGen.trans _ _ _ ?_).trans _ _ _ (h' t).eqvGen.symm
  rw [eq_post y, Form.post_attach, Form.post_attach, Form.post_post, Form.post_post]
  exact .rel _ _ (Step.move (a := A.rank) (b := D.rank) y.states h _)

/-- A strand passes in front of the strands on the left foot of a handle or behind them. -/
theorem passLeft (x : Form legs A (B ⊗ bundle 1)) (n : ℕ) :
    Joined ((x.state n).post ((α_ B (bundle 1) (legs n)).hom ≫ B ◁ ((α_ _ _ _).inv ≫
        (β_ (bundle 1) (bundle n)).hom ▷ bundle n)))
      ((x.state n).post ((α_ B (bundle 1) (legs n)).hom ≫ B ◁ ((α_ _ _ _).inv ≫
        (β_ (bundle n) (bundle 1)).inv ▷ bundle n))) := by
  let := pairing 1
  have h := (move x (Move.passLeft n)).post ((α_ B (bundle 1) _).hom ≫ B ◁ ((α_ _ _ _).inv ≫
    ε_ (bundle 1) (bundle 1) ▷ ((bundle n ⊗ bundle 1) ⊗ bundle n) ≫ (λ_ _).hom))
  simp only [NormalForm.attach_feet, Form.attach_post, Form.attach_state, Form.attach_ofHom,
    Form.state_post, Form.post_post] at h
  rw [show cupOne = η_ (bundle 1) (bundle 1) from minima_one.symm] at h
  rwa [Passing.comp_left, Passing.comp_left] at h

/-- A strand passes in front of the strands on the right foot of a handle or behind them. -/
theorem passRight (x : Form legs A (B ⊗ bundle 1)) (n : ℕ)
    (k : bundle 1 ⊗ bundle n ⟶ bundle n ⊗ bundle 1) :
    Joined ((x.state n).post ((α_ B (bundle 1) (legs n)).hom ≫ B ◁ ((α_ _ _ _).inv ≫
        k ▷ bundle n ≫ (α_ _ _ _).hom ≫ bundle n ◁ (β_ (bundle 1) (bundle n)).hom)))
      ((x.state n).post ((α_ B (bundle 1) (legs n)).hom ≫ B ◁ ((α_ _ _ _).inv ≫
        k ▷ bundle n ≫ (α_ _ _ _).hom ≫ bundle n ◁ (β_ (bundle n) (bundle 1)).inv))) := by
  let := pairing 1
  have h := (move x (Move.passRight n)).post ((α_ B (bundle 1) _).hom ≫ B ◁ ((α_ _ _ _).inv ≫
    k ▷ ((bundle 1 ⊗ bundle n) ⊗ bundle 1) ≫ (α_ _ _ _).hom ≫
      bundle n ◁ (bundle 1 ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        ε_ (bundle 1) (bundle 1) ▷ (bundle n ⊗ bundle 1) ≫ (λ_ _).hom)))
  simp only [NormalForm.attach_feet, Form.attach_post, Form.attach_ofHom, Form.post_post] at h
  rw [show cupOne = η_ (bundle 1) (bundle 1) from minima_one.symm] at h
  rw [Passing.comp_right, Passing.comp_right, Passing.turned_braiding,
    Passing.turned_braiding_inv] at h
  exact h.symm

/-- One strand passes in front of a handle or behind it. -/
theorem passOne (x : Form legs A (B ⊗ bundle 1)) (n : ℕ) :
    Joined ((x.state n).post (AdjoinedStates.exchange B (bundle 1) (legs n)).hom)
      ((x.state n).post (AdjoinedStates.exchange B (legs n) (bundle 1)).inv) := by
  have h := (passRight x n (β_ (bundle 1) (bundle n)).hom).post
    (B ◁ (α_ _ _ _).inv ≫ (α_ B (legs n) (bundle 1)).inv)
  have h' := (passLeft x n).post
    (B ◁ ((α_ _ _ _).hom ≫ bundle n ◁ (β_ (bundle n) (bundle 1)).inv ≫ (α_ _ _ _).inv) ≫
      (α_ B (legs n) (bundle 1)).inv)
  simp only [Form.post_post, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h h'
  simp only [exchange_hom, exchange_inv, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h.trans h'

/-- If each of two bundles may pass in front of a handle or behind it, then so may both side by
side. -/
theorem pass_tensor {W : Undotted} {n : ℕ}
    (hZ : ∀ {B : Undotted} (x : Form legs A (B ⊗ Z)),
      Joined ((x.state n).post (AdjoinedStates.exchange B Z (legs n)).hom)
        ((x.state n).post (AdjoinedStates.exchange B (legs n) Z).inv))
    (hW : ∀ {B : Undotted} (x : Form legs A (B ⊗ W)),
      Joined ((x.state n).post (AdjoinedStates.exchange B W (legs n)).hom)
        ((x.state n).post (AdjoinedStates.exchange B (legs n) W).inv))
    (x : Form legs A (B ⊗ (Z ⊗ W))) :
    Joined ((x.state n).post (AdjoinedStates.exchange B (Z ⊗ W) (legs n)).hom)
      ((x.state n).post (AdjoinedStates.exchange B (legs n) (Z ⊗ W)).inv) := by
  rw [Passing.exchange_tensor_left, Passing.exchange_tensor_right_inv]
  have h := (hW (x.post (α_ B Z W).inv)).post
    ((AdjoinedStates.exchange B Z (legs n)).hom ▷ W ≫ (α_ _ _ _).hom)
  have h' := (hZ ((x.post (α_ B Z W).inv).post (AdjoinedStates.exchange B Z W).hom)).post
    ((α_ (B ⊗ W) (legs n) Z).hom ≫ (AdjoinedStates.exchange B (legs n ⊗ Z) W).inv ≫
      (α_ B (legs n) Z).inv ▷ W ≫ (α_ _ _ _).hom)
  have e := Passing.exchange_inv_comp B (W := W) (β_ Z (legs n)).hom
  have e' := Passing.exchange_inv_comp B (W := W) (β_ (legs n) Z).inv
  rw [← exchange_hom, ← exchange_hom] at e
  rw [← exchange_inv, ← exchange_inv] at e'
  simp only [Form.state_post, Form.post_post, comp_whiskerRight, Category.assoc] at h h' ⊢
  refine h.trans ?_
  rw [reassoc_of% e, reassoc_of% e']
  exact h'

/-- Strands pass in front of a handle or behind it. -/
theorem pass (x : Form legs A (B ⊗ Z)) (n : ℕ) :
    Joined ((x.state n).post (AdjoinedStates.exchange B Z (legs n)).hom)
      ((x.state n).post (AdjoinedStates.exchange B (legs n) Z).inv) := by
  obtain ⟨k⟩ := Z
  induction k generalizing B with
  | zero =>
    have e : (AdjoinedStates.exchange B (𝟙_ Undotted) (legs n)).hom =
        (AdjoinedStates.exchange B (legs n) (𝟙_ Undotted)).inv := by
      rw [exchange_hom, exchange_inv, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
    rw [show (AdjoinedStates.exchange B (bundle 0) (legs n)).hom = _ from e]
    exact refl _
  | succ k ih => exact pass_tensor (Z := bundle k) (W := bundle 1) ih (passOne · n) x

/-- Forms related by the moves of handles are joined. -/
theorem of_rel {x y : Form legs A B} (h : Rel legs Move x y) : Joined x y := by
  induction h with
  | refl x => exact refl x
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | post f _ ih => exact ih.post f
  | state n _ ih => exact ih.state n
  | exchange x m n => exact exchange x m n
  | pass x n => exact pass x n
  | given x h => exact move x h

end Joined

/-- **The steps generate all 2-deformations.**  Two normal forms have the same Kirby tangle exactly
when they are joined by steps. -/
theorem toHom_eq_iff {a b : ℕ} {x y : NormalForm a b} :
    x.toHom = y.toHom ↔ Relation.EqvGen Step x y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Handled.ofKirby.map (show formHom x = formHom y from h)
    rw [Handled.ofKirby_formHom, Handled.ofKirby_formHom] at h'
    exact (Joined.of_rel (Extended.homMk_eq_iff.1 h')).eqvGen
  · induction h with
    | rel x y h => exact toHom_eq_of_step h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'

end FurtherNotions.KirbyHandles.NormalForm
