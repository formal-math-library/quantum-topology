/-
Admissible classes are fixed by the identity diagrams.
-/
import Canon.Lemmas.FurtherTheory.Kirby.AbsorbInduction
import Canon.Lemmas.FurtherTheory.Kirby.AdmissibleFixed

/-!
# The morphisms of handlebodies are the admissible classes

The bent action may be turned round the maxima of a pair, so an admissible class absorbs the
identity diagram at the bottom as well as at the top.  With the converse this identifies the
morphisms of handlebodies with the classes of admissible diagrams.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

namespace FurtherTheory.KirbyArcs

section Generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C} [ExactPairing X X]

/-- An arc pair with a coupon between its inner legs is its own transpose. -/
theorem bend_act_turn (R : X ⊗ X ⟶ X ⊗ X)
    (h : letI : ExactPairing (X ⊗ X) (X ⊗ X) := ExactPairing.tensor
      R ▷ (X ⊗ X) ≫ ε_ (X ⊗ X) (X ⊗ X) = (X ⊗ X) ◁ R ≫ ε_ (X ⊗ X) (X ⊗ X)) :
    letI : ExactPairing (X ⊗ X) (X ⊗ X) := ExactPairing.tensor
    LoopTurn.bend (LoopTurn.act R) ▷ (X ⊗ X) ≫ ε_ (X ⊗ X) (X ⊗ X) =
      (X ⊗ X) ◁ LoopTurn.bend (LoopTurn.act R) ≫ ε_ (X ⊗ X) (X ⊗ X) := by
  let : ExactPairing (X ⊗ X) (X ⊗ X) := ExactPairing.tensor
  rw [ExactPairing.tensor_evaluation] at h ⊢
  have hl : LoopTurn.bend (LoopTurn.act R) ▷ (X ⊗ X) ⊗≫ X ◁ ε_ X X ▷ X ⊗≫ ε_ X X =
      (LoopTurn.bend (LoopTurn.act R) ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫
        X ◁ ((α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom)) ≫ ε_ X X := by monoidal
  rw [LoopTurn.bend_whiskerRight_merge] at hl
  refine Eq.trans (Eq.trans (by monoidal) hl) ?_
  symm
  calc _ = 𝟙 _ ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ η_ X X ⊗≫
        X ◁ ((X ⊗ X) ◁ R ≫ (𝟙 _ ⊗≫ X ◁ ε_ X X ▷ X ⊗≫ ε_ X X)) ▷ X ⊗≫ ε_ X X := by
        simp only [LoopTurn.bend, LoopTurn.act]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ η_ X X ⊗≫
        X ◁ (R ▷ (X ⊗ X) ≫ (𝟙 _ ⊗≫ X ◁ ε_ X X ▷ X ⊗≫ ε_ X X)) ▷ X ⊗≫ ε_ X X := by
        rw [← h]
    _ = 𝟙 _ ⊗≫ (((X ⊗ X) ⊗ (X ⊗ X)) ◁ η_ X X ≫
          (𝟙 ((X ⊗ X) ⊗ (X ⊗ X)) ⊗≫ X ◁ R ▷ X ⊗≫ (X ⊗ X) ◁ ε_ X X ⊗≫ 𝟙 (X ⊗ X)) ▷ (X ⊗ X)) ⊗≫
        X ◁ ε_ X X ▷ X ⊗≫ ε_ X X := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ R ▷ X ⊗≫ (X ⊗ X) ◁ ε_ X X ⊗≫
        X ◁ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ ε_ X X := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ R ▷ X ⊗≫ ((X ⊗ X) ◁ ε_ X X ≫ ε_ X X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [LoopTurn.act]
        monoidal

/-- A coupon which is its own transpose is absorbed below when the bent class absorbs it above. -/
theorem absorb_below [ExactPairing Y Y] {M B : C} (G : M ⊗ Y ⟶ B) (P : Y ⟶ Y)
    (hP : P ▷ Y ≫ ε_ Y Y = Y ◁ P ≫ ε_ Y Y)
    (h : ((ρ_ M).inv ≫ M ◁ η_ Y Y ≫ (α_ M Y Y).inv ≫ G ▷ Y) ≫ B ◁ P =
      (ρ_ M).inv ≫ M ◁ η_ Y Y ≫ (α_ M Y Y).inv ≫ G ▷ Y) :
    M ◁ P ≫ G = G := by
  have z : ∀ H : M ⊗ Y ⟶ B,
      ((ρ_ M).inv ≫ M ◁ η_ Y Y ≫ (α_ M Y Y).inv ≫ H ▷ Y) ▷ Y ≫ (α_ B Y Y).hom ≫
        B ◁ ε_ Y Y ≫ (ρ_ B).hom = H := by
    intro H
    calc _ = 𝟙 _ ⊗≫ M ◁ η_ Y Y ▷ Y ⊗≫ (H ▷ (Y ⊗ Y) ≫ B ◁ ε_ Y Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ M ◁ (η_ Y Y ▷ Y ⊗≫ Y ◁ ε_ Y Y) ⊗≫ H ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  let G' : M ⟶ B ⊗ Y := (ρ_ M).inv ≫ M ◁ η_ Y Y ≫ (α_ M Y Y).inv ≫ G ▷ Y
  calc M ◁ P ≫ G = M ◁ P ≫ G' ▷ Y ≫ (α_ B Y Y).hom ≫ B ◁ ε_ Y Y ≫ (ρ_ B).hom := by
        rw [z G]
    _ = 𝟙 _ ⊗≫ G' ▷ Y ⊗≫ B ◁ (Y ◁ P ≫ ε_ Y Y) ⊗≫ 𝟙 _ := by
        rw [← Category.assoc (M ◁ P), whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (G' ≫ B ◁ P) ▷ Y ⊗≫ B ◁ ε_ Y Y ⊗≫ 𝟙 _ := by
        rw [← hP]
        monoidal
    _ = G' ▷ Y ≫ (α_ B Y Y).hom ≫ B ◁ ε_ Y Y ≫ (ρ_ B).hom := by
        rw [show G' ≫ B ◁ P = G' from h]
        monoidal
    _ = G := z G

end Generic

attribute [local instance] strandPairing

/-- The bent action is its own transpose. -/
theorem proj_turn :
    letI : ExactPairing pair pair := ExactPairing.tensor
    proj ▷ pair ≫ ε_ pair pair = pair ◁ proj ≫ ε_ pair pair := by
  refine bend_act_turn (ringAt (strand ⊗ strand)) ?_
  rw [tensor_strand_evaluation]
  exact ringAt_turn pair

/-- A class absorbs at two bottom ends which every labelling labels alike. -/
theorem absorb_bottom {B : KirbyTangleCat} (L R : KirbyTangleCat)
    (T : (L ⊗ pair) ⊗ R ⟶ B)
    (hT : ∀ x y, HasLabels T x y → x[L.ends]? = x[L.ends + 1]?) :
    (L ◁ proj) ▷ R ≫ T = T := by
  let : ExactPairing pair pair := ExactPairing.tensor
  let M := L ⊗ R
  let G : M ⊗ pair ⟶ B := (moveOut L pair R).inv ≫ T
  let G' : M ⟶ B ⊗ pair := (ρ_ M).inv ≫ M ◁ η_ pair pair ≫ (α_ M pair pair).inv ≫ G ▷ pair
  have hη : η_ pair pair = homMk (KirbyDiagram.nestedCup 2) := tensor_strand_coevaluation
  obtain ⟨x, y, ⟨F, eF, hF⟩, hy⟩ := absorbsJoined G'
  obtain ⟨T₀, rfl⟩ := homMk_surjective T
  let F' : KirbyDiagram M.ends (B.ends + 2) :=
    ((KirbyDiagram.id M.ends).tensor (KirbyDiagram.nestedCup 2)).comp
      ((KirbyDiagram.strands (Nat.add_assoc M.ends 2 2).symm).comp
        (((((KirbyDiagram.strands (Nat.add_assoc L.ends R.ends 2)).comp
          (((KirbyDiagram.id L.ends).tensor (KirbyDiagram.crossingInv 2 R.ends)).comp
            (KirbyDiagram.strands (Nat.add_assoc L.ends 2 R.ends).symm))).comp T₀)).tensor
              (KirbyDiagram.id 2)))
  have eF' : (homMk F' : M ⟶ B ⊗ pair) = G' := by
    simp only [F', G', G, hη, homMk_comp, homMk_strands, moveOut, Iso.trans_inv,
      whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, KirbyTangleCat.rightUnitor_eq,
      KirbyTangleCat.associator_eq, eqToIso.inv, eqToIso.hom]
    repeat erw [Category.id_comp]
    congr 1
    refine congrArg (fun t => t ▷ pair) (?_ :
      homMk (((KirbyDiagram.strands (Nat.add_assoc L.ends R.ends 2)).comp
          (((KirbyDiagram.id L.ends).tensor (KirbyDiagram.crossingInv 2 R.ends)).comp
            (KirbyDiagram.strands (Nat.add_assoc L.ends 2 R.ends).symm))).comp T₀) = _)
    simp only [homMk_comp, homMk_strands, Category.assoc]
    repeat erw [Category.id_comp]
    rfl
  have hF' := (arcLabels_iff (Quotient.exact (eF.trans eF'.symm)) x y).1 hF
  obtain ⟨z, h₁, h₂⟩ := hF'
  obtain ⟨x₁, x₂, z₁, z₂, rfl, rfl, ⟨rfl, hx₁⟩, hc⟩ := h₁
  obtain ⟨rfl, d, hd, rfl⟩ := (arcLabels_nestedCup 2 _ _).1 hc
  obtain ⟨d₁, d₂, rfl⟩ := List.length_eq_two.1 hd
  rw [arcLabels_strands_comp] at h₂
  obtain ⟨p, q, p', q', e, rfl, ⟨r, h₃, hT₀⟩, rfl, hq⟩ := h₂
  obtain ⟨rfl, rfl⟩ := List.append_inj' (s₁ := x₁ ++ [d₁, d₂]) (t₁ := [d₂, d₁]) (s₂ := p) (t₂ := q)
    (by simpa using e) (by simp [hq])
  rw [arcLabels_strands_comp, arcLabels_comp_strands] at h₃
  obtain ⟨u, v, u', v', e', rfl, ⟨rfl, hu⟩, a, b, ha, hb, rfl, rfl⟩ := h₃
  obtain ⟨e'', rfl⟩ := List.append_inj' (s₁ := x₁) (t₁ := [d₁, d₂]) (s₂ := u ++ b) (t₂ := a)
    (by simpa [List.append_assoc] using e') (by simp [ha])
  have hd' : d₁ = d₂ := by
    have k := hT _ _ ⟨T₀, rfl, hT₀⟩
    rw [← hu] at k
    simpa [List.getElem?_append_right] using k
  have hp' : p'.length = B.ends := (arcLabels_length hT₀).2
  have hG : Fixed (G' ≫ (𝟙 (B ⊗ pair))) := by
    refine hy B.ends (B.ends + 1) (show B.ends < B.ends + (1 + 1) by omega)
      (show B.ends + 1 < B.ends + (1 + 1) by omega) (by omega) ?_ B (𝟙 _)
      (carries_id ?_) (carries_id ?_)
    · simp [← hp', hd']
    · exact (show B.ends < B.ends + (1 + 1) by omega)
    · exact (show B.ends + 1 < B.ends + (1 + 1) by omega)
  rw [Category.comp_id] at hG
  have k := absorb_below G proj proj_turn hG
  rw [← cancel_epi (moveOut L pair R).inv, ← Category.assoc]
  refine Eq.trans ?_ k
  rw [show M ◁ proj ≫ G = (M ◁ proj ≫ (moveOut L pair R).inv) ≫ homMk T₀ from
    (Category.assoc _ _ _).symm]
  congr 1
  rw [← cancel_mono (moveOut L pair R).hom]
  simp only [Category.assoc, moveOut_naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, M]

/-- A class absorbs at two top ends which every labelling labels alike. -/
theorem absorb_top {A : KirbyTangleCat} (L R : KirbyTangleCat) (T : A ⟶ (L ⊗ pair) ⊗ R)
    (hT : ∀ x y, HasLabels T x y → y[L.ends]? = y[L.ends + 1]?) :
    T ≫ (L ◁ proj) ▷ R = T := by
  obtain ⟨x, y, hxy, h⟩ := absorbsJoined T
  have h₀ := (carries_moveOut_inner L R (D := pair) (i := 0) (show 0 < 1 + 1 by omega)).1
  have h₁ := (carries_moveOut_inner L R (D := pair) (i := 1) (show 1 < 1 + 1 by omega)).1
  simp only [Nat.add_zero, ← Nat.add_assoc] at h₀ h₁
  have k : Fixed (T ≫ (moveOut L pair R).hom) :=
    h L.ends (L.ends + 1) (show L.ends < L.ends + (1 + 1) + R.ends by omega)
      (show L.ends + 1 < L.ends + (1 + 1) + R.ends by omega) (by omega) (hT x y hxy) _ _ h₀ h₁
  rw [← cancel_mono (moveOut L pair R).hom, Category.assoc, moveOut_naturality, ← Category.assoc]
  exact k

theorem idClass_whiskerRight (h : ℕ) (Q : KirbyTangleCat) :
    HEq (idClass (h + 1) ▷ Q) (((KirbyTangleCat.mk (2 * h)) ◁ proj) ▷ Q ≫
      (α_ (KirbyTangleCat.mk (2 * h)) pair Q).hom ≫ idClass h ▷ (pair ⊗ Q) ≫
        (α_ (KirbyTangleCat.mk (2 * h)) pair Q).inv) := by
  refine heq_of_eq ?_
  rw [idClass_succ, HandlebodyCat.idClass_one, ← whiskerRight_tensor_symm, tensorHom_def']
  exact comp_whiskerRight _ _ _

/-- An admissible class at the top. -/
theorem comp_idClass_of_labels {A : KirbyTangleCat} : ∀ (h : ℕ) (Q : KirbyTangleCat)
    (T : A ⟶ (KirbyTangleCat.mk (2 * h)) ⊗ Q),
    (∀ x y, HasLabels T x y → ∀ s, s < h → y[2 * s]? = y[2 * s + 1]?) →
      T ≫ idClass h ▷ Q = T
  | 0, Q, T, _ => by
    rw [show idClass 0 = 𝟙 (KirbyTangleCat.mk (2 * 0)) from homMk_id 0, id_whiskerRight,
      Category.comp_id]
  | h + 1, Q, T, hT => by
    let L : KirbyTangleCat := ⟨2 * h⟩
    let S : A ⟶ (L ⊗ pair) ⊗ Q := T
    have e₁ : S ≫ (L ◁ proj) ▷ Q = S :=
      absorb_top L Q S fun x y k => hT x y k h h.lt_succ_self
    have e₂ : (S ≫ (α_ L pair Q).hom) ≫ idClass h ▷ (pair ⊗ Q) = S ≫ (α_ L pair Q).hom := by
      refine comp_idClass_of_labels h (pair ⊗ Q) _ fun x y k s hs => ?_
      have hc : HasLabels ((S ≫ (α_ L pair Q).hom) ≫ (α_ L pair Q).inv) x y := by
        refine k.comp ?_
        rw [KirbyTangleCat.associator_eq, eqToIso.inv]
        exact hasLabels_eqToHom _ k.length.2
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hc
      exact hT x y hc s (by omega)
    change S ≫ (idClass (h + 1) ▷ Q : (L ⊗ pair) ⊗ Q ⟶ (L ⊗ pair) ⊗ Q) = S
    rw [eq_of_heq (idClass_whiskerRight h Q), reassoc_of% e₁, ← Category.assoc, ← Category.assoc,
      e₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An admissible class at the bottom. -/
theorem idClass_comp_of_labels {B : KirbyTangleCat} : ∀ (g : ℕ) (Q : KirbyTangleCat)
    (T : (KirbyTangleCat.mk (2 * g)) ⊗ Q ⟶ B),
    (∀ x y, HasLabels T x y → ∀ s, s < g → x[2 * s]? = x[2 * s + 1]?) →
      idClass g ▷ Q ≫ T = T
  | 0, Q, T, _ => by
    rw [show idClass 0 = 𝟙 (KirbyTangleCat.mk (2 * 0)) from homMk_id 0, id_whiskerRight,
      Category.id_comp]
  | g + 1, Q, T, hT => by
    let L : KirbyTangleCat := ⟨2 * g⟩
    let S : (L ⊗ pair) ⊗ Q ⟶ B := T
    have e₁ : (L ◁ proj) ▷ Q ≫ S = S :=
      absorb_bottom L Q S fun x y k => hT x y k g g.lt_succ_self
    have e₂ : idClass g ▷ (pair ⊗ Q) ≫ (α_ L pair Q).inv ≫ S = (α_ L pair Q).inv ≫ S := by
      refine idClass_comp_of_labels g (pair ⊗ Q) _ fun x y k s hs => ?_
      have hc : HasLabels ((α_ L pair Q).hom ≫ (α_ L pair Q).inv ≫ S) x y := by
        refine HasLabels.comp ?_ k
        rw [KirbyTangleCat.associator_eq, eqToIso.hom]
        refine hasLabels_eqToHom _ (k.length.1.trans ?_)
        change 2 * g + (2 + Q.ends) = 2 * g + 2 + Q.ends
        omega
      rw [Iso.hom_inv_id_assoc] at hc
      exact hT x y hc s (by omega)
    change (idClass (g + 1) ▷ Q : (L ⊗ pair) ⊗ Q ⟶ (L ⊗ pair) ⊗ Q) ≫ S = S
    rw [eq_of_heq (idClass_whiskerRight g Q)]
    simp only [Category.assoc]
    rw [e₂, Iso.hom_inv_id_assoc, e₁]

theorem Paired.getElem?_eq : ∀ {s : ℕ} {x : List ℕ}, Paired s x →
    ∀ k, k < s → x[2 * k]? = x[2 * k + 1]?
  | s + 1, x, ⟨x', c, e, h⟩, k, hk => by
    have hl := h.length_eq
    subst e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact Paired.getElem?_eq h k h'
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl,
        Nat.sub_self, Nat.add_sub_cancel_left]
      rfl

/-- The identity diagrams fix the class of an admissible diagram on both sides. -/
theorem fixed_of_isAdmissible {g h : ℕ} {T : KirbyDiagram (2 * g) (2 * h)} (hT : IsAdmissible T) :
    idClass g ≫ homMk T = homMk T ∧ homMk T ≫ idClass h = homMk T := by
  have hp : ∀ x y, HasLabels (homMk T) x y → Paired g x ∧ Paired h y := by
    rintro x y ⟨F, eF, hF⟩
    exact (isAdmissible_iff_paired.1 hT x y).1 ((arcLabels_iff (Quotient.exact eF) x y).1 hF)
  let U := 𝟙_ KirbyTangleCat
  constructor
  · have k := idClass_comp_of_labels g U ((ρ_ _).hom ≫ homMk T) fun x y k s hs => by
      have hc : HasLabels ((ρ_ (KirbyTangleCat.mk (2 * g))).inv ≫ (ρ_ _).hom ≫ homMk T) x y := by
        refine HasLabels.comp ?_ k
        rw [KirbyTangleCat.rightUnitor_eq, eqToIso.inv]
        exact hasLabels_eqToHom _ k.length.1
      rw [Iso.inv_hom_id_assoc] at hc
      exact (hp x y hc).1.getElem?_eq s hs
    rw [← Category.assoc, rightUnitor_naturality, Category.assoc] at k
    exact (cancel_epi _).1 k
  · have k := comp_idClass_of_labels h U (homMk T ≫ (ρ_ _).inv) fun x y k s hs => by
      have hc : HasLabels ((homMk T ≫ (ρ_ (KirbyTangleCat.mk (2 * h))).inv) ≫ (ρ_ _).hom) x y := by
        refine k.comp ?_
        rw [KirbyTangleCat.rightUnitor_eq, eqToIso.hom]
        exact hasLabels_eqToHom _ k.length.2
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc
      exact (hp x y hc).2.getElem?_eq s hs
    rw [Category.assoc, ← rightUnitor_inv_naturality, ← Category.assoc] at k
    exact (cancel_mono _).1 k

/-- A diagram is admissible exactly when the identity diagrams fix its class on both sides. -/
theorem isAdmissible_iff_fixed {g h : ℕ} (T : KirbyDiagram (2 * g) (2 * h)) :
    IsAdmissible T ↔ idClass g ≫ homMk T = homMk T ∧ homMk T ≫ idClass h = homMk T :=
  ⟨fixed_of_isAdmissible, fun e => isAdmissible_of_fixed (by rw [e.2, e.1])⟩

/-- The tangles of morphisms from `g` to `h` are the classes of admissible diagrams. -/
theorem range_tangle_eq (g h : ℕ) :
    Set.range (fun f : (HandlebodyCat.mk g) ⟶ ⟨h⟩ => HandlebodyCat.tangle f) =
      homMk '' {T : KirbyDiagram (2 * g) (2 * h) | IsAdmissible T} := by
  ext c
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨T, hT, e⟩ := exists_isAdmissible_tangle f
    exact ⟨T, hT, e⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨e₁, e₂⟩ := fixed_of_isAdmissible hT
    exact ⟨HandlebodyCat.ofTangle (homMk T) (by rw [e₂, e₁]), rfl⟩

end FurtherTheory.KirbyArcs
