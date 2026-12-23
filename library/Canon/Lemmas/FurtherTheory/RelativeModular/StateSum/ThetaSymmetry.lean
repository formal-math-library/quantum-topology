/-
The symmetries of the theta pairing.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ThetaPairing
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance
import Canon.Lemmas.RelativeModular.StateSum.Basic.Theta

/-!
# The symmetries of the theta pairing

A theta graph cut open at one edge gives mutually dual endomorphisms from its two vertices, so the
same scalar. Hence the theta pairing of a trivalent-ambidextrous pair is symmetric and invariant
under turning both vertices when all three colours are in the class, or exactly one.

## Main results

* `Pivotal.coevaluation_thetaEnd`: the cut theta graph from the two vertices.
* `FurtherTheory.IsTrivalentAmbidextrous.thetaPairing_turnEnds`: cyclic invariance.
* `FurtherTheory.IsTrivalentAmbidextrous.thetaPairing_comm`: symmetry.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The cut theta graph seen from the other vertex is the mate of the cut theta graph. -/
theorem coevaluation_thetaEnd {A B D : C} (A' B' D' : C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing B B'] [ExactPairing B' B] [ExactPairing D D'] [ExactPairing D' D]
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ A')) :
    η_ A A' ≫ thetaEnd A' B' D' x y ▷ A' =
      η_ A A' ≫ A ◁ thetaEnd A D B (rotateFirst B (rotateFirst D y)) (rotateFirst A' x) := by
  have h1 : η_ A A' ≫ splitLast A y ▷ A' = y ≫ (α_ D' B' A').inv := by
    dsimp only [splitLast]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ A A' ≫ (y ≫ (α_ D' B' A').inv) ▷ (A ⊗ A')) ⊗≫
            (D' ⊗ B') ◁ (ε_ A A' ▷ A') ⊗≫ 𝟙 _ := by monoidal
      _ = y ⊗≫ (D' ⊗ B') ◁ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have h2 : η_ A A' ≫ A ◁ splitFirst A' x = x := by
    dsimp only [splitFirst]
    calc
      _ = 𝟙 _ ⊗≫ (η_ A A' ▷ 𝟙_ C ≫ (A ⊗ A') ◁ x) ⊗≫ A ◁ (ε_ A A' ▷ (B ⊗ D)) ⊗≫ 𝟙 _ := by monoidal
      _ = x ⊗≫ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ▷ (B ⊗ D) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [thetaEnd, thetaEnd, splitLast_rotateFirst, ← lower_splitLast B D (rotateFirst D y),
    splitLast_rotateFirst, comp_whiskerRight, ← Category.assoc, h1,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, h2]
  simp only [tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, splitLast, splitFirst]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ y ≫ x ▷ (D' ⊗ (B' ⊗ A'))) ⊗≫ A ◁ (B ◁ (ε_ D' D ▷ (B' ⊗ A')) ⊗≫
          ε_ B' B ▷ A') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (x ▷ 𝟙_ C ≫ (A ⊗ (B ⊗ D)) ◁ y) ⊗≫ A ◁ (B ◁ (ε_ D' D ▷ (B' ⊗ A')) ⊗≫
          ε_ B' B ▷ A') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

end Pivotal

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The scalar of a cut theta graph is the same from both vertices, when the edge cut has simple
colour. -/
theorem endScalar_thetaEnd_reverse {P B D : C} (P' B' D' : C) [ExactPairing P P']
    [ExactPairing P' P] [ExactPairing B B'] [ExactPairing B' B] [ExactPairing D D']
    [ExactPairing D' D] (hP : IsSimple k P) (hP' : IsSimple k P') (x : 𝟙_ C ⟶ P ⊗ (B ⊗ D))
    (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ P')) :
    endScalar k (Pivotal.thetaEnd P' B' D' x y) =
      endScalar k (Pivotal.thetaEnd P D B (Pivotal.rotateFirst B (Pivotal.rotateFirst D y))
        (Pivotal.rotateFirst P' x)) := by
  have h := Pivotal.coevaluation_thetaEnd P' B' D' x y
  rw [← hP.endScalar_smul_id_eq (Pivotal.thetaEnd P' B' D' x y),
    ← hP'.endScalar_smul_id_eq (Pivotal.thetaEnd P D B _ _)] at h
  have hη : η_ P P' ≠ 0 := fun h0 => hP.id_ne_zero (by
    have h1 := ExactPairing.evaluation_coevaluation (X := P) (Y := P')
    rw [h0] at h1
    have h2 := congrArg (fun f => (λ_ P).inv ≫ f ≫ (ρ_ P).hom) h1
    simpa using h2.symm)
  refine smul_left_injective k hη ?_
  simpa using h

attribute [local instance] flipPairing flipPairing'

section Trivalent

variable (h : FurtherTheory.IsTrivalentAmbidextrous k A d) {e₁ e₂ e₃ : C × Bool}
  (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
  (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Three turns of a vertex. -/
theorem turnEnds_three : turnEnds (turnEnds (turnEnds x)) = x := by
  simp only [turnEnds_eq]
  exact rotateFirst_rotateFirst_rotateFirst (A := signedEnd id e₁) (B := signedEnd id e₂)
    (D := signedEnd id e₃) _ _ _ (flipPairing_compatible _) (flipPairing_compatible _)
    (flipPairing_compatible _) x

include h in
/-- The pairing does not change when both vertices are turned, all three colours being in the class,
or exactly one. -/
theorem _root_.FurtherTheory.IsTrivalentAmbidextrous.thetaPairing_turnEnds
    (hA : Xor (A e₁.1) (Xor (A e₂.1) (A e₃.1))) :
    thetaPairing k A d (turnEnds x) (turnEnds (turnEnds y)) = thetaPairing k A d x y := by
  by_cases h₁ : A e₁.1 <;> by_cases h₂ : A e₂.1 <;> by_cases h₃ : A e₃.1
  · exact SpineCalculus.thetaPairing_turnEnds h h₁ h₂ h₃ x y
  · simp [Xor, h₁, h₂, h₃] at hA
  · simp [Xor, h₁, h₂, h₃] at hA
  · rw [thetaPairing, thetaPairing, if_neg h₂, if_neg h₃, if_pos h₁, turnEnds_three, turnEnds_three]
  · simp [Xor, h₁, h₂, h₃] at hA
  · rw [thetaPairing, thetaPairing, if_pos h₂, if_neg h₁, if_pos h₂]
  · rw [thetaPairing, thetaPairing, if_neg h₂, if_pos h₃, if_neg h₁, if_neg h₂, turnEnds_three]
  · simp [Xor, h₁, h₂, h₃] at hA

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Turning a vertex is compatible with equal ends. -/
theorem turnEnds_comp_eqToHom {f₁ f₂ f₃ : C × Bool} (h₁ : e₁ = f₁) (h₂ : e₂ = f₂) (h₃ : e₃ = f₃) :
    turnEnds (x ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
      (by rw [h₁, h₂, h₃] : [e₁, e₂, e₃] = [f₁, f₂, f₃]))) =
      turnEnds x ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (by rw [h₁, h₂, h₃] : [e₂, e₃, e₁] = [f₂, f₃, f₁])) := by
  subst h₁ h₂ h₃
  simp

/-- The vector at the left vertex read with both directions flipped twice. -/
abbrev flipTwice : 𝟙_ C ⟶ rowObj (endRow id [flipEnd (flipEnd e₁), flipEnd (flipEnd e₂),
    flipEnd (flipEnd e₃)]) :=
  x ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) (by simp [flipEnd] : [e₁, e₂, e₃] =
    [flipEnd (flipEnd e₁), flipEnd (flipEnd e₂), flipEnd (flipEnd e₃)]))

include h in
/-- The theta graph may be seen from the other vertex, the edge cut having its colour in the
class. -/
theorem _root_.FurtherTheory.IsTrivalentAmbidextrous.cutValue_thetaGraph_reverse (h₁ : A e₁.1) :
    (thetaGraph e₁ e₂ e₃ x y).cutValue k d =
      (thetaGraph (flipEnd e₁) (flipEnd e₃) (flipEnd e₂) (turnEnds (turnEnds y))
        (turnEnds (flipTwice x))).cutValue k d := by
  rw [MarkedDrawing.cutValue, MarkedDrawing.cutValue, cutEnd_thetaGraph, cutEnd_thetaGraph]
  refine congrArg (d e₁.1 * ·) ?_
  refine (endScalar_thetaEnd_reverse (P := PivotalCategoryB.signedEnd id e₁)
    (B := PivotalCategoryB.signedEnd id e₂) (D := PivotalCategoryB.signedEnd id e₃)
    (PivotalCategoryB.signedEnd id (flipEnd e₁)) (PivotalCategoryB.signedEnd id (flipEnd e₂))
    (PivotalCategoryB.signedEnd id (flipEnd e₃)) (h.isSimple _ (h.signedEnd h₁).1)
    (h.isSimple _ (h.signedEnd (e := flipEnd e₁) h₁).1) x y).trans ?_
  simp only [turnEnds_eq]
  obtain ⟨a₁, _ | _⟩ := e₁ <;> obtain ⟨a₂, _ | _⟩ := e₂ <;> obtain ⟨a₃, _ | _⟩ := e₃ <;>
    congr 3 <;> first
      | rfl
      | exact (Category.comp_id x).symm

include h in
/-- The pairing is symmetric, all three colours being in the class, or exactly one. -/
theorem _root_.FurtherTheory.IsTrivalentAmbidextrous.thetaPairing_comm
    (hA : Xor (A e₁.1) (Xor (A e₂.1) (A e₃.1))) :
    thetaPairing k A d x y = thetaPairing k A d y (flipTwice x) := by
  have hrot : ∀ {a b c : Prop}, Xor a (Xor b c) → Xor b (Xor c a) := by
    intro a b c
    by_cases a <;> by_cases b <;> by_cases c <;> simp_all [Xor]
  have hrev : ∀ {a b c : Prop}, Xor a (Xor b c) → Xor c (Xor b a) := by
    intro a b c
    by_cases a <;> by_cases b <;> by_cases c <;> simp_all [Xor]
  have key : ∀ {e₁ e₂ e₃ : C × Bool} (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
      (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])), A e₁.1 →
      Xor (A e₁.1) (Xor (A e₂.1) (A e₃.1)) →
      thetaPairing k A d x y = thetaPairing k A d y (flipTwice x) := by
    intro e₁ e₂ e₃ x y h₁ hA
    have h₁' : A (flipEnd e₁).1 := h₁
    rw [← h.thetaPairing_turnEnds y (flipTwice x) (hrev hA),
      ← h.thetaPairing_turnEnds (turnEnds y) _ (hrot (hrev hA)), turnEnds_three]
    rw [thetaPairing, if_pos h₁, thetaPairing, if_pos h₁']
    exact h.cutValue_thetaGraph_reverse x y h₁
  have hflip : ∀ {e₁ e₂ e₃ : C × Bool} (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])),
      flipTwice (turnEnds x) = turnEnds (flipTwice x) := fun x =>
    (turnEnds_comp_eqToHom x (by simp [flipEnd]) (by simp [flipEnd]) (by simp [flipEnd])).symm
  by_cases h₁ : A e₁.1
  · exact key x y h₁ hA
  by_cases h₂ : A e₂.1
  · rw [← h.thetaPairing_turnEnds x y hA, key _ _ h₂ (hrot hA), hflip,
      ← h.thetaPairing_turnEnds y (flipTwice x) (hrev hA),
      ← h.thetaPairing_turnEnds (turnEnds y) _ (hrot (hrev hA)), turnEnds_three]
  · have h₃ : A e₃.1 := by simpa [Xor, h₁, h₂] using hA
    rw [← h.thetaPairing_turnEnds x y hA, ← h.thetaPairing_turnEnds (turnEnds x) _ (hrot hA),
      key _ _ h₃ (hrot (hrot hA)), hflip, hflip, turnEnds_three,
      h.thetaPairing_turnEnds y (flipTwice x) (hrev hA)]

end Trivalent

section Pairwise

variable (h : IsPairwiseAmbidextrous k A d) {P B D : C} (P' B' D' : C) [ExactPairing P P']
  [ExactPairing P' P] [ExactPairing B B'] [ExactPairing B' B] [ExactPairing D D']
  [ExactPairing D' D] (x : 𝟙_ C ⟶ P ⊗ (B ⊗ D)) (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ P'))

include h in
/-- The theta graph cut at the middle edge, seen from the other vertex. -/
theorem IsPairwiseAmbidextrous.thetaEnd_middle
    (hP' : Pivotal.MatesAgree P P' P (Pᘁ : C) (𝟙 P))
    (hB' : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B))
    (hD' : Pivotal.MatesAgree D D' D (Dᘁ : C) (𝟙 D))
    (hD'' : Pivotal.MatesAgree D' D D' (D'ᘁ : C) (𝟙 D')) (hP : A P) (hB : A B') :
    d P * endScalar k (Pivotal.thetaEnd P' B' D' x y) =
      d B' * endScalar k (Pivotal.thetaEnd B P D (Pivotal.rotateFirst D y)
        (Pivotal.rotateFirst B' (Pivotal.rotateFirst P' x))) := by
  dsimp only [Pivotal.thetaEnd]
  rw [← h.key_left hB hP _ (Pivotal.splitLast P y),
    ← Pivotal.leftPartialTrace_eq_of_matesAgree D' D _ hD'', Pivotal.leftPartialTrace_comp_eq,
    ← lower_splitLast_rotateFirst_rotateFirst P' B' D' hP' hB' hD', Equiv.apply_symm_apply,
    Pivotal.lower_splitLast D P y]

include h in
/-- Turning both vertices moves the cut to the next edge, when the colours of the two edges cut are
in the family. -/
theorem IsPairwiseAmbidextrous.thetaEnd_turn_of_two
    (hP : Pivotal.MatesAgree P P' P (Pᘁ : C) (𝟙 P))
    (hB : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B))
    (hD : Pivotal.MatesAgree D D' D (Dᘁ : C) (𝟙 D))
    (hD' : Pivotal.MatesAgree D' D D' (D'ᘁ : C) (𝟙 D')) (hAP : A P) (hAB : A B) (hAB' : A B')
    (hd : d B' = d B) :
    d P * endScalar k (Pivotal.thetaEnd P' B' D' x y) =
      d B * endScalar k (Pivotal.thetaEnd B' D' P' (Pivotal.rotateFirst P' x)
        (Pivotal.rotateFirst B (Pivotal.rotateFirst D y))) := by
  rw [h.thetaEnd_middle P' B' D' x y hP hB hD hD' hAP hAB', hd,
    endScalar_thetaEnd_reverse B P D (h.simple hAB') (h.simple hAB),
    rotateFirst_rotateFirst_rotateFirst P' B' D' hP hB hD x]

variable {e₁ e₂ e₃ : C × Bool} (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
  (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))

include h in
/-- The theta graph may be cut at the second edge instead of the first when both colours are in the
family. -/
theorem IsPairwiseAmbidextrous.cutValue_thetaGraph_turn (h₁ : A e₁.1) (h₂ : A e₂.1) :
    (thetaGraph e₁ e₂ e₃ x y).cutValue k d =
      (thetaGraph e₂ e₃ e₁ (turnEnds x) (turnEnds (turnEnds y))).cutValue k d := by
  rw [MarkedDrawing.cutValue, MarkedDrawing.cutValue, cutEnd_thetaGraph, cutEnd_thetaGraph]
  have hd₁ := h.signedEnd h₁
  have hd₂ := h.signedEnd h₂
  have hd₂' := h.signedEnd (e := flipEnd e₂) h₂
  have key := h.thetaEnd_turn_of_two (P := PivotalCategoryB.signedEnd id e₁)
    (B := PivotalCategoryB.signedEnd id e₂) (D := PivotalCategoryB.signedEnd id e₃)
    (PivotalCategoryB.signedEnd id (flipEnd e₁)) (PivotalCategoryB.signedEnd id (flipEnd e₂))
    (PivotalCategoryB.signedEnd id (flipEnd e₃)) x y (flipPairing_compatible e₁)
    (flipPairing_compatible e₂) (flipPairing_compatible e₃) (flipPairing'_compatible e₃) hd₁.1
    hd₂.1 hd₂'.1 (hd₂'.2.trans hd₂.2.symm)
  rw [hd₁.2, hd₂.2] at key
  refine key.trans ?_
  simp only [turnEnds_eq]
  obtain ⟨a₂, _ | _⟩ := e₂ <;> obtain ⟨a₃, _ | _⟩ := e₃ <;> rfl

include h in
/-- The pairing does not change when both vertices are turned, one of the colours being in the
family. -/
theorem IsPairwiseAmbidextrous.thetaPairing_turnEnds_of_or (hA : A e₁.1 ∨ A e₂.1 ∨ A e₃.1) :
    thetaPairing k A d (turnEnds x) (turnEnds (turnEnds y)) = thetaPairing k A d x y := by
  by_cases h₁ : A e₁.1
  · rw [thetaPairing, thetaPairing, if_pos h₁]
    by_cases h₂ : A e₂.1
    · rw [if_pos h₂, h.cutValue_thetaGraph_turn x y h₁ h₂]
    rw [if_neg h₂]
    by_cases h₃ : A e₃.1
    · rw [if_pos h₃, h.cutValue_thetaGraph_turn _ _ h₃ h₁, turnEnds_three, turnEnds_three,
        turnEnds_three]
    · rw [if_neg h₃, turnEnds_three, turnEnds_three]
  · rw [thetaPairing, thetaPairing, if_neg h₁]
    by_cases h₂ : A e₂.1
    · rw [if_pos h₂, if_pos h₂]
    · have h₃ : A e₃.1 := (hA.resolve_left h₁).resolve_left h₂
      rw [if_neg h₂, if_neg h₂, if_pos h₃, turnEnds_three]

include h in
/-- The pairing is symmetric, one of the colours being in the family. -/
theorem IsPairwiseAmbidextrous.thetaPairing_comm_of_or (hA : A e₁.1 ∨ A e₂.1 ∨ A e₃.1) :
    thetaPairing k A d x y = thetaPairing k A d y (flipTwice x) := by
  have key : ∀ {e₁ e₂ e₃ : C × Bool} (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
      (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])), A e₁.1 →
      thetaPairing k A d x y = thetaPairing k A d y (flipTwice x) := by
    intro e₁ e₂ e₃ x y h₁
    have h₁' : A (flipEnd e₁).1 := h₁
    rw [← h.thetaPairing_turnEnds_of_or y (flipTwice x) (.inr (.inr h₁)),
      ← h.thetaPairing_turnEnds_of_or (turnEnds y) _ (.inr (.inl h₁)), turnEnds_three]
    rw [thetaPairing, if_pos h₁, thetaPairing, if_pos h₁']
    exact h.isTrivalentAmbidextrous.cutValue_thetaGraph_reverse x y h₁
  have hflip : ∀ {e₁ e₂ e₃ : C × Bool} (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])),
      flipTwice (turnEnds x) = turnEnds (flipTwice x) := fun x =>
    (turnEnds_comp_eqToHom x (by simp [flipEnd]) (by simp [flipEnd]) (by simp [flipEnd])).symm
  rcases hA with h₁ | h₂ | h₃
  · exact key x y h₁
  · rw [← h.thetaPairing_turnEnds_of_or x y (.inr (.inl h₂)), key _ _ h₂, hflip,
      ← h.thetaPairing_turnEnds_of_or y (flipTwice x) (.inr (.inl h₂)),
      ← h.thetaPairing_turnEnds_of_or (turnEnds y) _ (.inl h₂), turnEnds_three]
  · rw [← h.thetaPairing_turnEnds_of_or x y (.inr (.inr h₃)),
      ← h.thetaPairing_turnEnds_of_or (turnEnds x) _ (.inr (.inl h₃)), key _ _ h₃, hflip, hflip,
      turnEnds_three, h.thetaPairing_turnEnds_of_or y (flipTwice x) (.inl h₃)]

end Pairwise

end ModifiedTrace
