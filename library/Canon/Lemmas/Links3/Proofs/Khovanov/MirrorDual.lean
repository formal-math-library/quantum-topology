import Canon.Lemmas.Links3.Proofs.Khovanov.DiagramComplex
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps
import Canon.Published3.Khovanov.MirrorDual
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The duality of Khovanov complexes under mirror image

The proofs about maps of Reidemeister moves identify the Khovanov chains of a diagram with those of
its mirror image by `Canon.LinkHomology.mirrorDual`, a map of chains. The official duality
`Published3.Khovanov.mirrorDual` starts from the dual of the chains of the diagram. For a planar
diagram the first is the second, applied to the pairing with a chain; the signs agree too.

## Main results

* `Published3.Links.Khovanov.isIsoVia_ofUnoriented_mirror`: the official code of the mirror image.
* `Published3.Links.Khovanov.mirrorDual_agreement`: the two dualities agree.
-/

universe u

noncomputable section

open Canon.LinkHomology KhovanovB Diagram.PD

namespace Published3.Links.Khovanov

/-- The mirror image of a planar diagram is planar. -/
theorem isPlanar_linkMirror {D : Canon.LinkDiagram} (hD : D.IsPlanar) : D.mirror.IsPlanar :=
  hD.rotate _

/-- The official code of the mirror image is the mirror image of the official code, with the slots
turned at each crossing. -/
theorem isIsoVia_ofUnoriented_mirror (D : Canon.LinkDiagram) (hD : D.IsPlanar) :
    (ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD)).IsIsoVia
      (ofUnoriented D.toUnorientedDiagram hD).mirror (Equiv.refl _)
      fun c => if D.isPositive c then 3 else 1 := by
  refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
  · exact ((D.rotateSlots fun c => if D.isPositive c then 3 else 1).apply_symm_apply _).symm
  · have key : ∀ (b : Bool) (i : ZMod 4), (!(decide (i + (if b = true then 3 else 1) = 1 ∨
        i + (if b = true then 3 else 1) = 3) == true)) = (decide (i = 1 ∨ i = 3) == true) := by
      decide
    exact key _ i

/-- The enhanced states of the code read from the mirror image are those of the mirror image of the
code. -/
def mirrorCodeEquiv (D : Canon.LinkDiagram) (hD : D.IsPlanar) :
    EnhancedState (ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD)) ≃
      EnhancedState (ofUnoriented D.toUnorientedDiagram hD).mirror :=
  EnhancedState.isoEquiv (isIsoVia_ofUnoriented_mirror D hD)

/-- The crossings smoothed in the second way by one state are those smoothed in the first way by the
other when the two states are opposite. -/
theorem trueSet_eq_compl_iff {n : ℕ} (s t : Fin n → Bool) :
    trueSet s = (trueSet t)ᶜ ↔ (fun c => !t c) = s := by
  rw [Finset.ext_iff, funext_iff]
  refine forall_congr' fun c => ?_
  simp only [trueSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  cases s c <;> cases t c <;> simp

/-- The product of the signs of the crossings smoothed in the second way. -/
theorem prod_neg_one_pow_eq {n : ℕ} (s : Fin n → Bool) :
    ∏ k : Fin n, (if s k = true then (-1 : ℤ) ^ k.val else 1) =
      (-1) ^ ∑ k ∈ trueSet s, k.val := by
  rw [← Finset.prod_pow_eq_pow_sum, trueSet, Finset.prod_filter]

section Entry

variable {D : Canon.LinkDiagram} {hD : D.IsPlanar}
  (y : EnhancedState (ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD)))

/-- The smoothings of an enhanced state of the mirror image are kept. -/
theorem mirrorCodeEquiv_state (c : Fin D.numCrossings) :
    (mirrorCodeEquiv D hD y).state c = y.state c :=
  rfl

/-- The labels of an enhanced state of the mirror image are kept. -/
theorem mirrorCodeEquiv_label (d : Fin D.numCrossings × Fin 4) :
    (mirrorCodeEquiv D hD y).label ((ofUnoriented D.toUnorientedDiagram hD).mirror.dartCircle
        (mirrorCodeEquiv D hD y).state
          (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) d)) =
      y.label ((ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD)).dartCircle
        y.state d) :=
  EnhancedState.isoEquiv_label (isIsoVia_ofUnoriented_mirror D hD) y
    ((ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD)).edgeOf d)

/-- The labels of the free circles are kept. -/
theorem mirrorCodeEquiv_label_loop (l : Fin D.numFreeCircles) :
    (mirrorCodeEquiv D hD y).label ((ofUnoriented D.toUnorientedDiagram hD).mirror.loopCircle
        (mirrorCodeEquiv D hD y).state l) =
      y.label ((ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD)).loopCircle
        y.state l) :=
  EnhancedState.isoEquiv_label (isIsoVia_ofUnoriented_mirror D hD) y (.inr l)

/-- The generators that the duality of the proofs pairs are those of opposite enhanced states. -/
theorem mirrorDual_entry_iff (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (((generatorEquiv _ (isPlanar_linkMirror hD) y).state : Finset (Fin D.numCrossings)) =
        (generatorEquiv _ hD x).stateᶜ ∧
      ∀ p, (generatorEquiv _ (isPlanar_linkMirror hD) y).label
          (markedCircle p (generatorEquiv _ (isPlanar_linkMirror hD) y).state) =
        Equiv.swap .one .x ((generatorEquiv _ hD x).label
          (markedCircle (mirrorPoint D p) (generatorEquiv _ hD x).state))) ↔
      mirrorState x = mirrorCodeEquiv D hD y := by
  have key : ∀ {a b p q : Bool} {P Q : KhovanovLabel}, p = !b → q = a → P = labelEquiv a →
      Q = labelEquiv b → (P = Equiv.swap .one .x Q ↔ p = q) := by
    rintro a b _ q _ _ rfl rfl rfl rfl
    revert b q
    decide
  have hd : ∀ d : Fin D.numCrossings × Fin 4, _ := fun d =>
    key (mirrorState_label_dartCircle x
        (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) d))
      (mirrorCodeEquiv_label (hD := hD) y d) (label_generatorEquiv _ (isPlanar_linkMirror hD) y d)
      (label_generatorEquiv _ hD x (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) d))
  have hl : ∀ l : Fin D.numFreeCircles, _ := fun l =>
    key (mirrorState_label_loopCircle x l) (mirrorCodeEquiv_label_loop (hD := hD) y l)
      (label_generatorEquiv_inr _ (isPlanar_linkMirror hD) y l) (label_generatorEquiv_inr _ hD x l)
  rw [EnhancedState.eq_iff_label]
  refine and_congr ?_ ⟨fun h => ⟨fun d => ?_, fun l => ?_⟩, fun h p => ?_⟩
  · exact trueSet_eq_compl_iff (n := D.numCrossings) y.state x.state
  · obtain ⟨d, rfl⟩ := (D.rotateSlots fun c => if D.isPositive c then 3 else 1).surjective d
    exact (hd d).1 (h (.inl d))
  · exact (hl l).1 (h (.inr l))
  · rcases p with d | l
    · exact (hd d).2 (h.1 _)
    · exact (hl l).2 (h.2 l)

end Entry

/-- The signs of the two dualities differ by the signs between the cubes of smoothings. -/
theorem neg_one_pow_sum_mul_neg_one_pow_choose {n : ℕ} (S : Finset (Fin n)) :
    ((-1 : ℤ) ^ ∑ k ∈ S, k.val) * (-1) ^ S.card.choose 2 =
      (-1) ^ Sᶜ.card.choose 2 * (-1) ^ ∑ k ∈ Sᶜ, (n - 1 - k.val) := by
  have h₁ : ∑ k ∈ Sᶜ, (n - 1 - k.val) + ∑ k ∈ Sᶜ, k.val = Sᶜ.card * (n - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel
      (Nat.le_sub_one_of_lt k.isLt), Finset.sum_const, smul_eq_mul]
  have h₂ : ∑ k ∈ S, k.val + ∑ k ∈ Sᶜ, k.val = n.choose 2 := by
    rw [Finset.sum_add_sum_compl, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id,
      Nat.choose_two_right]
  have h₃ : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have h₄ : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b ∧
      b * (a + b - 1) = a * b + 2 * b.choose 2 := fun a b => by
    induction b with
    | zero => simp
    | succ b ih =>
      have h : (b + 1).choose 2 = b + b.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      have h' : b * (b - 1) = 2 * b.choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd]
      constructor
      · rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih.1, h]
        ring
      · rw [h, mul_add 2, ← h', ← add_assoc, Nat.add_sub_cancel]
        cases b with
        | zero => simp
        | succ b => simp only [Nat.add_sub_cancel]; ring
  obtain ⟨h₅, h₆⟩ := h₄ S.card Sᶜ.card
  rw [h₃] at h₅ h₆
  rw [← pow_add, ← pow_add]
  refine neg_one_pow_congr (Nat.even_add.1
    ⟨S.card.choose 2 + 2 * Sᶜ.card.choose 2 + S.card * Sᶜ.card - ∑ k ∈ Sᶜ, k.val, ?_⟩)
  omega

/-- **The duality under mirror image.** Let `v` be a chain of the planar diagram `D`. The duality of
the proofs sends `v` to the chain of the mirror image that the official duality assigns to the
pairing with `v`, a functional on the chains of `D`. -/
theorem mirrorDual_agreement (R : Type u) [CommRing R] (D : Canon.LinkDiagram) (hD : D.IsPlanar)
    (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (y : EnhancedState (ofUnoriented D.mirror.toUnorientedDiagram (isPlanar_linkMirror hD))) :
    chainsEquiv R D.mirror (isPlanar_linkMirror hD) (mirrorDual R D v) y =
      Published3.Khovanov.mirrorDual R _ (dotProductEquiv R _ (chainsEquiv R D hD v))
        (mirrorCodeEquiv D hD y) := by
  obtain ⟨x, hx⟩ := mirrorState_surjective (mirrorCodeEquiv D hD y)
  have hs : trueSet (n := D.numCrossings) y.state = (trueSet (n := D.numCrossings) x.state)ᶜ :=
    ((mirrorDual_entry_iff y x).2 hx).1
  have hr : Published3.Khovanov.mirrorDual R _ (dotProductEquiv R _ (chainsEquiv R D hD v))
      (mirrorCodeEquiv D hD y) = mirrorSign x.state * chainsEquiv R D hD v x := by
    rw [← hx, ← mirrorStateEquiv_apply]
    simp [Published3.Khovanov.mirrorDual]
  have hl : mirrorDual R D v (generatorEquiv _ (isPlanar_linkMirror hD) y) =
      (-1) ^ (∑ k ∈ (trueSet (n := D.numCrossings) x.state)ᶜ, (D.numCrossings - 1 - k.val)) *
        v (generatorEquiv _ hD x) := by
    refine (Finset.sum_eq_single (generatorEquiv _ hD x) (fun g _ hg => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · obtain ⟨x', rfl⟩ := (generatorEquiv _ hD).surjective g
      refine mul_eq_zero_of_left (if_neg fun h => hg ?_) _
      rw [mirrorState_injective (((mirrorDual_entry_iff y x').1 h).trans hx.symm)]
    · refine congrArg (· * _) ((if_pos ((mirrorDual_entry_iff y x).2 hx)).trans ?_)
      rw [← hs]
      rfl
  have hm : mirrorSign x.state =
      (-1) ^ ∑ k ∈ trueSet (n := D.numCrossings) x.state, k.val :=
    prod_neg_one_pow_eq (n := D.numCrossings) x.state
  have hn := congrArg (Int.cast (R := R)) (neg_one_pow_sum_mul_neg_one_pow_choose
    (trueSet (n := D.numCrossings) x.state))
  have ht : stateTwist _ (isPlanar_linkMirror hD) y =
      (-1) ^ (trueSet (n := D.numCrossings) x.state)ᶜ.card.choose 2 := by
    rw [← hs]
    rfl
  have ht' : stateTwist _ hD x = (-1) ^ (trueSet (n := D.numCrossings) x.state).card.choose 2 :=
    rfl
  rw [hr, chainsEquiv_apply, chainsEquiv_apply, hl, hm, ht, ht']
  push_cast at hn ⊢
  rw [← mul_assoc, ← mul_assoc, hn]

end Published3.Links.Khovanov
