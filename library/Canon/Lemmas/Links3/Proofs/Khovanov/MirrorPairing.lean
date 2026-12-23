import Canon.Lemmas.Khovanov.Transverse.Renumber
import Canon.Lemmas.Links3.Proofs.Khovanov.IsotopyMap
import Canon.Lemmas.Links3.Proofs.Khovanov.MirrorDual
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.MirrorDual

/-!
# The pairing of Khovanov chains with those of the mirror image

A chain of a planar diagram is a functional on the chains of the mirror image.  The proofs and the
official duality define this pairing with different signs, and the official one uses the mirror
image of the code of the mirror image, which is a relabelling of the code of the diagram.  The two
pairings agree up to one sign that depends only on the number of crossings.

## Main definitions

* `Published3.Links.MirrorPairing.dual`: the enhanced state that is dual to one of the mirror image.

## Main results

* `Published3.Links.MirrorPairing.isIsoVia`: the mirror image of the code of the mirror image.
* `Published3.Links.MirrorPairing.symm_mirrorDual_apply`: the pairings agree up to a sign.
* `Published3.Links.MirrorPairing.symm_mirrorDual_renumber`: the sign changes when two neighbouring
  crossings are exchanged.
-/

noncomputable section

namespace Published3.Links.MirrorPairing

open Canon.LinkHomology KhovanovB Diagram Diagram.PD IsotopyMap
open Canon (LinkDiagram)

variable (D : LinkDiagram) (hD : D.IsPlanar)

/-- The official code of the mirror image. -/
abbrev mirrorCode : PD :=
  ofUnoriented D.mirror.toUnorientedDiagram (Khovanov.isPlanar_linkMirror hD)

/-- The mirror image of the official code of the mirror image is a relabelling of the official
code. -/
theorem isIsoVia : (mirrorCode D hD).mirror.IsIsoVia (ofUnoriented D.toUnorientedDiagram hD)
    (Equiv.refl _) fun c => if D.isPositive c then 3 else 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := Khovanov.isIsoVia_ofUnoriented_mirror D hD
  exact ⟨h₁, h₂, fun c i => (Bool.not_not _).symm.trans (congrArg (!·) (h₃ c i))⟩

/-- The enhanced state of the diagram that is dual to one of its mirror image: it has the other
smoothings and the other labels. -/
def dual (x : EnhancedState (mirrorCode D hD)) :
    EnhancedState (ofUnoriented D.toUnorientedDiagram hD) :=
  (generatorEquiv _ hD).symm
    (mirrorGenerator D (generatorEquiv _ (Khovanov.isPlanar_linkMirror hD) x))

variable {D hD}

/-- The generator of the dual enhanced state. -/
theorem generatorEquiv_dual (x : EnhancedState (mirrorCode D hD)) :
    generatorEquiv _ hD (dual D hD x) =
      mirrorGenerator D (generatorEquiv _ (Khovanov.isPlanar_linkMirror hD) x) :=
  Equiv.apply_symm_apply _ _

/-- The relabelling takes the mirror image of an enhanced state to the dual one. -/
theorem carries (x : EnhancedState (mirrorCode D hD)) :
    (ofIsIsoVia (isIsoVia D hD)).Carries (mirrorState x) (dual D hD x) := by
  have h := generatorEquiv_dual x
  have hl : ∀ p, (generatorEquiv _ hD (dual D hD x)).label
      (markedCircle (mirrorPoint D p) (generatorEquiv _ hD (dual D hD x)).state) = _ := fun p =>
    (congrArg (fun g : KhovanovGenerator D.toUnorientedDiagram =>
      g.label (markedCircle (mirrorPoint D p) g.state)) h).trans (mirrorGenerator_label _ p)
  have key : ∀ {a b : Bool} {P Q : KhovanovLabel}, P = labelEquiv a → Q = labelEquiv b →
      P = exchangeLabel Q → a = !b := by
    rintro a b _ _ rfl rfl
    revert a b
    decide
  refine ⟨fun c => ?_, fun c i => ?_, fun l => ?_⟩
  · have hs := congrArg KhovanovGenerator.state h
    rw [mirrorGenerator_state] at hs
    exact (congrFun ((Khovanov.trueSet_eq_compl_iff (n := D.numCrossings) _ x.state).1 hs)
      c).symm
  · refine Eq.trans ?_ (mirrorState_label_dartCircle x (c, i)).symm
    exact key (label_generatorEquiv _ hD _ _) (label_generatorEquiv _ _ x _) (hl (.inl (c, i)))
  · exact key (label_generatorEquiv_inr _ hD _ _) (label_generatorEquiv_inr _ _ x _) (hl (.inr l))

/-- The signs of the two dualities, at a set of crossings with the `1`-smoothing. -/
theorem sign_eq {n : ℕ} (S : Finset (Fin n)) :
    (-1 : ℤ) ^ (∑ k ∈ S, k.val) * (-1) ^ Sᶜ.card.choose 2 * (-1) ^ S.card.choose 2 =
      (-1) ^ n.choose 2 * (-1) ^ ∑ k ∈ S, (n - 1 - k.val) := by
  have h : n.choose 2 = ∑ k ∈ S, (n - 1 - k.val) + ∑ k ∈ Sᶜ, (n - 1 - k.val) := by
    rw [Finset.sum_add_sum_compl, Fin.sum_univ_eq_sum_range fun k => n - 1 - k,
      Finset.sum_range_reflect fun k => k, Finset.sum_range_id, Nat.choose_two_right]
  have h₂ : ∀ m : ℕ, (-1 : ℤ) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [mul_right_comm, Khovanov.neg_one_pow_sum_mul_neg_one_pow_choose, h, pow_add]
  linear_combination ((-1 : ℤ) ^ ∑ k ∈ Sᶜ, (n - 1 - k.val)) *
    (h₂ (Sᶜ.card.choose 2) - h₂ (∑ k ∈ S, (n - 1 - k.val)))

variable {R : Type*} [CommRing R]

/-- The pairing of the proofs as a sum over enhanced states. -/
theorem sum_mirrorSign_mul (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D.mirror.toUnorientedDiagram → R) :
    ∑ x, (mirrorSign x.state : R) * Khovanov.chainsEquiv R D hD v (dual D hD x) *
        Khovanov.chainsEquiv R D.mirror (Khovanov.isPlanar_linkMirror hD) w x =
      (-1) ^ D.numCrossings.choose 2 * (mirrorDual R D v ⬝ᵥ w) := by
  rw [dotProduct, Finset.mul_sum,
    ← Equiv.sum_comp (generatorEquiv D.mirror.toUnorientedDiagram _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have ht' : stateTwist _ hD (dual D hD x) =
      (-1) ^ (trueSet (n := D.numCrossings) x.state)ᶜ.card.choose 2 :=
    congrArg (fun S : Finset (Fin D.numCrossings) => (-1 : ℤ) ^ S.card.choose 2)
      ((congrArg KhovanovGenerator.state (generatorEquiv_dual x)).trans (mirrorGenerator_state _))
  have hm : mirrorSign x.state = (-1) ^ ∑ k ∈ trueSet (n := D.numCrossings) x.state, k.val :=
    Khovanov.prod_neg_one_pow_eq (n := D.numCrossings) x.state
  have hs := congrArg (Int.cast (R := R)) (sign_eq (trueSet (n := D.numCrossings) x.state))
  have ht : stateTwist _ (Khovanov.isPlanar_linkMirror hD) x =
      (-1) ^ (trueSet (n := D.numCrossings) x.state).card.choose 2 := rfl
  have hl : SlotMatch.laterCount (generatorEquiv _ (Khovanov.isPlanar_linkMirror hD) x).state =
      ∑ k ∈ trueSet (n := D.numCrossings) x.state, (D.numCrossings - 1 - k.val) :=
    laterCount_eq _
  rw [Khovanov.chainsEquiv_apply, Khovanov.chainsEquiv_apply, generatorEquiv_dual,
    mirrorDual_apply, ht', hm, ht, hl]
  push_cast at hs ⊢
  linear_combination v (mirrorGenerator D (generatorEquiv _ (Khovanov.isPlanar_linkMirror hD) x)) *
    w (generatorEquiv _ (Khovanov.isPlanar_linkMirror hD) x) * hs

/-- The official pairing as a sum over enhanced states. -/
theorem symm_mirrorDual_eq_sum {P : PD} (u : EnhancedState P.mirror → R) (z : EnhancedState P → R) :
    (Published3.Khovanov.mirrorDual R P).symm u z =
      ∑ x, (mirrorSign x.state : R) * u (mirrorState x) * z x :=
  LinearMap.sum_apply _ _ _

/-- The identity does not reorder the crossings. -/
theorem reorderSign_refl {n : ℕ} (s : Fin n → Bool) :
    CubeRelabel.reorderSign (Equiv.refl (Fin n)) s = 1 := by
  have h : CubeRelabel.inversions (Equiv.refl (Fin n)) s = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => lt_asymm h.1 h.2.2.2)
  rw [CubeRelabel.reorderSign, h, pow_zero]

/-- **The pairings agree** up to a sign. -/
theorem symm_mirrorDual_apply {u : EnhancedState (mirrorCode D hD).mirror → R}
    {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (h : Published3.Khovanov.isotopyMap R (ofIsIsoVia (isIsoVia D hD)) u =
      Khovanov.chainsEquiv R D hD v)
    (w : KhovanovGenerator D.mirror.toUnorientedDiagram → R) :
    (Published3.Khovanov.mirrorDual R (mirrorCode D hD)).symm u
        (Khovanov.chainsEquiv R D.mirror (Khovanov.isPlanar_linkMirror hD) w) =
      (-1) ^ D.numCrossings.choose 2 * (mirrorDual R D v ⬝ᵥ w) := by
  rw [symm_mirrorDual_eq_sum, ← sum_mirrorSign_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h, isotopyMap_apply (carries x), show CubeRelabel.reorderSign
    (ofIsIsoVia (isIsoVia D hD)).crossing (mirrorState x).state = 1 from reorderSign_refl _,
    Int.cast_one, one_mul]

/-- Exchanging two neighbours reverses only their own order. -/
theorem eq_of_swap_lt {n : ℕ} {a b k l : Fin n} (hab : (a : ℕ) + 1 = b) (h : k < l)
    (h' : Equiv.swap a b l < Equiv.swap a b k) : k = a ∧ l = b := by
  simp only [Equiv.swap_apply_def] at h'
  split_ifs at h' <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

/-- The signs of a state and of its mirror image when two neighbouring crossings are exchanged, the
second of which has the `0`-smoothing. -/
theorem prod_swap_mul_reorderSign {n : ℕ} {a b : Fin n} (hab : (a : ℕ) + 1 = b) (s : Fin n → Bool)
    (hb : s b = false) :
    (∏ k : Fin n, if s (Equiv.swap a b k) = true then (-1 : ℤ) ^ k.val else 1) *
        CubeRelabel.reorderSign (Equiv.swap a b) (fun k => !s (Equiv.swap a b k)) =
      -∏ k : Fin n, if s k = true then (-1 : ℤ) ^ k.val else 1 := by
  have h₁ : (∏ k : Fin n, if s (Equiv.swap a b k) = true then (-1 : ℤ) ^ k.val else 1) =
      ∏ k : Fin n, if s k = true then (-1 : ℤ) ^ (Equiv.swap a b k).val else 1 := by
    rw [← Equiv.prod_comp (Equiv.swap a b)]
    simp
  have hlt : a < b := Fin.lt_def.2 (by omega)
  have h₂ : CubeRelabel.inversions (Equiv.swap a b) (fun k => !s (Equiv.swap a b k)) =
      if s a = true then 0 else 1 := by
    rw [CubeRelabel.inversions]
    split_ifs with ha
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => ?_)
      obtain ⟨-, hp⟩ := eq_of_swap_lt hab h.1 h.2.2.2
      have := h.2.2.1
      rw [hp, Equiv.swap_apply_right, ha] at this
      exact Bool.false_ne_true this
    · refine Finset.card_eq_one.2 ⟨(a, b), Finset.ext fun p => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := eq_of_swap_lt hab h.2.1 h.2.2.2.2
        exact Prod.ext h1 h2
      · rintro rfl
        simp [hlt, hb, ha]
  have h₃ : ∀ k ∈ Finset.univ.erase a, (if s k = true then (-1 : ℤ) ^ (Equiv.swap a b k).val else 1)
      = if s k = true then (-1 : ℤ) ^ k.val else 1 := fun k hk => by
    by_cases hkb : k = b
    · rw [hkb, hb]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hk) hkb]
  rw [h₁, CubeRelabel.reorderSign, h₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    Finset.prod_congr rfl h₃, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    Equiv.swap_apply_left, ← hab]
  split_ifs <;> ring

/-- **The pairing when two neighbouring crossings are exchanged** has the other sign on chains that
are supported on the `0`-smoothing of the second of them. -/
theorem symm_mirrorDual_renumber {a c : Fin D.numCrossings} (hac : (a : ℕ) + 1 = c)
    {u : EnhancedState ((mirrorCode D hD).renumber (Equiv.swap a c)).mirror → R}
    {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hu : Published3.Khovanov.isotopyMap R (ofIsIsoVia ((isIsoVia_renumber (mirrorCode D hD)
      (Equiv.swap a c)).mirror.symm.trans (isIsoVia D hD))) u = Khovanov.chainsEquiv R D hD v)
    {z : EnhancedState ((mirrorCode D hD).renumber (Equiv.swap a c)) → R}
    {w : KhovanovGenerator D.mirror.toUnorientedDiagram → R}
    (hz : ∀ x, z (EnhancedState.isoEquiv (isIsoVia_renumber (mirrorCode D hD) (Equiv.swap a c)) x) =
      Khovanov.chainsEquiv R D.mirror (Khovanov.isPlanar_linkMirror hD) w x)
    (hw : ∀ x : EnhancedState (mirrorCode D hD), x.state c = true →
      Khovanov.chainsEquiv R D.mirror (Khovanov.isPlanar_linkMirror hD) w x = 0) :
    (Published3.Khovanov.mirrorDual R _).symm u z =
      -((-1) ^ D.numCrossings.choose 2 * (mirrorDual R D v ⬝ᵥ w)) := by
  have h := isIsoVia_renumber (mirrorCode D hD) (Equiv.swap a c)
  rw [symm_mirrorDual_eq_sum, ← sum_mirrorSign_mul, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (EnhancedState.isoEquiv h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hz]
  cases hx : x.state c with
  | true => rw [hw x hx, mul_zero, mul_zero, neg_zero]
  | false =>
    have hc := carries_trans h.mirror.symm (isIsoVia D hD)
      (carries_symm h.mirror (carries_mirror h (carries_isoEquiv h x))) (carries x)
    have hs : mirrorSign (EnhancedState.isoEquiv h x).state *
        CubeRelabel.reorderSign (ofIsIsoVia (h.mirror.symm.trans (isIsoVia D hD))).crossing
          (mirrorState (EnhancedState.isoEquiv h x)).state = -mirrorSign x.state :=
      prod_swap_mul_reorderSign hac x.state hx
    have hr := CubeRelabel.reorderSign_mul_self (ofIsIsoVia (h.mirror.symm.trans
      (isIsoVia D hD))).crossing (mirrorState (EnhancedState.isoEquiv h x)).state
    rw [← hu, isotopyMap_apply hc]
    generalize CubeRelabel.reorderSign _ _ = ε, mirrorSign (EnhancedState.isoEquiv h x).state = A,
      u _ = U at hs hr ⊢
    rw [← neg_eq_iff_eq_neg.2 hs]
    replace hr := congrArg (Int.cast (R := R)) hr
    push_cast at hr ⊢
    linear_combination -(A * U * Khovanov.chainsEquiv R D.mirror _ w x) * hr

end Published3.Links.MirrorPairing
