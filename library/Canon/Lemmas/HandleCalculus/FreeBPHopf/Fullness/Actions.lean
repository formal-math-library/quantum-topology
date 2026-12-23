/-
Actions of a pair on intervals of strands, absorbed into generated morphisms.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Absorbed
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Braids

/-!
# Absorbed actions and curls

A pair in front of an even number of strands acting on any interval of them is absorbed: the
coproduct splits the action into actions on single strands, and these are products.  So the curls
of intervals and their double crossings are absorbed, hence every pure braid of simple crossings.

## Main definitions

* `HandleCalculus.Strands.actAt`: a pair acting on an interval of strands.

## Main results

* `HandleCalculus.Strands.absorbed_actAt`, `absorbed_placed_twist`, `absorbed_of_mem_pure`.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat
open CategoryTheory.ActionAlgebra (actLeft actRight pairAct pairAct_eq)

namespace HandleCalculus.Strands

variable {W : MorphismProperty HandlebodyCat} {N N' : ℕ}

/-- A pair acting on `k` strands through a dotted unknot. -/
def act (k : ℕ) : Tang (2 + k) k :=
  action ⟨k⟩

/-- The curl of a bundle, between numbers of ends. -/
abbrev twist (s : Bool) (k : ℕ) : Tang k k :=
  bundleTwist s ⟨k⟩

/-- A pair in front passing over `L` strands and acting on the following `k`. -/
def actAt (L k R : ℕ) {N : ℕ} (h : L + k + R = N) : Tang (2 + N) N :=
  place 0 (k + R) (xing 2 L) (N' := L + (2 + k) + R) (by omega) (by omega) ≫
    place L R (act k) rfl h

theorem act_zero : act 0 = counitTang := by
  rw [show act 0 = action (𝟙_ KirbyTangleCat) from rfl, action_unit,
    KirbyTangleCat.rightUnitor_eq, eqToIso.hom]
  exact Category.id_comp _

theorem act_add (j k : ℕ) :
    act (j + k) = place 0 (j + k) comulTang (N' := 4 + (j + k)) (by omega) (by omega) ≫
      place 2 0 (actAt j k 0 (N := j + k) (by omega)) (N' := 2 + (j + k)) (by omega) (by omega) ≫
        place 0 k (act j) (by omega) (by omega) := by
  rw [act, act]
  refine (comulT_action (KirbyTangleCat.mk j) ⟨k⟩).symm.trans (eq_of_heq ?_)
  rw [pairAct_eq]
  refine comp_heq_comp rfl
    (congrArg KirbyTangleCat.mk (show 1 + 1 + (1 + 1) + (j + k) = 4 + (j + k) by omega))
    rfl (place_left_heq _ _ _).symm ?_
  rw [KirbyTangleCat.associator_eq, eqToIso.hom, eqToHom_comp_heq_iff]
  refine comp_heq_comp
    (congrArg KirbyTangleCat.mk (show 1 + 1 + (1 + 1 + (j + k)) = 4 + (j + k) by omega))
    rfl rfl ?_ ?_
  · refine HEq.trans ?_ (place_right_heq _ _ _).symm
    refine whiskerLeft_heq rfl rfl rfl ?_
    rw [actRight, actAt, KirbyTangleCat.associator_eq, KirbyTangleCat.associator_eq, eqToIso.inv,
      eqToIso.hom, eqToHom_comp_heq_iff]
    refine comp_heq_comp (congrArg KirbyTangleCat.mk (show 1 + 1 + j + k = 2 + (j + k) by omega))
      (congrArg KirbyTangleCat.mk (show j + (1 + 1) + k = j + (2 + k) + 0 by omega)) rfl
      (HEq.symm ((place_left_heq _ _ _).trans (whiskerRight_heq rfl rfl rfl HEq.rfl))) ?_
    rw [eqToHom_comp_heq_iff]
    exact (place_right_heq _ _ _).symm
  · rw [actLeft, KirbyTangleCat.associator_eq, eqToIso.inv, eqToHom_comp_heq_iff]
    exact (place_left_heq _ _ _).symm

theorem actAt_add (L j k R : ℕ) (h : L + j + k + R = N) :
    actAt (L + j) k R h = place 0 (j + k + R) (xing 2 L) (N := 2 + N) (N' := L + (2 + (j + k)) + R)
        (by omega) (by omega) ≫
      place L R (actAt j k 0 (N := j + k) (by omega)) rfl (by omega) := by
  rw [actAt, actAt, xing_add_right,
    ← place_comp (L := L) (R := R) (M := L + j + (2 + k) + R) _ _ _ (by omega),
    ← place_comp (L := 0) (R := k + R) (M := L + (2 + (j + k)) + R) _ _ _ (by omega)]
  simp only [place_place, Category.assoc, Nat.add_zero, Nat.zero_add, Nat.add_assoc]

theorem actAt_comul (L j k R : ℕ) (h : L + (j + k) + R = N) :
    actAt L (j + k) R h = place 0 N comulTang (N' := 4 + N) (by omega) (by omega) ≫
      place 2 0 (actAt (L + j) k R (N := N) (by omega)) (N' := 2 + N) (by omega) (by omega) ≫
        actAt L j (k + R) (by omega) := by
  have hn : place 0 (j + k + R) (xing 2 L) (N := 2 + N) (N' := L + (2 + (j + k)) + R)
        (by omega) (by omega) ≫
      place L (j + k + R) comulTang (N' := L + 4 + (j + k + R)) (by omega) rfl =
      place 0 N comulTang (N' := 4 + N) (by omega) (by omega) ≫
        place 2 (j + k + R) (xing 2 L) (N' := 2 + L + 2 + (j + k + R)) (by omega) (by omega) ≫
          place 0 (2 + (j + k + R)) (xing 2 L) (by omega) (by omega) := by
    have h' := congrArg (fun t => place 0 (j + k + R) t (N := 2 + N) (N' := L + 4 + (j + k + R))
      (by omega) (by omega)) (xing_natural_left comulTang L)
    rw [show xing 4 L = xing (2 + 2) L from rfl, xing_add_left,
      ← place_comp (M := 4 + N) _ _ _ (by omega),
      ← place_comp (M := 2 + L + 2 + (j + k + R)) _ _ _ (by omega),
      ← place_comp (M := L + (2 + (j + k)) + R) _ _ _ (by omega)] at h'
    simp only [place_place, Nat.add_zero, Nat.zero_add] at h'
    obtain rfl : N = L + (j + k + R) := by omega
    exact h'.symm
  have hc := place_comm (L := 0) (R := 2 + (j + k + R)) (L' := L + 2) (R' := R)
    (L'' := 2 + L) (R'' := j + k + R) (N := 2 + L + 2 + (j + k + R)) (N₁ := L + 4 + (j + k + R))
    (N' := L + (2 + j) + (k + R)) (N₂ := 2 + N) (xing 2 L)
    (actAt j k 0 (N := j + k) rfl) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [actAt, act_add,
    ← place_comp (L := L) (R := R) (M := L + 4 + (j + k + R)) _ _ _ (by omega),
    ← place_comp (L := L) (R := R) (M := L + (2 + j) + (k + R)) _ _ _ (by omega),
    place_place, place_place, place_place,
    actAt_add (N := N) L j k R (by omega),
    ← place_comp (L := 2) (R := 0) (M := 2 + L + 2 + (j + k + R)) _ _ _ (by omega),
    place_place, place_place, actAt]
  simp only [Category.assoc, Nat.add_zero, Nat.zero_add]
  simp only [actAt, Nat.add_zero, ← Nat.add_assoc] at hn hc ⊢
  rw [reassoc_of% hn, reassoc_of% hc]

theorem actAt_zero (L R : ℕ) (h : L + 0 + R = N) :
    actAt L 0 R h = place 0 N counitTang (by omega) (by omega) := by
  have h' := congrArg (fun t => place 0 R (a := 2 + L) (b := L + 0) t (N := 2 + N) (N' := N)
    (by omega) (by omega))
    (xing_natural_left counitTang L)
  rw [← place_comp (M := N) _ _ _ (by omega), ← place_comp (M := L + (2 + 0) + R) _ _ _ (by omega),
    xing_zero_left, place_castEnds, place_place, place_place, castEnds_self] at h'
  rw [actAt, act_zero]
  simp only [Nat.add_zero, Nat.zero_add] at h' ⊢
  rw [← h', Category.comp_id]
  exact place_congr rfl (by omega) rfl rfl HEq.rfl _ _

theorem actionTang_eq : actionTang = place 0 1 (act 1) (N := 4) (N' := 2) rfl rfl :=
  (eq_of_heq (place_left_heq (act 1) rfl rfl)).symm

theorem absorbed_actAt_one_one (hW : ContainsHandles W) :
    Absorbed W (actAt 1 1 0 (N := 2) rfl) := by
  have h := xingInv_natural_left (act 1) 1
  rw [xingInv_add_left 2 1 1] at h
  have e : actAt 1 1 0 (N := 2) rfl =
      place 2 0 (xingInv 1 1) (N := 4) (N' := 4) (by omega) (by omega) ≫
        place 0 1 (act 1) (by omega) (by omega) ≫ xing 1 1 := by
    have e₁ : place 1 0 (act 1) (N := 4) (N' := 2) (by omega) (by omega) =
        place 0 1 (xingInv 2 1) (N' := 4) (by omega) (by omega) ≫
          place 2 0 (xingInv 1 1) (N' := 4) (by omega) (by omega) ≫
            place 0 1 (act 1) (by omega) (by omega) ≫ xing 1 1 := by
      have h2 := congrArg (· ≫ xing 1 1) h
      simp only [Category.assoc, xingInv_comp_xing, Category.comp_id] at h2
      exact h2
    rw [actAt, e₁, ← Category.assoc, place_comp, xing_comp_xingInv, place_id, castEnds_self,
      Category.id_comp]
  rw [e]
  refine ((absorbed_crossing hW).2.placed hW (l := 1) (r := 0) rfl rfl _ _).comp hW
    (Absorbed.comp hW ?_ (absorbed_crossing hW).1)
  rw [← actionTang_eq]
  exact absorbed_action hW

/-- A pair acting on one strand of an even number is absorbed. -/
theorem absorbed_actAt_one (hW : ContainsHandles W) {L R n : ℕ} (hN : N = 2 * n)
    (h : L + 1 + R = N) : Absorbed W (actAt L 1 R h) := by
  obtain ⟨l, rfl | rfl⟩ : ∃ l, L = 2 * l ∨ L = 2 * l + 1 := ⟨L / 2, by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, R = 1 + 2 * r := ⟨R / 2, by omega⟩
    rw [actAt]
    refine ((absorbed_xing hW (i := 1) (j := l) rfl rfl).1.placed hW (l := 0) (r := r + 1)
      rfl (by omega) _ _).comp hW ?_
    rw [show place (2 * l) (1 + 2 * r) (act 1) rfl h =
      place (2 * l) (2 * r) actionTang (by omega) (by omega) by
        rw [actionTang_eq, place_place]; simp only [Nat.add_zero]]
    exact (absorbed_action hW).placed hW rfl rfl _ _
  · obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := ⟨R / 2, by omega⟩
    rw [actAt_add]
    exact ((absorbed_xing hW (i := 1) (j := l) rfl rfl).1.placed hW (l := 0) (r := r + 1)
      rfl (by omega) _ _).comp hW ((absorbed_actAt_one_one hW).placed hW rfl rfl _ _)

/-- A pair acting on any interval of an even number of strands is absorbed. -/
theorem absorbed_actAt (hW : ContainsHandles W) : ∀ (k : ℕ) {L R N n : ℕ} (_ : N = 2 * n)
    (h : L + k + R = N), Absorbed W (actAt L k R h)
  | 0, L, R, N, n, hN, h => by
    rw [actAt_zero]
    exact (absorbed_counitTangle hW).placed hW (l := 0) rfl hN _ _
  | k + 1, L, R, N, n, hN, h => by
    simp only [Nat.add_comm k 1]
    rw [actAt_comul]
    exact ((absorbed_comulT hW).placed hW (l := 0) rfl hN _ _).comp hW
      (((absorbed_actAt hW k hN _).placed hW (l := 1) (r := 0) rfl rfl _ _).comp hW
        (absorbed_actAt_one hW hN _))

theorem cupTang_ribbon_actAt (s : Bool) (k L R : ℕ) (h : L + k + R = N) :
    place 0 N (cupTang ≫ ribbonTang s) (by omega) (by omega) ≫ actAt L k R h =
      place L R (twist s k) h h := by
  have ha : place 0 k (cupTang ≫ ribbonTang s) (N := k) (N' := 2 + k) (by omega) (by omega) ≫
      act k = twist s k := by
    refine eq_of_heq (HEq.trans (comp_heq_comp (congrArg KirbyTangleCat.mk (Nat.zero_add k).symm)
      rfl rfl (place_left_heq _ _ _) HEq.rfl) ?_)
    simp only [cupTang, ribbonTang, act]
    rw [comp_whiskerRight, Category.assoc, ribbonTangle_action, reassoc_of% (cupOne_action _),
      KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToHom_comp_heq_iff]
  generalize cupTang ≫ ribbonTang s = f at ha ⊢
  have h' := congrArg (fun t => place 0 (k + R) (a := 0 + L) (b := L + 2) t (N := N)
    (N' := L + (2 + k) + R) (by omega) (by omega)) (xing_natural_left f L)
  rw [← place_comp (M := 2 + N) _ _ _ (by omega), ← place_comp (M := N) _ _ _ (by omega),
    xing_zero_left, place_castEnds, place_place, place_place, castEnds_self,
    Category.id_comp] at h'
  rw [← ha, ← place_comp (L := L) (R := R) (M := L + (2 + k) + R) _ _ h (by omega), place_place,
    actAt]
  simp only [Nat.add_zero, Nat.zero_add] at h' ⊢
  rw [← reassoc_of% h']
  congr 1
  exact place_congr rfl (by omega) rfl rfl HEq.rfl _ _

/-- The curls of intervals of an even number of strands are absorbed. -/
theorem absorbed_placed_twist (hW : ContainsHandles W) (s : Bool) {k L R n : ℕ} (hN : N = 2 * n)
    (h : L + k + R = N) : Absorbed W (place L R (twist s k) h h) := by
  rw [← cupTang_ribbon_actAt]
  exact (((absorbed_cupOne hW).comp hW (absorbed_ribbonTangle hW s)).placed hW (l := 0) rfl hN
    _ _).comp hW (absorbed_actAt hW k hN _)

end HandleCalculus.Strands
