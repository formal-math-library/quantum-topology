/-
Whitney disks between simply connected subsets.
-/
import Canon.Lemmas.HeegaardFloer.WhitneyPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simply connected subsets

The boundary of a Whitney disk from a common point of two simply connected subsets to itself can be
contracted in the subsets.

## Main results

* `SeidelSmith.exists_eq_mk_of_simplyConnected`: every such class has a disk that is constant on the
  circle.
-/

open Set Metric HeegaardFloer HeegaardFloer.WhitneyPath
open scoped unitInterval

namespace SeidelSmith

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x : X}

/-- Loops in a simply connected subset can be contracted there. -/
theorem exists_contraction_of_simplyConnected {T : Set X} [SimplyConnectedSpace T] {a : I → X}
    (ha : Continuous a) (haT : ∀ t, a t ∈ T) (h0 : a 0 = x) (h1 : a 1 = x) :
    ∃ A : C(I × I, X), (∀ p, A p ∈ T) ∧ (∀ t, A (0, t) = a t ∧ A (1, t) = x) ∧
      ∀ r, A (r, 0) = x ∧ A (r, 1) = x := by
  subst h0
  obtain ⟨A⟩ := SimplyConnectedSpace.paths_homotopic
    (⟨⟨fun t => ⟨a t, haT t⟩, ha.subtype_mk _⟩, rfl, Subtype.ext h1⟩ :
      Path (⟨a 0, haT 0⟩ : T) ⟨a 0, haT 0⟩) (Path.refl _)
  exact ⟨⟨fun p => A p, by fun_prop⟩, fun p => (A p).2,
    fun t => ⟨congrArg Subtype.val (A.apply_zero t), congrArg Subtype.val (A.apply_one t)⟩,
    fun r => ⟨congrArg Subtype.val (A.source r), congrArg Subtype.val (A.target r)⟩⟩

/-- A loop of arcs between simply connected subsets can be deformed into a loop of loops. -/
theorem exists_homotopic_of_simplyConnected [SimplyConnectedSpace Tα] [SimplyConnectedSpace Tβ]
    (hx : x ∈ Tα ∩ Tβ) (γ : Path (constArc x hx) (constArc x hx)) :
    ∃ γ' : Path (constArc x hx) (constArc x hx), γ.Homotopic γ' ∧
      ∀ t, (γ' t).1 0 = x ∧ (γ' t).1 1 = x := by
  have hγ (s : I) : squareMap γ (0, s) = x ∧ squareMap γ (1, s) = x :=
    ⟨congrArg (fun a => a.1 s) γ.source, congrArg (fun a => a.1 s) γ.target⟩
  obtain ⟨A, hA, hA', hAx⟩ := exists_contraction_of_simplyConnected (T := Tα)
    (a := fun t => squareMap γ (t, 1)) (by fun_prop) (fun t => (γ t).2.2) (hγ 1).1 (hγ 1).2
  obtain ⟨B, hB, hB', hBx⟩ := exists_contraction_of_simplyConnected (T := Tβ)
    (a := fun t => squareMap γ (t, 0)) (by fun_prop) (fun t => (γ t).2.1) (hγ 0).1 (hγ 0).2
  let E (p : I × ℝ) : X :=
    if p.2 ≤ 0 then B (projIcc 0 1 zero_le_one (-p.2), p.1) else
      if p.2 ≤ 1 then squareMap γ (p.1, projIcc 0 1 zero_le_one p.2) else
        A (projIcc 0 1 zero_le_one (p.2 - 1), p.1)
  have hE : Continuous E := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_snd continuous_const fun p hp => ?_) continuous_snd continuous_const fun p hp => ?_
    · simp [hp, (hA' _).1]
    · simp [hp, (hB' _).1]
  have hEB (t r : I) : E (t, -r) = B (r, t) := by simp [E, r.2.1]
  have hEγ (t s : I) : E (t, s) = squareMap γ (t, s) := by
    by_cases h : (s : ℝ) ≤ 0
    · obtain rfl : s = 0 := le_antisymm h s.2.1
      simp [E, (hB' t).1]
    · simp [E, h, s.2.2]
  have hEA (t r : I) : E (t, 1 + r) = A (r, t) := by
    by_cases h : (r : ℝ) ≤ 0
    · obtain rfl : r = 0 := le_antisymm h r.2.1
      simpa [(hA' t).1] using hEγ t 1
    · simp [E, h, (add_pos_of_pos_of_nonneg one_pos r.2.1).not_ge]
  have hEx (s : ℝ) : E (0, s) = x ∧ E (1, s) = x := by
    constructor <;> simp only [E] <;> split_ifs <;> simp [hAx, hBx, hγ]
  let F : C((I × I) × I, X) :=
    ⟨fun p => E (p.1.2, (1 + 2 * p.1.1) * p.2 - p.1.1), by fun_prop⟩
  have hFB (r t : I) : F ((r, t), 0) = B (r, t) := by simp [F, hEB]
  have hFA (r t : I) : F ((r, t), 1) = A (r, t) := by
    rw [← hEA]
    exact congrArg (fun s => E (t, s)) (by simp; ring)
  let H (p : I × I) : ArcSpace Tα Tβ :=
    ⟨F.curry p, (hFB p.1 p.2).symm ▸ hB _, (hFA p.1 p.2).symm ▸ hA _⟩
  have hH : Continuous H := F.curry.continuous.subtype_mk _
  have hHx (r : I) : H (r, 0) = constArc x hx ∧ H (r, 1) = constArc x hx :=
    ⟨Subtype.ext (ContinuousMap.ext fun s => (hEx _).1),
      Subtype.ext (ContinuousMap.ext fun s => (hEx _).2)⟩
  refine ⟨⟨⟨fun t => H (1, t), by fun_prop⟩, (hHx 1).1, (hHx 1).2⟩,
    ⟨{ toFun := H
       continuous_toFun := hH
       map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun s => ?_)
       map_one_left := fun t => rfl
       prop' := ?_ }⟩, fun t => ⟨(hFB 1 t).trans (hB' t).2, (hFA 1 t).trans (hA' t).2⟩⟩
  · exact (congrArg (fun s => E (t, s)) (by simp)).trans (hEγ t s)
  · rintro r t (rfl | rfl)
    · exact (hHx r).1.trans γ.source.symm
    · exact (hHx r).2.trans γ.target.symm

/-- A class of disks from a common point of simply connected subsets to itself has a disk that is
constant on the circle. -/
theorem exists_eq_mk_of_simplyConnected [SimplyConnectedSpace Tα] [SimplyConnectedSpace Tβ]
    (hx : x ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x x) :
    ∃ (w : C(closedBall (0 : ℂ) 1, X)) (hw : IsWhitneyDisk Tα Tβ x x w),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) ∧ φ = Quot.mk _ ⟨w, hw⟩ := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (classEquiv hx hx φ)
  obtain ⟨γ', h, h'⟩ := exists_homotopic_of_simplyConnected hx γ
  have hw := isWhitneyDisk_toDiskMap (Tα := {x}) (Tβ := {x}) (hx := ⟨rfl, rfl⟩) (hy := ⟨rfl, rfl⟩)
    ⟨⟨fun t => ⟨(γ' t).1, h' t⟩, (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val γ'.source :),
      Subtype.ext (congrArg Subtype.val γ'.target :)⟩
  refine ⟨toDiskMap γ', isWhitneyDisk_toDiskMap γ', fun z hz => ?_, ?_⟩
  · exact (le_total 0 (z : ℂ).re).elim (hw.2.2.1 z hz) (hw.2.2.2 z hz)
  · rw [← (classEquiv hx hx).symm_apply_apply φ, ← hγ, Path.Homotopic.Quotient.eq.2 h]
    rfl

end SeidelSmith
