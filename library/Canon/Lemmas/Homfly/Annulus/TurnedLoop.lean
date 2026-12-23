/-
Closed braids in the annulus with a field that turns around the strands.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Loops of configurations with a turning field

A loop of configurations may carry, instead of the vertical field, the field in the half-planes
at the angle `α a θ` from the vertical, measured towards the outside.  If the angle of every
strand `a` grows over a full turn to that of the strand `π a` plus `K a` turns, the framed curves
close up.  Their class depends only on the integers `K`, and in the skein it is
`(x v⁻¹) ^ (∑ a, K a)` times the class with the vertical field: one turn of the field is removed in
a tubular chart by the relation of a positive curl.

## Main definitions

* `Homfly.AnnulusLoop.IsTurning π K α`: the angles `α` gain `K` turns.
* `Homfly.AnnulusLoop.turnedClass`: the class of a loop with a turning field.

## Main results

* `Homfly.AnnulusLoop.turnedClass_eq_of_confHomotopic`.
* `Homfly.AnnulusLoop.proj_turnedClass`: the change of framing in the skein.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Braid Braid.ClosedBraid Skein
open scoped ContDiff Manifold Topology

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {K : Fin n → ℤ}
  {α : Fin n → ℝ → ℝ} {F : Set ℂ}

/-- The angles of a field along the strands gain the turns `K` over a full turn. -/
structure IsTurning (π : Equiv.Perm (Fin n)) (K : Fin n → ℤ) (α : Fin n → ℝ → ℝ) : Prop where
  /-- The angles are smooth. -/
  contDiff : ∀ a, ContDiff ℝ ∞ (α a)
  /-- After a full turn the angle of `a` is that of `π a` with `K a` turns more. -/
  shift : ∀ a θ, α a (θ + 2 * Real.pi) = α (π a) θ + K a * (2 * Real.pi)

/-- The unit vector of the half-plane at the angle `θ` that makes the angle `A` with the vertical,
measured towards the outside. -/
def turnField (A θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin A * Real.cos θ, Real.sin A * Real.sin θ, Real.cos A]

/-- The angle `0` is the vertical. -/
theorem turnField_zero (θ : ℝ) : turnField 0 θ = vertical := by
  simp [turnField, vertical]

/-- Full turns of either angle leave the vector unchanged. -/
theorem turnField_add_turns (A θ : ℝ) (j k : ℤ) :
    turnField (A + j * (2 * Real.pi)) (θ + k * (2 * Real.pi)) = turnField A θ := by
  simp only [turnField, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- The vector depends smoothly on the two angles. -/
theorem contDiff_turnField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => turnField (f x) (g x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [turnField] using (Real.contDiff_sin.comp hf).mul (Real.contDiff_cos.comp hg)
  · simpa [turnField] using (Real.contDiff_sin.comp hf).mul (Real.contDiff_sin.comp hg)
  · exact Real.contDiff_cos.comp hf

/-- The vector is nowhere tangent to a strand that turns around the axis. -/
theorem turnField_ne_smul_deriv {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ θ, 0 < (P θ).1) {d : ℝ} (hd : 0 < d) (A t a : ℝ) :
    turnField A (d * t) ≠ a • deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t := by
  intro h
  have hc : ∀ k, turnField A (d * t) k =
      a * deriv (fun t : ℝ => cyl (P (d * t)) (d * t)) t k := fun k => by
    rw [h, PiLp.smul_apply, smul_eq_mul]
  have h0 := hc 0
  have h1 := hc 1
  simp only [turnField, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h2 := cyl_mul_deriv_sub hP d t
  rw [cyl_apply_zero, cyl_apply_one] at h2
  have h3 : a * ((P (d * t)).1 ^ 2 * d) = 0 := by
    rw [← h2]
    linear_combination (P (d * t)).1 * Real.sin (d * t) * h0 -
      (P (d * t)).1 * Real.cos (d * t) * h1
  have ha : a = 0 := (mul_eq_zero.1 h3).resolve_right
    (mul_pos (pow_pos (hpos (d * t)) 2) hd).ne'
  have h4 : turnField A (d * t) = 0 := by rw [h, ha, zero_smul]
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h4
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h4
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h4
  simp only [turnField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.zero_apply] at e0 e1 e2
  have hs : Real.sin A = 0 := by
    linear_combination Real.cos (d * t) * e0 + Real.sin (d * t) * e1 -
      Real.sin A * Real.sin_sq_add_cos_sq (d * t)
  have h5 := Real.sin_sq_add_cos_sq A
  rw [hs, e2] at h5
  norm_num at h5

/-- Finitely many full turns add an integer number of turns to the angles. -/
theorem IsTurning.exists_shift_int (hα : IsTurning π K α) (j : ℤ) (a : Fin n) (θ : ℝ) :
    ∃ k : ℤ, α a (θ + j * (2 * Real.pi)) = α ((π ^ j) a) θ + k * (2 * Real.pi) := by
  induction j using Int.induction_on generalizing a with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih (π a)
    refine ⟨k + K a, ?_⟩
    rw [show θ + (((i : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      θ + ((i : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring, hα.shift, hk,
      zpow_add_one, Equiv.Perm.mul_apply]
    push_cast
    ring
  | pred i ih =>
    obtain ⟨k, hk⟩ := ih (π⁻¹ a)
    refine ⟨k - K (π⁻¹ a), ?_⟩
    have h := hα.shift (π⁻¹ a) (θ + (((-(i : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [show θ + (((-(i : ℤ)) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
      θ + ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, hk,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
    push_cast at h ⊢
    linear_combination -h

/-- The field of the strand `a` at the angle `θ`. -/
def turnedFrame (α : Fin n → ℝ → ℝ) (a : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  turnField (α a θ) θ

/-- Whole turns of the angle around the axis carry the field of a strand to that of the strand
that follows. -/
theorem IsTurning.turnedFrame_shift (hα : IsTurning π K α) (j : ℤ) (a : Fin n) (θ : ℝ) :
    turnedFrame α a (θ + j * (2 * Real.pi)) = turnedFrame α ((π ^ j) a) θ := by
  obtain ⟨k, hk⟩ := hα.exists_shift_int j a θ
  rw [turnedFrame, hk, turnField_add_turns]
  rfl

/-- The framed points of the squashed strands of a loop, with the turning field. -/
def turnedPoints (r z : Fin n → ℝ → ℝ) (α : Fin n → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ a, framedPointsOn (fun θ => cyl (squashPos r z a θ) θ) (turnedFrame α a) univ

/-- Strands of one cycle have the same framed points. -/
theorem framedPointsOn_turned_sameCycle (h : IsConfLoop π r z) (hα : IsTurning π K α)
    {a b : Fin n} (hab : π.SameCycle a b) :
    framedPointsOn (fun θ => cyl (squashPos r z a θ) θ) (turnedFrame α a) univ =
      framedPointsOn (fun θ => cyl (squashPos r z b θ) θ) (turnedFrame α b) univ := by
  obtain ⟨j, rfl⟩ := hab
  have h1 : (fun θ => cyl (squashPos r z ((π ^ j) a) θ) θ) =
      fun t => (fun θ => cyl (squashPos r z a θ) θ) (t + j * (2 * Real.pi)) := by
    funext t
    simp only [cyl_add_int_mul_two_pi,
      apply_add_int_mul_two_pi π (squashPos r z) (squashPos_add_two_pi h)]
  have h2 : turnedFrame α ((π ^ j) a) = fun t => turnedFrame α a (t + j * (2 * Real.pi)) :=
    funext fun t => (hα.turnedFrame_shift j a t).symm
  rw [h1, h2]
  exact (framedPointsOn_comp_add (fun θ => cyl (squashPos r z a θ) θ) (turnedFrame α a) _).symm

/-- The framed curves of a loop with a turning field, through the base slots `f`. -/
def turnedCurves (π : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (α : Fin n → ℝ → ℝ) {m : ℕ}
    (f : Fin m → Fin n) : FramedCurves :=
  ⟨0, m, fun i => (fun _ => i.elim0, fun _ => i.elim0), fun j =>
    (fun t => cyl (squashPos r z (f j) (turnSpeed π (f j) * t)) (turnSpeed π (f j) * t),
      fun t => turnedFrame α (f j) (turnSpeed π (f j) * t))⟩

/-- Their framed points are those of the strands. -/
theorem points_turnedCurves (h : IsConfLoop π r z) (hα : IsTurning π K α) {m : ℕ}
    {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) :
    (turnedCurves π r z α f).points = turnedPoints r z α := by
  have key : ∀ j : Fin m, framedPointsOn ((turnedCurves π r z α f).2.2.2 j).1
      ((turnedCurves π r z α f).2.2.2 j).2 univ =
      framedPointsOn (fun θ => cyl (squashPos r z (f j) θ) θ) (turnedFrame α (f j)) univ :=
    fun j => framedPointsOn_comp_mul (fun θ => cyl (squashPos r z (f j) θ) θ)
      (turnedFrame α (f j)) (turnSpeed_pos π (f j))
  have h0 : (⋃ i : Fin 0, framedPointsOn ((turnedCurves π r z α f).2.2.1 i).1
      ((turnedCurves π r z α f).2.2.1 i).2 (Icc 0 1)) = ∅ := by
    simp
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin m, _) = _
  rw [h0, empty_union, iUnion_congr key]
  refine subset_antisymm (iUnion_subset fun j => subset_iUnion
    (fun a => framedPointsOn (fun θ => cyl (squashPos r z a θ) θ) (turnedFrame α a) univ) (f j))
    (iUnion_subset fun a => ?_)
  obtain ⟨c, hc, -⟩ := hf a
  rw [← framedPointsOn_turned_sameCycle h hα hc]
  exact subset_iUnion (fun j => framedPointsOn (fun θ => cyl (squashPos r z (f j) θ) θ)
    (turnedFrame α (f j)) univ) c

/-- The curves form a framed tangle without ends. -/
theorem isSurfaceTangle_turnedCurves (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    (h : IsConfLoop π r z) (hα : IsTurning π K α) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) :
    IsSurfaceTangle F ∅ ∅ (turnedCurves π r z α f) := by
  obtain ⟨ha, hc, hia, hic, hiac, hma, hmc, hin, hout, hv⟩ := isSurfaceTangle_curves hF h hf
  refine ⟨fun i => i.elim0, fun j => ?_, fun i => i.elim0, hic, fun i => i.elim0,
    fun i => i.elim0, hmc, hin, hout, fun i => i.elim0⟩
  obtain ⟨h1, -, h3, -, h5⟩ := hc j
  have hlin : ContDiff ℝ ∞ fun t : ℝ => turnSpeed π (f j) * t := contDiff_const.mul contDiff_id
  refine ⟨h1, contDiff_turnField ((hα.contDiff (f j)).comp hlin) hlin, h3, fun t => ?_,
    fun t => ⟨(h5 t).1, turnField_ne_smul_deriv (contDiff_squashPos h (f j))
      (squashPos_pos h (f j)) (turnSpeed_pos π (f j)) _ t⟩⟩
  show turnedFrame α (f j) (turnSpeed π (f j) * (t + 1)) =
    turnedFrame α (f j) (turnSpeed π (f j) * t)
  rw [show turnSpeed π (f j) * (t + 1) = turnSpeed π (f j) * t +
    ((Function.minimalPeriod π (f j) : ℕ) : ℤ) * (2 * Real.pi) by
      rw [turnSpeed]; push_cast; ring, hα.turnedFrame_shift, zpow_natCast,
    pow_minimalPeriod_apply]

/-- The isotopy class of a loop with a turning field. -/
def turnedClass (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F) (h : IsConfLoop π r z)
    (hα : IsTurning π K α) : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  Quot.mk _ ⟨turnedCurves π r z α (cycleMin π),
    isSurfaceTangle_turnedCurves hF h hα (existsUnique_sameCycle_cycleMin π)⟩

variable {hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F}

/-- A tangle with the framed points of a turned loop has its class. -/
theorem mk_eq_turnedClass (h : IsConfLoop π r z) (hα : IsTurning π K α)
    {L : {L // IsSurfaceTangle F ∅ ∅ L}} (hL : L.1.points = turnedPoints r z α) :
    Quot.mk _ L = turnedClass hF h hα :=
  mk_eq_of_points_eq
    (hL.trans (points_turnedCurves h hα (existsUnique_sameCycle_cycleMin π)).symm)

/-- Homotopic loops whose fields gain the same turns have the same class. -/
theorem turnedClass_eq_of_confHomotopic {r' z' : Fin n → ℝ → ℝ} {α' : Fin n → ℝ → ℝ}
    (hh : ConfHomotopic π r z r' z') (h : IsConfLoop π r z) (h' : IsConfLoop π r' z')
    (hα : IsTurning π K α) (hα' : IsTurning π K α') :
    turnedClass hF h hα = turnedClass hF h' hα' := by
  obtain ⟨R, Z, hR, hZ, hRZ, rfl, rfl, rfl, rfl⟩ := hh
  set S := Real.smoothTransition with hS
  have hu : ∀ u : ℝ, IsConfLoop π (R (S u)) (Z (S u)) :=
    fun u => hRZ _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let A : ℝ → Fin n → ℝ → ℝ := fun u a θ => (1 - S u) * α a θ + S u * α' a θ
  have hA : ∀ u, IsTurning π K (A u) := fun u =>
    ⟨fun a => (contDiff_const.mul (hα.contDiff a)).add (contDiff_const.mul (hα'.contDiff a)),
      fun a θ => by simp only [A, hα.shift, hα'.shift]; ring⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (S p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine Quot.sound ⟨0, numCycles π, fun _ i _ => i.elim0, fun _ i _ => i.elim0,
    fun u j t => cyl (squashPos (R (S u)) (Z (S u)) (cycleMin π j) (turnSpeed π (cycleMin π j) * t))
      (turnSpeed π (cycleMin π j) * t),
    fun u j t => turnedFrame (A u) (cycleMin π j) (turnSpeed π (cycleMin π j) * t),
    fun i => i.elim0, fun j => ⟨?_, ?_⟩,
    fun u _ => isSurfaceTangle_turnedCurves hF (hu u) (hA u) (existsUnique_sameCycle_cycleMin π),
    ?_, ?_⟩
  · have hsp : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        squashPos (R (S p.1)) (Z (S p.1)) (cycleMin π j) p.2 :=
      (contDiff_squash ((hR _).comp hs) fun p => (hu p.1).pos _ _).prodMk ((hZ _).comp hs)
    exact contDiff_cyl (hsp.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      (contDiff_const.mul contDiff_snd)
  · have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnSpeed π (cycleMin π j) * p.2 :=
      contDiff_const.mul contDiff_snd
    have hS1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => S p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_turnField (((contDiff_const.sub hS1).mul ((hα.contDiff _).comp hlin)).add
      (hS1.mul ((hα'.contDiff _).comp hlin))) hlin
  · simp only [hS, A, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, one_mul, zero_mul,
      add_zero]
    rfl
  · simp only [hS, A, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_mul, one_mul,
      zero_add]
    rfl

/-- The vertical field gains no turns. -/
theorem isTurning_zero (π : Equiv.Perm (Fin n)) : IsTurning π 0 (fun _ _ => 0) :=
  ⟨fun _ => contDiff_const, fun _ _ => by simp⟩

/-- A field without turns gives the class of the loop. -/
theorem turnedClass_eq_loopClass (h : IsConfLoop π r z) (hα : IsTurning π 0 α) :
    turnedClass hF h hα = loopClass hF h := by
  rw [turnedClass_eq_of_confHomotopic (ConfHomotopic.refl h) h h hα (isTurning_zero π)]
  refine mk_eq_loopClass h ?_
  rw [points_turnedCurves h (isTurning_zero π) (existsUnique_sameCycle_cycleMin π)]
  exact iUnion_congr fun a => congrArg (fun f => framedPointsOn _ f univ)
    (funext fun θ => turnField_zero θ)

/-! ### Angles with prescribed turns -/

/-- The numbering by a turn and a strand advances by the turns that a strand gains. -/
def turnShift (π : Equiv.Perm (Fin n)) (K : Fin n → ℤ) : Equiv.Perm (ℤ × Fin n) where
  toFun p := (p.1 + K p.2, π p.2)
  invFun p := (p.1 - K (π.symm p.2), π.symm p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The continuation to all angles of angles given over the first turn, gaining the turns `K`. -/
def turningExtend (π : Equiv.Perm (Fin n)) (K : Fin n → ℤ) (g : Fin n → ℝ → ℝ) (a : Fin n) :
    ℝ → ℝ :=
  monodromyExtend (turnShift π K) (fun p θ => p.1 * (2 * Real.pi) + g p.2 θ) (0, a)

/-- The continuation gains the turns `K`. -/
theorem isTurning_turningExtend {g : Fin n → ℝ → ℝ} (hg : ∀ a, ContDiff ℝ ∞ (g a))
    (h0 : ∀ a, ∀ θ ≤ 0, g a θ = 0) (h1 : ∀ a θ, 2 * Real.pi ≤ θ → g a θ = K a * (2 * Real.pi)) :
    IsTurning π K (turningExtend π K g) := by
  refine ⟨fun a => contDiff_monodromyExtend
      (g := fun (p : ℤ × Fin n) θ => p.1 * (2 * Real.pi) + g p.2 θ)
      (fun p => contDiff_const.add (hg p.2)) (fun p => (p.1 : ℝ) * (2 * Real.pi))
      (fun p θ hθ => by simp [h0 p.2 θ hθ]) (fun p θ hθ => ?_) (0, a), fun a θ => ?_⟩
  · simp only [turnShift, Equiv.coe_fn_mk, h1 p.2 θ hθ]
    push_cast
    ring
  · unfold turningExtend
    rw [monodromyExtend_add_two_pi]
    have hτ : Commute (Equiv.prodCongr (Equiv.addRight (K a)) (Equiv.refl (Fin n)))
        (turnShift π K) := Equiv.ext fun p => Prod.ext (by
          simp [turnShift]
          ring) rfl
    have e : turnShift π K (0, a) =
        Equiv.prodCongr (Equiv.addRight (K a)) (Equiv.refl (Fin n)) (0, π a) :=
      Prod.ext rfl rfl
    rw [e]
    unfold monodromyExtend
    rw [← Equiv.Perm.mul_apply, ← (hτ.zpow_right (turns θ)).eq, Equiv.Perm.mul_apply]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight,
      Equiv.coe_refl, id_eq]
    push_cast
    ring

/-- Over the first turn the continuation is the given family. -/
theorem turningExtend_of_mem_Icc {g : Fin n → ℝ → ℝ} (h0 : ∀ a, g a 0 = 0)
    (h1 : ∀ a, g a (2 * Real.pi) = K a * (2 * Real.pi)) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) : turningExtend π K g a θ = g a θ := by
  unfold turningExtend
  rw [monodromyExtend_of_mem_Icc (fun p => ?_) _ hθ]
  · simp
  · simp only [turnShift, Equiv.coe_fn_mk, h1, h0]
    push_cast
    ring

/-! ### The chart around a piece of a strand -/

/-- The angle of one turn made within the distance `1` of the angle `π`. -/
def bumpTurn (θ : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((θ - Real.pi + 1) / 2)

/-- The angle of one turn made after the angle `π + 3`. -/
def tailTurn (θ : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((θ - (Real.pi + 3)) / (Real.pi - 3))

/-- Up to `π - 1` the first angle vanishes, from `π + 1` on it is a full turn. -/
theorem bumpTurn_values {θ : ℝ} :
    (θ ≤ Real.pi - 1 → bumpTurn θ = 0) ∧ (Real.pi + 1 ≤ θ → bumpTurn θ = 2 * Real.pi) :=
  ⟨fun h => by rw [bumpTurn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero],
    fun h => by rw [bumpTurn, Real.smoothTransition.one_of_one_le (by linarith), mul_one]⟩

/-- Up to `π + 3` the second angle vanishes, at `2π` it is a full turn. -/
theorem tailTurn_values {θ : ℝ} :
    (θ ≤ Real.pi + 3 → tailTurn θ = 0) ∧ (2 * Real.pi ≤ θ → tailTurn θ = 2 * Real.pi) := by
  have h3 : 0 < Real.pi - 3 := by linarith [Real.pi_gt_three]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [tailTurn, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le), mul_zero]
  · rw [tailTurn, Real.smoothTransition.one_of_one_le ((one_le_div h3).2 (by linarith)), mul_one]

/-- Both angles are smooth. -/
theorem contDiff_bumpTurn : ContDiff ℝ ∞ bumpTurn ∧ ContDiff ℝ ∞ tailTurn :=
  ⟨contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)),
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))⟩

/-- The angles that make `K a` turns on the strand `a`, after the angle `π + 3`. -/
def stdTurning (π : Equiv.Perm (Fin n)) (K : Fin n → ℤ) : Fin n → ℝ → ℝ :=
  turningExtend π K fun a θ => K a * tailTurn θ

/-- They gain the turns `K`. -/
theorem isTurning_stdTurning (π : Equiv.Perm (Fin n)) (K : Fin n → ℤ) :
    IsTurning π K (stdTurning π K) :=
  isTurning_turningExtend (fun _ => contDiff_const.mul contDiff_bumpTurn.2)
    (fun a θ hθ => by rw [tailTurn_values.1 (by linarith [Real.pi_pos]), mul_zero])
    (fun a θ hθ => by rw [tailTurn_values.2 hθ])

/-- The angles that make one further turn on the strand `a₀` around the angle `π`. -/
def bumpTurning (π : Equiv.Perm (Fin n)) (a₀ : Fin n) : Fin n → ℝ → ℝ :=
  turningExtend π (Pi.single a₀ 1) fun a θ => ((Pi.single a₀ 1 : Fin n → ℤ) a : ℝ) * bumpTurn θ

/-- They gain one turn on `a₀`. -/
theorem isTurning_bumpTurning (π : Equiv.Perm (Fin n)) (a₀ : Fin n) :
    IsTurning π (Pi.single a₀ 1) (bumpTurning π a₀) :=
  isTurning_turningExtend (fun _ => contDiff_const.mul contDiff_bumpTurn.1)
    (fun a θ hθ => by rw [bumpTurn_values.1 (by linarith [Real.pi_gt_three]), mul_zero])
    (fun a θ hθ => by rw [bumpTurn_values.2 (by linarith [Real.pi_gt_three])])

/-- Sums of angles gain the sums of the turns. -/
theorem IsTurning.add {K' : Fin n → ℤ} {α' : Fin n → ℝ → ℝ} (hα : IsTurning π K α)
    (hα' : IsTurning π K' α') : IsTurning π (K + K') fun a θ => α a θ + α' a θ :=
  ⟨fun a => (hα.contDiff a).add (hα'.contDiff a), fun a θ => by
    simp only [hα.shift, hα'.shift, Pi.add_apply]
    push_cast
    ring⟩

/-- The chart along a path of points of the half-planes: `p 0` runs along the path from the
angle `π`, `p 1` towards the axis and `p 2` upwards. -/
def tubularChart (P : ℝ → ℝ × ℝ) (η : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  cyl ((P (Real.pi + p 0)).1 - η * Real.arctan (p 1), (P (Real.pi + p 0)).2 + η * p 2)
    (Real.pi + p 0)

/-- The middle line of the chart is the path. -/
theorem tubularChart_line (P : ℝ → ℝ × ℝ) (η t : ℝ) :
    tubularChart P η !₂[t, 0, 0] = cyl (P (Real.pi + t)) (Real.pi + t) := by
  simp [tubularChart]

/-- The chart is smooth. -/
theorem contDiff_tubularChart {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (η : ℝ) :
    ContDiff ℝ ∞ (tubularChart P η) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hθ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.pi + p 0 :=
    contDiff_const.add (hc 0)
  exact contDiff_cyl (((hP.fst.comp hθ).sub (contDiff_const.mul
    (Real.contDiff_arctan.comp (hc 1)))).prodMk ((hP.snd.comp hθ).add
      (contDiff_const.mul (hc 2)))) hθ

/-- The differential of the chart. -/
theorem exists_fderiv_tubularChart {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (η : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ d d' : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (tubularChart P η) p v =
        !₂[(d * v 0 - η / (1 + p 1 ^ 2) * v 1) * Real.cos (Real.pi + p 0) -
            ((P (Real.pi + p 0)).1 - η * Real.arctan (p 1)) * v 0 * Real.sin (Real.pi + p 0),
          (d * v 0 - η / (1 + p 1 ^ 2) * v 1) * Real.sin (Real.pi + p 0) +
            ((P (Real.pi + p 0)).1 - η * Real.arctan (p 1)) * v 0 * Real.cos (Real.pi + p 0),
          d' * v 0 + η * v 2] := by
  refine ⟨deriv (fun t => (P t).1) (Real.pi + p 0), deriv (fun t => (P t).2) (Real.pi + p 0),
    fun v => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => tubularChart P η (p + t • v))
      (fderiv ℝ (tubularChart P η) p v) 0 :=
    HasFDerivAt.hasLineDerivAt
      (((contDiff_tubularChart hP η).differentiable (by simp)) p).hasFDerivAt v
  have hc : ∀ k : Fin 3, HasDerivAt (fun t : ℝ => tubularChart P η (p + t • v) k)
      (fderiv ℝ (tubularChart P η) p v k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hl : ∀ k : Fin 3, HasDerivAt (fun t : ℝ => p k + t * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (p k)
  have hθ : HasDerivAt (fun t : ℝ => Real.pi + (p 0 + t * v 0)) (v 0) 0 := (hl 0).const_add _
  have h1 : HasDerivAt (fun t : ℝ => (P (Real.pi + (p 0 + t * v 0))).1)
      (deriv (fun t => (P t).1) (Real.pi + p 0) * v 0) 0 :=
    ((hP.fst.differentiable (by simp) _).hasDerivAt).comp_of_eq (0 : ℝ) hθ (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (P (Real.pi + (p 0 + t * v 0))).2)
      (deriv (fun t => (P t).2) (Real.pi + p 0) * v 0) 0 :=
    ((hP.snd.differentiable (by simp) _).hasDerivAt).comp_of_eq (0 : ℝ) hθ (by simp)
  have ha : HasDerivAt (fun t : ℝ => η * Real.arctan (p 1 + t * v 1))
      (η / (1 + p 1 ^ 2) * v 1) 0 := by
    refine (((Real.hasDerivAt_arctan (p 1)).comp_of_eq (0 : ℝ) (hl 1) (by simp)).const_mul
      η).congr_deriv ?_
    ring
  have hr := h1.sub ha
  have hz := h2.add ((hl 2).const_mul η)
  have e0 : (fun t : ℝ => tubularChart P η (p + t • v) 0) = fun t =>
      ((P (Real.pi + (p 0 + t * v 0))).1 - η * Real.arctan (p 1 + t * v 1)) *
        Real.cos (Real.pi + (p 0 + t * v 0)) := funext fun t => by
    simp only [tubularChart, cyl_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e1 : (fun t : ℝ => tubularChart P η (p + t • v) 1) = fun t =>
      ((P (Real.pi + (p 0 + t * v 0))).1 - η * Real.arctan (p 1 + t * v 1)) *
        Real.sin (Real.pi + (p 0 + t * v 0)) := funext fun t => by
    simp only [tubularChart, cyl_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e2 : (fun t : ℝ => tubularChart P η (p + t • v) 2) = fun t =>
      (P (Real.pi + (p 0 + t * v 0))).2 + η * (p 2 + t * v 2) := funext fun t => by
    simp only [tubularChart, cyl_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0' := hc 0
  have h1' := hc 1
  have h2' := hc 2
  rw [e0] at h0'
  rw [e1] at h1'
  rw [e2] at h2'
  have k0 := h0'.unique (hr.mul hθ.cos)
  have k1 := h1'.unique (hr.mul hθ.sin)
  have k2 := h2'.unique hz
  simp only [zero_mul, add_zero, Pi.sub_apply] at k0 k1 k2
  ext k
  fin_cases k <;> simp [k0, k1, k2] <;> ring

/-- The chart has positive Jacobian. -/
theorem det_fderiv_tubularChart_pos {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ θ, 1 < (P θ).1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (p : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (tubularChart P η) p :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨d, d', h⟩ := exists_fderiv_tubularChart hP η p
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h]
  have hρ : 0 < (P (Real.pi + p 0)).1 - η * Real.arctan (p 1) := by
    have h1 := hpos (Real.pi + p 0)
    nlinarith [Real.arctan_lt_pi_div_two (p 1), Real.pi_le_four]
  have he : 0 < η / (1 + p 1 ^ 2) := by positivity
  rw [show η / (1 + p 1 ^ 2) = η * (1 + p 1 ^ 2)⁻¹ from div_eq_mul_inv _ _] at he ⊢
  nlinarith [mul_pos (mul_pos hη he) hρ,
    congrArg (fun x => η * (η * (1 + p 1 ^ 2)⁻¹) * ((P (Real.pi + p 0)).1 -
      η * Real.arctan (p 1)) * x) (Real.sin_sq_add_cos_sq (Real.pi + p 0))]

/-- Along the middle line the differential carries the framed strand to the framed path. -/
theorem fderiv_tubularChart_line {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (η t A : ℝ) :
    fderiv ℝ (tubularChart P η) !₂[t, 0, 0] !₂[1, 0, 0] =
        deriv (fun θ => cyl (P θ) θ) (Real.pi + t) ∧
      fderiv ℝ (tubularChart P η) !₂[t, 0, 0] !₂[0, -Real.sin A, Real.cos A] =
        η • turnField A (Real.pi + t) := by
  constructor
  · have hd : HasDerivAt (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) t := by
      have e : (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
          fun s => s • !₂[1, 0, 0] := by
        funext s
        ext k
        fin_cases k <;> simp
      rw [e]
      simpa using (hasDerivAt_id t).smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
    have h1 := (((contDiff_tubularChart hP η).differentiable (by simp)) !₂[t, 0, 0]).hasFDerivAt
      |>.comp_hasDerivAt t hd
    rw [show (tubularChart P η ∘ fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun s => (fun θ => cyl (P θ) θ) (Real.pi + s) from
      funext fun s => tubularChart_line P η s] at h1
    rw [← h1.deriv]
    exact deriv_comp_const_add (f := fun θ => cyl (P θ) θ) (a := Real.pi) t
  · obtain ⟨d, d', h⟩ := exists_fderiv_tubularChart hP η !₂[t, 0, 0]
    rw [h]
    ext k
    fin_cases k <;> simp [turnField] <;> ring

/-- The framed points of a turned loop are those of its strands over the first turn. -/
theorem turnedPoints_eq_Icc (h : IsConfLoop π r z) (hα : IsTurning π K α) :
    turnedPoints r z α = ⋃ a, framedPointsOn (fun θ => cyl (squashPos r z a θ) θ)
      (turnedFrame α a) (Icc 0 (2 * Real.pi)) := by
  refine subset_antisymm (fun q hq => ?_)
    (iUnion_mono fun a q ⟨t, _, hq⟩ => ⟨t, mem_univ t, hq⟩)
  obtain ⟨a, t, -, c, e, b, hc, he, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨k, θ, hθ, rfl⟩ := exists_int_mul_add_mem_Ico t
  have hfun : (fun t => cyl (squashPos r z a (t + k * (2 * Real.pi))) (t + k * (2 * Real.pi))) =
      fun t => cyl (squashPos r z ((π ^ k) a) t) t := funext fun t => by
    simp only [cyl_add_int_mul_two_pi, squashPos, h.shift_r_int, h.shift_z_int]
  refine mem_iUnion.2 ⟨(π ^ k) a, θ, ⟨hθ.1, hθ.2.le⟩, c, e, b, hc, he, ?_⟩
  have hd : deriv (fun t => cyl (squashPos r z a t) t) (θ + k * (2 * Real.pi)) =
      deriv (fun t => cyl (squashPos r z ((π ^ k) a) t) t) θ := by
    rw [← hfun, deriv_comp_add_const (fun t => cyl (squashPos r z a t) t)]
  rw [hd, hα.turnedFrame_shift]
  exact Prod.ext (congrFun hfun θ) rfl

/-- Around a piece of a strand there is room for a chart. -/
theorem exists_chart_margin (h : IsConfLoop π r z) (a₀ : Fin n) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ θ ∈ Icc (Real.pi - 3) (Real.pi + 3),
      1 + 2 * η < (squashPos r z a₀ θ).1 ∧ (squashPos r z a₀ θ).1 + 2 * η < 2 ∧
      ∀ b, b ≠ a₀ → 2 * η < |(squashPos r z b θ).1 - (squashPos r z a₀ θ).1| ∨
        3 * η < |(squashPos r z b θ).2 - (squashPos r z a₀ θ).2| := by
  have hne : (Icc (Real.pi - 3) (Real.pi + 3)).Nonempty := nonempty_Icc.2 (by linarith)
  let f : Option {b // b ≠ a₀} → ℝ → ℝ := fun o θ => o.elim
    (min ((squashPos r z a₀ θ).1 - 1) (2 - (squashPos r z a₀ θ).1))
    fun b => max |(squashPos r z b.1 θ).1 - (squashPos r z a₀ θ).1|
      |(squashPos r z b.1 θ).2 - (squashPos r z a₀ θ).2|
  have hc : ∀ a, Continuous (squashPos r z a) := fun a => (contDiff_squashPos h a).continuous
  have hfc : ∀ o, Continuous (f o) := by
    rintro (_ | b)
    · exact (((hc a₀).fst).sub continuous_const).min (continuous_const.sub (hc a₀).fst)
    · exact (((hc b.1).fst).sub (hc a₀).fst).abs.max (((hc b.1).snd).sub (hc a₀).snd).abs
  have hfp : ∀ o θ, 0 < f o θ := by
    rintro (_ | ⟨b, hb⟩) θ
    · exact lt_min (sub_pos.2 (one_lt_squash (h.pos a₀ θ))) (sub_pos.2 (squash_lt_two (h.pos a₀ θ)))
    · show 0 < max _ _
      by_contra hle
      rw [not_lt, max_le_iff] at hle
      exact hb (squashPos_injective h θ (Prod.ext (sub_eq_zero.1 (abs_nonpos_iff.1 hle.1))
        (sub_eq_zero.1 (abs_nonpos_iff.1 hle.2))))
  choose t ht hmin using fun o => isCompact_Icc.exists_isMinOn hne (hfc o).continuousOn
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_finite (fun o => f o (t o)) fun o => hfp o _
  refine ⟨min (1 / 4) (δ / 4), lt_min (by norm_num) (by linarith), min_le_left _ _,
    fun θ hθ => ?_⟩
  have hη := min_le_right (1 / 4 : ℝ) (δ / 4)
  have h0 : δ ≤ min ((squashPos r z a₀ θ).1 - 1) (2 - (squashPos r z a₀ θ).1) :=
    (hle none).trans (isMinOn_iff.1 (hmin none) θ hθ)
  refine ⟨by linarith [h0.trans (min_le_left _ _)], by linarith [h0.trans (min_le_right _ _)],
    fun b hb => ?_⟩
  have h1 : δ ≤ max |(squashPos r z b θ).1 - (squashPos r z a₀ θ).1|
      |(squashPos r z b θ).2 - (squashPos r z a₀ θ).2| :=
    (hle (some ⟨b, hb⟩)).trans (isMinOn_iff.1 (hmin (some ⟨b, hb⟩)) θ hθ)
  rcases le_max_iff.1 h1 with h2 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- An angle near `π` lies strictly inside the first turn. -/
theorem mem_Ioo_of_abs_le {s : ℝ} (hs : |s| ≤ 3) :
    Real.pi + s ∈ Ioo 0 (2 * Real.pi) ∧ Real.pi + s ∈ Icc (Real.pi - 3) (Real.pi + 3) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have := Real.pi_gt_three
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **A chart shows a turn of the field.** If near the angle `π` the field of the strand `a₀`
makes `k` turns, the chart shows the strand with `k` turns of its framing. -/
theorem showsPicture_tubularChart (h : IsConfLoop π r z) (hα : IsTurning π K α) {a₀ : Fin n}
    {η : ℝ} (hη : 0 < η) (hroom : ∀ θ ∈ Icc (Real.pi - 3) (Real.pi + 3),
      ∀ b, b ≠ a₀ → 2 * η < |(squashPos r z b θ).1 - (squashPos r z a₀ θ).1| ∨
        3 * η < |(squashPos r z b θ).2 - (squashPos r z a₀ θ).2|)
    (hρ : ∀ p ∈ standardBall,
      0 < (squashPos r z a₀ (Real.pi + p 0)).1 - η * Real.arctan (p 1))
    (k : ℤ) (hk : ∀ s : ℝ, |s| ≤ 3 → α a₀ (Real.pi + s) =
      2 * Real.pi * k * Real.smoothTransition ((s + 1) / 2)) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ j : Fin n, ∃! c : Fin m, π.SameCycle (f c) j) :
    ShowsPicture (tubularChart (squashPos r z a₀) η) (twistedStrand k)
      (turnedCurves π r z α f) := by
  have hP := contDiff_squashPos h a₀
  set P := squashPos r z a₀
  have he1 : ∀ t : ℝ, deriv (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) t =
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := fun t => by
    have e : (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
        fun s => s • !₂[1, 0, 0] := by
      funext s
      ext i
      fin_cases i <;> simp
    rw [e]
    simpa using ((hasDerivAt_id t).smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).deriv
  have hpush : ∀ t, |t| ≤ 3 → ∀ c e b : ℝ,
      pushPoints (tubularChart P η) (!₂[t, 0, 0],
          c • deriv (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) t,
          e • twistFrame k t + b • deriv (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) t) =
        (cyl (P (Real.pi + t)) (Real.pi + t),
          c • deriv (fun θ => cyl (P θ) θ) (Real.pi + t),
          (e * η) • turnedFrame α a₀ (Real.pi + t) +
            b • deriv (fun θ => cyl (P θ) θ) (Real.pi + t)) := fun t ht c e b => by
    have hf' := (fderiv_tubularChart_line hP η t
      (2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2)))
    rw [pushPoints]
    simp only [he1, map_smul, map_add, twistFrame, hf'.1, hf'.2, tubularChart_line, turnedFrame,
      hk t ht, smul_smul]
  show _ = pushPoints (tubularChart P η) '' _
  rw [points_turnedCurves h hα hf]
  refine subset_antisymm ?_ ?_
  · rintro q ⟨hq, hqc⟩
    rw [turnedPoints_eq_Icc h hα] at hq
    obtain ⟨a, θ, hθ, c, e, b, hc, he, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨p, hp, hpq⟩ := hqc
    obtain ⟨hIoo, hI⟩ := mem_Ioo_of_abs_le (hp 0)
    obtain ⟨hpe, j, hj⟩ := cyl_eq_cyl (hρ p hp) (squashPos_pos h a θ) hpq
    have hlo : (-1 : ℤ) < j := by
      have : (-1 : ℝ) < j := by nlinarith [hθ.2, hIoo.1, Real.pi_pos]
      exact_mod_cast this
    have hhi : j < 1 := by
      have : (j : ℝ) < 1 := by nlinarith [hθ.1, hIoo.2, Real.pi_pos]
      exact_mod_cast this
    obtain rfl : j = 0 := by omega
    obtain rfl : Real.pi + p 0 = θ := by
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hj
      exact hj
    have e1 := congrArg Prod.fst hpe
    have e2 := congrArg Prod.snd hpe
    simp only at e1 e2
    obtain rfl : a = a₀ := by
      by_contra hne
      rcases hroom _ hI a hne with hh | hh
      · rw [← e1, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hη] at hh
        have : |Real.arctan (p 1)| ≤ 2 := abs_le.2 ⟨by
          linarith [Real.neg_pi_div_two_lt_arctan (p 1), Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two (p 1), Real.pi_le_four]⟩
        nlinarith
      · rw [← e2, add_sub_cancel_left, abs_mul, abs_of_pos hη] at hh
        nlinarith [hp 2]
    refine ⟨(!₂[p 0, 0, 0],
      c • deriv (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) (p 0),
      (e / η) • twistFrame k (p 0) +
        b • deriv (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) (p 0)),
      ⟨⟨p 0, mem_univ _, c, e / η, b, hc, div_pos he hη, rfl⟩, fun i => ?_⟩, ?_⟩
    · fin_cases i <;> simp [hp 0]
    · rw [hpush _ (hp 0), div_mul_cancel₀ _ hη.ne']
  · rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    obtain ⟨t, -, c, e, b, hc, he, rfl⟩ := hx
    have ht : |t| ≤ 3 := by simpa using hxb 0
    refine ⟨?_, ⟨_, hxb, rfl⟩⟩
    rw [hpush t ht]
    exact mem_iUnion.2 ⟨a₀, _, mem_univ _, c, e * η, b, hc, mul_pos he hη, rfl⟩

/-- A chart along a strand with room around it is a coordinate cube over the annulus. -/
theorem isChartIn_tubularChart (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
    {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hpos : ∀ θ, 1 < (P θ).1) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (hmargin : ∀ θ ∈ Icc (Real.pi - 3) (Real.pi + 3),
      1 + 2 * η < (P θ).1 ∧ (P θ).1 + 2 * η < 2) :
    IsChartIn (thickening F) (tubularChart P η) := by
  have hat : ∀ y, |η * Real.arctan y| < 2 * η := fun y => by
    rw [abs_mul, abs_of_pos hη, mul_comm 2 η]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by
      linarith [Real.neg_pi_div_two_lt_arctan y, Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two y, Real.pi_le_four]⟩) hη
  refine ⟨⟨(contDiff_tubularChart hP η).contMDiff, fun p => ?_, fun p hp q hq he => ?_⟩, ?_⟩
  · exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      mfderiv_eq_fderiv (det_fderiv_tubularChart_pos hP hpos hη hη' p)
  · have hρ : ∀ x : EuclideanSpace ℝ (Fin 3),
        0 < (P (Real.pi + x 0)).1 - η * Real.arctan (x 1) := fun x => by
      linarith [hpos (Real.pi + x 0), (abs_lt.1 (hat (x 1))).2]
    obtain ⟨hpe, j, hj⟩ := cyl_eq_cyl (hρ p) (hρ q) he
    have hpi := Real.pi_gt_three
    have hlo : (-1 : ℤ) < j := by
      have : (-1 : ℝ) < j := by nlinarith [abs_le.1 (hp 0), abs_le.1 (hq 0)]
      exact_mod_cast this
    have hhi : j < 1 := by
      have : (j : ℝ) < 1 := by nlinarith [abs_le.1 (hp 0), abs_le.1 (hq 0)]
      exact_mod_cast this
    obtain rfl : j = 0 := by omega
    have e0 : p 0 = q 0 := by
      rw [Int.cast_zero, zero_mul] at hj
      linarith
    rw [e0] at hpe
    have e1 := congrArg Prod.fst hpe
    have e2 := congrArg Prod.snd hpe
    simp only [sub_right_inj, add_right_inj, mul_right_inj' hη.ne'] at e1 e2
    ext i
    fin_cases i
    exacts [e0, Real.arctan_injective e1, e2]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hmargin _ (mem_Ioo_of_abs_le (hp 0)).2
    obtain ⟨h3, h4⟩ := abs_lt.1 (hat (p 1))
    exact cyl_mem_thickening hF (p := (_, _)) (by simp only; linarith) (by simp only; linarith) _

/-- A turned loop has, outside a cube around a piece of a strand, the framed points of any other
turning of it that differs by whole turns there. -/
theorem turnedPoints_diff_subset (h : IsConfLoop π r z) {α' : Fin n → ℝ → ℝ}
    (hα : IsTurning π K α) {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hag : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), cyl (squashPos r z a θ) θ ∉ φ '' standardBall →
      ∃ k : ℤ, α' a θ = α a θ + k * (2 * Real.pi)) :
    turnedPoints r z α \ Prod.fst ⁻¹' (φ '' standardBall) ⊆
      turnedPoints r z α' \ Prod.fst ⁻¹' (φ '' standardBall) := by
  rintro q ⟨hq, hout⟩
  refine ⟨?_, hout⟩
  rw [turnedPoints_eq_Icc h hα] at hq
  obtain ⟨a, θ, hθ, c, e, b, hc, he, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨j, hj⟩ := hag a θ hθ hout
  have e' : turnedFrame α' a θ = turnedFrame α a θ := by
    rw [turnedFrame, hj]
    simpa [turnedFrame] using turnField_add_turns (α a θ) θ j 0
  exact mem_iUnion.2 ⟨a, θ, mem_univ _, c, e, b, hc, he, by rw [e']⟩

variable {R : Type*} [CommRing R]

/-- **One turn of the field is a positive curl**: the difference is a relator of the two local
relations alone, with no circle relation. -/
theorem single_turnedClass_add_single_mem (x v : Rˣ) (w : R) (h : IsConfLoop π r z)
    (K : Fin n → ℤ) (a₀ : Fin n) :
    Finsupp.single
        (turnedClass hF h ((isTurning_stdTurning π K).add (isTurning_bumpTurning π a₀))) (1 : R) -
      Finsupp.single (turnedClass hF h (isTurning_stdTurning π K)) ((x : R) * (v⁻¹ : Rˣ)) ∈
      skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v w := by
  obtain ⟨η, hη, hη', hroom⟩ := exists_chart_margin h a₀
  have hpi := Real.pi_gt_three
  have hone : ∀ θ, 1 < (squashPos r z a₀ θ).1 := fun θ => one_lt_squash (h.pos a₀ θ)
  have hK := isTurning_stdTurning π K
  have hK' := hK.add (isTurning_bumpTurning π a₀)
  have hstd : ∀ a, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), stdTurning π K a θ = K a * tailTurn θ :=
    fun a θ hθ => turningExtend_of_mem_Icc
      (fun b => by rw [tailTurn_values.1 (by linarith), mul_zero])
      (fun b => by rw [tailTurn_values.2 le_rfl]) a hθ
  have hbump : ∀ a, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), bumpTurning π a₀ a θ =
      ((Pi.single a₀ 1 : Fin n → ℤ) a : ℝ) * bumpTurn θ := fun a θ hθ => turningExtend_of_mem_Icc
      (fun b => by rw [bumpTurn_values.1 (by linarith), mul_zero])
      (fun b => by rw [bumpTurn_values.2 (by linarith)]) a hθ
  have hrho : ∀ p ∈ standardBall,
      0 < (squashPos r z a₀ (Real.pi + p 0)).1 - η * Real.arctan (p 1) := fun p _ => by
    nlinarith [hone (Real.pi + p 0), Real.arctan_lt_pi_div_two (p 1), Real.pi_le_four]
  have hzero : ∀ s : ℝ, |s| ≤ 3 → stdTurning π K a₀ (Real.pi + s) = 0 := fun s hs => by
    rw [hstd _ _ (Ioo_subset_Icc_self (mem_Ioo_of_abs_le hs).1),
      tailTurn_values.1 (mem_Ioo_of_abs_le hs).2.2, mul_zero]
  have hf := existsUnique_sameCycle_cycleMin π
  have hsub : ∀ a, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      cyl (squashPos r z a θ) θ ∉ tubularChart (squashPos r z a₀) η '' standardBall →
      ∃ k : ℤ, bumpTurning π a₀ a θ = k * (2 * Real.pi) := fun a θ hθ hout => by
    rw [hbump a θ hθ]
    by_cases ha : a = a₀
    · subst ha
      rcases le_total θ (Real.pi - 1) with h1 | h1
      · exact ⟨0, by rw [bumpTurn_values.1 h1]; simp⟩
      rcases le_total (Real.pi + 1) θ with h2 | h2
      · exact ⟨1, by rw [bumpTurn_values.2 h2]; simp⟩
      refine absurd ⟨!₂[θ - Real.pi, 0, 0], fun i => ?_, ?_⟩ hout
      · fin_cases i <;> simp
        rw [abs_le]
        constructor <;> linarith
      · rw [tubularChart_line, add_sub_cancel]
    · exact ⟨0, by simp [Pi.single_eq_of_ne ha]⟩
  refine Or.inr ⟨tubularChart (squashPos r z a₀) η,
    ⟨_, isSurfaceTangle_turnedCurves hF h hK' hf⟩, ⟨_, isSurfaceTangle_turnedCurves hF h hK hf⟩,
    isChartIn_tubularChart hF (contDiff_squashPos h a₀) hone hη hη'
      fun θ hθ => ⟨(hroom θ hθ).1, (hroom θ hθ).2.1⟩, ?_, ?_, ?_, ?_⟩
  · refine showsPicture_tubularChart h hK' hη (fun θ hθ => (hroom θ hθ).2.2) hrho 1
      (fun s hs => ?_) hf
    simp only [hzero s hs, hbump _ _ (Ioo_subset_Icc_self (mem_Ioo_of_abs_le hs).1),
      Pi.single_eq_same, bumpTurn, add_sub_cancel_left, zero_add, Int.cast_one, one_mul, mul_one]
  · exact showsPicture_tubularChart h hK hη (fun θ hθ => (hroom θ hθ).2.2) hrho 0
      (fun s hs => by simp [hzero s hs]) hf
  · unfold AgreeOff
    rw [points_turnedCurves h hK' hf, points_turnedCurves h hK hf]
    refine subset_antisymm (turnedPoints_diff_subset h hK' fun a θ hθ hout => ?_)
      (turnedPoints_diff_subset h hK fun a θ hθ hout => ?_) <;>
      obtain ⟨k, hk⟩ := hsub a θ hθ hout
    · exact ⟨-k, by simp only [hk]; push_cast; ring⟩
    · exact ⟨k, by simp only [hk]⟩
  · rfl

/-- One turn of the field multiplies the class in the skein by `x v⁻¹`. -/
theorem proj_turnedClass_add_single (x v : Rˣ) (w : R) (h : IsConfLoop π r z)
    (K : Fin n → ℤ) (a₀ : Fin n) :
    ClosedSkein.proj F x v w (Finsupp.single
        (turnedClass hF h ((isTurning_stdTurning π K).add (isTurning_bumpTurning π a₀))) 1) =
      ((x * v⁻¹ : Rˣ) : R) • ClosedSkein.proj F x v w
        (Finsupp.single (turnedClass hF h (isTurning_stdTurning π K)) 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ClosedSkein.proj_eq_proj_iff,
    Units.val_mul]
  exact Submodule.subset_span (Or.inl (single_turnedClass_add_single_mem x v w h K a₀))

/-- **Change of framing.** A field that gains the turns `K` multiplies the class of a loop in
the skein by `(x v⁻¹) ^ (∑ a, K a)`. -/
theorem proj_turnedClass (x v : Rˣ) (w : R) (h : IsConfLoop π r z) (hα : IsTurning π K α) :
    ClosedSkein.proj F x v w (Finsupp.single (turnedClass hF h hα) 1) =
      (((x * v⁻¹) ^ (∑ a, K a) : Rˣ) : R) •
        ClosedSkein.proj F x v w (Finsupp.single (loopClass hF h) 1) := by
  classical
  let G : (Fin n → ℤ) → ClosedSkein F x v w := fun L =>
    ClosedSkein.proj F x v w (Finsupp.single (turnedClass hF h (isTurning_stdTurning π L)) 1)
  have hG : ∀ {L : Fin n → ℤ} {β : Fin n → ℝ → ℝ} (hβ : IsTurning π L β),
      ClosedSkein.proj F x v w (Finsupp.single (turnedClass hF h hβ) 1) = G L := fun hβ => by
    rw [turnedClass_eq_of_confHomotopic (ConfHomotopic.refl h) h h hβ (isTurning_stdTurning π _)]
  have hstep : ∀ L a, G (L + Pi.single a 1) = ((x * v⁻¹ : Rˣ) : R) • G L := fun L a => by
    rw [← hG ((isTurning_stdTurning π L).add (isTurning_bumpTurning π a)),
      proj_turnedClass_add_single x v w h L a]
  have hpow : ∀ (a : Fin n) (j : ℤ) L,
      G (L + Pi.single a j) = (((x * v⁻¹) ^ j : Rˣ) : R) • G L := fun a j => by
    induction j using Int.induction_on with
    | zero => intro L; simp
    | succ i ih =>
      intro L
      rw [Pi.single_add, ← add_assoc, hstep, ih, smul_smul, ← Units.val_mul, zpow_add_one,
        mul_comm]
    | pred i ih =>
      intro L
      have e := hstep (L + Pi.single a (-(i : ℤ) - 1)) a
      rw [add_assoc, ← Pi.single_add, sub_add_cancel, ih L] at e
      have e' := congrArg (fun y => (((x * v⁻¹)⁻¹ : Rˣ) : R) • y) e
      simp only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at e'
      rw [← e', zpow_sub_one, mul_comm]
  have hsum : ∀ s : Finset (Fin n),
      G (∑ a ∈ s, Pi.single a (K a)) = (((x * v⁻¹) ^ (∑ a ∈ s, K a) : Rˣ) : R) • G 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm _ (∑ b ∈ s, Pi.single b (K b)),
        hpow, ih, smul_smul, ← Units.val_mul, ← zpow_add]
  have hK : ∑ a, Pi.single a (K a) = K := Finset.univ_sum_single K
  have h0 : G 0 = ClosedSkein.proj F x v w (Finsupp.single (loopClass hF h) 1) := by
    show ClosedSkein.proj F x v w (Finsupp.single (turnedClass hF h _) 1) = _
    rw [turnedClass_eq_loopClass h (isTurning_stdTurning π 0)]
  rw [hG hα, ← h0, ← hsum Finset.univ, hK]

end AnnulusLoop

end Homfly
