/-
Flat connections over the three-torus.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.FlatInstantons
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TwoClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ConstantSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.ChangedTerm

/-!
# Flat connections over the three-torus

The bundle over `ℝ³ / ℤ³` with half turns about two orthogonal axes along the first two periods
carries the flat connection zero.  The constant sections along these axes are parallel over `ℝ³`,
and the periods change their signs.  So there are at most two classes of flat connections.

## Main results

* `FurtherProofs.InstantonKnot.TorusClasses.isTwistedCover`: the parallel sections.
* `FurtherProofs.InstantonKnot.TorusClasses.isGaugeEquivalent_or`: the classes.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis.TwistedTorus
open InstantonFloer.Admissible.TorusModel (atlas metric self_mem_domain)
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)
open FarTopology.Excision.ParallelFrame
open FlatModel (im_re im_imI im_imJ im_imK isRotation_one ofMatrix_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot.TorusClasses

open Official

variable (hA : ∀ i, Convex ℝ (atlas.domain i))

/-- The bundle of quaternion algebras of the twisted bundle. -/
abbrev quaternions :
    QuaternionBundle (frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame :=
  quaternionBundle metric isOriented_atlas hA isConnection_zero

/-- The section over the space which is constant in the charts. -/
def constant (c : ℍ[ℝ]) (x : Coord 3) : ℍ[ℝ] :=
  (chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle x (proj x)).symm c

variable {hA}

/-- The constant sections in two charts. -/
theorem symm_chartTurn {z w : Coord 3} {y s : Coord 3} (hy : y ∈ atlas.domain z)
    (hs : s ∈ atlas.domain w) (e : proj s = proj y) (c : ℍ[ℝ]) :
    (chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle w (proj y)).symm
      (quaternionTurn (twist (s - y)) c) =
        (chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle z (proj y)).symm c := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  have h := quaternionTurn_chartTurn (I := 𝓡 3) metric isOriented_atlas hA (P := bundle)
    (p := proj y) (i := w) (j := z) ⟨s, hs, e⟩ ⟨y, hy, rfl⟩
      ((chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle z (proj y)).symm c)
  rw [← h, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (quaternionTurn · c) (change_chart (I := 𝓡 3) (hA := hA) bundle hy hs e).symm

/-- The imaginary units. -/
def unit (k : Fin 3) : ℍ[ℝ] := imQuaternion (EuclideanSpace.single k 1)

/-- The half turns change the signs of the imaginary units. -/
theorem quaternionTurn_twist (v : Coord 3) (k : Fin 3) :
    quaternionTurn (twist v) (unit k) = signs v k • unit k := by
  rw [quaternionTurn_eq (isRotation_twist v), imAction_apply]
  ext <;> simp [im_re, im_imI, im_imJ, im_imK, twist, diag, ofMatrix_apply, vecPart, unit,
    Matrix.diagonal_apply]
  all_goals fin_cases k <;> simp

theorem constant_eq {y z : Coord 3} (hy : y ∈ atlas.domain z) (c : ℍ[ℝ]) : constant hA c y =
    (chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle z (proj y)).symm c := by
  have h := symm_chartTurn (hA := hA) hy (self_mem_domain y) rfl c
  rw [sub_self, twist_zero] at h
  rw [← h, constant]
  exact congrArg _ ((quaternionTurn_eq isRotation_one c).trans (re_add_imQuaternion_vecPart c)).symm

/-- The periods change the signs of constant sections. -/
theorem constant_add_single (k m : Fin 3) (x : Coord 3) :
    constant hA (unit k) (x + EuclideanSpace.single m 1) =
      signs (EuclideanSpace.single m 1) k • constant hA (unit k) x := by
  have h1 := Manifold.FlatTorus.proj_add_single_one x m
  have h := symm_chartTurn (hA := hA) (self_mem_domain x)
    (self_mem_domain (x + EuclideanSpace.single m (1 : ℝ))) h1 (unit k)
  rw [add_sub_cancel_left, quaternionTurn_twist, map_smul] at h
  have h2 : signs (EuclideanSpace.single m 1) k * signs (EuclideanSpace.single m 1) k = 1 := by
    fin_cases m <;> fin_cases k <;> simp [signs, parity]
  rw [constant, h1, constant, ← h, smul_smul, h2, one_smul]

/-- Constant sections are parallel. -/
theorem isParallelAlong_constant (c : ℍ[ℝ]) :
    (quaternions hA).IsParallelAlong (proj (d := 3)) (constant hA c) := fun x => by
  refine ⟨fun q => (chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle x q).symm c, ?_, ?_⟩
  · filter_upwards [(atlas.isOpen_image x _ (atlas.isOpen_domain x) Subset.rfl).mem_nhds
      ⟨x, self_mem_domain x, rfl⟩] with q hq
    exact isParallelAt_chartTurn_symm metric isOriented_atlas hA isConnection_zero hq c
  · filter_upwards [(atlas.isOpen_domain x).mem_nhds (self_mem_domain x)] with y hy
    exact constant_eq hy c

/-- Products of constant sections. -/
theorem constant_mul (c c' : ℍ[ℝ]) (x : Coord 3) :
    constant hA c x * constant hA c' x = constant hA (c * c') x := by
  set e := chartTurn (I := 𝓡 3) metric isOriented_atlas hA bundle x (proj x)
  have h (p q : ℍ[ℝ]) : e (p * q) = e p * e q := quaternionTurn_mul _ p q
  refine e.injective ((h _ _).trans ?_)
  simp only [constant, e, LinearIsometryEquiv.apply_symm_apply]

/-- Real constants. -/
theorem constant_one (x : Coord 3) : constant hA 1 x = 1 := by
  have h1 := constant_mul (hA := hA) 1 1 x
  have h2 : constant hA 1 x ≠ 0 := by simp [constant]
  rw [one_mul] at h1
  exact mul_left_cancel₀ h2 (h1.trans (mul_one _).symm)

theorem constant_neg (c : ℍ[ℝ]) (x : Coord 3) : constant hA (-c) x = -constant hA c x := map_neg _ _

theorem unit_mul_unit (k : Fin 3) : unit k * unit k = -1 := by
  fin_cases k <;> ext <;> simp [unit, im_re, im_imI, im_imJ, im_imK]

variable (hA) in
/-- **The twisted parallel sections**: the first two periods change the sign of one of two
orthogonal constant sections. -/
theorem isTwistedAlong : (quaternions hA).IsTwistedAlong (proj (d := 3))
    (· + EuclideanSpace.single 0 1) (· + EuclideanSpace.single 1 1) (constant hA (unit 0))
      (constant hA (unit 1)) where
  isParallelAlong_left := isParallelAlong_constant _
  isParallelAlong_right := isParallelAlong_constant _
  left_mul_left x := by rw [constant_mul, unit_mul_unit, constant_neg, constant_one]
  right_mul_right x := by rw [constant_mul, unit_mul_unit, constant_neg, constant_one]
  right_mul_left x := by
    rw [constant_mul, constant_mul, ← constant_neg]
    congr 1
    ext <;> simp [unit, im_re, im_imI, im_imJ, im_imK]
  left_apply x := by simp [constant_add_single, signs, parity]
  right_apply x := by simp [constant_add_single, signs, parity]
  left_apply' x := by simp [constant_add_single, signs, parity]
  right_apply' x := by simp [constant_add_single, signs, parity]

variable (hA) in
/-- The connection zero has twisted parallel sections over the space. -/
theorem isTwistedCover : QuaternionBundle.IsTwistedCover (quaternions hA).isConnection_zero
    (proj (d := 3)) (· + EuclideanSpace.single 0 1) (· + EuclideanSpace.single 1 1) where
  isLocalHomeomorph := Manifold.FlatTorus.isLocalHomeomorph_proj
  continuous_left := by fun_prop
  continuous_right := by fun_prop
  map_left x := Manifold.FlatTorus.proj_add_single_one x 0
  map_right x := Manifold.FlatTorus.proj_add_single_one x 1
  comm x := add_right_comm _ _ _
  exists_isTwistedAlong := by
    have h0 := (quaternions hA).isConnection_zero
    have key {u : Coord 3 → ℍ[ℝ]} (hu : (quaternions hA).IsParallelAlong (proj (d := 3)) u) :
        ((quaternions hA).recentre h0.1).IsParallelAlong (proj (d := 3)) u := fun x => by
      obtain ⟨s, hs, hus⟩ := hu x
      refine ⟨s, hs.mono fun y hy => ⟨hy.1, ?_⟩, hus⟩
      rw [QuaternionBundle.gradient_recentre, QuaternionBundle.covForm_zero]
      exact hy.2
    have h := isTwistedAlong hA
    exact ⟨_, _, { h with
      isParallelAlong_left := key h.isParallelAlong_left
      isParallelAlong_right := key h.isParallelAlong_right }⟩

/-- The connection zero is flat. -/
theorem isCritical_zero : (0 : SliceTerm (quaternions hA)).IsCritical 0 := by
  have h1 : Official.toForm (I := 𝓡 3) metric isOriented_atlas hA 0 = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas hA 0 0
  have h2 := (isCritical_toForm_iff (I := 𝓡 3) metric isOriented_atlas hA isConnection_zero
    (isTermOf_nil metric isOriented_atlas hA emptyLift isConnection_zero) isConnection_zero).2
      (zero_mem_criticalSet emptyLift)
  rwa [sub_self, h1] at h2

/-- **There are at most two classes of flat connections.** -/
theorem isGaugeEquivalent_or {A C : FlatTorus 3 → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA' : (0 : SliceTerm (quaternions hA)).IsCritical A)
    (hC : (0 : SliceTerm (quaternions hA)).IsCritical C) :
    (quaternions hA).IsGaugeEquivalent A 0 ∨ (quaternions hA).IsGaugeEquivalent C 0 ∨
      (quaternions hA).IsGaugeEquivalent A C := by
  refine (isTwistedCover hA).isGaugeEquivalent_or Manifold.FlatTorus.proj_surjective hA'.1 hC.1
    (fun i j x => hA'.curvature_eq_zero rfl i j)
    (fun i j x => isCritical_zero.curvature_eq_zero rfl i j)
    (fun i j x => hC.curvature_eq_zero rfl i j) (σ := (· + EuclideanSpace.single 2 1)) (by fun_prop)
    (fun x => Manifold.FlatTorus.proj_add_single_one x 2) (fun x => add_right_comm _ _ _)
    (fun x => add_right_comm _ _ _) fun v h0 h1 h2 x z hxz =>
      Manifold.FlatTorus.eq_of_proj_eq_of_forall_add_single (fun k y => ?_) hxz
  fin_cases k
  exacts [h0 y, h1 y, h2 y]

end FurtherProofs.InstantonKnot.TorusClasses
