/-
The plane with the area form and its rotations by right angles.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicDerivative
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneForm
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Topology.Instances.ZMod

/-!
# The plane and its rotations by right angles

The cyclic group of order four, a Lie group of dimension zero, rotates the plane.  With a
constant moment map the plane is a quasi-Hamiltonian space
for the area form of either sign, and for the trivial action as well.

## Main results

* `LieGroup.PlaneRotation.isQuasiHamiltonian`: the model.
* `LieGroup.PlaneRotation.false_of_commute_of_pullback`: a linear map that commutes with the
  rotations does not reverse the orientation.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.PlaneRotation

/-- The cyclic group of order four. -/
abbrev Rot : Type := Multiplicative (ZMod 4)

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The charts of the finite group. -/
@[instance_reducible]
def rotCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Rot := ChartedSpace.ofDiscreteTopology

attribute [local instance] rotCharts

/-- The finite group is a Lie group. -/
theorem lieGroup_rot : LieGroup (𝓡 0) ∞ Rot :=
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Rot)
  { contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

attribute [local instance] lieGroup_rot

/-- The form on the zero Lie algebra. -/
def rotForm : OrthogonalStructure (𝓡 0) Rot where
  form := 0
  nondegenerate := ⟨fun X _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) X 0,
    fun X _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) X 0⟩
  isSymm := ⟨fun _ _ => rfl⟩
  adjoint_invariant _ _ _ := rfl

/-- The rotation by a right angle, counterclockwise. -/
def quarter : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

@[simp] theorem quarter_apply_zero (v : Plane) : quarter v 0 = -v 1 := rfl

@[simp] theorem quarter_apply_one (v : Plane) : quarter v 1 = v 0 := rfl

/-- The powers of the rotation by a right angle. -/
def turn (g : Rot) : Plane →L[ℝ] Plane := quarter ^ (Multiplicative.toAdd g).val

theorem quarter_pow_four : quarter ^ 4 = 1 := by
  ext v i
  fin_cases i <;> simp [pow_succ]

theorem turn_one : turn 1 = 1 := by simp [turn]

theorem turn_mul (g h : Rot) : turn (g * h) = turn g * turn h := by
  rw [turn, turn, turn, ← pow_add, toAdd_mul, ZMod.val_add, ← pow_mod_orderOf]
  conv_rhs => rw [← pow_mod_orderOf]
  have hd : orderOf quarter ∣ 4 := orderOf_dvd_of_pow_eq_one quarter_pow_four
  rw [Nat.mod_mod_of_dvd _ hd]

/-- The action by rotations. -/
@[instance_reducible]
def rotAction : MulAction Rot Plane where
  smul g v := turn g v
  one_smul v := by show turn 1 v = v; rw [turn_one]; rfl
  mul_smul g h v := by show turn (g * h) v = turn g (turn h v); rw [turn_mul]; rfl

/-- The generator of the group turns by a right angle. -/
theorem turn_gen : turn (Multiplicative.ofAdd 1) = quarter := by
  show quarter ^ (1 : ZMod 4).val = quarter
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

/-- The area form times `ε`. -/
def area (ε : ℝ) (x : Plane) : TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  show Plane [⋀^Fin 2]→L[ℝ] ℝ from ContinuousLinearMap.toTwoForm (ε •
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (0 : Fin 2))
        (EuclideanSpace.proj (1 : Fin 2)) -
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (1 : Fin 2))
        (EuclideanSpace.proj (0 : Fin 2))))

/-- The values of the area form. -/
theorem area_apply (ε : ℝ) (x u v : Plane) :
    area ε x ![u, v] = ε * (u 0 * v 1 - u 1 * v 0) := by
  show ContinuousLinearMap.toTwoForm _ ![u, v] = _
  rw [ContinuousLinearMap.toTwoForm_apply_pair]
  simp
  ring

/-- The area form is smooth. -/
theorem isSmoothForm_area (ε : ℝ) : Manifold.IsSmoothForm (𝓡 2) (area ε) :=
  (Manifold.isSmoothForm_self_iff _).2 contDiff_const

/-- There are no three-forms on the plane. -/
theorem threeForm_eq (x : Plane) (t u : TangentSpace (𝓡 2) x [⋀^Fin 3]→L[ℝ] ℝ) : t = u := by
  suffices h : ∀ t : TangentSpace (𝓡 2) x [⋀^Fin 3]→L[ℝ] ℝ, t = 0 from (h t).trans (h u).symm
  intro t
  ext v
  refine t.toAlternatingMap.map_linearDependent v fun hli => ?_
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) := inferInstanceAs (FiniteDimensional ℝ Plane)
  have hc := hli.fintype_card_le_finrank
  rw [show Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 from finrank_euclideanSpace_fin] at hc
  simp at hc

/-- The area form is nondegenerate. -/
theorem eq_zero_of_area {ε : ℝ} (hε : ε ≠ 0) (x : Plane) (v : TangentSpace (𝓡 2) x)
    (h : ∀ w, area ε x ![v, w] = 0) : v = 0 := by
  have h1 : ε * _ = 0 := (area_apply ε x v !₂[0, 1]).symm.trans (h _)
  have h2 : ε * _ = 0 := (area_apply ε x v !₂[1, 0]).symm.trans (h _)
  simp [hε] at h1 h2
  refine PiLp.ext (x := (show Plane from v)) (y := (0 : Plane)) fun i => ?_
  fin_cases i
  · exact h1
  · exact h2

/-- The pullback of an area form, on a pair of vectors. -/
theorem pullback_area_apply (f : Plane → Plane) (ε : ℝ) (x u v : Plane) :
    (show Plane [⋀^Fin 2]→L[ℝ] ℝ from Manifold.pullback (𝓡 2) (𝓡 2) f (area ε) x) ![u, v] =
      ε * (fderiv ℝ f x u 0 * fderiv ℝ f x v 1 - fderiv ℝ f x u 1 * fderiv ℝ f x v 0) := by
  refine (Manifold.pullback_apply f (area ε) x ![u, v]).trans ?_
  rw [← mfderiv_eq_fderiv]
  exact (congrArg (area ε (f x)) (funext fun i => by fin_cases i <;> rfl)).trans (area_apply ..)

/-- Two forms on the plane agree when they agree on pairs. -/
theorem pullback_area_of_forall {f : Plane → Plane} {ε ε' : ℝ}
    (h : ∀ x u v : Plane, ε * (fderiv ℝ f x u 0 * fderiv ℝ f x v 1 -
      fderiv ℝ f x u 1 * fderiv ℝ f x v 0) = ε' * (u 0 * v 1 - u 1 * v 0)) :
    Manifold.pullback (𝓡 2) (𝓡 2) f (area ε) = area ε' := funext fun x => by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [show w = ![w 0, w 1] from funext fun i => by fin_cases i <;> rfl]
  exact ((pullback_area_apply f ε x _ _).trans (h x _ _)).trans (area_apply ..).symm

/-- The rotations keep the area. -/
theorem pullback_turn (ε : ℝ) (g : Rot) :
    Manifold.pullback (𝓡 2) (𝓡 2) (turn g) (area ε) = area ε := by
  have key : ∀ n (u v : Plane), (quarter ^ n) u 0 * (quarter ^ n) v 1 -
      (quarter ^ n) u 1 * (quarter ^ n) v 0 = u 0 * v 1 - u 1 * v 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro u v
      rw [pow_succ]
      simp only [mul_apply_eq_comp, ih, quarter_apply_zero, quarter_apply_one]
      ring
  refine pullback_area_of_forall fun x u v => ?_
  show ε * (fderiv ℝ (turn g) x u 0 * fderiv ℝ (turn g) x v 1 -
    fderiv ℝ (turn g) x u 1 * fderiv ℝ (turn g) x v 0) = _
  rw [(turn g).fderiv]
  exact congrArg (ε * ·) (key _ u v)

/-- A map of the plane that commutes with the turn by a right angle has no negative Jacobian. -/
theorem false_of_commute_of_pullback {f : Plane → Plane} (hf : DifferentiableAt ℝ f 0)
    (hcomm : ∀ p, f (quarter p) = quarter (f p))
    (hpull : Manifold.pullback (𝓡 2) (𝓡 2) f (area (-1)) = area 1) : False := by
  set A := fderiv ℝ f 0
  have h0 : quarter (0 : Plane) = 0 := map_zero _
  have h1 : HasFDerivAt (fun p => f (quarter p)) (A.comp quarter) 0 :=
    (show HasFDerivAt f A (quarter 0) by rw [h0]; exact hf.hasFDerivAt).comp 0 quarter.hasFDerivAt
  have h2 : HasFDerivAt (fun p => quarter (f p)) (quarter.comp A) 0 :=
    quarter.hasFDerivAt.comp 0 hf.hasFDerivAt
  rw [show (fun p => f (quarter p)) = fun p => quarter (f p) from funext hcomm] at h1
  have hc := DFunLike.congr_fun (h1.unique h2) !₂[1, 0]
  have he : quarter !₂[1, 0] = !₂[0, 1] := by ext i; fin_cases i <;> simp
  simp only [ContinuousLinearMap.comp_apply, he] at hc
  have h := pullback_area_apply f (-1) 0 !₂[1, 0] !₂[0, 1]
  rw [hpull] at h
  replace h := (area_apply 1 0 !₂[1, 0] !₂[0, 1]).symm.trans h
  rw [show fderiv ℝ f 0 !₂[0, 1] = quarter (fderiv ℝ f 0 !₂[1, 0]) from hc] at h
  simp at h
  nlinarith [sq_nonneg (fderiv ℝ f 0 !₂[1, 0] 0), sq_nonneg (fderiv ℝ f 0 !₂[1, 0] 1)]

section Models

variable [MulAction Rot Plane] (hact : ∀ g : Rot, ∃ L : Plane →L[ℝ] Plane,
  (∀ v, g • v = L v) ∧ ∀ ε, Manifold.pullback (𝓡 2) (𝓡 2) L (area ε) = area ε)
include hact

/-- An action by linear maps that keep the area is smooth. -/
theorem contMDiff_smul : ContMDiff ((𝓡 0).prod (𝓡 2)) (𝓡 2) ∞
    fun p : Rot × Plane => p.1 • p.2 := fun p => by
  obtain ⟨L, hL, -⟩ := hact p.1
  refine ((L.contMDiff.comp contMDiff_snd) p).congr_of_eventuallyEq ?_
  have h1 : {q : Rot × Plane | q.1 = p.1} ∈ nhds p :=
    ((isOpen_discrete ({p.1} : Set Rot)).preimage continuous_fst).mem_nhds rfl
  filter_upwards [h1] with q hq
  rw [hq, hL]
  rfl

/-- The plane with the area form and a constant moment map is quasi-Hamiltonian. -/
theorem isQuasiHamiltonian {ε : ℝ} (hε : ε ≠ 0) :
    IsQuasiHamiltonian (𝓡 2) rotForm (area ε) (fun _ : Plane => (1 : Rot)) := by
  constructor
  · exact ⟨contMDiff_smul hact⟩
  · exact isSmoothForm_area ε
  · exact contMDiff_const
  · exact fun g _ => by simp
  · intro g
    obtain ⟨L, hL, h⟩ := hact g
    rw [show (fun x : Plane => g • x) = L from funext hL]
    exact h ε
  · exact funext fun x => threeForm_eq x _ _
  · intro ξ x v
    rw [show ξ = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, generatingVectorField,
      map_zero]
    exact ((area ε x).map_coord_zero 0 rfl).trans (mul_zero _).symm
  · refine fun x v => ⟨fun h => ⟨0, by simp, ?_⟩, ?_⟩
    · rw [generatingVectorField, map_zero]
      exact (eq_zero_of_area hε x v h).symm
    · rintro ⟨ξ, -, rfl⟩ w
      rw [show ξ = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
        generatingVectorField, map_zero]
      exact (area ε x).map_coord_zero 0 rfl

end Models

end LieGroup.PlaneRotation
