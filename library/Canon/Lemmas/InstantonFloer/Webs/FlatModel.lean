/-
The flat model of a bifold with a marked bundle: space, with or without a line taken out.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# The flat model

Space as a bifold without singular points, its trivial bundle and flat metric, rotations about an
axis, and the two lifts of the trivial bundle to `SU(2)` off an axis: the trivial one and the one
with monodromy `-1`.  These serve the tests of bifold gauge theory on webs.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter

namespace FlatModel

theorem coord_ext {n : ℕ} {x y : Coord n} (h : ∀ k, x k = y k) : x = y := by
  ext k
  exact h k

@[simp] theorem signAct_apply {n : ℕ} (s : Fin n → ℤˣ) (x : Coord n) (k : Fin n) :
    signAct s x k = ((s k : ℤ) : ℝ) * x k := rfl

@[simp] theorem signAct_one {n : ℕ} (x : Coord n) : signAct 1 x = x :=
  coord_ext fun k => by simp

theorem one_mem_signGroup {n : ℕ} (S : Finset (Fin n)) : 1 ∈ signGroup S :=
  ⟨fun _ _ => rfl, by simp⟩

/-- A point of three-space. -/
def pt (a b c : ℝ) : Coord 3 := WithLp.toLp 2 ![a, b, c]

@[simp] theorem pt_zero (a b c : ℝ) : pt a b c 0 = a := rfl
@[simp] theorem pt_one (a b c : ℝ) : pt a b c 1 = b := rfl
@[simp] theorem pt_two (a b c : ℝ) : pt a b c 2 = c := rfl

theorem mem_signGroup_empty {n : ℕ} {s : Fin n → ℤˣ} : s ∈ signGroup ∅ ↔ s = 1 :=
  ⟨fun h => funext fun k => h.1 k (Finset.notMem_empty k), fun h => h ▸ one_mem_signGroup _⟩

theorem isFree_empty {n : ℕ} (x : Coord n) : IsFree ∅ x :=
  fun _ hs _ => mem_signGroup_empty.1 hs

/-- Euclidean space with no singular points is a bifold. -/
def smoothAtlas (n : ℕ) : BifoldAtlas n 𝓘(ℝ, Coord n) (Coord n) ∅ where
  Index := Unit
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨(), p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift _ _ x _ y _ h := ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, h,
    fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩

/-- The singular line. -/
def axis : Set (Coord 3) := {p | p 1 = 0 ∧ p 2 = 0}

theorem jacobian_id (x : Coord 3) : jacobian id x = 1 := by
  ext a b
  simp [jacobian, Matrix.one_apply, fderiv_id]

/-- The flat metric of space. -/
def flatMetric : BifoldMetric (smoothAtlas 3) where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have : jacobian ψ r = 1 := by
      rw [← jacobian_id r]; ext a b; simp [jacobian, e.fderiv_eq]
    simp [this]

/-- The endomorphism of a matrix. -/
def ofMatrix (m : Matrix (Fin 3) (Fin 3) ℝ) : End3 := Matrix.toEuclideanCLM (𝕜 := ℝ) m

theorem ofMatrix_apply (m : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    ofMatrix m v k = ∑ l, m k l * v l :=
  congrFun (Matrix.ofLp_toEuclideanCLM m v) k

/-- The generator of the rotations about the axis `0`. -/
def generator : End3 := ofMatrix !![0, 0, 0; 0, 0, -1; 0, 1, 0]

theorem isRotation_one : IsRotation 1 :=
  ⟨by simp, by rw [ContinuousLinearMap.det]; exact LinearMap.det_id⟩

theorem star_generator : star generator = -generator := by
  rw [generator, ofMatrix, ← map_star, ← map_neg]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.star_eq_conjTranspose]

theorem zero_smul_end (a : End3) : (0 : ℝ) • a = 0 := zero_smul ℝ a

theorem smul_zero_end (c : ℝ) : c • (0 : End3) = 0 :=
  ContinuousLinearMap.ext fun _ => smul_zero c

theorem star_zero_end : star (0 : End3) = 0 := star_zero End3

/-- The first imaginary unit. -/
def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem unitI_re : unitI.re = 0 := rfl
theorem unitI_imI : unitI.imI = 1 := rfl
theorem unitI_imJ : unitI.imJ = 0 := rfl
theorem unitI_imK : unitI.imK = 0 := rfl
theorem im_re (v : EuclideanSpace ℝ (Fin 3)) : (imQuaternion v).re = 0 := rfl
theorem im_imI (v : EuclideanSpace ℝ (Fin 3)) : (imQuaternion v).imI = v 0 := rfl
theorem im_imJ (v : EuclideanSpace ℝ (Fin 3)) : (imQuaternion v).imJ = v 1 := rfl
theorem im_imK (v : EuclideanSpace ℝ (Fin 3)) : (imQuaternion v).imK = v 2 := rfl
theorem spin_re (a : End3) : (spinValue a).re = 0 := rfl
theorem spin_imI (a : End3) :
    (spinValue a).imI = a (EuclideanSpace.single 1 1) 2 / 2 := rfl
theorem spin_imJ (a : End3) :
    (spinValue a).imJ = a (EuclideanSpace.single 2 1) 0 / 2 := rfl
theorem spin_imK (a : End3) :
    (spinValue a).imK = a (EuclideanSpace.single 0 1) 1 / 2 := rfl

theorem liftsRotation_one : LiftsRotation 1 1 := ⟨norm_one, fun v => by simp⟩

theorem liftsRotation_neg_one : LiftsRotation (-1) 1 :=
  ⟨by rw [norm_neg, norm_one], fun v => by simp⟩

theorem smoothAtlas_lift {n : ℕ} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (smoothAtlas n).IsLift () () U ψ) {r : Coord n} (hr : r ∈ U) :
    ψ =ᶠ[𝓝 r] id ∧ ψ r = r := by
  refine ⟨?_, h.2.2.2.2 r hr⟩
  filter_upwards [h.1.mem_nhds hr] with q hq
  exact h.2.2.2.2 q hq

/-- The trivial bundle on space. -/
def trivialBundle : BifoldBundle (smoothAtlas 3) where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ x _ s hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The rotation by the angle `t` about the axis `0`. -/
def rotation (t : ℝ) : End3 :=
  ofMatrix !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

theorem rotation_eq (t : ℝ) : rotation t = ofMatrix (Matrix.diagonal ![1, 0, 0]) +
    Real.cos t • ofMatrix (Matrix.diagonal ![0, 1, 1]) + Real.sin t • generator := by
  rw [rotation, generator, ofMatrix, ofMatrix, ofMatrix, ofMatrix, ← map_smul, ← map_smul,
    ← map_add, ← map_add]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

theorem hasDerivAt_rotation (t : ℝ) : HasDerivAt rotation (generator * rotation t) t := by
  have h := (((Real.hasDerivAt_cos t).smul_const (ofMatrix (Matrix.diagonal ![0, 1, 1]))).const_add
    (ofMatrix (Matrix.diagonal ![1, 0, 0]))).add ((Real.hasDerivAt_sin t).smul_const generator)
  rw [show rotation = fun s => _ from funext rotation_eq]
  refine h.congr_deriv ?_
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  fin_cases k <;>
    simp [mul_apply_eq_comp, generator, ofMatrix_apply,
      Fin.sum_univ_three] <;> ring

theorem rotation_add (s t : ℝ) : rotation (s + t) = rotation s * rotation t := by
  rw [rotation, rotation, rotation, ofMatrix, ofMatrix, ofMatrix, ← map_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem rotation_zero : rotation 0 = 1 := by
  rw [rotation, ofMatrix]
  simp [← Matrix.one_fin_three]

theorem generator_rotation (t : ℝ) : generator * rotation t = rotation t * generator := by
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  fin_cases k <;>
    simp [mul_apply_eq_comp, generator, rotation, ofMatrix_apply, Fin.sum_univ_three] <;> ring

/-- The regular set of the marking by the axis. -/
abbrev offLine : Set (Coord 3) := univ \ (∅ ∪ axis)

/-- Space less one of the half planes `x 2 = 0`, `± x 1 ≤ 0`. -/
def slit (σ : ℝ) : Set (Coord 3) := {x | x 2 ≠ 0 ∨ 0 < σ * x 1}

theorem isOpen_slit (σ : ℝ) : IsOpen (slit σ) :=
  (isOpen_ne_fun (PiLp.continuous_apply 2 _ 2) continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))

theorem slit_subset {σ : ℝ} {x : Coord 3} (hx : x ∈ slit σ) : x ∈ offLine := by
  refine ⟨mem_univ _, ?_⟩
  rintro (h | ⟨h1, h2⟩)
  · exact h.elim
  · rcases hx with h | h
    · exact h h2
    · simp [h1] at h

/-- The sign of the height. -/
def heightSign (x : Coord 3) : ℍ[ℝ] := if 0 < x 2 then 1 else -1

theorem continuousAt_heightSign {r : Coord 3} (hr : r 2 ≠ 0) : ContinuousAt heightSign r := by
  have hc : Continuous fun x : Coord 3 => x 2 := PiLp.continuous_apply 2 _ 2
  rcases hr.lt_or_gt with h | h
  · refine (continuousAt_const (y := (-1 : ℍ[ℝ]))).congr ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
    rw [heightSign, if_neg (not_lt.2 (le_of_lt hq))]
  · refine (continuousAt_const (y := (1 : ℍ[ℝ]))).congr ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with q hq
    rw [heightSign, if_pos hq]

/-- The two pieces of the lift with monodromy `-1`. -/
def piece (σ : ℝ) : (smoothAtlas 3).Index × Set (Coord 3) := ((), slit σ)

theorem slit_ne : piece 1 ≠ piece (-1) := fun h => by
  have h1 : pt 0 1 0 ∈ slit 1 := Or.inr (by simp)
  have h2 : slit 1 = slit (-1) := congrArg Prod.snd h
  rw [h2] at h1
  rcases h1 with h | h <;> simp at h
  linarith

theorem height_ne_zero {x : Coord 3} (h : x ∈ slit 1) (h' : x ∈ slit (-1)) : x 2 ≠ 0 := fun e => by
  have a : 0 < 1 * x 1 := h.resolve_left (not_not.2 e)
  have b : 0 < -1 * x 1 := h'.resolve_left (not_not.2 e)
  linarith

open Classical in
/-- The lift off the axis with monodromy `-1` around it. -/
def twistedLift : SpinLift trivialBundle offLine where
  pieces := {piece 1, piece (-1)}
  isOpen_piece := by
    rintro p (rfl | rfl) <;>
      exact ⟨isOpen_slit _, fun x hx => ⟨⟨mem_univ _, isFree_empty x⟩, slit_subset hx⟩⟩
  exists_piece m hm := by
    by_cases h : m 2 = 0
    · rcases lt_trichotomy (m 1) 0 with h1 | h1 | h1
      · exact ⟨piece (-1), Or.inr rfl, m, Or.inr (by linarith), rfl⟩
      · exact absurd (Or.inr ⟨h1, h⟩) hm.2
      · exact ⟨piece 1, Or.inl rfl, m, Or.inr (by linarith), rfl⟩
    · exact ⟨piece 1, Or.inl rfl, m, Or.inl h, rfl⟩
  lift p q x _ := if p = q then 1 else heightSign x
  liftsRotation p _ q _ x _ y _ _ := by
    split_ifs
    · exact liftsRotation_one
    · unfold heightSign
      split_ifs
      · exact liftsRotation_one
      · exact liftsRotation_neg_one
  lift_comp p hp q hq o ho x _ y _ z _ h1 _ := by
    obtain rfl : x = y := h1
    by_cases e1 : p = q
    · subst e1
      simp
    · by_cases e2 : q = o
      · subst e2
        simp
      · have e3 : p = o := by
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases ho with rfl | rfl <;>
            first | rfl | exact absurd rfl e1 | exact absurd rfl e2
        subst e3
        rw [if_neg e2, if_neg e1, if_pos rfl, heightSign]
        split_ifs <;> simp
  continuousOn_lift p hp q hq U ψ hl := by
    by_cases e : p = q
    · simp only [if_pos e]
      exact continuousOn_const
    · simp only [if_neg e]
      rintro r ⟨⟨hrU, hrp⟩, hrq⟩
      have hψ : ψ r = r := (smoothAtlas_lift hl hrU).2
      rw [hψ] at hrq
      refine (continuousAt_heightSign ?_).continuousWithinAt
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl e
      · exact height_ne_zero hrp hrq
      · exact height_ne_zero hrq hrp
      · exact absurd rfl e

/-- The lift in one piece on a subset of space. -/
def flatLift {R : Set (Coord 3)} (hR : IsOpen R) : SpinLift trivialBundle R where
  pieces := {((), R)}
  isOpen_piece := by
    rintro p rfl
    exact ⟨hR, fun x hx => ⟨⟨mem_univ _, isFree_empty x⟩, hx⟩⟩
  exists_piece m hm := ⟨_, rfl, m, hm, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- Space in two charts, both the identity. -/
def doubleAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨true, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift _ _ x _ y _ h := ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, h,
    fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩

theorem star_rotation (t : ℝ) : star (rotation t) = rotation (-t) := by
  rw [rotation, rotation, ofMatrix, ofMatrix, ← map_star]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.star_eq_conjTranspose]

theorem isRotation_rotation (t : ℝ) : IsRotation (rotation t) := by
  refine ⟨?_, ?_⟩
  · rw [star_rotation, ← rotation_add, neg_add_cancel, rotation_zero]
  · rw [ContinuousLinearMap.det, rotation, ofMatrix,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin,
      LinearMap.det_toLin, Matrix.det_fin_three]
    simp
    linear_combination Real.cos_sq_add_sin_sq t

/-- The weight of a chart. -/
def weight (i : Bool) : ℝ := if i then 1 else 0

/-- The bundle whose frames in the two charts differ by the rotation by `x 0`. -/
def changeBundle : BifoldBundle doubleAtlas where
  transition i j x _ := rotation ((weight j - weight i) * x 0)
  isRotation _ _ _ _ _ _ _ := isRotation_rotation _
  transition_self i x _ := by simp [rotation_zero]
  transition_comp i j l x y z _ _ _ h1 _ := by
    obtain rfl : x = y := h1
    rw [← rotation_add]
    congr 1
    ring
  exists_extension i j U ψ _ := by
    refine ⟨fun r => rotation ((weight j - weight i) * r 0), ?_, fun _ _ _ => rfl⟩
    have hc : ContDiff ℝ ∞ rotation := by
      rw [show rotation = fun s => _ from funext rotation_eq]
      exact (contDiff_const.add (Real.contDiff_cos.smul contDiff_const)).add
        (Real.contDiff_sin.smul contDiff_const)
    exact (hc.comp (contDiff_const.mul
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := 0)))).contDiffOn
  nontrivial_action _ x _ s hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The components `0` and `-J dx₀` in the two charts. -/
def changeForm : FrameOneForm doubleAtlas :=
  fun i _ μ => if μ = 0 then -weight i • generator else 0

end FlatModel

end InstantonWeb

end
