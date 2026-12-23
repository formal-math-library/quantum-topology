/-
Continuous quaternions over rotations that vary continuously, near a point.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame

/-!
# Local quaternions over a family of rotations

The unit quaternion `q` over a rotation `h` is read from the entries of `h` up to sign where its
real part does not vanish: `4 q.re • q` has the real part `1 + tr h` and for its imaginary part
the antisymmetric part of `h`.  So a continuous family of rotations has continuous unit quaternions
over it near each point.

## Main results

* `GaugeAnalysis.Marking.exists_continuousOn_lifts`: the quaternions near a point.
-/

open scoped Quaternion Topology
open Set Filter InstantonWeb FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.Marking

/-- The entry of an endomorphism in the row `k` and the column `l`. -/
def entry (h : End3) (k l : Fin 3) : ℝ := h (EuclideanSpace.single l 1) k

/-- The quaternion with the real part `1 + tr h` and the antisymmetric part of `h` for its
imaginary part. -/
def quaternionPart (h : End3) : ℍ[ℝ] :=
  ⟨1 + (entry h 0 0 + entry h 1 1 + entry h 2 2), entry h 2 1 - entry h 1 2,
    entry h 0 2 - entry h 2 0, entry h 1 0 - entry h 0 1⟩

/-- The entries are continuous. -/
theorem continuous_entry (k l : Fin 3) : Continuous fun h : End3 => entry h k l :=
  (PiLp.continuous_apply 2 _ k).comp
    (continuous_id.clm_apply continuous_const)

/-- The quaternion is continuous in the endomorphism. -/
theorem continuous_quaternionPart : Continuous quaternionPart := by
  have e : quaternionPart = fun h : End3 =>
      (1 + (entry h 0 0 + entry h 1 1 + entry h 2 2)) • (1 : ℍ[ℝ]) +
        (entry h 2 1 - entry h 1 2) • imQuaternion (EuclideanSpace.single 0 1) +
        (entry h 0 2 - entry h 2 0) • imQuaternion (EuclideanSpace.single 1 1) +
        (entry h 1 0 - entry h 0 1) • imQuaternion (EuclideanSpace.single 2 1) := by
    funext h
    ext <;> simp [quaternionPart, FlatModel.im_re, FlatModel.im_imI, FlatModel.im_imJ,
      FlatModel.im_imK]
  rw [e]
  have := continuous_entry
  fun_prop

/-- On a rotation it is the quaternion over the rotation, scaled by four times its real part. -/
theorem quaternionPart_eq {q : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h) :
    quaternionPart h = (4 * q.re) • q := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq.1, one_mul]
  have hI := fun l : Fin 3 => congrArg QuaternionAlgebra.imI (hq.2 (EuclideanSpace.single l 1))
  have hJ := fun l : Fin 3 => congrArg QuaternionAlgebra.imJ (hq.2 (EuclideanSpace.single l 1))
  have hK := fun l : Fin 3 => congrArg QuaternionAlgebra.imK (hq.2 (EuclideanSpace.single l 1))
  have c0 := hI 0; have c1 := hJ 0; have c2 := hK 0
  have c3 := hI 1; have c4 := hJ 1; have c5 := hK 1
  have c6 := hI 2; have c7 := hJ 2; have c8 := hK 2
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    FlatModel.im_re, FlatModel.im_imI, FlatModel.im_imJ, FlatModel.im_imK]
    at c0 c1 c2 c3 c4 c5 c6 c7 c8
  ext <;> simp [quaternionPart, entry]
  · linear_combination c0 + c4 + c8 - hn
  · linear_combination c5 - c7
  · linear_combination c6 - c2
  · linear_combination c1 - c3

/-- The quaternion over the identity. -/
theorem quaternionPart_one_ne_zero : quaternionPart 1 ≠ 0 := fun h => by
  have := quaternionPart_eq FlatModel.liftsRotation_one
  rw [h] at this
  simpa using congrArg QuaternionAlgebra.re this

/-- **Continuous quaternions over rotations.**  Near a point a continuous family of rotations has
continuous unit quaternions over it. -/
theorem exists_continuousOn_lifts {X : Type*} [TopologicalSpace X] {O : Set X} (hO : IsOpen O)
    {f : X → End3} (hf : ContinuousOn f O) (hrot : ∀ x ∈ O, IsRotation (f x)) {x₀ : X}
    (hx₀ : x₀ ∈ O) :
    ∃ (N : Set X) (c : X → ℍ[ℝ]), IsOpen N ∧ x₀ ∈ N ∧ N ⊆ O ∧ ContinuousOn c N ∧
      ∀ x ∈ N, LiftsRotation (c x) (f x) := by
  obtain ⟨q₀, hq₀⟩ := ParallelFrame.exists_lifts (hrot x₀ hx₀)
  obtain ⟨hq₀', hunit⟩ := ParallelFrame.lifts_star hq₀
  let g : X → ℍ[ℝ] := fun x => quaternionPart (f x * star (f x₀))
  have hg : ContinuousOn g O :=
    continuous_quaternionPart.comp_continuousOn (hf.mul continuousOn_const)
  refine ⟨O ∩ g ⁻¹' {0}ᶜ, fun x => (‖g x‖⁻¹ • g x) * q₀,
    hg.isOpen_inter_preimage hO isOpen_compl_singleton, ⟨hx₀, ?_⟩, inter_subset_left, ?_,
    fun x hx => ?_⟩
  · show g x₀ ≠ 0
    simpa only [g, hunit] using quaternionPart_one_ne_zero
  · have hg' := hg.mono (inter_subset_left : O ∩ g ⁻¹' {0}ᶜ ⊆ O)
    exact ((hg'.norm.inv₀ fun x hx => norm_ne_zero_iff.2 hx.2).smul hg').mul continuousOn_const
  obtain ⟨q, hq⟩ := ParallelFrame.exists_lifts (hrot x hx.1)
  have hr := ParallelFrame.lifts_mul hq hq₀'
  have hne : g x ≠ 0 := hx.2
  have hl : LiftsRotation (‖g x‖⁻¹ • g x) (f x * star (f x₀)) := by
    rw [show g x = _ from quaternionPart_eq hr] at hne ⊢
    have hre : (4 * (q * star q₀).re) ≠ 0 := left_ne_zero_of_smul hne
    rw [norm_smul, hr.1, mul_one, Real.norm_eq_abs, smul_smul]
    rcases abs_choice (4 * (q * star q₀).re) with e | e <;> rw [e]
    · rwa [inv_mul_cancel₀ hre, one_smul]
    · rw [inv_neg, neg_mul, inv_mul_cancel₀ hre, neg_one_smul]
      simpa using ParallelFrame.lifts_mul FlatModel.liftsRotation_neg_one hr
  have h := ParallelFrame.lifts_mul hl hq₀
  rwa [mul_assoc, (ParallelFrame.star_mul_self_of_lifts hq₀), mul_one] at h

end GaugeAnalysis.Marking
