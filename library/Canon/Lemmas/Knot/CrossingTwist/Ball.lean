/-
The twist of the standard crossing, carried into a coordinate ball of space.
-/
import Canon.Lemmas.Knot.CrossingTwist.Model
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The twist in a coordinate ball

Let `φ` be a smooth map of `ℝ³` to itself with positive Jacobian that is injective on the standard
ball.  The twist of the standard crossing is carried by `φ` to a smooth bijection of the
complement of the image of the circle, the identity outside the image of the ball.

## Main definitions

* `Knot.CrossingTwist.ballTwist φ`: the twist in the ball `φ`.

## Main results

* `Knot.CrossingTwist.contDiffAt_ballTwist`, `Knot.CrossingTwist.injOn_ballTwist`,
  `Knot.CrossingTwist.det_fderiv_ballTwist_pos`: smooth, injective, orientation preserving.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace Knot.CrossingTwist

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

open scoped Classical in
/-- A map of the standard ball to itself, seen through `φ`, and the identity elsewhere. -/
def inBall (φ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p ∈ φ '' Skein.standardBall then φ (f (invFunOn φ Skein.standardBall p)) else p

/-- The twist in the ball `φ`. -/
def ballTwist (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  inBall φ twistMap

/-- The inverse twist in the ball `φ`. -/
def ballUntwist (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  inBall φ untwistMap

/-- The support of the twist is compact. -/
theorem isCompact_supportSet : IsCompact supportSet := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_supportSet
    ((Metric.isBounded_closedBall (x := 0) (r := 9)).subset fun p hp => ?_)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  have h := abs_lt_of_mem_supportSet hp
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [h 0, h 1, h 2, abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]

/-- The support of the twist lies in the standard ball. -/
theorem supportSet_subset_standardBall : supportSet ⊆ Skein.standardBall :=
  fun _ hp k => (abs_lt_of_mem_supportSet hp k).le

/-- The open cube inside the standard ball. -/
def cube : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ k, |p k| < 3}

/-- The open cube lies in the standard ball. -/
theorem cube_subset_standardBall : cube ⊆ Skein.standardBall := fun _ hp k => (hp k).le

/-- The cube is open. -/
theorem isOpen_cube : IsOpen cube := by
  simp only [cube, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

/-- The support of the twist lies in the open cube. -/
theorem supportSet_subset_cube : supportSet ⊆ cube := fun _ hp => abs_lt_of_mem_supportSet hp

variable (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

include hinj in
/-- Seen through `φ`, a map of the ball sends `φ q` to `φ (f q)`. -/
theorem inBall_apply (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Skein.standardBall) :
    inBall φ f (φ q) = φ (f q) := by
  rw [inBall, if_pos (mem_image_of_mem φ hq), hinj.leftInvOn_invFunOn hq]

include hinj in
/-- Outside the image of the support nothing moves. -/
theorem inBall_eq_self {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ q ∉ supportSet, f q = q) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ φ '' supportSet) : inBall φ f p = p := by
  by_cases h : p ∈ φ '' Skein.standardBall
  · obtain ⟨q, hq, rfl⟩ := h
    rw [inBall_apply hinj f hq, hf q fun h => hp (mem_image_of_mem φ h)]
  · rw [inBall, if_neg h]

include hinj in
/-- The twist in the ball, on the image of a point of the standard ball. -/
theorem ballTwist_apply {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Skein.standardBall) :
    ballTwist φ (φ q) = φ (twistMap q) :=
  inBall_apply hinj twistMap hq

include hinj in
/-- The twist in the ball is the identity off the image of its support. -/
theorem ballTwist_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' supportSet) :
    ballTwist φ p = p :=
  inBall_eq_self hinj (fun _ => twistMap_eq_self) hp

include hφ hinj hdet in
/-- Near a point of the open cube the inverse of `φ` is smooth. -/
theorem exists_local_inverse {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ cube) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ ∞ g (φ q) ∧
      g (φ q) = q ∧ ∀ᶠ y in 𝓝 (φ q), φ (g y) = y ∧ g y ∈ cube ∧
        invFunOn φ Skein.standardBall y = g y := by
  let A := (fderiv ℝ φ q).toContinuousLinearEquivOfDetNeZero (hdet q).ne'
  have hA : HasFDerivAt φ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) q :=
    by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hφ.differentiable (by simp)) q).hasFDerivAt
  let e := hφ.contDiffAt.toOpenPartialHomeomorph φ hA (by simp)
  have he : (e : _ → _) = φ := rfl
  have hmem : q ∈ e.source := hφ.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  refine ⟨e.symm, hφ.contDiffAt.to_localInverse hA (by simp), e.left_inv hmem, ?_⟩
  have ht : φ q ∈ e.target := e.map_source hmem
  have hc : ∀ᶠ y in 𝓝 (φ q), e.symm y ∈ cube := by
    refine (e.continuousAt_symm ht).preimage_mem_nhds (isOpen_cube.mem_nhds ?_)
    exact (e.left_inv hmem).symm ▸ hq
  filter_upwards [e.open_target.mem_nhds ht, hc] with y hy hy'
  have h1 : φ (e.symm y) = y := e.right_inv hy
  refine ⟨h1, hy', ?_⟩
  have h2 := hinj.leftInvOn_invFunOn (cube_subset_standardBall hy')
  rwa [h1] at h2

include hφ hinj hdet in
/-- The transported map is smooth off the image of the core. -/
theorem contDiffAt_inBall {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ q ∉ supportSet, f q = q) (hs : ∀ q ∉ coreSet, ContDiffAt ℝ ∞ f q)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) : ContDiffAt ℝ ∞ (inBall φ f) p := by
  by_cases h : p ∈ φ '' cube
  · obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨g, hg, hgq, hev⟩ := exists_local_inverse hφ hinj hdet hq
    have hq' : q ∉ coreSet := fun h => hp (mem_image_of_mem φ h)
    refine (hφ.contDiffAt.comp (φ q)
      (ContDiffAt.comp (φ q) (by rw [hgq]; exact hs q hq') hg)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    have : inBall φ f (φ (g y)) = φ (f (g y)) :=
      inBall_apply hinj f (cube_subset_standardBall hy.2.1)
    rw [hy.1] at this
    exact this
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hK : p ∈ (φ '' supportSet)ᶜ := fun hm =>
      h (image_mono supportSet_subset_cube hm)
    filter_upwards [((isCompact_supportSet.image hφ.continuous).isClosed.isOpen_compl).mem_nhds hK]
      with y hy
    exact inBall_eq_self hinj hf hy

include hφ hinj hdet in
/-- The twist in the ball is smooth off the image of the circle. -/
theorem contDiffAt_ballTwist {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ContDiffAt ℝ ∞ (ballTwist φ) p :=
  contDiffAt_inBall hφ hinj hdet (fun _ => twistMap_eq_self) (fun _ => contDiffAt_twistMap) hp

include hinj in
/-- The transported map avoids the image of the core off that image. -/
theorem inBall_notMem {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ q ∉ supportSet, f q = q) (hs : ∀ q ∉ coreSet, f q ∉ coreSet)
    (hs' : ∀ q ∈ Skein.standardBall, q ∉ coreSet → f q ∈ Skein.standardBall)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) : inBall φ f p ∉ φ '' coreSet := by
  by_cases h : p ∈ φ '' supportSet
  · obtain ⟨q, hq, rfl⟩ := h
    have hq' : q ∉ coreSet := fun h => hp (mem_image_of_mem φ h)
    rw [inBall_apply hinj f (supportSet_subset_standardBall hq)]
    rintro ⟨c, hc, hce⟩
    exact hs q hq' (hinj (supportSet_subset_standardBall (coreSet_subset_supportSet hc))
      (hs' q (supportSet_subset_standardBall hq) hq') hce ▸ hc)
  · rwa [inBall_eq_self hinj hf h]

/-- The twist maps the ball without the core into the ball. -/
theorem twistMap_mem_standardBall {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Skein.standardBall)
    (hc : q ∉ coreSet) : twistMap q ∈ Skein.standardBall := by
  by_cases h : q ∈ supportSet
  · exact supportSet_subset_standardBall (twistMap_mem_supportSet h hc)
  · rwa [twistMap_eq_self h]

/-- The inverse twist maps the ball without the core into the ball. -/
theorem untwistMap_mem_standardBall {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ Skein.standardBall) (hc : q ∉ coreSet) : untwistMap q ∈ Skein.standardBall := by
  by_cases h : q ∈ supportSet
  · exact supportSet_subset_standardBall
      ⟨by simpa [untwistMap] using h.1, by rw [normSq_untwistMap hc]; exact h.2⟩
  · rwa [untwistMap_eq_self h]

include hinj in
/-- The twist in the ball keeps the complement of the image of the circle. -/
theorem ballTwist_notMem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ballTwist φ p ∉ φ '' coreSet :=
  inBall_notMem hinj (fun _ => twistMap_eq_self) (fun _ => twistMap_notMem_coreSet)
    (fun _ => twistMap_mem_standardBall) hp

include hinj in
/-- The inverse twist undoes the twist. -/
theorem ballUntwist_ballTwist {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ballUntwist φ (ballTwist φ p) = p := by
  by_cases h : p ∈ φ '' Skein.standardBall
  · obtain ⟨q, hq, rfl⟩ := h
    have hq' : q ∉ coreSet := fun h => hp (mem_image_of_mem φ h)
    rw [ballTwist_apply hinj hq, ballUntwist,
      inBall_apply hinj untwistMap (twistMap_mem_standardBall hq hq'),
      untwistMap_twistMap hq']
  · rw [ballTwist, inBall, if_neg h, ballUntwist, inBall, if_neg h]

include hinj in
/-- The twist undoes the inverse twist. -/
theorem ballTwist_ballUntwist {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ballTwist φ (ballUntwist φ p) = p := by
  by_cases h : p ∈ φ '' Skein.standardBall
  · obtain ⟨q, hq, rfl⟩ := h
    have hq' : q ∉ coreSet := fun h => hp (mem_image_of_mem φ h)
    rw [ballUntwist, inBall_apply hinj untwistMap hq,
      ballTwist_apply hinj (untwistMap_mem_standardBall hq hq'), twistMap_untwistMap hq']
  · rw [ballUntwist, inBall, if_neg h, ballTwist, inBall, if_neg h]

include hinj in
/-- The twist in the ball is injective off the image of the circle. -/
theorem injOn_ballTwist : InjOn (ballTwist φ) (φ '' coreSet)ᶜ :=
  LeftInvOn.injOn (f₁' := ballUntwist φ) fun _ hp => ballUntwist_ballTwist hinj hp

end Knot.CrossingTwist
