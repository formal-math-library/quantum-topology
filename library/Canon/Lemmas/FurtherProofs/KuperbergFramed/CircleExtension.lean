/-
Maps to the circle on closed sets: angles and extensions.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible

/-!
# Maps to the circle on closed sets

A continuous map from a closed set of a normal space to the circle need not be the exponential of a
real function. It is one on an embedded disc, and then also near this disc. If it is one near the
points of a closed set `W`, then, after division by the exponential, it extends to a map to the unit
disc which is constant near `W`.

## Main results

* `exists_angle_of_isClosedEmbedding`: the angle on a disc.
* `exists_angle_near`: the angle near a closed set.
* `exists_extension_eq_one`: the extension to the unit disc.
-/

open Set Filter Metric Topology
open scoped Real

namespace FurtherProofs.KuperbergFramed

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] {S K W V : Set X} {b : X → Circle}

/-- **A map to the circle has an angle on an embedded disc.** -/
theorem exists_angle_of_isClosedEmbedding {d : closedBall (0 : ℂ) 1 → X}
    (hd : IsClosedEmbedding d) (hb : ContinuousOn b (range d)) :
    ∃ a : C(X, ℝ), ∀ z, Circle.exp (2 * π * a (d z)) = b (d z) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  let f : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => b (d z), hb.comp_continuous hd.continuous mem_range_self⟩
  obtain ⟨θ, hθ⟩ := Circle.exists_lift_of_nullhomotopic f
    ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_right f)
  obtain ⟨a, ha⟩ := ContinuousMap.exists_extension' hd
    ⟨fun z => θ z / (2 * π), θ.continuous.div_const _⟩
  refine ⟨a, fun z => ?_⟩
  have h1 : a (d z) = θ z / (2 * π) := congrFun ha z
  rw [h1, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact hθ z

/-- **An angle on a closed set extends to points near this set.** -/
theorem exists_angle_near (hS : IsClosed S) (hK : IsClosed K) (hb : ContinuousOn b S)
    {a : X → ℝ} (ha : ContinuousOn a K) (hab : ∀ p ∈ K, Circle.exp (2 * π * a p) = b p) :
    ∃ (A : C(X, ℝ)) (V : Set X), IsOpen V ∧ K ⊆ V ∧
      ∀ p ∈ S ∩ V, Circle.exp (2 * π * A p) = b p := by
  obtain ⟨A, hA⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨K.domRestrict a, continuousOn_iff_continuous_domRestrict.1 ha⟩
  have hA' : ∀ p ∈ K, A p = a p := fun p hp => DFunLike.congr_fun hA ⟨p, hp⟩
  -- the quotient is near `1` at the points of `K`
  let f : X → ℂ := fun p => (b p / Circle.exp (2 * π * A p) : Circle)
  have hf : ContinuousOn f S := continuous_subtype_val.comp_continuousOn
    (hb.div' (Circle.exp.continuous.comp (continuous_const.mul A.continuous)).continuousOn)
  have hT : IsClosed (S ∩ f ⁻¹' closedBall 1 (1 / 2)) :=
    hf.preimage_isClosed_of_isClosed hS isClosed_closedBall
  have hslit : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), z ∈ Complex.slitPlane := fun z hz => by
    have h1 : |(z - 1).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.one_re] at h1
    exact .inl (by linarith [(abs_le.1 h1).1])
  obtain ⟨B, hB⟩ := ContinuousMap.exists_restrict_eq hT
    ⟨(S ∩ f ⁻¹' closedBall 1 (1 / 2)).domRestrict fun p => Complex.arg (f p) / (2 * π),
      continuousOn_iff_continuous_domRestrict.1 (ContinuousOn.div_const (fun p hp =>
        (Complex.continuousAt_arg (hslit _ hp.2)).comp_continuousWithinAt
          ((hf p hp.1).mono inter_subset_left)) _)⟩
  refine ⟨A + B, (S ∩ f ⁻¹' (ball 1 (1 / 2))ᶜ)ᶜ, (hf.preimage_isClosed_of_isClosed hS
    isOpen_ball.isClosed_compl).isOpen_compl, fun p hp hp' => hp'.2 ?_, fun p hp => ?_⟩
  · have h1 : f p = 1 := by
      change ((b p / Circle.exp (2 * π * A p) : Circle) : ℂ) = 1
      rw [hA' p hp, hab p hp, div_self', Circle.coe_one]
    rw [h1]
    exact mem_ball_self (by norm_num)
  · have h1 : f p ∈ ball (1 : ℂ) (1 / 2) := by
      by_contra h2
      exact hp.2 ⟨hp.1, h2⟩
    have h2 : B p = Complex.arg (f p) / (2 * π) :=
      DFunLike.congr_fun hB ⟨p, hp.1, ball_subset_closedBall h1⟩
    rw [ContinuousMap.add_apply, mul_add, Circle.exp_add, h2, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      Circle.exp_arg, mul_div_cancel]

/-- **The extension to the unit disc** of a map to the circle which is `1` near a closed set. -/
theorem exists_extension_eq_one (hS : IsClosed S) (hW : IsClosed W) (hV : IsOpen V)
    (hWV : S ∩ W ⊆ V) (hb : ContinuousOn b S) (h1 : ∀ p ∈ S ∩ V, b p = 1) :
    ∃ c : C(X, ℂ), (∀ p, ‖c p‖ ≤ 1) ∧ (∀ p ∈ S, c p = b p) ∧ ∀ p ∈ W, ∀ᶠ x in 𝓝 p, c x = 1 := by
  classical
  obtain ⟨U, hU, hWU, hUV⟩ := normal_exists_closure_subset hW (hS.sdiff hV).isOpen_compl
    fun p hp hp' => hp'.2 (hWV ⟨hp'.1, hp⟩)
  let f : X → ℂ := fun p => if p ∈ S then (b p : ℂ) else 1
  have hfU : ∀ p ∈ closure U, f p = 1 := fun p hp => by
    by_cases hpS : p ∈ S
    · have hpV : p ∈ V := by
        by_contra h2
        exact hUV hp ⟨hpS, h2⟩
      simp [f, hpS, h1 p ⟨hpS, hpV⟩]
    · simp [f, hpS]
  have hf : ContinuousOn f (S ∪ closure U) :=
    ((continuous_subtype_val.comp_continuousOn hb).congr fun p hp => if_pos hp).union_of_isClosed
      (continuousOn_const.congr hfU) hS isClosed_closure
  obtain ⟨c, hc1, hc⟩ := ContinuousMap.exists_forall_mem_restrict_eq (hS.union isClosed_closure)
    ⟨(S ∪ closure U).domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩
    (t := closedBall 0 1) fun p => by
      by_cases hpS : (p : X) ∈ S <;> simp [f, hpS, Circle.norm_coe]
  have hc' : ∀ p ∈ S ∪ closure U, c p = f p := fun p hp => DFunLike.congr_fun hc ⟨p, hp⟩
  refine ⟨c, fun p => mem_closedBall_zero_iff.1 (hc1 p), fun p hp => ?_, fun p hp => ?_⟩
  · rw [hc' p (.inl hp)]
    exact if_pos hp
  · filter_upwards [hU.mem_nhds (hWU hp)] with x hx
    rw [hc' x (.inr (subset_closure hx)), hfU x (subset_closure hx)]

end FurtherProofs.KuperbergFramed
