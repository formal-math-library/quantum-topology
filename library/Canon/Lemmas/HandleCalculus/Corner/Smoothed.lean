/-
Bendings of a tube that are diffeomorphisms, and bendings in shrunk tubes.
-/
import Canon.Lemmas.HandleCalculus.Corner.SectorTube

/-!
# Smoothing a bending

A family that is a turn by a fixed angle for small radius bends a tube by a diffeomorphism.  Any
family that agrees with such a turn on given rays for small radius can be replaced by one that
does, with the same values on the rays.

* `HandleCalculus.AngleFamily.turned`: the replacement.
* `HandleCalculus.tubeDiffeomorph`: the diffeomorphism.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

namespace AngleFamily

variable (P : AngleFamily)

/-- The turn by `d` for `s ≤ a`, the family itself for `a + 1 ≤ s`, their mixture between. -/
def turned (d a : ℝ) : AngleFamily where
  toFun p := Real.smoothTransition (p.1 - a) * P p +
    (1 - Real.smoothTransition (p.1 - a)) * (p.2 + d)
  contDiff := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (p.1 - a) :=
      Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
    exact (h.mul P.contDiff).add ((contDiff_const.sub h).mul (contDiff_snd.add contDiff_const))
  deriv_pos s θ := by
    set t := Real.smoothTransition (s - a) with ht
    have hd : HasDerivAt (fun x => t * P (s, x) + (1 - t) * (x + d))
        (t * deriv (fun x => P (s, x)) θ + (1 - t) * 1) θ :=
      ((P.hasDerivAt s θ).const_mul t).add (((hasDerivAt_id θ).add_const d).const_mul (1 - t))
    rw [show (fun x => Real.smoothTransition ((s, x).1 - a) * P (s, x) +
      (1 - Real.smoothTransition ((s, x).1 - a)) * ((s, x).2 + d)) =
      fun x => t * P (s, x) + (1 - t) * (x + d) from rfl, hd.deriv]
    rcases (Real.smoothTransition.nonneg (s - a)).eq_or_lt with h0 | h0
    · simp [ht, ← h0]
    · have := mul_pos h0 (P.deriv_pos s θ)
      linarith [Real.smoothTransition.le_one (s - a)]
  periodic s θ := by simp only [P.periodic]; ring
  eventually_id := by
    obtain ⟨b, hb⟩ := P.eventually_id
    refine ⟨max b (a + 1), fun s hs θ => ?_⟩
    simp [hb s (le_of_max_le_left hs), Real.smoothTransition.one_of_one_le
      (show (1 : ℝ) ≤ s - a by linarith [le_of_max_le_right hs])]

theorem turned_of_le {d a s : ℝ} (hs : s ≤ a) (θ : ℝ) : P.turned d a (s, θ) = θ + d := by
  simp [turned, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]

/-- Rays on which the family is the turn keep their images. -/
theorem turned_eq {d a s θ : ℝ} (h : s < a + 1 → P (s, θ) = θ + d) :
    P.turned d a (s, θ) = P (s, θ) := by
  rcases lt_or_ge s (a + 1) with hs | hs
  · simp only [turned, h hs]; ring
  · simp [turned, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s - a by linarith)]

/-- A family that is a turn for small radius bends the plane smoothly. -/
theorem contDiff_bendPlane_of_turn {d a : ℝ} (h : ∀ s ≤ a, ∀ θ, P (s, θ) = θ + d) :
    ContDiff ℝ ∞ P.bendPlane := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · have hlin : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
        planeEquiv (Complex.exp (d * Complex.I) * planeEquiv.symm v) :=
      planeEquiv.contDiff.comp (contDiff_const.mul planeEquiv.symm.contDiff)
    refine hlin.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp_pos a)] with v hv
    rw [mem_ball_zero_iff] at hv
    rw [bendPlane]
    congr 1
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (planeEquiv.symm v)]
    rw [bend]
    rcases eq_or_ne (planeEquiv.symm v) 0 with h0 | h0
    · simp [h0]
    rw [h _ ((Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).2 (by simpa using hv.le))]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · exact P.contDiffAt_bendPlane hw

theorem symm_eq_sub {d a : ℝ} (h : ∀ s ≤ a, ∀ θ, P (s, θ) = θ + d) :
    ∀ s ≤ a, ∀ θ, P.symm (s, θ) = θ + -d := fun s hs θ => by
  conv_lhs => rw [show θ = P (s, θ + -d) by rw [h s hs]; ring]
  exact P.symm_apply_apply _ _

end AngleFamily

variable {S X : Type*} {Φ : S × EuclideanSpace ℝ (Fin 2) → X}

variable [TopologicalSpace S] [CompactSpace S] [TopologicalSpace X] [T2Space X]
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [ChartedSpace HS S]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X]

/-- A bending that is a turn near the core is smooth. -/
theorem contMDiff_tubeBend_of_turn (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ) (P : AngleFamily) {d a : ℝ}
    (h : ∀ s ≤ a, ∀ θ, P (s, θ) = θ + d) : ContMDiff IX IX ∞ (tubeBend Φ P) := by
  intro x
  by_cases hx : x ∈ Φ '' (univ ×ˢ {0})
  · obtain ⟨q, -, rfl⟩ := hx
    have hj := hΦ' q
    have hs : ContMDiffAt (IS.prod (𝓡 2)) IX ∞ (Φ ∘ Prod.map id P.bendPlane) q :=
      (hΦ' _).contMDiffAt.comp q
        ((contMDiff_id.prodMap (P.contDiff_bendPlane_of_turn h).contMDiff) q)
    have hq : hj.localInverse (Φ q) = q := hj.localInverse_left_inv hj.localInverse_mem_target
    have h2 := hj.localInverse_contMDiffAt
    rw [← hq] at hs
    refine (hs.comp (Φ q) h2).congr_of_eventuallyEq ?_
    filter_upwards [hj.localInverse_eventuallyEq_right] with z hz
    replace hz : Φ (hj.localInverse z) = z := hz
    conv_lhs => rw [← hz]
    exact tubeBend_apply P hΦ.injective _
  · exact (isLocalDiffeomorphAt_tubeBend P hΦ hΦ' hx).contMDiffAt

/-- The bending by a family that is a turn near the core, as a diffeomorphism. -/
def tubeDiffeomorph (hΦ : IsOpenEmbedding Φ) (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ)
    (P : AngleFamily) {d a : ℝ} (h : ∀ s ≤ a, ∀ θ, P (s, θ) = θ + d) : X ≃ₘ⟮IX, IX⟯ X where
  toEquiv := (tubeBendHomeomorph P hΦ).toEquiv
  contMDiff_toFun := contMDiff_tubeBend_of_turn hΦ hΦ' P h
  contMDiff_invFun := contMDiff_tubeBend_of_turn hΦ hΦ' P.symm (P.symm_eq_sub h)

@[simp] theorem coe_tubeDiffeomorph (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ) (P : AngleFamily) {d a : ℝ}
    (h : ∀ s ≤ a, ∀ θ, P (s, θ) = θ + d) :
    ⇑(tubeDiffeomorph hΦ hΦ' P h) = tubeBend Φ P := rfl

end HandleCalculus

end
