/-
The turn of the combing along a curve which is pushed into a fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanCurve
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RayTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleSigns

/-!
# The combing along a curve which is pushed into a fan

Let a framing have a fan on one side of the Heegaard surface. A curve on the surface from one level
curve of a function `f` to itself is pushed off the surface along the fan. If the first vector of
the frame does not lie in the angle between the fan and the gradient of `f`, then the combing turns
by half a turn against the tangent vectors which cross the level curves of `f` in one direction.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isAngle_of_pushOff`: the half turn.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h f : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ X Θ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p : M}

/-- The gradient of a continuously differentiable function is continuous. -/
theorem continuousAt_gradVec (hF : IsFraming o F) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f p) :
    ContinuousAt (gradVec F f) p := by
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  have h1 : Continuous fun q : M =>
      (⟨q, F q (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M) :=
    hF.1.comp (Continuous.prodMk_left (EuclideanSpace.single i (1 : ℝ)))
  exact (continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).continuousAt.comp
    ((continuousAt_tangentMap (p := ⟨p, F p (EuclideanSpace.single i 1)⟩) hf).comp
      (f := fun q : M => (⟨q, F q (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M))
      h1.continuousAt)

/-- The direction of a vector against the combing depends continuously on the point and the vector.
-/
theorem continuous_combingTurn (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    Continuous fun q : M × EuclideanSpace ℝ (Fin 3) => combingTurn F h q.1 q.2 := by
  have h1 : ∀ i : Fin 3, Continuous fun q : M × EuclideanSpace ℝ (Fin 3) => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have h2 : ∀ i : Fin 3, Continuous fun q : M × EuclideanSpace ℝ (Fin 3) =>
      frameGradient F h q.1 i := fun i => (continuous_frameGradient hF hh i).comp continuous_fst
  exact continuous_complex_mk ((h1 0).mul (continuous_finsetSum _ fun i _ => (h2 i).pow 2).sqrt)
    (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential and the unit normal. -/
theorem frameGradient_eq_mul_unitNormal (hN : gradVec F h p ≠ 0) (i : Fin 3) :
    frameGradient F h p i = ‖gradVec F h p‖ * unitNormal F h p i :=
  (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (norm_smul_unitNormal hN)).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of the slope of `f` with a tangent vector seen from the combing, and the slope for a
tangent vector of the level curve of `f`. -/
theorem signs_of_tripleDet {V : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hN : gradVec F h p ≠ 0)
    (hp : ¬IsCombingZero F h p) (hVN : ∑ i, V i * frameGradient F h p i = 0)
    (hdet : ε * tripleDet V (gradVec F h p) (gradVec F f p) < 0) :
    ε * (combingTurn F h p V * raySlope (unitNormal F h p) (gradVec F f p)).im < 0 ∧
      (V 0 ≠ 0 → ∑ i, V i * frameGradient F f p i = 0 →
        ε * (raySlope (unitNormal F h p) (gradVec F f p)).im * V 0 < 0) := by
  have h1 : 0 < ‖gradVec F h p‖ := norm_pos_iff.2 hN
  have h2 := frameGradient_eq_mul_unitNormal hN
  have h3 : ∀ i, gradVec F h p i = ‖gradVec F h p‖ * unitNormal F h p i := h2
  have hV : V 0 * unitNormal F h p 0 + V 1 * unitNormal F h p 1 + V 2 * unitNormal F h p 2 = 0 := by
    rw [Fin.sum_univ_three, h2, h2, h2] at hVN
    exact (mul_eq_zero.1 (show ‖gradVec F h p‖ * _ = 0 by linear_combination hVN)).resolve_left
      h1.ne'
  have hdet' : ε * tripleDet V (unitNormal F h p) (gradVec F f p) < 0 := by
    refine neg_of_mul_neg_right (a := ‖gradVec F h p‖) (lt_of_eq_of_lt ?_ hdet) h1.le
    simp only [tripleDet, h3]
    ring
  have hn := EuclideanSpace.real_norm_sq_eq (unitNormal F h p)
  rw [norm_unitNormal hN, Fin.sum_univ_three, one_pow] at hn
  constructor
  · have h4 : combingTurn F h p V = (‖gradVec F h p‖ : ℝ) *
        (⟨V 0, V 1 * unitNormal F h p 2 - V 2 * unitNormal F h p 1⟩ : ℂ) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]
        simp only [combingTurn, ← norm_gradVec]
        ring
      · rw [Complex.im_ofReal_mul]
        simp only [combingTurn, h2]
        ring
    have h5 : 0 < unitNormal F h p 1 ^ 2 + unitNormal F h p 2 ^ 2 := by
      refine (by positivity : (0 : ℝ) ≤ _).lt_of_ne' fun h7 => hp ⟨?_, ?_⟩
      · rw [h2, (pow_eq_zero_iff two_ne_zero).1 (by
          nlinarith [sq_nonneg (unitNormal F h p 1), sq_nonneg (unitNormal F h p 2)] :
            unitNormal F h p 1 ^ 2 = 0), mul_zero]
      · rw [h2, (pow_eq_zero_iff two_ne_zero).1 (by
          nlinarith [sq_nonneg (unitNormal F h p 1), sq_nonneg (unitNormal F h p 2)] :
            unitNormal F h p 2 ^ 2 = 0), mul_zero]
    rw [h4, mul_assoc, Complex.im_ofReal_mul, im_mul_raySlope hV hn.symm]
    have h6 := mul_neg_of_pos_of_neg (mul_pos h1 h5) hdet'
    linarith
  · intro hV0 hVf
    rw [Fin.sum_univ_three] at hVf
    refine neg_of_mul_neg_left (b := V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) (lt_of_eq_of_lt ?_
      (mul_neg_of_neg_of_pos hdet' (sq_pos_of_ne_zero hV0))) (by positivity)
    linear_combination ε * V 0 * im_raySlope_mul (g := gradVec F f p) hV hVf

/-- **The combing turns by half a turn** along a curve which is pushed into a fan. -/
theorem exists_isAngle_of_pushOff [T2Space M] (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : σ = 1 ∨ σ = -1) (hX : IsSurfaceChart o h X)
    (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hz : ∀ i, IsCombingZero F h (γ i 1)) {c : ℝ → M} {V : ℝ → EuclideanSpace ℝ (Fin 3)}
    {P : ℝ × ℝ → M} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : Continuous c) (hV : Continuous V)
    (hcX : ∀ θ, ∃ y, y 2 = 0 ∧ X y = c θ) (hnz : ∀ θ, ¬IsCombingZero F h (c θ))
    (hball : ∀ θ, c θ ∉ χ '' Metric.closedBall 0 1) (hN : ∀ θ, gradVec F h (c θ) ≠ 0)
    (hVN : ∀ θ, ∑ i, V θ i * frameGradient F h (c θ) i = 0)
    (hf : ∀ θ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f (c θ))
    (hdet : ∀ θ, ε * tripleDet (V θ) (gradVec F h (c θ)) (gradVec F f (c θ)) < 0)
    (hD : ∀ θ, ∀ᶠ x : M × EuclideanSpace ℝ (Fin 3) in 𝓝 (c θ, unitNormal F h (c θ)),
      0 < σ * (x.2 0 * (gradVec F f x.1 1 ^ 2 + gradVec F f x.1 2 ^ 2) -
        gradVec F f x.1 0 * (x.2 1 * gradVec F f x.1 1 + x.2 2 * gradVec F f x.1 2)))
    (hPt : ∀ θ, Tendsto P (𝓝 (0, θ)) (𝓝 (c θ)))
    (hP : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, ContinuousAt (fun θ' => P (l, θ')) θ ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f (P (l, θ)) ∧ ∃ v, 0 < σ * v 2 ∧ Θ v = P (l, θ) ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          (a * σ) • fanVelocity F Θ v + b • gradVec F f (Θ v) ≠ EuclideanSpace.single 0 1)
    (h0 : 0 < V 0 0) (h1 : V 1 0 < 0) (hf0 : ∑ i, V 0 i * frameGradient F f (c 0) i = 0)
    (hf1 : ∑ i, V 1 i * frameGradient F f (c 1) i = 0) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, IsAngle (combingTurn F h (c θ) (V θ)).re
        (combingTurn F h (c θ) (V θ)).im (a θ)) ∧ |a 0| < 1 / 4 ∧ |a 1 - ε / 2| < 1 / 4 := by
  have hT : Continuous fun θ => combingTurn F h (c θ) (V θ) :=
    (continuous_combingTurn hF hh).comp (hc.prodMk hV)
  have hR : ∀ θ, ContinuousAt (fun x : (ℝ × M) × EuclideanSpace ℝ (Fin 3) =>
      raySlope x.2 (gradVec F f x.1.2)) ((θ, c θ), unitNormal F h (c θ)) := fun θ =>
    continuous_raySlope.continuousAt.comp (f := fun x : (ℝ × M) × EuclideanSpace ℝ (Fin 3) =>
      (x.2, gradVec F f x.1.2)) (continuousAt_snd.prodMk
        (ContinuousAt.comp (g := gradVec F f) (f := fun x : (ℝ × M) × EuclideanSpace ℝ (Fin 3) =>
          x.1.2) (x := ((θ, c θ), unitNormal F h (c θ))) (continuousAt_gradVec hF (hf θ))
            (continuous_snd.comp continuous_fst).continuousAt))
  have key : ∀ {K : Set ℝ}, IsCompact K → ∀ {Q : (ℝ × M) × EuclideanSpace ℝ (Fin 3) → Prop},
      (∀ θ ∈ K, ∀ᶠ x in 𝓝 ((θ, c θ), unitNormal F h (c θ)), Q x) → ∀ᶠ l in 𝓝 (0 : ℝ), ∀ θ ∈ K,
        ∀ v, 0 < σ * v 2 → Θ v = P (l, θ) →
          Q ((θ, Θ v), ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) := fun hK Q hQ =>
    eventually_forall_of_isFan hF hh hσ hX hχ hΘ hK (fun θ _ => hPt θ) (fun θ _ => hcX θ)
      (fun θ _ i hi => hnz θ (hi ▸ hz i)) (fun θ _ => hball θ) (fun θ _ => hN θ) hQ
  have hQ1 := key isCompact_Icc (K := Icc 0 1) (Q := fun x => (0 < σ * (x.2 0 *
      (gradVec F f x.1.2 1 ^ 2 + gradVec F f x.1.2 2 ^ 2) - gradVec F f x.1.2 0 *
        (x.2 1 * gradVec F f x.1.2 1 + x.2 2 * gradVec F f x.1.2 2))) ∧
      ε * (combingTurn F h (c x.1.1) (V x.1.1) * raySlope x.2 (gradVec F f x.1.2)).im < 0)
      fun θ _ => (Tendsto.eventually (((continuous_snd.comp continuous_fst).prodMk
        continuous_snd).tendsto ((θ, c θ), unitNormal F h (c θ))) (hD θ)).and
      ((continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
        ((hT.comp (continuous_fst.comp continuous_fst)).continuousAt.mul (hR θ)))).eventually_lt
          continuousAt_const (signs_of_tripleDet (hN θ) (hnz θ) (hVN θ) (hdet θ)).1)
  have hend : ∀ θ ∈ ({0, 1} : Set ℝ), V θ 0 ≠ 0 ∧ ∑ i, V θ i * frameGradient F f (c θ) i = 0 := by
    rintro θ (rfl | rfl)
    exacts [⟨h0.ne', hf0⟩, ⟨h1.ne, hf1⟩]
  have hQ2 := key (Set.toFinite {0, 1}).isCompact
    (Q := fun x => ε * (raySlope x.2 (gradVec F f x.1.2)).im * V x.1.1 0 < 0) fun θ hθ =>
      ((continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (hR θ))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (hV.comp (continuous_fst.comp continuous_fst))).continuousAt).eventually_lt
          continuousAt_const ((signs_of_tripleDet (hN θ) (hnz θ) (hVN θ) (hdet θ)).2
            (hend θ hθ).1 (hend θ hθ).2)
  obtain ⟨l, ⟨hl1, hl2⟩, hl⟩ := (((hQ1.and hQ2).filter_mono nhdsWithin_le_nhds).and hP).exists
  choose! hPc hPf v hv hvP hcone using hl
  have hvc : ContinuousOn v (Icc 0 1) := fun θ hθ O hO => by
    have h2 := eventually_mem_of_isFan hΘ (hv θ hθ) hO
    rw [hvP θ hθ] at h2
    change ∀ᶠ θ' in 𝓝[Icc 0 1] θ, v θ' ∈ O
    filter_upwards [nhdsWithin_le_nhds ((hPc θ hθ).eventually h2), self_mem_nhdsWithin] with
      θ' h3 hθ'
    exact h3 (v θ') (hv θ' hθ') (hvP θ' hθ')
  have hgl : ContinuousOn (fun θ => gradVec F f (Θ (v θ))) (Icc 0 1) :=
    ContinuousOn.congr (f := fun θ => gradVec F f (P (l, θ))) (fun θ hθ =>
      ((continuousAt_gradVec hF (hPf θ hθ)).comp (f := fun θ' => P (l, θ'))
        (hPc θ hθ)).continuousWithinAt) fun θ hθ => by rw [hvP θ hθ]
  have hvel : ∀ θ ∈ Icc (0 : ℝ) 1, fanVelocity F Θ (v θ) ≠ 0 := fun θ hθ =>
    fanVelocity_ne_zero (hΘ.2.2.2.1 (v θ) (hv θ hθ)).1
  have hre : ∀ θ, (combingTurn F h (c θ) (V θ)).re = V θ 0 * ‖gradVec F h (c θ)‖ := fun θ => by
    rw [norm_gradVec]
    rfl
  refine exists_isAngle_of_notMem_ray (w := fun θ =>
    raySlope (‖fanVelocity F Θ (v θ)‖⁻¹ • fanVelocity F Θ (v θ)) (gradVec F f (Θ (v θ)))) hε
    hT.continuousOn (fun θ hθ => ?_) (fun θ hθ => im_raySlope_ne_zero hσ (hvel θ hθ)
      (hl1 θ hθ (v θ) (hv θ hθ) (hvP θ hθ)).1 (hcone θ hθ))
    (fun θ hθ => (hl1 θ hθ (v θ) (hv θ hθ) (hvP θ hθ)).2) ?_ ?_ ?_ ?_
  · have h2 := (continuousAt_fanVelocity hF hΘ (hv θ hθ)).comp_continuousWithinAt (hvc θ hθ)
    exact continuous_raySlope.continuousAt.comp_continuousWithinAt
      (((h2.norm.inv₀ (norm_ne_zero_iff.2 (hvel θ hθ))).smul h2).prodMk (hgl θ hθ))
  · rw [hre]
    exact mul_pos h0 (norm_pos_iff.2 (hN 0))
  · exact neg_of_mul_neg_left (hl2 0 (by simp) (v 0) (hv 0 (by simp)) (hvP 0 (by simp))) h0.le
  · rw [hre]
    exact mul_neg_of_neg_of_pos h1 (norm_pos_iff.2 (hN 1))
  · have h2 := hl2 1 (by simp) (v 1) (hv 1 (by simp)) (hvP 1 (by simp))
    exact pos_of_mul_neg_left h2 h1.le

end FurtherProofs.KuperbergFramed
