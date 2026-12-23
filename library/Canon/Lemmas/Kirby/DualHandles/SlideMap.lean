/-
The slide of the ring of dual handles along a loop of translations.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Kirby.DualHandles.RingCoordMap
import Canon.Lemmas.Kirby.DualHandles.SphereExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Slides

In the projection from the pole `(1, 0)` the translations by the values of a bounded function
`v` of the parameter, cut off outside a disc and at small radii, give a diffeomorphism of
`P × (ℝ × ℂ)` that keeps the parameter and the radius.  Long translations are composed of short
ones, each of which is a small perturbation of the identity.  With the unit circle as parameters
this is a self-map of the ring.

## Main results

* `Kirby.DualHandles.exists_slide`: the slide of the product.
* `Kirby.DualHandles.RingMap.exists_slide`: the slide of the ring.
-/

open scoped ContDiff Manifold NNReal Topology
open Function Metric

noncomputable section

namespace Kirby.DualHandles

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A short slide, and what it does in the projection. -/
theorem exists_slideStep {R R' : ℝ} (hR : 0 < R) (hR' : R < R') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : P → ℂ, ContDiff ℝ ∞ v → (∀ p, ‖v p‖ ≤ ε) →
      ∃ Φ : (P × (ℝ × ℂ)) ≃ₘ^∞⟮𝓘(ℝ, P × (ℝ × ℂ)), 𝓘(ℝ, P × (ℝ × ℂ))⟯ (P × (ℝ × ℂ)),
        (∀ q, (Φ q).1 = q.1 ∧ ballRadius (Φ q).2 = ballRadius q.2) ∧
        (∀ q, ballRadius q.2 ≤ 1 / 4 ∨ R' * (ballRadius q.2 - q.2.1) ≤ ‖q.2.2‖ ∨ v q.1 = 0 →
          Φ q = q) ∧
        ∀ p ρ y, 1 / 2 ≤ ρ → ‖y‖ ≤ R → Φ (p, polePoint ρ y) = (p, polePoint ρ (y + v p)) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R', hR, hR'⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨K, hK⟩ := hχ.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport (by simp)
  refine ⟨1 / ((K : ℝ) + 1), by positivity, fun v hv hvε => ?_⟩
  set c : ℝ → ℝ := fun ρ => Real.smoothTransition (4 * ρ - 1) with hc
  set f : (P × ℝ) × ℂ → ℂ := fun s => s.2 + χ s.2 • (c s.1.2 • v s.1.1) with hf
  have hfs : ContDiff ℝ ∞ f :=
    contDiff_snd.add ((hχ.comp contDiff_snd).smul
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).sub contDiff_const)).smul
          (hv.comp (contDiff_fst.comp contDiff_fst))))
  have hfam : IsPlaneFamily f R' := by
    refine ⟨hfs, fun p ρ y h => ?_, fun p ρ y h => ?_⟩
    · have : c ρ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [hf, this]
    · have : χ y = 0 := χ.zero_of_le_dist (by simpa using h)
      simp [hf, this]
  -- each map of the family is a small perturbation of the identity
  have hsmall : ∀ s : P × ℝ, ‖c s.2 • v s.1‖₊ * K < 1 := fun s => by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc c s.2 * ‖v s.1‖ * K ≤ 1 * (1 / ((K : ℝ) + 1)) * K := by
          gcongr
          · exact Real.smoothTransition.le_one _
          · exact hvε _
      _ < 1 := by rw [one_mul, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  have hlip : ∀ s : P × ℝ,
      LipschitzWith (‖c s.2 • v s.1‖₊ * K) fun y => χ y • (c s.2 • v s.1) := fun s =>
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_comm ‖χ y - χ z‖,
        mul_assoc]
      gcongr
      simpa [dist_eq_norm] using hK.dist_le_mul y z
  obtain ⟨Φ, hΦ⟩ := hfam.exists_diffeomorph
    (fun s => (LipschitzPerturbation.homeomorph _ (hlip s) (hsmall s)).bijective)
    (fun s y => by
      have h := LipschitzPerturbation.hasFDerivAt_homeomorph (hlip s) (hsmall s)
        ((hχ.smul contDiff_const).differentiable (by simp)) y
      rw [show (fun y => f (s, y)) = ⇑(LipschitzPerturbation.homeomorph _ (hlip s) (hsmall s))
        from rfl, h.fderiv]
      exact ContinuousLinearEquiv.injective _)
  refine ⟨Φ, fun q => ?_, fun q h => ?_, fun p ρ y hρ hy => ?_⟩
  · rw [hΦ]
    exact ⟨rfl, ballRadius_sphereExtend f q⟩
  · rw [hΦ]
    refine Prod.ext rfl ?_
    rcases h with h | h | h
    · exact hfam.sphereExtend_of_radius_le h
    · exact hfam.sphereExtend_of_le_norm h
    · exact sphereExtend_eq_self fun _ => by simp [hf, h]
  · rw [hΦ]
    refine Prod.ext rfl ?_
    show sphereExtend f (p, polePoint ρ y) = _
    rw [sphereExtend_polePoint f p (by linarith)]
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (by simpa using hy)
    have h2 : c ρ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [hf, h1, h2]

/-- **Slides.**  For a bounded smooth `v : P → ℂ` and radii `0 < R < R'` there is a
diffeomorphism of `P × (ℝ × ℂ)` keeping the parameter and the radius, which is the identity at
radii at most `1 / 4`, where the projection from the pole has norm at least `R'`, and where `v`
vanishes, and which at radii at least `1 / 2` translates the projection by `v` as long as it
stays in the disc of radius `R`. -/
theorem exists_slide {v : P → ℂ} (hv : ContDiff ℝ ∞ v) {M : ℝ} (hM : ∀ p, ‖v p‖ ≤ M) {R R' : ℝ}
    (hR : 0 < R) (hR' : R < R') :
    ∃ Φ : (P × (ℝ × ℂ)) ≃ₘ^∞⟮𝓘(ℝ, P × (ℝ × ℂ)), 𝓘(ℝ, P × (ℝ × ℂ))⟯ (P × (ℝ × ℂ)),
      (∀ q, (Φ q).1 = q.1 ∧ ballRadius (Φ q).2 = ballRadius q.2) ∧
      (∀ q, ballRadius q.2 ≤ 1 / 4 ∨ R' * (ballRadius q.2 - q.2.1) ≤ ‖q.2.2‖ ∨ v q.1 = 0 →
        Φ q = q) ∧
      ∀ p ρ y, 1 / 2 ≤ ρ → ‖y‖ ≤ R → ‖y + v p‖ ≤ R →
        Φ (p, polePoint ρ y) = (p, polePoint ρ (y + v p)) := by
  obtain ⟨ε, hε, hstep⟩ := exists_slideStep (P := P) hR hR'
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  obtain ⟨Ψ, h1, h2, h3⟩ := hstep (fun p => ((n + 1 : ℕ) : ℝ)⁻¹ • v p)
    (hv.const_smul _) fun p => by
      have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn0, inv_mul_le_iff₀ hn0]
      have := (div_lt_iff₀ hε).1 hn
      push_cast
      nlinarith [hM p]
  -- the composite of the short slides
  suffices H : ∀ k : ℕ, k ≤ n + 1 →
      ∃ Φ : (P × (ℝ × ℂ)) ≃ₘ^∞⟮𝓘(ℝ, P × (ℝ × ℂ)), 𝓘(ℝ, P × (ℝ × ℂ))⟯ (P × (ℝ × ℂ)),
        (∀ q, (Φ q).1 = q.1 ∧ ballRadius (Φ q).2 = ballRadius q.2) ∧
        (∀ q, ballRadius q.2 ≤ 1 / 4 ∨ R' * (ballRadius q.2 - q.2.1) ≤ ‖q.2.2‖ ∨ v q.1 = 0 →
          Φ q = q) ∧
        ∀ p ρ y, 1 / 2 ≤ ρ → ‖y‖ ≤ R → ‖y + v p‖ ≤ R →
          Φ (p, polePoint ρ y) =
            (p, polePoint ρ (y + ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) • v p)) by
    obtain ⟨Φ, e1, e2, e3⟩ := H (n + 1) le_rfl
    refine ⟨Φ, e1, e2, fun p ρ y hρ hy hy' => ?_⟩
    rw [e3 p ρ y hρ hy hy', div_self (by positivity), one_smul]
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨Diffeomorph.refl _ _ _, fun q => ⟨rfl, rfl⟩, fun q _ => rfl,
      fun p ρ y _ _ _ => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨Φ, e1, e2, e3⟩ := ih (by omega)
    refine ⟨Φ.trans Ψ, fun q => ?_, fun q hq => ?_, fun p ρ y hρ hy hy' => ?_⟩
    · exact ⟨(h1 _).1.trans (e1 q).1, (h1 _).2.trans (e1 q).2⟩
    · show Ψ (Φ q) = q
      rw [e2 q hq]
      exact h2 q (hq.imp_right (Or.imp_right fun h => by simp [h]))
    · show Ψ (Φ (p, polePoint ρ y)) = _
      rw [e3 p ρ y hρ hy hy']
      have ht : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k ≤ n + 1)
      have hmem : y + ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) • v p ∈ closedBall (0 : ℂ) R :=
        (convex_closedBall (0 : ℂ) R).add_smul_mem (by simpa using hy) (by simpa using hy')
          ⟨by positivity, ht⟩
      rw [h3 p ρ _ hρ (by simpa using hmem), add_assoc, ← add_smul]
      congr 4
      push_cast
      ring

/-- **Slides of the ring.**  For a bounded smooth `v` and radii `0 < R < R'` a self-map of the ring
keeps the angle, fixes the points whose projection from the pole has norm at least `R'` or at
whose angle `v` vanishes, and at radii at least `1 / 2` translates the projection by `v` as long
as it stays in the disc of radius `R`. -/
theorem RingMap.exists_slide {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) {M : ℝ} (hM : ∀ p, ‖v p‖ ≤ M)
    {R R' : ℝ} (hR : 0 < R) (hR' : R < R') :
    ∃ Φ : RingMap,
      (∀ x ∈ solidRing, (ringCoord (Φ x)).1 = (ringCoord x).1) ∧
      (∀ x ∈ solidRing, R' * (ballRadius (ringCoord x).2 - (ringCoord x).2.1) ≤
          ‖(ringCoord x).2.2‖ ∨ v (ringCoord x).1 = 0 → Φ x = x) ∧
      ∀ u ρ y, ‖u‖ = 1 → 1 / 2 ≤ ρ → ρ ≤ 1 → ‖y‖ ≤ R → ‖y + v u‖ ≤ R →
        Φ (ringPoint (u, polePoint ρ y)) = ringPoint (u, polePoint ρ (y + v u)) := by
  obtain ⟨Φ, h1, h2, h3⟩ := Kirby.DualHandles.exists_slide hv hM hR hR'
  have h1' : ∀ q, (Φ.symm q).1 = q.1 ∧ ballRadius (Φ.symm q).2 = ballRadius q.2 := fun q => by
    have h := h1 (Φ.symm q)
    rw [Φ.apply_symm_apply] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hm : ∀ f : ℂ × ℝ × ℂ → ℂ × ℝ × ℂ,
      (∀ q, (f q).1 = q.1 ∧ ballRadius (f q).2 = ballRadius q.2) →
      Set.MapsTo f coordRing coordRing := fun f hf c hc => by
    refine ⟨by rw [(hf c).1]; exact hc.1, ?_⟩
    rw [← ballRadius_sq, (hf c).2, ballRadius_sq]
    exact hc.2
  have hc₀ : ((1, 0, 0) : ℂ × ℝ × ℂ) ∈ coordRing := by simp [coordRing]
  have he : ⇑Φ =ᶠ[𝓝 ((1, 0, 0) : ℂ × ℝ × ℂ)] id := by
    filter_upwards [(continuous_ballRadius.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show ballRadius ((1, 0, 0) : ℂ × ℝ × ℂ).2 < 1 / 4 by
        norm_num [ballRadius])] with q hq
    exact h2 q (Or.inl (le_of_lt hq))
  obtain ⟨Ψ, hΨ, -⟩ := exists_ringMap_of_eventuallyEq (hm _ h1) (hm _ h1')
    (fun c _ => Φ.symm_apply_apply c) (fun c _ => Φ.apply_symm_apply c)
    (fun _ _ => Φ.contMDiff.contDiff.contDiffAt)
    (fun _ _ => Φ.symm.contMDiff.contDiff.contDiffAt) hc₀ he
  refine ⟨Ψ, fun x hx => ?_, fun x hx h => ?_, fun u ρ y hu hρ hρ1 hy hy' => ?_⟩
  · rw [hΨ, ringCoord_ringConj (hm _ h1) hx, (h1 _).1]
  · rw [hΨ]
    show ringPoint (Φ (ringCoord x)) = x
    rw [h2 _ (Or.inr h), ringPoint_ringCoord (zPart_ne_zero hx)]
  · have hc : (u, polePoint ρ y) ∈ coordRing := by
      refine ⟨hu, ?_⟩
      show (polePoint ρ y).1 ^ 2 + ‖(polePoint ρ y).2‖ ^ 2 ≤ 1
      rw [← ballRadius_sq, ballRadius_polePoint (by linarith)]
      nlinarith
    rw [hΨ, ringConj_ringPoint _ hc, h3 u ρ y hρ hy hy']

end Kirby.DualHandles
