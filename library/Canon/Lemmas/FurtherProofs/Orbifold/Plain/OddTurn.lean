/-
Points of a surface about which a frame turns once.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SmoothConjugation

/-!
# Points about which a frame turns

A bundle of quaternion algebras is framed by constants off a set.  If they turn once about a point
of the set, then no unit frame near this point is continuous off the set.

## Main result

* `FurtherProofs.Orbifold.isOddAt_plainQuaternions`
-/

open scoped Manifold ContDiff Quaternion Topology Real RealInnerProductSpace
open Set Filter Manifold
open FurtherProofs.InstantonKnot (direction lineTurn lineTurn_apply ofPair)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] plainSpace

/-- The quaternion of a phase. -/
private def spin (c : Circle) : ℍ[ℝ] := ofPair c 0

private theorem norm_spin (c : Circle) : ‖spin c‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (spin c)
  rw [Quaternion.normSq_def'] at h
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  simp only [spin, InstantonKnot.re_ofPair, InstantonKnot.imI_ofPair, InstantonKnot.imJ_ofPair,
    InstantonKnot.imK_ofPair, Complex.zero_re, Complex.zero_im] at h ⊢
  linear_combination InstantonKnot.normSq_circle c - h

private theorem spin_ne_zero (c : Circle) : spin c ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_spin])

/-- The turn of a line is the conjugation with a square root of the phase. -/
private theorem lineTurn_mul_self (c : Circle) (v : ℍ[ℝ]) :
    lineTurn (c * c) v = spin c * v * (spin c)⁻¹ := by
  have h := InstantonKnot.normSq_circle c
  refine (eq_mul_inv_iff_mul_eq₀ (spin_ne_zero c)).2 ?_
  ext <;> simp [lineTurn_apply, spin]
  · ring
  · ring
  · linear_combination (v.imJ * (c : ℂ).re - v.imK * (c : ℂ).im) * h
  · linear_combination (v.imK * (c : ℂ).re + v.imJ * (c : ℂ).im) * h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {T : InstantonKnot.MetricFrame I M n} {G : InstantonKnot.QuaternionBundle T}

/-- **Points about which a frame turns once.** -/
theorem isOddAt_plainQuaternions {w : Set M} {f : M → ℂ} {γ : ℂ → M}
    (hG : ∀ q, G.IsSmoothAt (fun y => lineTurn (direction (f y)) q) (γ 0))
    (hγ : ∀ᶠ z in 𝓝 0, ContinuousAt γ z ∧ f (γ z) = z ∧ (z ≠ 0 → γ z ∉ w)) :
    (plainQuaternions G).IsOddAt (fun _ : Unit => wᶜ) (fun _ _ => 1) (γ 0) := by
  intro O hO hxO g hg
  by_contra! hc
  have hgc : ContinuousOn g (wᶜ ∩ O) := by simpa using hc ()
  have hg0 (y : M) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.1])
  -- the unit frame in the frame which turns
  let r (y : M) : Circle := Circle.exp ((f y).arg / 2)
  have hr (y : M) (v : ℍ[ℝ]) : lineTurn (direction (f y)) v = spin (r y) * v * (spin (r y))⁻¹ := by
    rw [← lineTurn_mul_self, ← Circle.exp_add, add_halves]
    rfl
  let c (y : M) : ℍ[ℝ] := (spin (r y))⁻¹ * g y
  have hc1 (y : M) : ‖c y‖ = 1 := by simp [c, norm_spin, hg.1]
  let S (y : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (c y) (c y)⁻¹
  have hS : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ S (γ 0) := by
    refine InstantonKnot.contMDiffAt_clm_of_apply fun v => ?_
    let b := stdOrthonormalBasis ℝ ℍ[ℝ]
    have h1 (y : M) : S y v =
        ∑ i, ⟪lineTurn (direction (f y)) (b i), g y * v * (g y)⁻¹⟫ • b i := by
      have h2 : lineTurn (direction (f y)) (S y v) = g y * v * (g y)⁻¹ := by
        rw [hr]
        simp [S, c, mul_assoc, spin_ne_zero]
      conv_lhs => rw [← b.sum_repr' (S y v)]
      simp only [← h2, LinearIsometryEquiv.inner_map_map]
    have h2 (i) : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y => ⟪lineTurn (direction (f y)) (b i), g y * v * (g y)⁻¹⟫) (γ 0) :=
      G.isParallelPairing_inner.isSmoothAt (hG (b i)) (hg.2 _ hxO v)
    simp only [h1]
    exact contMDiffAt_finsetSum fun i _ => (h2 i).smul contMDiffAt_const
  obtain ⟨u, hu, hu'⟩ := PropertyP.exists_contMDiffAt_of_conj hS hc1 (.of_forall fun y v => rfl)
  -- it has no continuous values on a small circle
  have h1 : ContinuousAt γ 0 := hγ.self_of_nhds.1
  have h2 : ∀ᶠ y in 𝓝 (γ 0), ContinuousAt u y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hu.of_le zero_le)).mono
      fun _ h => h.continuousAt
  obtain ⟨ρ, hρ, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hγ.and (h1.eventually (hO.mem_nhds hxO))).and (h1.eventually (h2.and hu')))
  let z (θ : ℝ) : ℂ := ρ * Circle.exp θ
  have hz : Continuous z := by fun_prop
  have hz0 (θ : ℝ) : z θ ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero _)
  replace h3 (θ : ℝ) := h3 (x := z θ) (by simp [z, abs_of_pos hρ])
  have h4 : Continuous fun θ => γ (z θ) := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (h3 θ).1.1.1 hz.continuousAt
  have h5 : Continuous fun θ => g (γ (z θ)) := hgc.comp_continuous h4 fun θ =>
    ⟨(h3 θ).1.1.2.2 (hz0 θ), (h3 θ).1.2⟩
  have h6 : Continuous fun θ => u (γ (z θ)) := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (h3 θ).2.1 h4.continuousAt
  have h7 : Continuous fun θ : ℝ => spin (Circle.exp (θ / 2)) := by
    have h7 : Continuous fun θ : ℝ => ((Circle.exp (θ / 2) : ℂ), (0 : ℂ)) := by fun_prop
    exact InstantonKnot.contDiff_ofPair.continuous.comp h7
  have h8 (θ : ℝ) : u (γ (z θ)) ≠ 0 := fun h => by
    have h8 := hc1 (γ (z θ))
    rcases (h3 θ).2.2 with h9 | h9 <;> simp [h9, h] at h8
  let F (θ : ℝ) : ℍ[ℝ] := (spin (Circle.exp (θ / 2)))⁻¹ * (g (γ (z θ)) * (u (γ (z θ)))⁻¹)
  have hF : Continuous F := (h7.inv₀ fun θ => spin_ne_zero _).mul (h5.mul (h6.inv₀ h8))
  have hF1 (θ : ℝ) : F θ = 1 ∨ F θ = -1 := by
    have h9 : g (γ (z θ)) = spin (r (γ (z θ))) * c (γ (z θ)) := by simp [c, spin_ne_zero]
    have h10 : spin (r (γ (z θ))) = spin (Circle.exp (θ / 2)) ∨
        spin (r (γ (z θ))) = -spin (Circle.exp (θ / 2)) := by
      have h11 : r (γ (z θ)) * r (γ (z θ)) = Circle.exp (θ / 2) * Circle.exp (θ / 2) := by
        rw [← Circle.exp_add, ← Circle.exp_add, add_halves, add_halves, (h3 θ).1.1.2.1]
        exact InstantonKnot.direction_real_mul hρ _
      refine (mul_self_eq_mul_self_iff.1 (congrArg (fun e : Circle => (e : ℂ)) h11)).imp
        (fun h => congrArg (ofPair · 0) h) fun h => ?_
      ext <;> simp [spin, h]
    rcases (h3 θ).2.2 with h11 | h11 <;> rcases h10 with h10 | h10 <;>
      simp [F, h9, h10, h11, h8, spin_ne_zero]
  have hF2 : F (2 * π) = -F 0 := by
    have h9 : z (2 * π) = z 0 := by simp [z]
    have h10 : spin (Circle.exp (2 * π / 2)) = -spin (Circle.exp (0 / 2)) := by
      ext <;> simp [spin]
    simp only [F, h9, h10, inv_neg, neg_mul]
  have hF3 : F (2 * π) = F 0 := by
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hF.continuousOn
      (fun θ _ => by rcases hF1 θ with h | h <;> simp [h]) with h | h <;> simp [h (mem_univ _)]
  have h9 := congrArg (fun q : ℍ[ℝ] => q.re) (hF2.symm.trans hF3)
  rcases hF1 0 with h | h <;> norm_num [h] at h9

end FurtherProofs.Orbifold
