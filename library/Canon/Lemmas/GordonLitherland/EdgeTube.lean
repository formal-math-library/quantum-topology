/-
A tube of a link whose zero direction is a given field along the link.
-/
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Skein.Fibred.ChartShrink

/-!
# Tubes adapted to a field along a link

Along a link `L` of `ℝ³` let `v` be a smooth periodic field which is nowhere tangent to the link.
The maps `(t, w) ↦ L j t + re w • v j t + im w • (L j' t × v j t)` give a tube whose parallels are
small push-offs along `v` and whose disc coordinate has a positive real derivative along `v`.

## Main results

* `Knot.GordonLitherland.exists_edgeTube`: the tube.
* `Knot.GordonLitherland.exists_edgeTube_linkingIntegral_eq_zero`: the tube when the push-offs
  along `v` have linking number zero with the whole link.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

namespace Knot.GordonLitherland

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The standard diffeomorphism of `ℂ` onto a disc takes the real point `1` to a smaller
positive real. -/
theorem univBall_apply_one {ε : ℝ} (hε : 0 < ε) :
    OpenPartialHomeomorph.univBall (0 : ℂ) ε 1 = ((ε * (√2)⁻¹ : ℝ) : ℂ) := by
  rw [Skein.Fibred.univBall_zero_apply hε]
  norm_num

/-- **A tube from a field along the link.**  A smooth periodic field `v`, nowhere tangent to the
link, gives a tube whose parallels are the push-offs along `v` by numbers `δ` below any given
bound and whose disc coordinate increases along `v` in the positive real direction. -/
theorem exists_edgeTube {v : Fin n → ℝ → E3}
    (hv : ∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi))
    (hnt : ∀ j t, ∀ c : ℝ, v j t ≠ c • deriv (L j) t) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ T : Tube L, ∀ j, (∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ t, T j (t, 1) = L j t + δ • v j t) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t, fderiv ℝ (T.discCoordE j) (L j t) (v j t) = (c : ℂ) := by
  set N : Fin n → ℝ → E3 := fun j t => cross (deriv (L j) t) (v j t) with hN
  have hd : ∀ j, ContDiff ℝ ∞ (deriv (L j)) := fun j =>
    (contDiff_infty_iff_deriv.1 (L.contDiff j)).2
  have hNsm : ∀ j, ContDiff ℝ ∞ (N j) := fun j => contDiff_cross (hd j) (hv j).1
  have hdper : ∀ j, Function.Periodic (deriv (L j)) (2 * Real.pi) := fun j t => by
    rw [← deriv_comp_add_const (L j) (2 * Real.pi) t]
    exact congrArg (fun g => deriv g t) (funext fun s => L.periodic j s)
  set Φ : Fin n → ℝ × ℂ → E3 :=
    fun j p => L j p.1 + p.2.re • v j p.1 + p.2.im • N j p.1 with hΦ
  have hΦs : ∀ j, ContDiff ℝ ∞ (Φ j) := fun j =>
    (((L.contDiff j).comp contDiff_fst).add
      ((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hv j).1.comp contDiff_fst))).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul ((hNsm j).comp contDiff_fst))
  have hper : ∀ j t z, Φ j (t + 2 * Real.pi, z) = Φ j (t, z) := fun j t z => by
    simp only [hΦ, hN, L.periodic j t, (hv j).2 t, hdper j t]
  have hcore : ∀ j t, Φ j (t, 0) = L j t := fun j t => by simp [hΦ]
  have hD : ∀ j t, HasFDerivAt (Φ j)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv (L j) t) +
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (v j t) +
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (N j t)) (t, (0 : ℂ)) := by
    intro j t
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => L j p.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv (L j) t)) (t, (0 : ℂ)) := by
      refine ((((L.contDiff j).differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp
        (t, (0 : ℂ)) hasFDerivAt_fst).congr_fderiv ?_
      ext <;> simp
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => p.2.re • v j p.1)
        ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (v j t)) (t, (0 : ℂ)) := by
      refine (((Complex.reCLM.hasFDerivAt).comp (t, (0 : ℂ)) hasFDerivAt_snd).smul
        ((((hv j).1.differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp
          (t, (0 : ℂ)) hasFDerivAt_fst)).congr_fderiv ?_
      ext <;> simp
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => p.2.im • N j p.1)
        ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (N j t)) (t, (0 : ℂ)) := by
      refine (((Complex.imCLM.hasFDerivAt).comp (t, (0 : ℂ)) hasFDerivAt_snd).smul
        ((((hNsm j).differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp
          (t, (0 : ℂ)) hasFDerivAt_fst)).congr_fderiv ?_
      ext <;> simp
    exact (h1.add h2).add h3
  have hinv0 : ∀ j t, ∃ e : (ℝ × ℂ) ≃L[ℝ] E3,
      (e : ℝ × ℂ →L[ℝ] E3) = fderiv ℝ (Φ j) (t, 0) := fun j t => by
    have hne := inner_cross_self_pos (L.deriv_ne_zero j t) (hnt j t)
    have hinj : Function.Injective (fderiv ℝ (Φ j) (t, 0)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨s, w⟩ h => ?_
      rw [(hD j t).fderiv] at h
      simp only [ContinuousLinearMap.coe_coe, _root_.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply] at h
      have him : w.im = 0 := by
        have := congrArg (fun x => ⟪cross (deriv (L j) t) (v j t), x⟫_ℝ) h
        simp only [hN, inner_add_right, inner_smul_right, inner_cross_left, inner_cross_right,
          inner_zero_right, mul_zero, zero_add, mul_eq_zero] at this
        exact this.resolve_right hne.ne'
      rw [him, zero_smul, add_zero] at h
      have hre : w.re = 0 := by
        by_contra hre
        have h' : w.re • v j t = (-s) • deriv (L j) t := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right h
        refine hnt j t (w.re⁻¹ * -s) ?_
        rw [mul_smul, ← h', inv_smul_smul₀ hre]
      rw [hre, zero_smul, add_zero, smul_eq_zero] at h
      exact Prod.ext (h.resolve_right (L.deriv_ne_zero j t)) (Complex.ext hre him)
    have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E3 := by simp
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim).1 hinj⟩).toContinuousLinearEquiv, ContinuousLinearMap.ext fun x => rfl⟩
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Tube.exists_eq_comp_univBall L Φ hΦs hper hcore hinv0 hδ₀
  refine ⟨T, fun j => ⟨⟨ε * (√2)⁻¹, by positivity, ?_, fun t => ?_⟩, ε⁻¹, by positivity,
    fun t => ?_⟩⟩
  · refine le_trans (mul_le_of_le_one_right hε.le (inv_le_one_of_one_le₀ ?_)) hεδ
    exact Real.one_le_sqrt.2 (by norm_num)
  · rw [hT, univBall_apply_one hε]
    simp [hΦ, Real.sqrt_div_self', one_div]
  · have hcomp : HasFDerivAt (T j) ((fderiv ℝ (Φ j) (t, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((ε • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) (t, (0 : ℂ)) :=
        by
      have hG : HasFDerivAt (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε q.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((ε • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, (0 : ℂ)) :=
        hasFDerivAt_fst.prodMk ((Skein.Fibred.hasFDerivAt_univBall_zero hε).comp (t, (0 : ℂ))
          hasFDerivAt_snd)
      have hΦd : HasFDerivAt (Φ j) (fderiv ℝ (Φ j) (t, 0))
          ((fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε q.2)) (t, 0)) := by
        simpa [OpenPartialHomeomorph.univBall_apply_zero] using
          (((hΦs j).differentiable (by simp)) (t, 0)).hasFDerivAt
      have h := hΦd.comp (t, (0 : ℂ)) hG
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun p => by
        rw [hT j p]; rfl)
    have hv' : fderiv ℝ (T j) (t, 0) (0, ((ε⁻¹ : ℝ) : ℂ)) = v j t := by
      rw [hcomp.fderiv, (hD j t).fderiv]
      simp [hε.ne']
    have := T.fderiv_discCoordE_apply j (t, 0) (0, ((ε⁻¹ : ℝ) : ℂ))
    rwa [hv', T.core] at this

/-- **The tube when the slope is zero.**  If the small push-off along `v` of every component has
linking number zero with the whole link, some tube adapted to `v` has parallels whose linking
integrals with the whole link are zero. -/
theorem exists_edgeTube_linkingIntegral_eq_zero {v : Fin n → ℝ → E3}
    (hv : ∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi))
    (hnt : ∀ j t, ∀ c : ℝ, v j t ≠ c • deriv (L j) t)
    (hslope : ∀ j, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∑ i, curveLinkingNumber (L i) (fun t => L j t + e • v j t) = 0) :
    ∃ T : Tube L, (∀ j, ∑ i, linkingIntegral (L i) (fun t => T j (t, 1)) = 0) ∧
      ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ t, fderiv ℝ (T.discCoordE j) (L j t) (v j t) = (c : ℂ) := by
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∀ j, ∑ i, curveLinkingNumber (L i) (fun t => L j t + e • v j t) = 0 :=
    eventually_all.2 hslope
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  obtain ⟨T, hT⟩ := exists_edgeTube hv hnt hδ₀
  refine ⟨T, fun j => ?_, fun j => (hT j).2⟩
  obtain ⟨⟨δ, hδ, hδle, hpar⟩, -⟩ := hT j
  have hne : ∀ i s t, L i s ≠ T j (t, 1) := fun i s t h => by
    rw [← T.core i s] at h
    exact one_ne_zero (T.injective h).2.1.symm
  have hint : ∀ i, ∃ k : ℤ, linkingIntegral (L i) (fun t => T j (t, 1)) = 4 * Real.pi * k :=
    fun i => exists_int_linkingIntegral ((L.contDiff i).of_le (by simp))
      (((T.contDiff_apply j).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
      (L.periodic i) (fun t => T.periodic j t 1) (hne i)
  choose k hk using hint
  have h0 : ∑ i, k i = 0 := by
    have := hsub ⟨hδ, hδle⟩ j
    simp only [← hpar] at this
    rwa [Finset.sum_congr rfl fun i _ => Link.curveLinkingNumber_eq_of_linkingIntegral_eq (hk i)]
      at this
  rw [Finset.sum_congr rfl fun i _ => hk i, ← Finset.mul_sum, ← Int.cast_sum, h0, Int.cast_zero,
    mul_zero]

end Knot.GordonLitherland
