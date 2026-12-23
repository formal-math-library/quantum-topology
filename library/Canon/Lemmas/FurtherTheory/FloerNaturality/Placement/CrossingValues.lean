/-
Almost every point of a surface is crossed transversally by a disc in the symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.Complex.DiscMoebiusMap
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The points which a disc crosses transversally

A disc in the symmetric product of a surface, smooth inside and with repeated points at finitely
many times only, crosses the divisor of almost every point of the surface transversally: off these
times its points are smooth functions, and by Sard's theorem almost every point is a regular value
of them.  A disc and its translates cross the same divisors transversally.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_isTransverseCrossing_of_isTranslate`: translates.
* `FurtherTheory.FloerNaturality.Placement.volume_badValues`: almost every point.
-/

noncomputable section

open Set Metric Filter Function MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FurtherTheory.FloerNaturality.Placement

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- At each time a translate of a disc has the value of the disc at another time, and it crosses the
divisors transversally which the disc crosses transversally there. -/
theorem exists_isTransverseCrossing_of_isTranslate {X : Type*} [TopologicalSpace X]
    {q : (Fin d → S) → X} {u v : C(closedBall (0 : ℂ) 1, X)} (h : IsTranslate u v) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ∃ ζ' ∈ ball (0 : ℂ) 1, diskExtension v ζ = diskExtension u ζ' ∧ ∀ (w : S) (ε : ℤ),
      IsTransverseCrossing q w u ζ' ε → IsTransverseCrossing q w v ζ ε := by
  obtain ⟨c, hc, h⟩ := h
  set a : ℂ := -(Complex.I * c) with ha
  have ha1 : ‖a‖ < 1 := by simpa [ha] using hc
  have hca : conj a = Complex.I * c := by simp [ha]
  set τ := Complex.discMoebius a 1
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, 1 + Complex.I * c * z ≠ 0 := fun z hz => by
    have := Complex.one_add_conj_mul_mul_ne_zero_of_le ha1 norm_one (mem_closedBall_zero_iff.1 hz)
    rwa [mul_one, hca] at this
  have hτ : ∀ z ∈ closedBall (0 : ℂ) 1, τ z * (1 + Complex.I * c * z) = z - Complex.I * c :=
    fun z hz => by
      show (1 * z + a) / (1 + conj a * 1 * z) * _ = _
      rw [mul_one, hca, div_mul_cancel₀ _ (hden z hz), one_mul, ha, sub_eq_add_neg]
  have hmaps := (Complex.bijOn_discMoebius_ball ha1 norm_one).mapsTo
  have hval : ∀ z ∈ ball (0 : ℂ) 1, diskExtension v z = diskExtension u (τ z) := fun z hz => by
    have hz' := ball_subset_closedBall hz
    have hz'' := ball_subset_closedBall (hmaps hz)
    rw [diskExtension, dif_pos hz', diskExtension, dif_pos hz'']
    exact h ⟨z, hz'⟩ ⟨τ z, hz''⟩ (hτ z hz')
  -- the derivative of the translation
  have hd : HasDerivAt τ (((1 : ℂ) - a * conj a) / (1 + conj a * 1 * ζ) ^ 2) ζ := by
    have hne : 1 + conj a * 1 * ζ ≠ 0 := by
      rw [mul_one, hca]
      exact hden ζ (ball_subset_closedBall hζ)
    have h1 : HasDerivAt (fun z : ℂ => 1 * z + a) 1 ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (1 : ℂ)).add_const a
    have h2 : HasDerivAt (fun z : ℂ => 1 + conj a * 1 * z) (conj a) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (conj a * 1)).const_add (1 : ℂ)
    refine (h1.div h2 hne).congr_deriv (congrArg (· / _) ?_)
    ring
  set D : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ
    (((1 : ℂ) - a * conj a) / (1 + conj a * 1 * ζ) ^ 2)
  have hD : 0 < (D.restrictScalars ℝ).det := by
    refine det_restrictScalars_pos D ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    refine div_ne_zero ?_ (pow_ne_zero 2 (by
      rw [mul_one, hca]
      exact hden ζ (ball_subset_closedBall hζ)))
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    nlinarith [norm_nonneg a]
  refine ⟨τ ζ, hmaps hζ, hval ζ hζ, fun w ε hw => ?_⟩
  obtain ⟨hun, r, L, hr, hrc, hev, hL, hε, hdet⟩ := hw
  have hτc : ContinuousAt τ ζ := hd.continuousAt
  refine ⟨fun p hp => hun p (hp.trans (hval ζ hζ)), r ∘ τ, L.comp (D.restrictScalars ℝ), hr,
    hrc.comp hτc, ?_, ?_, hε, ?_⟩
  · filter_upwards [hτc.eventually hev, isOpen_ball.mem_nhds hζ] with z hz hzb
    obtain ⟨p, hp, hk⟩ := hz
    exact ⟨p, hp.trans (hval z hzb).symm, hk⟩
  · exact hL.comp ζ (hd.hasFDerivAt.restrictScalars ℝ)
  · rw [det_comp_clm, ← mul_assoc]
    exact mul_pos hdet hD

variable [RiemannSurface S] [Nonempty S]

/-- **Almost every point is crossed transversally.**  The coordinates of the points inside a disc of
a chart whose divisors a disc does not cross transversally at some time form a null set. -/
theorem volume_badValues {z : OpenPartialHomeomorph S ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hfin : {ζ ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (diskExtension u ζ)).Nodup}.Finite) :
    volume {a ∈ z.target | ∃ ζ ∈ ball (0 : ℂ) 1,
      z.symm a ∈ SymmetricProductSpace.points (diskExtension u ζ) ∧
      ¬ ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) u ζ ε} = 0 := by
  classical
  set Δ := {ζ ∈ ball (0 : ℂ) 1 | ¬ (SymmetricProductSpace.points (diskExtension u ζ)).Nodup}
  -- the values at the times with repeated points
  set F : Set S := ⋃ ζ ∈ Δ, {x | x ∈ SymmetricProductSpace.points (diskExtension u ζ)}
  have hF : F.Finite := hfin.biUnion fun ζ _ => Multiset.finite_toSet _
  -- the sheets at the other times
  set U := ball (0 : ℂ) 1 \ Δ
  have hU : IsOpen U := isOpen_ball.sdiff hfin.isClosed
  have hsheet : ∀ ζ : U, ∃ (W : Set ℂ) (P : ℂ → Fin d → S), IsOpen W ∧ (ζ : ℂ) ∈ W ∧ W ⊆ U ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => P y k) W) ∧
      ∀ y ∈ W, SymmetricProductSpace.mk (P y) = diskExtension u y ∧ Injective (P y) := fun ζ => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u ζ)
    have hn : (SymmetricProductSpace.points (diskExtension u ζ)).Nodup := by
      by_contra hn
      exact ζ.2.2 ⟨ζ.2.1, hn⟩
    obtain ⟨W, P, hW, hζW, hWU, -, hP, hPm, -, -⟩ := exists_smoothLift hU
      (hsm.mono sdiff_subset) ζ.2 hp (SymmetricProductSpace.nodup_points_mk.1 (hp ▸ hn))
    exact ⟨W, P, hW, hζW, hWU, hP, hPm⟩
  choose W P hW hζW hWU hP hPm using hsheet
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hz := contMDiffOn_of_mem_maximalAtlas hzm
  have hzr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z z.source := fun x hx =>
    ⟨(hz x hx).1, ((hz x hx).2.restrict_scalars ℝ).of_le le_top⟩
  -- the critical values of a sheet
  let crit : U → Fin d → Set ℂ := fun ζ k =>
    {y ∈ W ζ | P ζ y k ∈ z.source ∧ (fderiv ℝ (fun y => z (P ζ y k)) y).det = 0}
  have hnull : ∀ ζ k, volume ((fun y => z (P ζ y k)) '' crit ζ k) = 0 := fun ζ k => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun y => fderiv ℝ (fun y => z (P ζ y k)) y) (fun y hy => ?_) fun y hy => hy.2.2
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => z (P ζ y k)) y :=
      (hzr.contMDiffAt (z.open_source.mem_nhds hy.2.1)).comp y
        ((hP ζ k).contMDiffAt ((hW ζ).mem_nhds hy.1))
    exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hTc : Countable T := hT.to_subtype
  refine measure_mono_null (t := z '' F ∪ ⋃ ζ : T, ⋃ k, (fun y => z (P ζ y k)) '' crit ζ k) ?_
    (measure_union_null ((hF.image z).measure_zero volume) (measure_iUnion_null fun ζ =>
      measure_iUnion_null fun k => hnull ζ k))
  rintro a ⟨hat, ζ, hζ, hmem, hbad⟩
  by_cases hΔ : ζ ∈ Δ
  · exact Or.inl ⟨z.symm a, mem_biUnion hΔ hmem, z.right_inv hat⟩
  · right
    have hζU : ζ ∈ ⋃ i ∈ T, W i := hTU ▸ mem_iUnion.2 ⟨⟨ζ, hζ, hΔ⟩, hζW ⟨ζ, hζ, hΔ⟩⟩
    obtain ⟨i, hi, hζi⟩ := mem_iUnion₂.1 hζU
    obtain ⟨hmk, hinj⟩ := hPm i ζ hζi
    obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 (hmk ▸ hmem)
    refine mem_iUnion.2 ⟨⟨i, hi⟩, mem_iUnion.2 ⟨k, ζ, ⟨hζi, ?_, ?_⟩, ?_⟩⟩
    · rw [hk]
      exact z.map_target hat
    · by_contra hdet
      refine hbad ?_
      have hks : P i ζ k ∈ z.source := hk ▸ z.map_target hat
      have hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => P i y k) ζ :=
        (hP i k).contMDiffAt ((hW i).mem_nhds hζi)
      have hrd := hr.mdifferentiableAt (by simp)
      set φ := chartAt ℂ (z.symm a)
      have hφ : P i ζ k ∈ φ.source := hk ▸ mem_chart_source ℂ _
      have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (P i ζ k) :=
        mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hφ
      have hdφ : (fderiv ℝ (fun y => φ (P i y k)) ζ).det ≠ 0 := by
        have h1 := det_mfderiv_comp (g := z) (f := fun y => P i y k) (x := ζ)
          ((hzr.contMDiffAt (z.open_source.mem_nhds hks)).mdifferentiableAt (by simp)) hrd
        have h2 := det_mfderiv_comp (g := φ) (f := fun y => P i y k) (x := ζ) hφd hrd
        rw [mfderiv_eq_fderiv] at h1 h2
        refine fun h0 => hdet (h1.trans (mul_eq_zero_of_right _ ?_))
        exact (mul_eq_zero.1 (h2.symm.trans h0)).resolve_left (det_mfderiv_chartAt_pos hφ).ne'
      have hL : HasFDerivAt (fun y => φ (P i y k)) (fderiv ℝ (fun y => φ (P i y k)) ζ) ζ :=
        (hφd.comp ζ hrd).differentiableAt.hasFDerivAt
      have hcross : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → 0 < ε * (fderiv ℝ (fun y => φ (P i y k)) ζ).det →
          IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) u ζ ε := fun ε hε hpos =>
        ⟨fun p hp => by
          obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff (P i ζ) p).1 (hmk.trans hp.symm)
          refine ⟨π.symm k, by simpa using hk, fun j hj => ?_⟩
          rw [Equiv.eq_symm_apply]
          exact hinj (hj.trans hk.symm),
          fun y => P i y k, _, hk, hr.continuousAt, by
            filter_upwards [(hW i).mem_nhds hζi] with y hy
            exact ⟨P i y, (hPm i y hy).1, k, rfl⟩, hL, hε, hpos⟩
      rcases lt_or_gt_of_ne hdφ with h | h
      · exact ⟨-1, hcross (-1) (Or.inr rfl) (by push_cast; linarith)⟩
      · exact ⟨1, hcross 1 (Or.inl rfl) (by push_cast; linarith)⟩
    · show z (P i ζ k) = a
      rw [hk, z.right_inv hat]

end FurtherTheory.FloerNaturality.Placement

end
