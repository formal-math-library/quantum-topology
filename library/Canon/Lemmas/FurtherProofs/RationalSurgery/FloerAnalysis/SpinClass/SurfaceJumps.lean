/-
Jumps on a Riemann surface read in the bands of a lower flow.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandTwist
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SurfaceSign
import Mathlib.Analysis.Calculus.Darboux

/-!
# Jumps read in bands

Let a Riemann surface be embedded onto the level of a lower flow and a regular curve of it onto
one of the circles.  The angle of the curve is then a regular function of the angle of the band.
The jump of a function across the curve, from the right to the left, is its jump from the lower
to the upper half of the band times the sign of that function, the orientation of the band and
the side of the field at the surface.

## Main results

* `FloerAnalysis.SpinClass.crossCount_comp`: passages under a change of angle.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_surface_angle`: the change of angle and the
  jumps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function ComplexConjugate PoleDegree HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- A monotone change of angle of degree `ρ` multiplies the passages by `ρ`. -/
theorem crossCount_comp {Φ : ℝ → ℝ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hper : ∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π))
    (hmono : StrictMono fun t => (ρ : ℝ) * Φ t) {θ a b : ℝ} (ha : ¬IsAngle a θ)
    (hb : ¬IsAngle b θ) : crossCount (Φ θ) (Φ a) (Φ b) = ρ * crossCount θ a b := by
  have key : ∀ a, ¬IsAngle a θ → ⌊(Φ a - Φ θ) / (2 * π)⌋ =
      ρ * ⌊(a - θ) / (2 * π)⌋ + (ρ - 1) / 2 := by
    intro a ha
    have hne : ∀ n : ℤ, (a - θ) / (2 * π) ≠ n := fun n e => ha ⟨-n, by
      rw [div_eq_iff (by positivity)] at e
      push_cast
      linarith⟩
    set m := ⌊(a - θ) / (2 * π)⌋
    have h1 : θ + m * (2 * π) < a := by
      have h := lt_of_le_of_ne (Int.floor_le _) (hne m).symm
      rw [lt_div_iff₀ Real.two_pi_pos] at h
      linarith
    have h2 : a < θ + ((m + 1 : ℤ) : ℝ) * (2 * π) := by
      have h := Int.lt_floor_add_one ((a - θ) / (2 * π))
      rw [div_lt_iff₀ Real.two_pi_pos] at h
      push_cast
      linarith
    have l1 := hmono h1
    have l2 := hmono h2
    simp only [hper] at l1 l2
    rcases hρ with rfl | rfl
    · norm_num
      rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      push_cast at l1 l2
      constructor <;> linarith
    · norm_num
      rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      push_cast at l1 l2 ⊢
      constructor <;> linarith
  simp only [crossCount, key a ha, key b hb]
  ring

namespace LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
  (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a composition in a frame, read at an equal point of the middle space. -/
private theorem apply_mfderiv_comp {T : ℂ → M} {E : ℝ × ℂ → M} {Z : ℂ → ℝ × ℂ}
    {DZ : ℂ →L[ℝ] ℝ × ℂ} {Y₀ : ℝ × ℂ} (hT : T = E ∘ Z)
    (hE : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) E (Z 0)) (hZ : HasFDerivAt Z DZ 0) (hY : Z 0 = Y₀)
    (v : ℂ) : L (T 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) T 0 v) =
      L (E Y₀) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) E Y₀ (DZ v)) := by
  subst hT hY
  rw [(hE.hasMFDerivAt.comp 0 hZ.hasMFDerivAt).mfderiv]
  rfl

include hι hemb hdι hrange hLc hLi

/-- **The band at a point of the surface.**  The chart map of the band at a point of a circle,
read in the chart of the surface there, and the carried velocity of the angle. -/
theorem exists_band_reading (i : Fin g) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u) (θ : ℝ) {p : S}
    (hp : ι p = B.param i (0, θ)) :
    ∃ (G : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), G 0 = chartAt ℂ p p ∧ HasFDerivAt G A 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), G z ∈ (chartAt ℂ p).target ∧
        ι ((chartAt ℂ p).symm (G z)) = B.param i (z.re, θ + z.im)) ∧
      (conj (A 1) * A Complex.I).im * ((τ : ℝ) * B.o i) < 0 ∧
      chartVel ι L (chartAt ℂ p) (chartAt ℂ p p) (A Complex.I) =
        F.levelVector i L (sideLoop (B.R i) 0 θ) (sideVel (B.R i) θ) := by
  set T : ℂ → M := fun z => B.param i (z.re, θ + z.im) with hT
  set Z : ℂ → ℝ × ℂ := fun z => sideLoop (B.R i) z.re (θ + z.im) with hZ
  have hs : ((0 : ℝ), θ) ∈ B.strip i :=
    ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
  have hm := B.sideLoop_mem i hs
  have hZ0 : Z 0 = sideLoop (B.R i) 0 θ := by simp [hZ]
  have hTe : T = (fun Y => F.exitMap i (axes Y)) ∘ Z :=
    funext fun z => (F.exitMap_sideLoop i (B.R i) z.re (θ + z.im)).symm
  have hEd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y)) (Z 0) := by
    rw [hZ0]
    exact (((F.contMDiffAt_exitMap i hm.1 hm.2).comp (sideLoop (B.R i) 0 θ)
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
  set u : ℂ := (B.R i : ℂ) * Complex.exp (θ * Complex.I) * Complex.I with hu
  set DZ : ℂ →L[ℝ] ℝ × ℂ := Complex.reCLM.prod (Complex.imCLM.smulRight u) with hDZ
  have hZd : HasFDerivAt Z DZ 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (B.R i : ℂ) * Complex.exp (((θ + t : ℝ) : ℂ) * Complex.I))
        u 0 := by
      have h :=
        (((((hasDerivAt_id (0 : ℝ)).const_add θ).ofReal_comp).mul_const Complex.I).cexp).const_mul
        (B.R i : ℂ)
      refine h.congr_deriv ?_
      simp [hu, mul_assoc]
    refine (Complex.reCLM.hasFDerivAt.prodMk
      (HasFDerivAt.comp (f := fun z : ℂ => z.im) (0 : ℂ) (g := fun t : ℝ =>
        (B.R i : ℂ) * Complex.exp (((θ + t : ℝ) : ℂ) * Complex.I))
        (by rw [Complex.zero_im]; exact h2.hasFDerivAt) Complex.imCLM.hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hDZ]
  have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) T 0 :=
    hTe ▸ hEd.comp 0 hZd.hasMFDerivAt.mdifferentiableAt
  have hT0 : T 0 = B.param i (0, θ) := by simp [hT]
  have hr : ∀ᶠ z in 𝓝 (0 : ℂ), T z ∈ range ι := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (show -B.ε i < (0 : ℂ).re by simpa using B.ε_pos i)
        (show (0 : ℂ).re < B.ε i by simpa using B.ε_pos i))] with z hz
    rw [hrange]
    exact F.exit_mem_level (B.crossing i _ _ (abs_le.2 hz))
  obtain ⟨G, A, hG0, hA, hGT, hvel⟩ :=
    exists_chart_reading (L := L) hι hemb hdι hTd (hT0.trans hp.symm) hr
  suffices h : _ ∧ _ from ⟨G, A, hG0, hA, hGT, h⟩
  set φ := chartAt ℂ p
  set u₀ := φ p
  set K : ℂ →ₗ[ℝ] ℝ × ℂ := (L (ι (φ.symm u₀))).comp
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) u₀).toLinearMap
  have hK : ∀ v, K v = chartVel ι L φ u₀ v := fun v => rfl
  have hlv : ∀ v, chartVel ι L φ u₀ (A v) =
      F.levelVector i L (sideLoop (B.R i) 0 θ) (DZ v) := fun v => by
    rw [← hvel v, F.levelVector_eq i L hm.1 hm.2]
    exact apply_mfderiv_comp hTe hEd hZd hZ0 v
  obtain ⟨d, hd, htr⟩ := F.exists_triple_levelVector i L hLc hLi hm.1 hm.2
    (B.det_pos i _ (by simpa [sideLoop] using (B.ε_pos i).le)
      (by simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos (B.isRadius i).1]))
  have hN : ∀ q, q = ι (φ.symm u₀) → L q (w q) = L (ι (φ.symm u₀)) (w (ι (φ.symm u₀))) := by
    rintro q rfl
    rfl
  have hq : F.exitMap i (axes (sideLoop (B.R i) 0 θ)) = ι (φ.symm u₀) := by
    rw [F.exitMap_sideLoop, φ.left_inv (mem_chart_source ℂ p), hp]
    rfl
  have h1 := htr (DZ 1) (DZ Complex.I)
  rw [hN _ hq, ← hlv, ← hlv, ← hK, ← hK, triple_change, hK, hK] at h1
  have hval : triple (saddleField (sideLoop (B.R i) 0 θ)) (DZ 1) (DZ Complex.I) = -(B.R i ^ 2) := by
    simp [triple, saddleField, sideLoop, hDZ, hu, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hval] at h1
  change (conj (A 1) * A Complex.I).im * surfaceTriple ι L w φ u₀ = d * -(B.R i ^ 2) at h1
  have hS := hsign p u₀ (mem_chart_target ℂ p)
  have hτ2 : (τ : ℝ) * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  set X := (conj (A 1) * A Complex.I).im
  set Sv := surfaceTriple ι L w φ u₀
  have hoR : 0 < (B.o i : ℝ) * d * B.R i ^ 2 := mul_pos hd (pow_pos (B.isRadius i).1 2)
  have e : X * ((τ : ℝ) * B.o i) * ((τ : ℝ) * Sv) = -((B.o i : ℝ) * d * B.R i ^ 2) := by
    linear_combination (B.o i : ℝ) * h1 + (B.o i : ℝ) * X * Sv * hτ2
  refine ⟨?_, (hlv Complex.I).trans (congrArg _ ?_)⟩
  · by_contra hle
    nlinarith [mul_nonneg (not_lt.1 hle) hS.le]
  · simp [hDZ, hu, sideVel]

/-- **The change of angle and the jumps.** -/
theorem exists_surface_angle (i : Fin g) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Circle → S} (hinj : Injective a)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => a (Circle.exp φ))
    (hv : ∀ s, HeegaardFloer.velocity a s ≠ 0) (hcirc : range (fun s => ι (a s)) = F.circle i) :
    ∃ (Φ : ℝ → ℝ) (ρ : ℤ), (ρ = 1 ∨ ρ = -1) ∧ Surjective Φ ∧
      (∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π)) ∧
      StrictMono (fun t => (ρ : ℝ) * Φ t) ∧
      (∀ θ, ι (a (Circle.exp (Φ θ))) = B.param i (0, θ)) ∧
      ∀ (θ : ℝ) (f : S → ℤ) (n : ℤ) [Nonempty S],
        (∀ᶠ y in 𝓝 (a (Circle.exp (Φ θ))), y ∉ range a → ∀ᶠ z in 𝓝 y, f z = f y) →
        HasJump f a (Φ θ) n →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), f (invFun ι (B.param i (δ, θ))) -
          f (invFun ι (B.param i (-δ, θ))) = τ * ρ * B.o i * n := by
  have : T2Space S := hemb.t2Space
  have hac : Continuous a := by
    have h : Continuous fun φ : ℝ => a (Circle.exp φ) := hc.continuous
    exact (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective).continuous_iff.2 h
  have hja : Topology.IsClosedEmbedding fun s => ι (a s) :=
    (hemb.continuous.comp hac).isClosedEmbedding (hemb.injective.comp hinj)
  have h0 : ∀ θ : ℝ, ((0 : ℝ), θ) ∈ B.strip i := fun θ =>
    ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
  have hC : IsCompact (F.circle i) := hcirc ▸ isCompact_range (hemb.continuous.comp hac)
  have hne : (F.circle i).Nonempty := hcirc ▸ range_nonempty _
  have hmem : ∀ θ, B.param i (0, θ) ∈ range fun s => ι (a s) := fun θ => by
    rw [hcirc]
    exact (mem_circle_iff (B.isRadius i) hC hne).2 ⟨θ, rfl⟩
  choose κ hκ using hmem
  have hκc : Continuous κ := by
    refine hja.toIsEmbedding.continuous_iff.2 ?_
    rw [show (fun s => ι (a s)) ∘ κ = fun θ => B.param i (0, θ) from funext hκ]
    exact (B.continuousOn_param i).comp_continuous (by fun_prop) h0
  obtain ⟨l, hlc, hle⟩ := CircleLog.exists_continuous_log (fun θ : ℝ => (κ θ : ℂ))
    (continuous_subtype_val.comp hκc) fun θ => Circle.coe_ne_zero _
  set Φ : ℝ → ℝ := fun θ => (l θ).im
  have hΦc : Continuous Φ := Complex.continuous_im.comp hlc
  have hΦe : ∀ θ, Circle.exp (Φ θ) = κ θ := fun θ => Circle.ext (by
    have h : Complex.exp (l θ) = (κ θ : ℂ) := hle θ
    have hre : (l θ).re = 0 := by
      have := congrArg norm h
      rw [Complex.norm_exp, Circle.norm_coe, Real.exp_eq_one_iff] at this
      exact this
    rw [Circle.coe_exp, ← h]
    congr 1
    exact Complex.ext (by simp [hre]) (by simp [Φ]))
  have hΦa : ∀ θ, ι (a (Circle.exp (Φ θ))) = B.param i (0, θ) := fun θ => by
    rw [hΦe]
    exact hκ θ
  -- the derivative
  have hder : ∀ θ, ∃ (r : ℝ) (G : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ),
      HasDerivAt Φ r θ ∧ G 0 = chartAt ℂ (a (Circle.exp (Φ θ))) (a (Circle.exp (Φ θ))) ∧
      HasFDerivAt G A 0 ∧ (∀ᶠ z in 𝓝 (0 : ℂ), G z ∈ (chartAt ℂ (a (Circle.exp (Φ θ)))).target ∧
        ι ((chartAt ℂ (a (Circle.exp (Φ θ)))).symm (G z)) = B.param i (z.re, θ + z.im)) ∧
      0 < r * (τ : ℝ) * B.o i *
        (conj (coordVelocity a (a (Circle.exp (Φ θ))) (Circle.exp (Φ θ))) * A 1).im := by
    intro θ
    set p := a (Circle.exp (Φ θ)) with hp
    obtain ⟨G, A, hG0, hA, hGT, hX, -⟩ :=
      B.exists_band_reading hι hemb hdι hrange hLc hLi i hτ hsign θ (p := p) (hΦa θ)
    set φ := chartAt ℂ p
    set v := coordVelocity a p (Circle.exp (Φ θ))
    set γ : ℝ → ℂ := fun t => φ (a (Circle.exp t))
    have hps : a (Circle.exp (Φ θ)) ∈ φ.source := mem_chart_source ℂ p
    have hγd : HasDerivAt γ v (Φ θ) := hasDerivAt_coordVelocity hc hps
    have hγs : ContDiffAt ℝ 1 γ (Φ θ) := by
      have := HeegaardFloer.SmoothEmbedding.isManifold_real S
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (Φ θ) ?_ hc.contMDiffAt)
      exact ((contMDiffOn_chart (n := ∞) (x := p)).contMDiffAt
        (φ.open_source.mem_nhds hps)).of_le (by simp)
    have hv0 : v ≠ 0 := coordVelocity_ne_zero (hv _) hps
    set ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ) v⁻¹) with hℓ
    have hℓv : ℓ v = 1 := by simp [hℓ, inv_mul_cancel₀ hv0]
    have hstrict : HasStrictDerivAt (fun t => ℓ (γ t)) 1 (Φ θ) := by
      have h := ℓ.hasStrictFDerivAt.comp_hasStrictDerivAt (Φ θ) (hγs.hasStrictDerivAt one_ne_zero)
      rwa [hγd.deriv, hℓv] at h
    have hline : HasDerivAt (fun y : ℝ => G (y * Complex.I)) (A Complex.I) 0 :=
      hA.comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I) (by simp)
    have hGΦ : ∀ᶠ y : ℝ in 𝓝 0, G (y * Complex.I) = γ (Φ (θ + y)) := by
      have hc' : ContinuousAt (fun y : ℝ => (y : ℂ) * Complex.I) 0 := by fun_prop
      rw [ContinuousAt, Complex.ofReal_zero, zero_mul] at hc'
      filter_upwards [hc'.eventually hGT] with y hy
      have e : φ.symm (G (y * Complex.I)) = a (Circle.exp (Φ (θ + y))) :=
        hemb.injective (by rw [hy.2, hΦa]; simp)
      show _ = φ (a (Circle.exp (Φ (θ + y))))
      rw [← e, φ.right_inv hy.1]
    set inv := hstrict.localInverse _ _ _ one_ne_zero
    have hΦd : HasDerivAt (fun y : ℝ => Φ (θ + y)) (ℓ (A Complex.I)) 0 := by
      have h1 : HasDerivAt (fun y : ℝ => inv (ℓ (G (y * Complex.I)))) (ℓ (A Complex.I)) 0 := by
        have hi : HasDerivAt inv (1 : ℝ)⁻¹ (ℓ (γ (Φ θ))) :=
          (hstrict.to_localInverse one_ne_zero).hasDerivAt
        simpa [Function.comp_def] using hi.comp_of_eq (0 : ℝ) (ℓ.hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hline)
          (by simp [hG0, γ, hp])
      refine h1.congr_of_eventuallyEq ?_
      have hcont : Tendsto (fun y : ℝ => Φ (θ + y)) (𝓝 0) (𝓝 (Φ θ)) := by
        have h := (hΦc.comp (continuous_const_add θ)).tendsto 0
        simp only [comp_apply, add_zero] at h
        exact h
      filter_upwards [hcont.eventually (hstrict.eventually_left_inverse one_ne_zero), hGΦ]
        with y hy hy'
      rw [hy']
      exact hy.symm
    set r := ℓ (A Complex.I)
    have hΦr : HasDerivAt Φ r θ := by
      have h := HasDerivAt.comp_sub_const θ θ (f := fun y => Φ (θ + y)) (by simpa using hΦd)
      simpa using h
    have hAI : A Complex.I = r • v := by
      refine hline.unique ((hγd.scomp_of_eq (0 : ℝ) hΦd (by simp)).congr_of_eventuallyEq ?_)
      exact hGΦ
    refine ⟨r, G, A, hΦr, hG0, hA, hGT, ?_⟩
    have e : (conj (A 1) * A Complex.I).im = -(r * (conj v * A 1).im) := by
      rw [hAI]
      simp [Complex.mul_im]
      ring
    rw [e] at hX
    linarith
  choose r G A hΦd hG0 hA hGT hpos using hder
  have hr : ∀ θ, r θ ≠ 0 := fun θ e => by simpa [e] using hpos θ
  have hderiv : ∀ θ, deriv Φ θ = r θ := fun θ => (hΦd θ).deriv
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧ ∀ θ, 0 < (ρ : ℝ) * r θ := by
    rcases _root_.hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := univ) convex_univ
      (fun θ _ => (hΦd θ).hasDerivWithinAt) (m := 0) (fun θ _ => hr θ) with h | h
    · exact ⟨-1, Or.inr rfl, fun θ => by have := h θ (mem_univ _); push_cast; linarith⟩
    · exact ⟨1, Or.inl rfl, fun θ => by simpa using h θ (mem_univ _)⟩
  have hmono : StrictMono fun t => (ρ : ℝ) * Φ t :=
    strictMono_of_deriv_pos fun t => by
      rw [((hΦd t).const_mul (ρ : ℝ)).deriv]
      exact hρr t
  have hper1 : ∀ θ, Φ (θ + 2 * π) = Φ θ + ρ * (2 * π) := by
    intro θ
    have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Φ (θ + 2 * π) = Φ θ + m * (2 * π) :=
      Circle.exp_eq_exp.1 (hinj (hemb.injective (by
        rw [hΦa, hΦa]
        simpa using B.param_add_int i 0 θ (1 : ℤ))))
    have hlt := hmono (show θ < θ + 2 * π by linarith [Real.two_pi_pos])
    simp only [hm] at hlt
    have hm1 : 1 ≤ ρ * m := by
      by_contra h
      have : ((ρ * m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : ρ * m ≤ 0)
      push_cast at this
      nlinarith [Real.two_pi_pos]
    rcases hm1.eq_or_lt with h | h
    · have h' : (ρ : ℝ) * m = 1 := by exact_mod_cast h.symm
      rw [hm, show (m : ℝ) = ρ by linear_combination (ρ : ℝ) * h' - (m : ℝ) * hρ2]
    exfalso
    have h2 : (2 : ℝ) ≤ (ρ : ℝ) * m := by exact_mod_cast (by omega : 2 ≤ ρ * m)
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Ioo
      (show θ ≤ θ + 2 * π by linarith [Real.two_pi_pos])
      ((continuous_const.mul hΦc : Continuous fun t => (ρ : ℝ) * Φ t).continuousOn)
      (show (ρ : ℝ) * Φ θ + 2 * π ∈ Ioo ((ρ : ℝ) * Φ θ) ((ρ : ℝ) * Φ (θ + 2 * π)) by
        rw [hm]
        constructor <;> nlinarith [Real.two_pi_pos])
    have hΦt : Φ t = Φ θ + ρ * (2 * π) := by
      simp only [Pi.mul_apply] at ht
      linear_combination (ρ : ℝ) * ht + (Φ θ - Φ t) * hρ2
    have hpt : B.param i (0, t) = B.param i (0, θ) := by
      rw [← hΦa t, ← hΦa θ, hΦt, show (ρ : ℝ) * (2 * π) = ρ * (2 * π) from rfl,
        Circle.exp_eq_exp.2 ⟨ρ, rfl⟩]
    obtain ⟨-, k, hk⟩ := B.eq_of_param i (h0 θ) (h0 t) hpt.symm
    simp only at hk
    rw [hk] at ht1 ht2
    have hk1 : (0 : ℝ) < k := by nlinarith [Real.two_pi_pos]
    have hk2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    norm_cast at hk1 hk2
    omega
  have hper : ∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π) := by
    intro θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = θ + (n : ℤ) * (2 * π) + 2 * π by
        push_cast; ring, hper1, ih]
      push_cast; ring
    | pred n ih =>
      have h := hper1 (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
      rw [show θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ +
        ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, ih] at h
      push_cast at h ⊢
      linarith
  refine ⟨Φ, ρ, hρ, fun y => ?_, hper, hmono, hΦa, fun θ f n _ hf hj => ?_⟩
  · set K : ℤ := ⌊(y - Φ 0) / (2 * π)⌋
    have hA : ∀ k : ℤ, Φ ((ρ * k : ℤ) * (2 * π)) = Φ 0 + k * (2 * π) := fun k => by
      have h := hper 0 (ρ * k)
      rw [zero_add] at h
      rw [h]
      rcases hρ with rfl | rfl <;> push_cast <;> ring
    have hlo := Int.floor_le ((y - Φ 0) / (2 * π))
    have hhi := Int.lt_floor_add_one ((y - Φ 0) / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at hlo
    rw [div_lt_iff₀ Real.two_pi_pos] at hhi
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (hΦc.continuousOn (s := uIcc
      (((ρ * K : ℤ) : ℝ) * (2 * π)) (((ρ * (K + 1) : ℤ) : ℝ) * (2 * π))))
      (show y ∈ uIcc (Φ _) (Φ _) by
        rw [hA, hA]
        exact mem_uIcc_of_le (by linarith) (by push_cast; linarith))
    exact ⟨t, ht⟩
  set p := a (Circle.exp (Φ θ))
  set φ := chartAt ℂ p
  obtain ⟨n', -, hn'⟩ := exists_eventually_hasJump hinj hc hv (x₀ := p)
    (mem_chart_source ℂ p) hf
  obtain ⟨hj', hpath⟩ := hn'.self_of_nhds
  obtain rfl := hj.unique hj'
  set σ : ℝ → S := fun ε => φ.symm (G θ ε)
  have hre : ContinuousAt (fun ε : ℝ => (ε : ℂ)) 0 := by fun_prop
  have hG0' : ∀ᶠ ε : ℝ in 𝓝 0, G θ ε ∈ φ.target ∧ ι (σ ε) = B.param i (ε, θ) := by
    rw [ContinuousAt, Complex.ofReal_zero] at hre
    filter_upwards [hre.eventually (hGT θ)] with ε hε
    exact ⟨hε.1, by simpa [σ] using hε.2⟩
  have hσ0 : σ 0 = p := by
    show φ.symm (G θ ((0 : ℝ) : ℂ)) = p
    rw [Complex.ofReal_zero, hG0, φ.left_inv (mem_chart_source ℂ p)]
  have hGd : HasDerivAt (fun ε : ℝ => G θ ε) (A θ 1) 0 :=
    (hA θ).comp_hasDerivAt_of_eq (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (by simp)
  have hσd : HasDerivAt (fun ε => φ (σ ε)) (A θ 1) 0 :=
    hGd.congr_of_eventuallyEq (hG0'.mono fun ε hε => φ.right_inv hε.1)
  have hσc : ContinuousAt σ 0 :=
    (φ.continuousAt_symm (by rw [Complex.ofReal_zero, hG0]; exact mem_chart_target ℂ p)).comp
      (f := fun ε : ℝ => G θ ε) (x := 0) hGd.continuousAt
  have hval : ∀ᶠ ε in 𝓝[>] (0 : ℝ), invFun ι (B.param i (ε, θ)) = σ ε ∧
      invFun ι (B.param i (-ε, θ)) = σ (-ε) := by
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    filter_upwards [nhdsWithin_le_nhds hG0', nhdsWithin_le_nhds (hneg.eventually hG0')] with ε h h'
    rw [← h.2, ← h'.2]
    exact ⟨leftInverse_invFun hemb.injective _, leftInverse_invFun hemb.injective _⟩
  set X := (conj (coordVelocity a p (Circle.exp (Φ θ))) * A θ 1).im
  have hsX : 0 < (ρ : ℝ) * τ * B.o i * X := by
    have h := mul_pos (hpos θ) (mul_pos (hρr θ) (mul_pos (hρr θ) (hρr θ)))
    have hρ2 : (ρ : ℝ) * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
    have h' : 0 < ((ρ : ℝ) * τ * B.o i * X) * (r θ) ^ 4 := by
      refine h.trans_eq ?_
      linear_combination (r θ) ^ 4 * (τ : ℝ) * (B.o i) * X * (ρ : ℝ) * hρ2
    exact pos_of_mul_pos_left h' (by positivity)
  obtain ⟨hp1, hp2⟩ := hpath σ hσ0 hσc (A θ 1) hσd
  obtain ⟨s, hs, hse⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ τ * ρ * B.o i = s :=
    ⟨_, by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;>
      rcases B.o_eq i with e | e <;> simp [e], rfl⟩
  have hsR : (ρ : ℝ) * τ * B.o i = s := by rw [← hse]; push_cast; ring
  rw [hse]
  rw [hsR] at hsX
  rcases hs with rfl | rfl <;> push_cast at hsX
  · filter_upwards [hval, hp1 (by linarith)] with ε hε h'
    rw [hε.1, hε.2, h', one_mul]
  · filter_upwards [hval, hp2 (by linarith)] with ε hε h'
    rw [hε.1, hε.2, h', neg_one_mul]

end LowerFlow.Bands

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
