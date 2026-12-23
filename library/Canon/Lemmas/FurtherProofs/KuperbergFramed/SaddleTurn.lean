/-
The combing near the base point of a circle with a fan up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.HalfDiscAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnVector

/-!
# The combing near the base point of a circle with a fan up to homotopy

At the base point of a circle of the diagram the combing of a framing has a zero. If the framing has
a fan up to homotopy, then on either side of the circle the combing turns by half a turn, towards
the circle.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.exists_turn`: the half turns.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A map with an injective derivative takes its value at no other point nearby. -/
theorem eventually_ne_of_injective_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → M} {z : E} (hG : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) G z)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) G z)) : ∀ᶠ x in 𝓝[≠] z, G x ≠ G z := by
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, E) (𝓡 3) G z
  have h1 : HasFDerivAt (fun x => extChartAt (𝓡 3) (G z) (G x)) L z := by
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) (𝓡 3) z G) L (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) z z) := hG.hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ, writtenInExtChartAt,
      extChartAt_model_space_eq_id] at h2
    exact h2
  filter_upwards [h1.eventually_ne (c := extChartAt (𝓡 3) (G z) (G z))
    ((L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)).imp
      fun C hC => hC.2)] with x hx hxz
  exact hx (by rw [hxz])

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- **The velocity of a circle** which runs along the real axis of a map. -/
theorem eventually_frameVelocity_eq {c : Circle → M} {κ : ℂ → M} {φ : ℝ → ℝ}
    (hκ : ∀ᶠ z in 𝓝 0, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) κ z)
    (hκc : ∀ᶠ x : ℝ in 𝓝 0, κ x = c (Circle.exp (φ x))) (hφ : ContDiffAt ℝ ∞ φ 0)
    (hφ1 : 0 < deriv φ 0) : ∀ᶠ x : ℝ in 𝓝 0, ∃ s : ℝ, 0 < s ∧
      ∀ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
        frameVelocity F c (φ x) = s • frameImage F κ 1 x := by
  have hst : HasStrictDerivAt φ (deriv φ 0) 0 := hφ.hasStrictDerivAt (by simp)
  let e : OpenPartialHomeomorph ℝ ℝ :=
    (hst.hasStrictFDerivAt_equiv hφ1.ne').toOpenPartialHomeomorph φ
  have he0 : (0 : ℝ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hφd : ∀ᶠ x in 𝓝 0, HasDerivAt φ (deriv φ x) x ∧ 0 < deriv φ x := by
    have h1 : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ 1 φ x := (hφ.of_le (by simp)).eventually (by simp)
    have h2 : ContinuousAt (deriv φ) 0 := by
      have h3 : ContDiffAt ℝ 0 (fderiv ℝ φ) 0 := hφ.fderiv_right (by simp)
      exact h3.continuousAt.clm_apply continuousAt_const
    filter_upwards [h1, continuousAt_const.eventually_lt h2 hφ1] with x hx hx0
    exact ⟨(hx.differentiableAt (by simp)).hasDerivAt, hx0⟩
  have hof : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [e.open_source.mem_nhds he0, hφd, eventually_eventually_nhds.2 hκc,
    hof.eventually hκ] with x hx hφx hκx hκdx
  refine ⟨(deriv φ x)⁻¹, inv_pos.2 hφx.2, fun F => ?_⟩
  have hxt : φ x ∈ e.target := e.map_source hx
  have hex : e.symm (φ x) = x := e.left_inv hx
  have h1 : HasDerivAt e.symm (deriv φ x)⁻¹ (φ x) :=
    e.hasDerivAt_symm hxt hφx.2.ne' (by rw [hex]; exact hφx.1)
  have h2 : (fun s : ℝ => c (Circle.exp s)) =ᶠ[𝓝 (φ x)] κ ∘ fun s => ((e.symm s : ℝ) : ℂ) := by
    have h3 : Tendsto e.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa only [hex] using (e.continuousAt_symm hxt).tendsto
    filter_upwards [h3.eventually hκx, e.open_target.mem_nhds hxt] with s hs hst
    rw [Function.comp_apply, hs]
    exact congrArg (fun s => c (Circle.exp s)) (e.right_inv hst).symm
  rw [← hex] at hκdx
  have h3 := ((hκdx.hasMFDerivAt.comp (φ x)
    h1.ofReal_comp.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h2).mfderiv
  have h4 : ∀ {p p' : M}, p = p' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F p).symm w = (F p').symm w := by
    rintro p _ rfl w
    rfl
  refine (h4 hκx.self_of_nhds.symm _).trans ?_
  rw [← frameImage_smul]
  have h5 : ∀ {z z' : ℂ}, z = z' → ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z w :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z' w := by
    rintro z _ rfl w
    rfl
  refine congrArg (F (κ x)).symm ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
    h3).trans ((h5 (congrArg Complex.ofReal hex) _).trans
      (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ x) ?_)))
  change (1 : ℝ) • (((deriv φ x)⁻¹ : ℝ) : ℂ) = (deriv φ x)⁻¹ • (1 : ℂ)
  rw [one_smul, Complex.real_smul, mul_one]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The images of the vectors of the plane. -/
theorem frameImage_eq_re_smul_add (κ : ℂ → M) (w z : ℂ) : frameImage F κ w z =
    w.re • frameImage F κ 1 z + w.im • frameImage F κ Complex.I z := by
  let L : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (κ z)).symm.toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z).toLinearMap
  have h1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  change L w = w.re • L 1 + w.im • L Complex.I
  conv_lhs => rw [h1, map_add, map_smul, map_smul]

omit [T2Space M] in
/-- **The orientation of the surface** seen from a framing does not change along a path of framings
which are normal to the surface at the point. -/
theorem orientation_pos_of_path (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {K : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) {κ : ℂ → M}
    (hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 κ 0) (hκh : ∀ᶠ z in 𝓝 0, h (κ z) = 0)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0))
    (hz : ∀ t, IsCombingZero (K t) h (κ 0) ∧ frameGradient (K t) h (κ 0) 0 ≠ 0)
    (h0 : 0 < frameGradient (K 0) h (κ 0) 0 *
      (frameImage (K 0) κ 1 0 1 * frameImage (K 0) κ Complex.I 0 2 -
        frameImage (K 0) κ 1 0 2 * frameImage (K 0) κ Complex.I 0 1)) :
    0 < frameGradient (K 1) h (κ 0) 0 *
      (frameImage (K 1) κ 1 0 1 * frameImage (K 1) κ Complex.I 0 2 -
        frameImage (K 1) κ 1 0 2 * frameImage (K 1) κ Complex.I 0 1) := by
  have hc : ∀ w i, Continuous fun t => frameImage (K t) κ w 0 i := fun w i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_iff_continuousAt.2 fun t =>
      (continuousAt_frameImage_family hF hK hκ w t).comp (f := fun t => (t, (0 : ℂ)))
        (Continuous.prodMk_left (0 : ℂ)).continuousAt)
  have hN : Continuous fun t => frameGradient (K t) h (κ 0) 0 :=
    (continuous_frameGradient_family hh hK 0).comp (Continuous.prodMk_left (κ 0))
  by_contra! h1
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 (hN.mul (((hc 1 1).mul
    (hc Complex.I 2)).sub ((hc 1 2).mul (hc Complex.I 1)))) ⟨h1, h0.le⟩
  have hdet : frameImage (K t) κ 1 0 1 * frameImage (K t) κ Complex.I 0 2 -
      frameImage (K t) κ 1 0 2 * frameImage (K t) κ Complex.I 0 1 = 0 :=
    (mul_eq_zero.1 ht).resolve_left (hz t).2
  have hA : ∀ {w}, frameImage (K t) κ w 0 = 0 → w = 0 := fun {w} hw =>
    hinj (((K t (κ 0)).symm.map_eq_zero_iff.1 hw).trans
      (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0)).symm)
  have hA0 : ∀ w, frameImage (K t) κ w 0 0 = 0 := fun w => by
    have h2 := fderiv_comp_eq_sum (F := K t) (hh.mdifferentiableAt (x := κ 0) (by simp))
      (hκ.mdifferentiableAt (by simp)) w
    have h3 : h ∘ κ =ᶠ[𝓝 0] fun _ => 0 := hκh
    rw [h3.fderiv_eq, Fin.sum_univ_three, (hz t).1.1, (hz t).1.2, mul_zero, mul_zero, add_zero,
      add_zero] at h2
    exact (mul_eq_zero.1 (h2.symm.trans (by simp))).resolve_right (hz t).2
  have h2 : ∀ i k, frameImage (K t) κ Complex.I 0 i * frameImage (K t) κ 1 0 k -
      frameImage (K t) κ 1 0 i * frameImage (K t) κ Complex.I 0 k = 0 := fun i k => by
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hA0] <;> linarith
  have h3 : ∀ i, frameImage (K t) κ 1 0 i = 0 := fun i => by
    have h4 := hA (w := ⟨frameImage (K t) κ Complex.I 0 i, -frameImage (K t) κ 1 0 i⟩) (by
      rw [frameImage_eq_re_smul_add]
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      linarith [h2 i k])
    simpa using congrArg Complex.im h4
  exact one_ne_zero (hA (w := 1) (by ext i; exact h3 i))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near the base point of a circle there are no other points at which the first vector of the
framing may be normal to the surface and point into the handlebody. -/
theorem eventually_notMem_sideZeros (hσ : σ = 1 ∨ σ = -1) (hχ : Continuous χ) {κ : ℂ → M}
    (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ≠ κ 0) (hκ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) κ 0)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0)) :
    ∀ᶠ z in 𝓝[≠] 0, κ z ∉ sideZeros γ χ σ := by
  have h1 : ∀ᶠ z in 𝓝[≠] 0, κ z ∉ χ '' startBall σ := by
    refine (hκ.continuousAt.eventually (((isCompact_closedBall _ _).image
      hχ).isClosed.isOpen_compl.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    rintro ⟨v, hv, hvκ⟩
    exact hoff v (norm_le_one_of_mem_startBall hσ hv) hvκ
  have h2 : ∀ᶠ z in 𝓝[≠] 0, ∀ i, κ z ≠ γ i 1 := eventually_all.2 fun i => by
    by_cases hi : γ i 1 = κ 0
    · rw [hi]
      exact eventually_ne_of_injective_mfderiv hκ hinj
    · exact (hκ.continuousAt.eventually_ne (Ne.symm hi)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with z hz1 hz2
  rintro (⟨i, hi⟩ | hz)
  exacts [hz2 i hi.symm, hz1 hz]

/-- **The half turns of the combing** at the base point of a circle: on either side of the circle
the combing turns towards the circle. -/
theorem HasLooseFan.exists_turn (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : Continuous χ) {j : Fin g}
    (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ≠ γ j 1) {κ : ℂ → M} {φ : ℝ → ℝ}
    (hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ 0) (hκh : ∀ᶠ z in 𝓝 0, h (κ z) = 0)
    (hκγ : ∀ᶠ x : ℝ in 𝓝 0, κ x = γ j (Circle.exp (φ x))) (hφ : ContDiffAt ℝ ∞ φ 0)
    (hφ0 : φ 0 = 0) (hφ1 : 0 < deriv φ 0) {V W : EuclideanSpace ℝ (Fin 3)}
    (hV : F (κ 0) V = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0 (1 : ℂ))
    (hW : F (κ 0) W = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0 Complex.I)
    (hpos : 0 < frameGradient F h (κ 0) 0 * (V 1 * W 2 - V 2 * W 1)) :
    ∃ r > 0, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ a : ℂ → ℝ,
      ContinuousOn a {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ ε * z.im} ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < r → 0 ≤ ε * z.im →
        IsAngle (turnVector F h (κ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z (1 : ℂ))).re
          (turnVector F h (κ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z (1 : ℂ))).im (a z)) ∧
      ∀ x : ℝ, x ∈ Ioo 0 r → |a x| < 1 / 4 ∧ |a (-x) - ε / 2| < 1 / 4 := by
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, rfl, rfl, hp⟩, hΘ⟩ := hF
  have hκ0 : κ 0 = γ j 1 := by simpa [hφ0] using hκγ.self_of_nhds
  have hκ1 : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 κ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hκ.of_le (by simp))
  have hκd : ∀ᶠ z in 𝓝 (0 : ℂ), MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) κ z :=
    hκ1.mono fun z hz => hz.mdifferentiableAt (by simp)
  obtain rfl : V = frameImage (K 0) κ 1 0 := ((K 0 (κ 0)).symm_apply_eq.2 hV.symm).symm
  obtain rfl : W = frameImage (K 0) κ Complex.I 0 := ((K 0 (κ 0)).symm_apply_eq.2 hW.symm).symm
  have hdet := right_ne_zero_of_mul hpos.ne'
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ 0) := by
    refine (injective_iff_map_eq_zero _).2 fun (z : ℂ) hz => ?_
    have h1 : frameImage (K 0) κ z 0 = 0 :=
      (congrArg (K 0 (κ 0)).symm hz).trans (map_zero (K 0 (κ 0)).symm)
    rw [frameImage_eq_re_smul_add] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h2 h3
    apply Complex.ext
    · refine (mul_eq_zero.1 ?_).resolve_right hdet
      linear_combination frameImage (K 0) κ Complex.I 0 2 * h2 -
        frameImage (K 0) κ Complex.I 0 1 * h3
    · refine (mul_eq_zero.1 ?_).resolve_right hdet
      linear_combination frameImage (K 0) κ 1 0 1 * h3 - frameImage (K 0) κ 1 0 2 * h2
  have hN0 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, 0 < σ * frameGradient (K t) h (κ z) 0 := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually (K := (univ : Set unitInterval))
      fun t _ => ?_).mono fun z hz t => hz t (mem_univ t)
    have h1 : ContinuousAt (fun q : ℂ × unitInterval => frameGradient (K q.2) h (κ q.1) 0) (0, t) :=
      (continuous_frameGradient_family hh hK 0).continuousAt.comp
        (f := fun q : ℂ × unitInterval => (q.2, κ q.1)) (continuousAt_snd.prodMk
          (ContinuousAt.comp (x := ((0 : ℂ), t)) (f := Prod.fst) hκ.continuousAt continuousAt_fst))
    exact continuousAt_const.eventually_lt (continuousAt_const.mul h1)
      (hκ0 ▸ ((hp t).2.zero j).2)
  have hnz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ t, ¬IsCombingZero (K t) h (κ z) := by
    filter_upwards [hN0.filter_mono nhdsWithin_le_nhds, hκh.filter_mono nhdsWithin_le_nhds,
      eventually_notMem_sideZeros (γ := γ) hσ hχ (hκ0 ▸ hoff) hκd.self_of_nhds hinj] with
      z hz1 hz2 hz3 t hzt
    exact hz3 ((hp t).2.mem _ hz2 hzt (hz1 t))
  have hT : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ t, combingTurn (K t) h (κ z) (frameImage (K t) κ 1 z) ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), frameImage (K 0) κ 1 z ≠ 0 :=
      (continuousAt_frameImage (hp 0).1 hκ1.self_of_nhds 1).eventually_ne fun h2 =>
        hdet (by simp [h2])
    filter_upwards [hnz, h1.filter_mono nhdsWithin_le_nhds, hκd.filter_mono nhdsWithin_le_nhds,
      (eventually_eventually_nhds.2 hκh).filter_mono nhdsWithin_le_nhds] with z hz1 hz2 hz3 hz4 t
    refine combingTurn_ne_zero (fun h2 => hz2 ?_) ?_ (hz1 t)
    · exact (congrArg (K 0 (κ z)).symm ((K t (κ z)).symm.map_eq_zero_iff.1 h2)).trans
        (map_zero (K 0 (κ z)).symm)
    · rw [← fderiv_comp_eq_sum (hh.mdifferentiableAt (by simp)) hz3]
      have h2 : h ∘ κ =ᶠ[𝓝 z] fun _ => 0 := hz4
      rw [h2.fderiv_eq]
      simp
  have hsign : ∀ᶠ x : ℝ in 𝓝[≠] 0, ∀ t, 0 < x * frameImage (K t) κ 1 x 0 := by
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < x⁻¹ * φ x := by
      have h2 := hasDerivAt_iff_tendsto_slope.1 (hφ.differentiableAt (by simp)).hasDerivAt
      filter_upwards [h2.eventually (lt_mem_nhds hφ1)] with x hx
      simpa [slope, hφ0] using hx
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), |φ x| < δ :=
      hφ.continuousAt.abs.eventually_lt continuousAt_const (by simpa [hφ0] using hδ)
    filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (eventually_frameVelocity_eq hκd hκγ hφ hφ1).filter_mono nhdsWithin_le_nhds] with
      x hx1 hx2 hx0 hx3 t
    obtain ⟨s, hs, hsF⟩ := hx3
    have h3 : frameVelocity (K t) (γ j) (φ x) 0 = s * frameImage (K t) κ 1 x 0 := by
      rw [hsF]
      rfl
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · have h4 : φ x < 0 := by
        by_contra! h5
        exact hx1.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hx.le) h5)
      have h5 := ((hp t).2.leaves j (-φ x) ⟨neg_pos.2 h4, (neg_le_abs _).trans_lt hx2⟩).2
      rw [neg_neg, h3] at h5
      exact mul_pos_of_neg_of_neg hx (neg_of_mul_neg_right h5 hs.le)
    · have h4 : 0 < φ x := pos_of_mul_pos_right hx1 (inv_nonneg.2 hx.le)
      have h5 := ((hp t).2.leaves j (φ x) ⟨h4, (le_abs_self _).trans_lt hx2⟩).1
      rw [h3] at h5
      exact mul_pos hx (pos_of_mul_pos_right h5 hs.le)
  obtain ⟨r₁, hr₁, hz₁⟩ := Metric.eventually_nhds_iff.1
    (hκ1.and (hN0.and (eventually_nhdsWithin_iff.1 hT)))
  obtain ⟨r₂, hr₂, hx₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsign)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ε hε => ?_⟩
  have hu : Tendsto (fun x => Circle.exp (φ x)) (𝓝 0) (𝓝 1) := by
    simpa [hφ0, Function.comp_def] using
      (Circle.exp.continuous.continuousAt.comp hφ.continuousAt).tendsto
  have hr : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (neg_neg_of_pos hx).ne
  have hre : ∀ x : ℝ, x ≠ 0 → |x| < min r₁ r₂ → ∀ t,
      0 < x * (combingTurn (K t) h (κ x) (frameImage (K t) κ 1 x)).re := fun x hx hxr t => by
    have h1 := (hz₁ (y := (x : ℂ)) (by simpa using hxr.trans_le (min_le_left _ _))).2.1 t
    have h2 := hx₂ (y := x) (by simpa using hxr.trans_le (min_le_right _ _)) hx t
    have h3 : 0 < √(∑ i, frameGradient (K t) h (κ x) i ^ 2) :=
      Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨0, Finset.mem_univ _, sq_pos_of_ne_zero (right_ne_zero_of_mul h1.ne')⟩)
    exact (mul_pos h2 h3).trans_eq (mul_assoc _ _ _)
  have hfan := eventually_exists_isAngle_halfArc (hp 1).1 hh hσ hχ hΘ hoff
    (fun i => ((hp 1).2.zero i).1) ((hp 1).2.zero j).2 hκ hκh hκ0 hu hκγ
    (hnz.mono fun z hz => hz 1) ?_ ?_ (orientation_pos_of_path (hp 0).1 hh hK hκ1.self_of_nhds hκh
      hinj (fun t => ?_) hpos) hε
  · obtain ⟨ρ, ⟨b, hb, hbT, hb0, hb1⟩, hρ⟩ :=
      (hfan.and (Ioo_mem_nhdsGT (lt_min hr₁ hr₂))).exists
    refine exists_halfDisc_angle
      (T := fun q => combingTurn (K q.1) h (κ q.2) (frameImage (K q.1) κ 1 q.2)) hε
      (fun t z hz hzr => ?_) (fun t x hx => ⟨?_, ?_⟩) hρ hb hbT hb0 hb1
    · obtain ⟨h1, -, h2⟩ := hz₁ (y := z) (by simpa using hzr.trans_le (min_le_left _ _))
      exact ⟨continuousAt_combingTurn_family (hp 0).1 hK hh h1 1 t, h2 hz t⟩
    · exact pos_of_mul_pos_right (hre x hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2) t) hx.1.le
    · have h1 := hre (-x) (neg_ne_zero.2 hx.1.ne') (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2) t
      by_contra! h2
      exact h1.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hx.1.le) h2)
  · filter_upwards [hsign.filter_mono (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne'),
      self_mem_nhdsWithin] with x hx hx0
    exact pos_of_mul_pos_right (hx 1) (le_of_lt hx0)
  · filter_upwards [hr.eventually hsign, self_mem_nhdsWithin] with x hx hx0
    by_contra! h2
    exact (hx 1).not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_of_lt hx0)) h2)
  · have h1 := (hp t).2.zero j
    rw [← hκ0] at h1
    exact ⟨h1.1, right_ne_zero_of_mul h1.2.ne'⟩

end FurtherProofs.KuperbergFramed
