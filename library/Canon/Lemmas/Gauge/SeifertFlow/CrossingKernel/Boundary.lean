/-
The bounds of invariant readings of smooth forms at the cusps.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Core
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Invariant

/-!
# Readings of smooth forms at the cusps

An entry of a smooth function on the manifold that turns with the integer `k` along the fibre is
bounded at the cusps. So are, in the cone metric, the two parts of the horizontal entry of a smooth
one-form that turns with `k`.

## Main results

* `Gauge.SeifertFlow.isBigO_sliceEntry_function`: functions.
* `Gauge.SeifertFlow.isBigO_sliceEntry_form`: forms.
-/

open Set Metric Function Filter Topology Asymptotics Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
  {n n' : Fin 3 → Fin 2 → ℤ} {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The entries depend continuously on the frames. -/
theorem continuousAt_frameEntry {X : Type*} [TopologicalSpace X]
    {K K' : X → Matrix (Fin 2) (Fin 2) ℂ} {x : X} (hK : ContinuousAt K x)
    (hK' : ContinuousAt K' x) (i j : Fin 2) :
    ContinuousAt (fun y => frameEntry (K y) (K' y) i j) x := by
  exact continuousAt_const.clm_comp
    ((((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip.continuous.continuousAt).comp
      hK').clm_comp
      ((((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).continuous.continuousAt).comp
        hK.star).clm_comp continuousAt_const))

/-- The pull-back of a smooth form to a solid torus is continuous. -/
theorem continuous_pullback_torus {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (m : Fin 3) :
    Continuous (show ℝ × ℂ → (ℝ × ℂ) [⋀^Fin k]→L[ℝ] W from
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus m) η) :=
  ((Manifold.isSmoothForm_self_iff _).1 (hη.pullback (B.contMDiff_torus m))).continuous

/-- The turning phases along a core cancel. -/
private theorem exp_cancel (c : ℤ) (t : ℝ) :
    Complex.exp ((c * t : ℝ) * Complex.I) * Complex.exp (-(c * t : ℝ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  ring

include hβ in
/-- **The entry of a function is bounded at the cusps.** -/
theorem isBigO_sliceEntry_function (hG : IsPantsFrame α β a b n G)
    (hG' : IsPantsFrame α β a b n' G') {i j : Fin 2} {k : ℤ} (m : Fin 3)
    (H : valuedForms (𝓡 3) M MatrixValues 0) {S : ℂ → ℂ}
    (hH : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      frameEntry (G p) (G' p) i j (chartFunction B H.1 p) =
        Complex.exp (-(k * p.1 : ℝ) * Complex.I) * S p.2) :
    (fun ξ => ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * S (cusp m ξ)) =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  obtain ⟨r, hr, hr2, K, K', hK, hK', hKK⟩ := exists_core_frames hG hG' hβ m
  have hU : (univ : Set ℝ) ×ˢ ball (0 : ℂ) r ∈ 𝓝 ((0 : ℝ), (0 : ℂ)) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_self hr⟩
  let h : ℝ × ℂ → MatrixValues := fun p =>
    (show (ℝ × ℂ) [⋀^Fin 0]→L[ℝ] MatrixValues from
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus m) H.1 p) ![]
  let T : ℝ × ℂ → ℂ := fun p => Complex.exp (((k * a m : ℤ) * p.1 : ℝ) * Complex.I) *
    frameEntry (K p) (K' p) i j (h p)
  refine isBigO_section (b := b m) (n := entryLine α n n' k i j m) (T := T) (hβ m) ?_ ?_
  · have he : Continuous fun p : ℝ × ℂ =>
        Complex.exp (((k * a m : ℤ) * p.1 : ℝ) * Complex.I) := by fun_prop
    have hh : ContinuousAt h ((0 : ℝ), (0 : ℂ)) :=
      ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) MatrixValues ![]).continuous.comp
        (continuous_pullback_torus B H.2 m)).continuousAt
    exact he.continuousAt.mul ((continuousAt_frameEntry (hK.continuousOn.continuousAt hU)
      (hK'.continuousOn.continuousAt hU) i j).clm_apply hh)
  · filter_upwards [hU] with p hp hp0
    have hlt : ‖p.2‖ < r := mem_ball_zero_iff.1 hp.2
    obtain ⟨u, θ, D, -, hw, hz, hx, -, -, -⟩ := exists_core_chart B hβ m hp0 (hlt.trans_le hr2)
    obtain ⟨-, -, hX⟩ := hKK p u θ hw hlt
    have hval : h p = chartFunction B H.1
        ((α m : ℝ) * θ + (a m : ℝ) * p.1, cusp m (coreCoordinate (β m) (b m) p)) := by
      have key : ∀ z y : M, z = y →
          (H.1 z : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] MatrixValues) ![] =
            (H.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] MatrixValues) ![] := by
        rintro z _ rfl
        rfl
      refine Eq.trans (congrArg (H.1 (B.torus m p)) (funext fun l => l.elim0)) (key _ _ hx)
    change Complex.exp _ * frameEntry (K p) (K' p) i j (h p) = _
    rw [hX k i j (h p), hval, hH _ hz, entryLine]
    have e1 := exp_cancel (k * a m) p.1
    have e2 := exp_cancel k ((α m : ℝ) * θ + (a m : ℝ) * p.1)
    simp only []
    linear_combination (coreFrame (n m i - n' m j + k * α m) p.2 *
      S (cusp m (coreCoordinate (β m) (b m) p))) *
      ((Complex.exp ((k * ((α m : ℝ) * θ + (a m : ℝ) * p.1) : ℝ) * Complex.I) *
        Complex.exp (-(k * ((α m : ℝ) * θ + (a m : ℝ) * p.1) : ℝ) * Complex.I)) * e1 + e2)

include hβ in
/-- **The horizontal entries of a form are bounded at the cusps in the cone metric.** -/
theorem isBigO_sliceEntry_form (hG : IsPantsFrame α β a b n G)
    (hG' : IsPantsFrame α β a b n' G') {i j : Fin 2} {k : ℤ} (m : Fin 3)
    (η : valuedForms (𝓡 3) M MatrixValues 1) {U V : ℂ → ℂ}
    (hU : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      frameEntry (G p) (G' p) i j (chartLift B η.1 1 p) =
        Complex.exp (-(k * p.1 : ℝ) * Complex.I) * U p.2)
    (hV : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      frameEntry (G p) (G' p) i j (chartLift B η.1 Complex.I p) =
        Complex.exp (-(k * p.1 : ℝ) * Complex.I) * V p.2) :
    ((fun ξ => ((‖ξ‖ ^ ((coneExponent β m : ℝ) / β m) : ℝ) : ℂ) *
        (U (cusp m ξ) + -Complex.I * V (cusp m ξ))) =O[𝓝[≠] 0] fun _ => (1 : ℂ)) ∧
      (fun ξ => ((‖ξ‖ ^ ((coneExponent β m : ℝ) / β m) : ℝ) : ℂ) *
        (U (cusp m ξ) + Complex.I * V (cusp m ξ))) =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  obtain ⟨r, hr, hr2, K, K', hK, hK', hKK⟩ := exists_core_frames hG hG' hβ m
  have hU' : (univ : Set ℝ) ×ˢ ball (0 : ℂ) r ∈ 𝓝 ((0 : ℝ), (0 : ℂ)) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_self hr⟩
  -- the vertical vector of the torus and the projection along it
  let v₀ : ℝ × ℂ → ℝ × ℂ := fun p => (-(β m : ℝ), (b m : ℂ) * Complex.I * p.2)
  let P : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℝ × ℂ) := fun p =>
    ContinuousLinearMap.id ℝ (ℝ × ℂ) - (coreForm β m).smulRight (v₀ p)
  let L : ℝ × ℂ → (ℝ × ℂ →L[ℝ] MatrixValues) := fun p =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := MatrixValues)
      (0 : Fin 1)).symm (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus m) η.1 p)
  let T : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℂ) := fun p =>
    (Complex.exp (((k * a m : ℤ) * p.1 : ℝ) * Complex.I)) •
      ((frameEntry (K p) (K' p) i j).comp ((L p).comp (P p)))
  have hT : ContinuousAt T ((0 : ℝ), (0 : ℂ)) := by
    have he : Continuous fun p : ℝ × ℂ =>
        Complex.exp (((k * a m : ℤ) * p.1 : ℝ) * Complex.I) := by fun_prop
    have hL : ContinuousAt L ((0 : ℝ), (0 : ℂ)) :=
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := MatrixValues)
        (0 : Fin 1)).symm.continuous.comp (continuous_pullback_torus B η.2 m)).continuousAt
    have hP : Continuous P := continuous_const.sub
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) (ℝ × ℂ) (coreForm β m)).continuous.comp
        (by fun_prop : Continuous v₀))
    exact he.continuousAt.smul ((continuousAt_frameEntry (hK.continuousOn.continuousAt hU')
      (hK'.continuousOn.continuousAt hU') i j).clm_comp (hL.clm_comp hP.continuousAt))
  have key : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℂ)), p.2 ≠ 0 →
      T p = coreFrame (entryLine α n n' k i j m) p.2 •
        ((1 / 2 * (U (cusp m (coreCoordinate (β m) (b m) p)) +
            -Complex.I * V (cusp m (coreCoordinate (β m) (b m) p)))) •
            fderiv ℝ (fun y => cusp m (coreCoordinate (β m) (b m) y)) p +
          (1 / 2 * (U (cusp m (coreCoordinate (β m) (b m) p)) +
            Complex.I * V (cusp m (coreCoordinate (β m) (b m) p)))) •
            Complex.conjCLE.toContinuousLinearMap.comp
              (fderiv ℝ (fun y => cusp m (coreCoordinate (β m) (b m) y)) p)) := by
    filter_upwards [hU'] with p hp hp0
    have hlt : ‖p.2‖ < r := mem_ball_zero_iff.1 hp.2
    obtain ⟨u, θ, D, -, hw, hz, hx, hd, hD2, hf⟩ :=
      exists_core_chart B hβ m hp0 (hlt.trans_le hr2)
    obtain ⟨-, -, hX⟩ := hKK p u θ hw hlt
    set q : ℝ × ℂ := ((α m : ℝ) * θ + (a m : ℝ) * p.1, cusp m (coreCoordinate (β m) (b m) p))
      with hq
    refine ContinuousLinearMap.ext fun v => ?_
    have hv₀ : fderiv ℝ (fun y => cusp m (coreCoordinate (β m) (b m) y)) p (v₀ p) = 0 := by
      have h0 : coreCoordinate (β m) (b m) p ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ (by simpa using hp0)) (Complex.exp_ne_zero _)
      have h : HasFDerivAt (fun y => cusp m (coreCoordinate (β m) (b m) y)) _ p :=
        (Manifold3.SeifertBlocks.hasDerivAt_cusp h0 m).comp_hasFDerivAt p
          (hasFDerivAt_coreCoordinate (β m) (b m) hp0)
      rw [h.fderiv]
      have hc : (starRingEnd ℂ) p.2 ≠ 0 := by simpa using hp0
      simp [v₀]
      field_simp
      simp
    have hcf : coreForm β m (v₀ p) = 1 := by
      have : (β m : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ m).ne'
      simp [v₀, coreForm, this]
    -- the horizontal part of the value
    set w := P p v with hwdef
    have hw2 : (D w).2 = fderiv ℝ (fun y => cusp m (coreCoordinate (β m) (b m) y)) p v := by
      rw [hD2, hwdef]
      simp [P, map_sub, hv₀]
    have hw1 : (D w).1 + connectionForm α β q.2 (D w).2 = 0 := by
      have h := congrArg (fun F : ℝ × ℂ →L[ℝ] ℝ => F w) hf
      simp only [ContinuousLinearMap.comp_apply, chartForm, _root_.add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h
      refine h.trans ?_
      simp [hwdef, P, map_sub, hcf]
    have hLw : L p w = chartValue B η.1 (D w) q := by
      have hkey : ∀ z y : M, z = y → ∀ e : Fin 1 → EuclideanSpace ℝ (Fin 3),
          (η.1 z : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] MatrixValues) e =
            (η.1 y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] MatrixValues) e := by
        rintro z _ rfl e
        rfl
      refine Eq.trans ?_ ((hkey _ _ hx
        (fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus m) p w)).trans
        (congrArg (η.1 (B.chart q)) (funext fun l => ?_)))
      · exact congrArg (η.1 (B.torus m p)) (funext fun l => by fin_cases l; rfl)
      · fin_cases l
        exact hd w
    obtain ⟨Λ, hΛ⟩ := exists_chartValue_eq (B := B) η.1 q
    have hlin : chartValue B η.1 (D w) q =
        (D w).2.re • chartLift B η.1 1 q + (D w).2.im • chartLift B η.1 Complex.I q := by
      have e1 : (((1 : ℝ), (0 : ℂ)) : ℝ × ℂ) = ((1 : ℝ), 0) := rfl
      have hζ : D w = (-connectionForm α β q.2 (D w).2) • ((1 : ℝ), (0 : ℂ)) +
          ((D w).2.re • ((0 : ℝ), (1 : ℂ)) + (D w).2.im • ((0 : ℝ), Complex.I)) :=
        Prod.ext (by simp; linarith) (by simp [Complex.re_add_im])
      have hc : connectionForm α β q.2 (D w).2 = (D w).2.re * connectionForm α β q.2 1 +
          (D w).2.im * connectionForm α β q.2 Complex.I := by
        conv_lhs => rw [show (D w).2 = (D w).2.re • (1 : ℂ) + (D w).2.im • Complex.I by
          simp [Complex.re_add_im]]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      conv_lhs => rw [hΛ, hζ]
      simp only [chartLift, hΛ, map_add, map_smul, hc]
      module
    change Complex.exp _ * frameEntry (K p) (K' p) i j (L p w) = _
    rw [hX k i j (L p w), hLw, hlin, map_add, map_smul, map_smul, hU q hz, hV q hz, hw2]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.real_smul, entryLine]
    generalize fderiv ℝ (fun y => cusp m (coreCoordinate (β m) (b m) y)) p v = ζ
    have e1 := exp_cancel (k * a m) p.1
    have e2 := exp_cancel k q.1
    have hz1 : (ζ.re : ℂ) = (ζ + (starRingEnd ℂ) ζ) / 2 := by simp [Complex.add_conj]
    have hz2 : (ζ.im : ℂ) = -Complex.I * (ζ - (starRingEnd ℂ) ζ) / 2 := by
      rw [Complex.sub_conj]
      push_cast
      linear_combination (ζ.im : ℂ) * Complex.I_mul_I
    rw [hz1, hz2]
    linear_combination (coreFrame (n m i - n' m j + k * α m) p.2 *
      ((ζ + (starRingEnd ℂ) ζ) / 2 * U q.2 +
        -Complex.I * (ζ - (starRingEnd ℂ) ζ) / 2 * V q.2)) *
      ((Complex.exp ((k * q.1 : ℝ) * Complex.I) * Complex.exp (-(k * q.1 : ℝ) * Complex.I)) * e1 +
        e2)
  obtain ⟨h1, h2⟩ := isBigO_form hβ (q := fun z => 1 / 2 * (U z + -Complex.I * V z))
    (q' := fun z => 1 / 2 * (U z + Complex.I * V z)) hT key
  exact ⟨(h1.const_mul_left 2).congr_left fun ξ => by ring,
    (h2.const_mul_left 2).congr_left fun ξ => by ring⟩

end Gauge.SeifertFlow

end
