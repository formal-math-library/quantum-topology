/-
Linear equations far out on the ends of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndSystem
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.EitherSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.VariableCoefficients

/-!
# Linear equations on the ends of a punctured surface

A punctured surface is cut far out on an end into itself and the cylinder.  There the operator of a
linear equation `dk(Y) + i dk(iY) = B (k, dk)` almost splits into an operator on the surface and the
operator `∂/∂s + i ∂/∂t + b` on the cylinder, if `b` is close to the equation on the end.

## Main definitions

* `FarFloer.Taubes.SurfaceEnds.pieces W k r`: functions are cut far out on an end.
* `FarFloer.Taubes.SurfaceEnds.read W L`: operators, read in the frame.

## Main result

* `FarFloer.Taubes.SurfaceEnds.isSplit_read`: **the operator splits**.
-/

universe u

open Complex EmbeddedContact MeasureTheory Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (lateTime lateTime_of_ge neckLeft_eq_zero)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}

namespace SurfaceEnds

theorem sign_mul_self (k : v.punctures) : ((σ k.1 : ℤ) : ℝ) * (σ k.1 : ℤ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self (σ k.1)

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y} {R₀ : ℝ} (W : SurfaceEnds hY R₀)

/-- The operator `L`, read in the frame. -/
def read (L : SobolevField hY →L[ℝ] SquareField hY) :
    (MetricBundle.trivial W.metric ℂ).jets →L[ℝ] Lp ℂ 2 W.metric.volume :=
  W.squares.toContinuousLinearMap ∘L L ∘L W.jets.symm.toContinuousLinearMap

/-- The coefficients of the operator with the term `B`, read in the frame. -/
private def coefficients (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (z : surface v) :
    ℂ × (PiLp 2 fun _ : Fin 2 => ℂ) →L[ℝ] ℂ :=
  (symbolMap ![.id ℝ ℂ, mulI]).comp (.snd ℝ _ _) -
    W.turn z • (B z).comp ((ContinuousLinearMap.id ℝ ℂ).prodMap (W.derivs z))

theorem ae_metric {P : surface v → Prop} :
    (∀ᵐ z ∂W.metric.volume, P z) ↔ ∀ᵐ z ∂(surfaceMetric hY).volume, P z := by
  rw [W.volume_eq]

variable {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

private theorem hasCoefficients_read (hB : IsBoundedTerm v B) :
    MetricBundle.HasCoefficients (W.read (termOperator hY hB)) (W.coefficients B) := fun J => by
  set K := W.jets.symm J
  have hK : W.jets K = J := W.jets.apply_symm_apply J
  have h1 : W.squares ((MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0
      K) = (MetricBundle.trivial W.metric ℂ).diracOperator ![.id ℝ ℂ, mulI] 0 J := by
    rw [W.squares_diracOperator, hK]
  have h2 := (termOperator_eq_iff hB).1 (rfl : termOperator hY hB K = _)
  have h3 := ae_diracOperator_eq hY K
  have h4 := W.squares_apply ((MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator
    ![.id ℝ ℂ, mulI] 0 K)
  have h5 := W.weakJet_eq K
  rw [h1] at h4
  rw [hK] at h5
  filter_upwards [W.ae_metric.2 h2, W.ae_metric.2 h3, h4, h5,
    W.squares_apply (termOperator hY hB K),
    MetricBundle.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) J] with z k2 k3 k4 k5 k6 k7
  have k8 : W.coefficients B z ((MetricBundle.trivial W.metric ℂ).jetValue J z,
      (MetricBundle.trivial W.metric ℂ).jetGradient J z) =
        symbolMap ![.id ℝ ℂ, mulI] ((MetricBundle.trivial W.metric ℂ).jetGradient J z) -
          W.turn z * B z (weakJet hY K z) := by
    rw [k5]
    rfl
  rw [k8, symbolMap_apply, ← k7, k4, k3, k2]
  refine k6.trans ?_
  ring

private theorem hasCoefficients_periodicMap {b : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (hb : MemLp (onCylinder b) ∞ circleMetric.cylinder.volume) :
    MetricBundle.HasCoefficients (periodicMap b) fun p => (symbolMap ![.id ℝ ℂ, mulI]).comp
      (.snd ℝ _ _) + (onCylinder b p).comp (.fst ℝ _ _) := fun K => by
  filter_upwards [coeFn_periodicMap hb K,
    MetricBundle.coeFn_diracOperator_zero (γ := ![.id ℝ ℂ, mulI]) K] with p h1 h2
  rw [h1, h2, ← symbolMap_apply]
  rfl

section Ends

variable (k : v.punctures)

/-- The points of an end in the chart. -/
theorem mem_source_chartAt {p : ℝ × Circle} (hp : 0 < σ k.1 * p.1) :
    (W.map k p : v.Domain) ∈ (chartAt ℂ k.1).source ∧
      ∃ n : ℤ, endCoordinate v k.1 (σ k.1) (W.map k p) =
        ⟨p.1 + σ k.1 * R₀, arg p.2 / (2 * Real.pi) - n⟩ := by
  obtain ⟨s, c⟩ := p
  obtain ⟨t, ht, h1⟩ : ∃ t, arg c / (2 * Real.pi) = t ∧ Circle.exp (2 * Real.pi * t) = c :=
    ⟨_, rfl, by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  dsimp only at hp ⊢
  rw [ht]
  have h2 := W.map_apply k s t hp
  rw [h1] at h2
  have h3 := W.mem_target k (s + (σ k.1 : ℤ) * R₀ + t * I) (by
    have h3 : (s + (σ k.1 : ℤ) * R₀ + t * I : ℂ).re = s + (σ k.1 : ℤ) * R₀ := by simp
    rw [h3, mul_add, ← mul_assoc, sign_mul_self, one_mul]
    exact lt_add_of_pos_left _ hp)
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h3
  refine ⟨?_, n, ?_⟩
  · rw [h2, endMap_eq]
    exact (chartAt ℂ k.1).map_target h3
  · rw [h2, hn]
    apply Complex.ext <;> simp

/-- The point of an end with a given coordinate. -/
theorem map_endCoordinate {z : surface v} (hz : (z : v.Domain) ∈ (chartAt ℂ k.1).source)
    (h : R₀ < σ k.1 * (endCoordinate v k.1 (σ k.1) z).re) :
    0 < σ k.1 * ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * R₀) ∧
      W.map k ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * R₀,
        Circle.exp (2 * Real.pi * (endCoordinate v k.1 (σ k.1) z).im)) = z := by
  set ζ := endCoordinate v k.1 (σ k.1) z with hζ
  have h1 : 0 < σ k.1 * (ζ.re - σ k.1 * R₀) := by
    rw [mul_sub, ← mul_assoc, sign_mul_self, one_mul]
    exact sub_pos.2 h
  refine ⟨h1, Subtype.ext ((W.map_apply k _ _ h1).trans ?_)⟩
  have h2 : ((ζ.re - σ k.1 * R₀ : ℝ) : ℂ) + (σ k.1 : ℤ) * R₀ + ζ.im * I = ζ := by
    apply Complex.ext <;> simp
  rw [h2, hζ]
  exact endMap_endCoordinate _ hz fun h => z.2 (h ▸ k.2)

private theorem norm_symbolMap_le (P : PiLp 2 fun _ : Fin 2 => ℂ) :
    ‖symbolMap ![.id ℝ ℂ, mulI] P‖ ≤ 2 * ‖P‖ := by
  have h1 (i : Fin 2) := PiLp.norm_apply_le P i
  have h2 : ‖mulI (P 1)‖ = ‖P 1‖ := by
    change ‖I * P 1‖ = _
    rw [norm_mul, norm_I, one_mul]
  rw [symbolMap_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ((add_le_add (h1 0) (h2.trans_le (h1 1))).trans_eq ?_)
  ring

private theorem norm_coefficients_le (h : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (z : surface v) (P : PiLp 2 fun _ : Fin 2 => ℂ) : ‖W.coefficients B z (0, P)‖ ≤ 3 * ‖P‖ := by
  have h1 : W.coefficients B z (0, P) = symbolMap ![.id ℝ ℂ, mulI] P -
      W.turn z * B z (0, W.derivs z P) := rfl
  have h2 : ‖W.turn z * B z (0, W.derivs z P)‖ ≤ 1 / 4 * ‖P‖ := by
    rw [norm_mul, W.norm_turn, one_mul]
    exact (h z z.2 _).trans (mul_le_mul_of_nonneg_left (W.norm_derivs_apply_le z P) (by norm_num))
  rw [h1]
  linarith [norm_sub_le (symbolMap ![.id ℝ ℂ, mulI] P) (W.turn z * B z (0, W.derivs z P)),
    norm_symbolMap_le P, norm_nonneg P]

private theorem norm_prodMap_derivs_le (z : surface v) (q : ℂ × PiLp 2 fun _ : Fin 2 => ℂ) :
    ‖(ContinuousLinearMap.id ℝ ℂ).prodMap (W.derivs z) q‖ ≤ ‖q‖ :=
  max_le_max le_rfl (W.norm_derivs_apply_le z q.2)

private theorem norm_coefficients_sub_le {z : surface v} {ε : ℝ} (h : ‖B' z - B z‖ ≤ ε) :
    ‖W.coefficients B' z - W.coefficients B z‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h) fun q => ?_
  have h1 : (W.coefficients B' z - W.coefficients B z) q =
      -(W.turn z * (B' z - B z) ((ContinuousLinearMap.id ℝ ℂ).prodMap (W.derivs z) q)) := by
    rw [sub_apply, sub_apply, mul_sub, neg_sub]
    exact sub_sub_sub_cancel_left _ _ _
  rw [h1, norm_neg, norm_mul, W.norm_turn, one_mul]
  exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans
    (mul_le_mul_of_nonneg_left (W.norm_prodMap_derivs_le z q) ((norm_nonneg _).trans h))

/-- The time far out on an end. -/
theorem lateTimeOn_eq {z : surface v} (hz : (z : v.Domain) ∈ (chartAt ℂ k.1).source)
    (h : R₀ + 3 ≤ σ k.1 * (endCoordinate v k.1 (σ k.1) z).re) :
    lateTimeOn W.time (fun k => circularEnd (σ k.1) (W.mem_source k) (W.isIdentification k)) {k} z =
      σ k.1 * (endCoordinate v k.1 (σ k.1) z).re - (R₀ + 3) := by
  obtain ⟨h1, h2⟩ := W.map_endCoordinate k hz (by linarith)
  have h3 := W.isEndSystem.lateTimeOn_map (S := {k}) rfl ((W.mem_source k
    ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * R₀,
      Circle.exp (2 * Real.pi * (endCoordinate v k.1 (σ k.1) z).im))).2 h1)
  have h4 : (σ k.1 : ℤ) * ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * R₀) =
      σ k.1 * (endCoordinate v k.1 (σ k.1) z).re - R₀ := by
    rw [mul_sub, ← mul_assoc, sign_mul_self, one_mul]
  refine ((congrArg _ h2.symm).trans h3).trans ?_
  change lateTime ((σ k.1 : ℤ) * ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * R₀) - 1) = _
  rw [h4, lateTime_of_ge (by linarith)]
  ring

end Ends

variable [CompactSpace v.Domain] (k : v.punctures)

/-- Functions are cut far out on the end `k`. -/
def pieces (r : Ioi (0 : ℝ)) :
    Pieces (MetricBundle.trivial W.metric ℂ).jets (Lp ℂ 2 W.metric.volume)
      ((MetricBundle.trivial W.metric ℂ).jets × CylinderSobolev)
      (Lp ℂ 2 W.metric.volume × CylinderSquare) :=
  W.isEndSystem.pieces k ℂ isIdentification_cylinder (W.isIdentification k).trivial r

/-- **The operator of a linear equation splits** far out on an end. -/
theorem isSplit_read (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') {b : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (hb : MemLp (onCylinder b) ∞ circleMetric.cylinder.volume)
    (hbp : ∀ s t, b (s, t + 1) = b (s, t))
    (h : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (h' : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖B' z (0, P)‖ ≤ 1 / 4 * ‖P‖) (r : Ioi (0 : ℝ)) {ε : ℝ}
    (hε : 0 ≤ ε) (h1 : ∀ z ∈ v.interior, (z ∈ (chartAt ℂ k.1).source →
      σ k.1 * (endCoordinate v k.1 (σ k.1) z).re < R₀ + 3 + 3 / 2 * r) → ‖B' z - B z‖ ≤ ε)
    (h2 : ∀ z ∈ (chartAt ℂ k.1).source, z ≠ k →
      R₀ + 3 + r / 2 < σ k.1 * (endCoordinate v k.1 (σ k.1) z).re → ∀ q,
        ‖endTurn v k.1 (σ k.1) (l k.1) z * B z q + b ((endCoordinate v k.1 (σ k.1) z).re -
          σ k.1 * (R₀ + 2 * r + 3), (endCoordinate v k.1 (σ k.1) z).im) q.1‖ ≤ ε * ‖q‖) :
    (W.pieces k r).IsSplit (W.read (termOperator hY hB))
      ((W.read (termOperator hY hB')).prodMap (periodicMap b))
        (2 * (3 * (neckSlope / r) + 2 * ε)) := by
  have hr : (0 : ℝ) < r := r.2
  have h0 : 0 ≤ 3 * (neckSlope / r) + 2 * ε := by
    have := neckSlope_nonneg
    positivity
  refine LongNeck.isSplit (X := W.isEndSystem.neck k r.2) ?_ ?_ h0
  · refine MetricFrame.IsSharedCutoff.intertwines_of_hasCoefficients _ _ (W.hasCoefficients_read hB)
      (W.hasCoefficients_read hB') zero_le_three (fun z _ P => ⟨W.norm_coefficients_le h _ P,
        W.norm_coefficients_le h' _ P⟩) hε fun z hz h3 => ?_
    refine W.norm_coefficients_sub_le (h1 z z.2 fun hz' => ?_)
    by_contra! h4
    refine h3 (neckLeft_eq_zero ?_)
    rw [W.lateTimeOn_eq k hz' (by linarith), le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  · refine MetricFrame.IsSharedCutoff.intertwines_of_hasCoefficients _ _ (W.hasCoefficients_read hB)
      (hasCoefficients_periodicMap hb) zero_le_three (fun z _ P => ⟨W.norm_coefficients_le h _ P,
        ?_⟩) hε fun p hp h3 => ?_
    · have h3 : ‖symbolMap ![.id ℝ ℂ, mulI] P‖ ≤ 3 * ‖P‖ := by
        linarith [norm_symbolMap_le P, norm_nonneg P]
      simpa using h3
    · have hs : -(σ k.1 * p.1) < 3 / 2 * r := by
        by_contra! h4
        refine h3 (neckLeft_eq_zero ?_)
        rw [le_sub_iff_add_le, le_div_iff₀ hr]
        change _ ≤ -((σ k.1 : ℤ) : ℝ) * p.1
        linarith
      have h4 : σ k.1 * (p.1 + σ k.1 * (2 * r + 3)) = σ k.1 * p.1 + (2 * r + 3) := by
        rw [mul_add, ← mul_assoc, sign_mul_self, one_mul]
      have h5 : 0 < σ k.1 * (p.1 + σ k.1 * (2 * r + 3)) := by linarith
      obtain ⟨h6, n, h7⟩ := W.mem_source_chartAt k (p := (p.1 + σ k.1 * (2 * r + 3), p.2)) h5
      have h8 := W.turn_eq k _ ((W.map k).map_source
        ((W.mem_source k (p.1 + σ k.1 * (2 * r + 3), p.2)).2 h5))
      change ‖_ - W.coefficients B (W.map k (p.1 + σ k.1 * (2 * r + 3), p.2))‖ ≤ ε
      generalize W.map k (p.1 + σ k.1 * (2 * r + 3), p.2) = z at h6 h7 h8 ⊢
      have h9 : σ k.1 * (endCoordinate v k.1 (σ k.1) z).re = σ k.1 * p.1 + (2 * r + 3) + R₀ := by
        rw [h7, ← h4]
        dsimp only
        rw [mul_add, ← mul_assoc _ _ R₀, sign_mul_self, one_mul]
      have h10 : b ((endCoordinate v k.1 (σ k.1) z).re - σ k.1 * (R₀ + 2 * r + 3),
          (endCoordinate v k.1 (σ k.1) z).im) = onCylinder b p := by
        have h10 : Function.Periodic (fun t => b (p.1, t)) 1 := hbp p.1
        rw [h7]
        refine Eq.trans ?_ (h10.sub_int_mul_eq n)
        congr 2
        · ring
        · simp
      refine ContinuousLinearMap.opNorm_le_bound _ hε fun q => ?_
      have h11 := h2 z h6 (fun h => z.2 (h ▸ k.2)) (by linarith)
        ((ContinuousLinearMap.id ℝ ℂ).prodMap (W.derivs z) q)
      rw [h10, ← h8] at h11
      refine (congrArg norm ?_).trans_le (h11.trans
        (mul_le_mul_of_nonneg_left (W.norm_prodMap_derivs_le z q) hε))
      have h12 : W.coefficients B z q = symbolMap ![.id ℝ ℂ, mulI] q.2 -
        W.turn z * B z ((ContinuousLinearMap.id ℝ ℂ).prodMap (W.derivs z) q) := rfl
      rw [sub_apply, add_apply, h12]
      exact (add_sub_sub_cancel _ _ _).trans (add_comm _ _)

end SurfaceEnds

end FarFloer.Taubes
