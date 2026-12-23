/-
The holonomy round the tubes at small connections, to second order.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebValue
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Datum

/-!
# The tubes at small connections

On the twisted bundle the holonomy of a small connection `s b` round a circle of a tube is a half
turn times the solution of the transport equation over the space.  So its trace is `-1` to first
order, and its second-order term is the square of the integral of the first coordinate of `b`.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.exists_abs_eval_tube_le`: the cylinder function of a tube
  at small connections, to second order.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open InstantonFloer.Admissible.TorusModel hiding bundle
open GaugeAnalysis.TwistedTorus
open Manifold.FlatTorus (proj)
open CylinderExamples (traceFun traceFun_eq densityBump density_eq_zero)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-! ### Iterated integrals -/

section Series

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {Y : Type*}

/-- The iterated integrals of a family of paths. -/
def iterated (f : Y → ℝ → 𝔸) : ℕ → Y → ℝ → 𝔸
  | 0 => fun _ _ => 1
  | m + 1 => fun y t => ∫ u in (0 : ℝ)..t, f y u * iterated f m y u

variable [TopologicalSpace Y] {f : Y → ℝ → 𝔸} (hf : Continuous fun p : Y × ℝ => f p.1 p.2)
include hf

/-- Iterated integrals of a continuous family are continuous. -/
theorem continuous_iterated (m : ℕ) : Continuous fun p : Y × ℝ => iterated f m p.1 p.2 := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : Y × ℝ) u => f p.1 u * iterated f m p.1 u) (a₀ := 0) ?_ continuous_snd
    exact (hf.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (ih.comp (continuous_fst.fst.prodMk continuous_snd))

/-- The derivative of an iterated integral. -/
theorem hasDerivAt_iterated [CompleteSpace 𝔸] (m : ℕ) (y : Y) (t : ℝ) :
    HasDerivAt (iterated f (m + 1) y) (f y t * iterated f m y t) t := by
  have hc : Continuous fun u => f y u * iterated f m y u :=
    (hf.comp (by fun_prop : Continuous fun u : ℝ => (y, u))).mul
      ((continuous_iterated hf m).comp (by fun_prop : Continuous fun u : ℝ => (y, u)))
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The derivative of an iterated integral of a multiple of the family. -/
theorem hasDerivAt_pow_smul_iterated [CompleteSpace 𝔸] (s : ℝ) (m : ℕ) (y : Y) (t : ℝ) :
    HasDerivAt (fun t => s ^ (m + 1) • iterated f (m + 1) y t)
      (s • f y t * s ^ m • iterated f m y t) t :=
  ((hasDerivAt_iterated hf m y t).const_smul (s ^ (m + 1))).congr_deriv (by
    rw [smul_mul_smul_comm, pow_succ'])

/-- The derivative of a linear function of an iterated integral. -/
theorem hasDerivAt_apply_iterated [CompleteSpace 𝔸] (L : 𝔸 →L[ℝ] ℝ) (m : ℕ) (y : Y) (t : ℝ) :
    HasDerivAt (fun t => L (iterated f (m + 1) y t)) (L (f y t * iterated f m y t)) t :=
  L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_iterated hf m y t)

/-- The bound of the iterated integrals. -/
theorem norm_iterated_le [CompleteSpace 𝔸] {y : Y} {R K : ℝ} (hK : ∀ t ∈ Icc (-R) R, ‖f y t‖ ≤ K)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    ‖iterated f m y t‖ ≤ ‖(1 : 𝔸)‖ * (K * |t|) ^ m / m.factorial :=
  LinearEquationLine.norm_expansion_le (F := fun m => iterated f m y)
    (hf.comp (Continuous.prodMk_right y)) (fun _ => rfl) (fun _ => intervalIntegral.integral_same)
    (fun m => hasDerivAt_iterated hf m y) hK m t ht

/-- A linear map that is minus the identity on the family is so on its integrals. -/
theorem map_iterated_one [CompleteSpace 𝔸] (L : 𝔸 →L[ℝ] 𝔸) {y : Y} (h : ∀ t, L (f y t) = -f y t)
    (t : ℝ) : L (iterated f 1 y t) = -iterated f 1 y t := by
  have hc : Continuous (f y) := hf.comp (by fun_prop : Continuous fun u : ℝ => (y, u))
  simp only [iterated, mul_one]
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp only [h, intervalIntegral.integral_neg]

omit hf [TopologicalSpace Y] in
/-- A combination of conjugates is the conjugate of the combination. -/
theorem mul_neg_sum_mul {ι : Type*} [Fintype ι] {T : 𝔸} {v w : ι → 𝔸}
    (h : ∀ i, w i * T = T * v i) (c : ι → ℝ) (U : 𝔸) :
    T * ((-∑ i, c i • v i) * U) = (-∑ i, c i • w i) * (T * U) := by
  rw [← mul_assoc, ← mul_assoc, mul_neg, neg_mul, neg_mul, neg_mul, Finset.mul_sum,
    Finset.sum_mul _ _ T]
  simp only [smul_mul_assoc, mul_smul_comm, h]

end Series

/-- A power series with summable coefficients is its part of degree two up to the third power. -/
theorem abs_sub_le_of_hasSum {a u : ℕ → ℝ} {g : ℝ} (hu : Summable u) (ha : ∀ m, |a m| ≤ u m)
    {s : ℝ} (hs : |s| ≤ 1) (h : HasSum (fun m => s ^ m * a m) g) :
    |g - (a 0 + s * a 1 + s ^ 2 * a 2)| ≤ (∑' m, u (m + 3)) * |s| ^ 3 := by
  have h3 : HasSum (fun m => s ^ (m + 3) * a (m + 3)) (g - (a 0 + s * a 1 + s ^ 2 * a 2)) := by
    have := (hasSum_nat_add_iff' (f := fun m => s ^ m * a m) 3).2 h
    simpa [Finset.sum_range_succ] using this
  refine h3.norm_le_of_bounded (((summable_nat_add_iff 3).2 hu).hasSum.mul_right _) fun m => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, pow_add, mul_comm]
  exact mul_le_mul (ha _) (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg s) hs))
    (by positivity) ((abs_nonneg _).trans (ha _))

/-! ### The trace after a half turn -/

/-- The trace of an endomorphism after the half turn about the first axis. -/
def turnedTrace : End3 →L[ℝ] ℝ := entry 0 0 - entry 1 1 - entry 2 2

/-- The translation back along the first period is the half turn. -/
theorem traceFun_twist_mul (a : End3) :
    traceFun (twist (-EuclideanSpace.single 0 1) * a) = turnedTrace a := by
  have h (k : Fin 3) : (twist (-EuclideanSpace.single 0 1) * a) (EuclideanSpace.single k 1) k =
      signs (-EuclideanSpace.single 0 1) k * entry k k a := entry_diag_mul _ _ _ _
  rw [traceFun_eq, Fin.sum_univ_three, h, h, h]
  simp [signs, turnedTrace, parity]
  ring

/-- The half turn has trace `-1`. -/
theorem turnedTrace_one : turnedTrace 1 = -1 := by
  simp [turnedTrace, entry]

/-- On skew endomorphisms the trace after the half turn vanishes. -/
theorem turnedTrace_of_star {a : End3} (ha : star a = -a) : turnedTrace a = 0 := by
  rw [eq_so3_of_star ha]
  simp [turnedTrace, entry, so3, ofMatrix_apply]

/-- On products of skew endomorphisms it is twice the product of the first coordinates. -/
theorem turnedTrace_mul {a b : End3} (ha : star a = -a) (hb : star b = -b) :
    turnedTrace (a * b) = 2 * (coordinate 0 a * coordinate 0 b) := by
  have h0 : ∀ c : End3, coordinate 0 c = entry 2 1 c := fun _ => rfl
  rw [h0, h0]
  generalize hx : entry 2 1 a = x
  generalize hx' : entry 2 1 b = x'
  rw [eq_so3_of_star ha, eq_so3_of_star hb, hx, hx']
  simp [turnedTrace, entry, so3, ofMatrix_apply, Fin.sum_univ_three]
  ring

/-! ### Transport round the circles -/

/-- Minus the value of a one-form on the velocity of a circle, over the space. -/
def transportCoeff (k : Fin 2) (b : FrameOneForm atlas) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    End3 :=
  -∑ μ, velocity k t μ • unfold₀ (fun i x => b i x μ) (point k t y)

/-- The derivative of a circle. -/
theorem hasDerivAt_point (k : Fin 2) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t => point k t y) (WithLp.toLp 2 (velocity k t)) t := by
  have h := (((contDiff_point k).differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  refine h.congr_deriv ((fderiv_point k t y _).trans (coord_ext fun μ => ?_))
  fin_cases μ <;> simp

/-- A path with integral coordinates is locally constant. -/
theorem eventuallyEq_of_int {f : ℝ → Coord 3} {S : Set ℝ} {t : ℝ} (ht : t ∈ S)
    (hf : ContinuousWithinAt f S t) (hi : ∀ s ∈ S, ∀ μ, ∃ n : ℤ, f s μ = n) :
    f =ᶠ[𝓝[S] t] fun _ => f t := by
  filter_upwards [hf.eventually_mem (Metric.ball_mem_nhds _ one_pos), self_mem_nhdsWithin]
    with s hs hsS
  refine coord_ext fun μ => ?_
  obtain ⟨m, hm⟩ := hi s hsS μ
  obtain ⟨n, hn⟩ := hi t ht μ
  have hd : ‖(f s - f t) μ‖ < 1 :=
    lt_of_le_of_lt (PiLp.norm_apply_le _ μ) (mem_ball_iff_norm.1 hs)
  have he : (f s - f t) μ = ((m - n : ℤ) : ℝ) := by
    rw [Int.cast_sub, ← hm, ← hn]
    rfl
  rw [he, Real.norm_eq_abs, ← Int.cast_abs] at hd
  have : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
  rw [hm, hn, sub_eq_zero.1 this]

/-- The translations by integral vectors carry a one-form over the space to its conjugate. -/
theorem oneForm_add_mul_twist {b : FrameOneForm atlas} (hb : TwistedTorus.bundle.IsOneForm b)
    {j : atlas.Index} {z v : Coord 3} (hj : z + v ∈ atlas.domain j) (hv : ∀ μ, ∃ n : ℤ, v μ = n)
    (μ : Fin 3) : b j (z + v) μ * twist v = twist v * unfold₀ (fun i x => b i x μ) z := by
  have hl : atlas.IsLift z j (Metric.ball z (1 / 2) ∩ (· + v) ⁻¹' atlas.domain j) (· + v) :=
    ⟨Metric.isOpen_ball.inter ((atlas.isOpen_domain j).preimage (by fun_prop)), inter_subset_left,
      fun w hw => hw.2, by fun_prop, fun w _ => (Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => by
        simpa using hv i).symm⟩
  have := (isUnfolded_oneForm hb μ).carried z j _ _ hl z ⟨self_mem_domain z, hj⟩
  rwa [add_sub_cancel_left] at this

/-- The solution of the transport equation over the space, after a half turn, is the holonomy. -/
theorem isHolonomy_twist_mul {k : Fin 2} {b : FrameOneForm atlas}
    (hb : TwistedTorus.bundle.IsOneForm b) {y : EuclideanSpace ℝ (Fin 2)} {U : ℝ → End3}
    (h0 : U 0 = 1) (hU : ∀ t, HasDerivAt U (transportCoeff k b y t * U t) t) :
    IsHolonomy TwistedTorus.bundle b (fun t => proj (point k t y)) (point k 0 y : Coord 3)
      (point k 0 y) (twist (-EuclideanSpace.single 0 1) * U (2 * Real.pi)) := by
  have hint {j : atlas.Index} {z : Coord 3} {t : ℝ} (h : atlas.chart j z = proj (point k t y))
      (μ : Fin 3) : ∃ n : ℤ, (z - point k t y) μ = n := by
    simpa using Manifold.FlatTorus.proj_eq_proj_iff.1 h.symm μ
  refine ⟨fun t _ z => twist (z - point k t y) * U t, by simp [h0, twist_zero], ?_,
    fun t _ i j z w _ _ hz hw => ?_, fun c d j γ _ _ hγ hc => ?_⟩
  · have h : point k 0 y - point k (2 * Real.pi) y = -EuclideanSpace.single 0 1 := by
      have hπ := Real.pi_ne_zero
      refine coord_ext fun μ => ?_
      fin_cases μ <;> simp [point, hπ]
    simp only [h]
  · have e : TwistedTorus.bundle.transition i j z w = twist (w - z) := rfl
    have hwz : ∀ μ, ∃ n : ℤ, (w - z) μ = n := int_sub (hz.trans hw.symm)
    rw [e, ← mul_assoc, ← twist_mul hwz (hint hz), sub_add_sub_cancel]
  · have hloc {t : ℝ} (ht : t ∈ Icc c d) : (fun s => γ s - point k s y) =ᶠ[𝓝[Icc c d] t]
        fun _ => γ t - point k t y :=
      eventuallyEq_of_int (f := fun s => γ s - point k s y) ht
        ((hγ.continuousOn t ht).sub (hasDerivAt_point k t y).continuousAt.continuousWithinAt)
        fun s hs => hint (hc s hs).2
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · refine ContinuousWithinAt.congr_of_eventuallyEq
        (f := fun s => twist (γ t - point k t y) * U s)
        (continuousWithinAt_const.mul (hU t).continuousAt.continuousWithinAt) ?_ rfl
      filter_upwards [hloc ht] with s hs
      rw [hs]
    · have ht' := Ioo_subset_Icc_self ht
      have hl : (fun s => γ s - point k s y) =ᶠ[𝓝 t] fun _ => γ t - point k t y := by
        have := hloc ht'
        rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)] at this
      set v := γ t - point k t y with hv
      have hd : deriv γ t = WithLp.toLp 2 (velocity k t) := by
        have e : γ =ᶠ[𝓝 t] fun s => point k s y + v := by
          filter_upwards [hl] with s hs
          rw [← hs, add_sub_cancel]
        rw [e.deriv_eq]
        exact ((hasDerivAt_point k t y).add_const v).deriv
      have hγt : γ t = point k t y + v := (add_sub_cancel _ _).symm
      refine ((((hU t).const_mul (twist v)).congr_of_eventuallyEq ?_)).congr_deriv ?_
      · filter_upwards [hl] with s hs
        rw [hs]
      · have hj : point k t y + v ∈ atlas.domain j := hγt ▸ (hc t ht').1.1
        rw [hd, hγt]
        change _ = _ * (twist (point k t y + v - point k t y) * U t)
        rw [add_sub_cancel_left]
        exact mul_neg_sum_mul (oneForm_add_mul_twist hb hj (hint (hc t ht').2)) _ _

/-- The coefficients of the transport equation are linear in the form. -/
theorem transportCoeff_smul (k : Fin 2) (b : FrameOneForm atlas) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    transportCoeff k (s • b) y t = s • transportCoeff k b y t := by
  rw [transportCoeff, transportCoeff, smul_neg, Finset.smul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun μ _ =>
    smul_comm (velocity k t μ) s (unfold₀ (fun i x => b i x μ) (point k t y)))

/-- The value of a tube at a multiple of a one-form, as a power series. -/
theorem hasSum_value_tube {w : Set Torus} (L : SpinLift TwistedTorus.bundle (univ \ (∅ ∪ w)))
    (k : Fin 2) {b : FrameOneForm atlas} (hb : TwistedTorus.bundle.IsOneForm b)
    (hf : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => transportCoeff k b p.1 p.2) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    HasSum (fun m => s ^ m * turnedTrace (iterated (transportCoeff k b) m y (2 * Real.pi)))
      ((tube w k).value L (s • b) y) := by
  have hsb : TwistedTorus.bundle.IsOneForm (s • b) := isOneForm_smul s hb
  have hB : TwistedTorus.bundle.IsConnection (s • b) := by
    simpa using isConnection_add isConnection_zero hsb
  obtain ⟨G, hG, hG0, hGd⟩ := LinearEquationLine.exists_hasSum_expansion
    (F := fun m t => s ^ m • iterated (transportCoeff k b) m y t)
    (show Continuous fun t => s • transportCoeff k b y t from
      (hf.comp (by fun_prop : Continuous fun t : ℝ => (y, t))).const_smul s)
    (fun t => by simp [iterated]) (fun m => by simp [iterated])
    fun m t => hasDerivAt_pow_smul_iterated hf s m y t
  have hv : (tube w k).value L (s • b) y = turnedTrace (G (2 * Real.pi)) := by
    refine value_eq_of_isValue (tube w k) L hB hy ⟨((point k 0 y : Coord 3), ∅), point k 0 y,
      fun _ => 1, fun _ => twist (-EuclideanSpace.single 0 1) * G (2 * Real.pi),
      ⟨self_mem_domain _, isFree_empty _⟩, fun ⟨_, h⟩ => Bool.noConfusion h, fun _ => ⟨rfl,
        isHolonomy_twist_mul hsb hG0 fun t => by rw [transportCoeff_smul]; exact hGd t,
        fun h => Bool.noConfusion h, fun _ => rfl⟩, (traceFun_twist_mul _).symm⟩
  rw [hv]
  simpa using turnedTrace.hasSum (hG (2 * Real.pi))

/-- The coefficients of the transport equation are continuous. -/
theorem continuous_transportCoeff (k : Fin 2) {b : FrameOneForm atlas}
    (hb : TwistedTorus.bundle.IsOneForm b) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => transportCoeff k b p.1 p.2 := by
  have hp : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => point k p.2 p.1 :=
    (contDiff_point k).continuous.comp continuous_swap
  have hv (μ : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => velocity k p.2 μ := by
    fin_cases μ <;> simp [velocity] <;> fun_prop
  exact (continuous_finsetSum _ fun μ _ =>
    (hv μ).smul ((isUnfolded_oneForm hb μ).contDiff.continuous.comp hp)).neg

/-- They are skew. -/
theorem star_transportCoeff (k : Fin 2) {b : FrameOneForm atlas}
    (hb : TwistedTorus.bundle.IsOneForm b) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    star (transportCoeff k b y t) = -transportCoeff k b y t := by
  have h (μ : Fin 3) (z : Coord 3) : (starL' ℝ : End3 ≃L[ℝ] End3) (unfold₀ (fun i x => b i x μ) z) =
      -unfold₀ (fun i x => b i x μ) z := (isUnfolded_oneForm hb μ).skew z z
  change (starL' ℝ : End3 ≃L[ℝ] End3) _ = _
  rw [transportCoeff, map_neg, map_sum]
  simp only [map_smul, h, smul_neg, Finset.sum_neg_distrib]

/-- Their first coordinates. -/
theorem coordinate_transportCoeff (k : Fin 2) (b : FrameOneForm atlas)
    (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coordinate 0 (transportCoeff k b y t) = -∑ μ, velocity k t μ * axial b μ (point k t y) := by
  rw [transportCoeff, map_neg, map_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun μ _ => map_smul _ _ _)

/-- The terms of the expansion up to the second order. -/
theorem turnedTrace_iterated (k : Fin 2) {b : FrameOneForm atlas}
    (hb : TwistedTorus.bundle.IsOneForm b) (y : EuclideanSpace ℝ (Fin 2)) :
    turnedTrace (iterated (transportCoeff k b) 1 y (2 * Real.pi)) = 0 ∧
      turnedTrace (iterated (transportCoeff k b) 2 y (2 * Real.pi)) =
        loopIntegral k (axial b) y ^ 2 := by
  have hf := continuous_transportCoeff k hb
  have hfy : Continuous fun t => transportCoeff k b y t := by
    have := hf.comp (Continuous.prodMk_right y)
    exact this
  have hs (t : ℝ) : star (iterated (transportCoeff k b) 1 y t) =
      -iterated (transportCoeff k b) 1 y t :=
    map_iterated_one (𝔸 := End3) hf ((starL' ℝ : End3 ≃L[ℝ] End3) : End3 →L[ℝ] End3)
      (star_transportCoeff k hb y) t
  have hd (m : ℕ) (L : End3 →L[ℝ] ℝ) (t : ℝ) :
      HasDerivAt (fun t => L (iterated (transportCoeff k b) (m + 1) y t))
        (L (transportCoeff k b y t * iterated (transportCoeff k b) m y t)) t :=
    hasDerivAt_apply_iterated (𝔸 := End3) hf L m y t
  have h0 (m : ℕ) : iterated (transportCoeff k b) (m + 1) y 0 = 0 := by simp [iterated]
  have h2 (t : ℝ) : turnedTrace (iterated (transportCoeff k b) 2 y t) =
      coordinate 0 (iterated (transportCoeff k b) 1 y t) ^ 2 := by
    have h (t : ℝ) : HasDerivAt (fun t => turnedTrace (iterated (transportCoeff k b) 2 y t) -
        coordinate 0 (iterated (transportCoeff k b) 1 y t) ^ 2) (0 : ℝ) t := by
      refine ((hd 1 turnedTrace t).sub ((hd 0 (coordinate 0) t).pow 2)).congr_deriv ?_
      rw [turnedTrace_mul (star_transportCoeff k hb y t) (hs t)]
      simp [iterated]
      ring
    have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
    simpa [h0, sub_eq_zero] using this
  refine ⟨turnedTrace_of_star (hs _), ?_⟩
  have h1 : coordinate 0 (iterated (transportCoeff k b) 1 y (2 * Real.pi)) =
      ∫ u in (0 : ℝ)..2 * Real.pi, coordinate 0 (transportCoeff k b y u) := by
    rw [(coordinate 0).intervalIntegral_comp_comm (hfy.intervalIntegrable _ _)]
    simp [iterated]
  rw [h2, h1]
  simp only [coordinate_transportCoeff, intervalIntegral.integral_neg, neg_sq]
  rfl

/-- The product of a continuous function on the disc with the density is integrable. -/
theorem integrable_mul_density {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (Metric.closedBall 0 1)) :
    Integrable fun y => g y * densityBump.normed volume y := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 1)
    fun y hy => ?_).1 ((hg.mul densityBump.continuous_normed.continuousOn).integrableOn_compact
      (isCompact_closedBall _ _))
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  exact hy (mul_eq_zero_of_right _ (density_eq_zero (by linarith)))

/-- **The cylinder function of a tube** at the small multiples of a one-form on the twisted torus,
to second order. -/
theorem exists_abs_eval_tube_le {w : Set Torus}
    {L : SpinLift TwistedTorus.bundle (univ \ (∅ ∪ w))} (k : Fin 2) {b : FrameOneForm atlas}
    (hb : TwistedTorus.bundle.IsOneForm b) :
    ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → |(tube w k).eval L (s • b) + 1 -
      s ^ 2 * ∫ y, loopIntegral k (axial b) y ^ 2 * densityBump.normed volume y| ≤ C * |s| ^ 3 := by
  have hf := continuous_transportCoeff k hb
  have hπ : 2 * Real.pi ∈ Icc (-(2 * Real.pi)) (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 →
      ∀ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi), ‖transportCoeff k b y t‖ ≤ K := by
    obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (isCompact_Icc (a := -(2 * Real.pi)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
        hf.continuousOn
    exact ⟨K, fun y hy t ht => hK (y, t) ⟨by simpa using hy, ht⟩⟩
  set a : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun m y =>
    turnedTrace (iterated (transportCoeff k b) m y (2 * Real.pi))
  set u : ℕ → ℝ := fun m => ‖turnedTrace‖ * (‖(1 : End3)‖ * (K * |2 * Real.pi|) ^ m / m.factorial)
  have hu : Summable u := by
    refine Summable.mul_left _ ?_
    simp only [mul_div_assoc]
    exact (Real.summable_pow_div_factorial _).mul_left _
  have hau (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) (m : ℕ) : |a m y| ≤ u m :=
    (turnedTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_iterated_le (𝔸 := End3) hf (hK y hy) m hπ) (norm_nonneg _))
  have hac (m : ℕ) : Continuous (a m) := by
    have := (continuous_iterated hf m).comp (Continuous.prodMk_left (2 * Real.pi))
    exact turnedTrace.continuous.comp this
  refine ⟨∑' m, u (m + 3), fun s hs => ?_⟩
  have hV (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) :
      HasSum (fun m => s ^ m * a m y) ((tube w k).value L (s • b) y) :=
    hasSum_value_tube L k hb hf s hy
  have hVc : ContinuousOn ((tube w k).value L (s • b)) (Metric.closedBall 0 1) := by
    refine (continuousOn_tsum (fun m => (continuous_const.mul (hac m)).continuousOn) hu
      fun m y hy => ?_).congr fun y hy => (hV y (by simpa using hy)).tsum_eq.symm
    refine (norm_mul (s ^ m) (a m y)).trans_le ?_
    rw [norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)).trans
      (hau y (by simpa using hy) m)
  have ha2 (y : EuclideanSpace ℝ (Fin 2)) : loopIntegral k (axial b) y ^ 2 = a 2 y :=
    (turnedTrace_iterated k hb y).2.symm
  simp only [ha2]
  have h1 := integrable_mul_density hVc
  have h2 := integrable_mul_density (g := fun _ => 1) continuousOn_const
  have h3 := (integrable_mul_density (hac 2).continuousOn).const_mul (s ^ 2)
  have hμ : ∫ y, 1 * densityBump.normed volume y = 1 := by
    simpa using densityBump.integral_normed (μ := volume)
  have e : (tube w k).eval L (s • b) + 1 - s ^ 2 * ∫ y, a 2 y * densityBump.normed volume y =
      ∫ y, ((tube w k).value L (s • b) y * densityBump.normed volume y +
        1 * densityBump.normed volume y - s ^ 2 * (a 2 y * densityBump.normed volume y)) := by
    refine Eq.trans ?_ (integral_sub (h1.add h2) h3).symm
    refine Eq.trans ?_ (congrArg (· - _) (integral_add h1 h2).symm)
    rw [hμ, integral_const_mul]
    rfl
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h2.const_mul ((∑' m, u (m + 3)) * |s| ^ 3))
    (Eventually.of_forall fun y => ?_)).trans_eq (by rw [integral_const_mul, hμ, mul_one])
  by_cases hy : ‖y‖ ≤ 1
  · have h := abs_sub_le_of_hasSum hu (hau y hy) hs (hV y hy)
    have h0 : a 0 y = -1 := turnedTrace_one
    rw [h0, show a 1 y = 0 from (turnedTrace_iterated k hb y).1] at h
    have hn := densityBump.nonneg_normed (μ := volume) y
    have e : (tube w k).value L (s • b) y * densityBump.normed volume y +
        1 * densityBump.normed volume y - s ^ 2 * (a 2 y * densityBump.normed volume y) =
        ((tube w k).value L (s • b) y - (-1 + s * 0 + s ^ 2 * a 2 y)) *
          densityBump.normed volume y := by ring
    rw [e, norm_mul, one_mul, Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right h hn
  · simp [density_eq_zero (y := y) (by linarith [not_le.1 hy])]

end FurtherNotions.InstantonFloer.LinkedTubes
