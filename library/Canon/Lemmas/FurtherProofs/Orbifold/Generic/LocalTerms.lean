/-
Cylinder functions which are constant away from the values at one connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DiscNorm
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LoopValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localised cylinder functions

The integrand of a cylinder function over a trivial part of an orbifold is a function of the
holonomies round the loops through a point of the disc.  On small pieces of the disc its values at
one connection are almost constant.  A function of one variable which is the identity near this
constant, and constant further away, is applied to the integrand.  The combination of the resulting
cylinder functions has the same gradient at the given connection.  At other connections its gradient
comes only from the points at which the two values are near.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_localised`: the gradients and their norm.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold TopologicalSpace MeasureTheory
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FarTopology.InstantonClosed
open FurtherProofs.InstantonKnot (Plane)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The density of a cylinder function has compact support. -/
private theorem hasCompactSupport_density {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (D : CylinderData M) :
    HasCompactSupport D.μ := by
  obtain ⟨r, -, hμ⟩ := D.support_μ
  refine .of_support_subset_isCompact (isCompact_closedBall (0 : Plane) r) fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (hμ y (not_le.1 h).le)

/-- **Functions of the integrand** on a piece of the disc: up to a factor, the mean is a cylinder
function around the same loops. -/
private theorem exists_integral_discVariation_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) (D : CylinderData M) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ y, 0 ≤ χ y) :
    ∃ (c : ℝ) (D' : CylinderData M), ∀ A b, c * ∫ y, discVariation e A b D' y * D'.μ y =
      ∫ y, deriv ψ (D.h (discData e A b D.q y).1) * discVariation e A b D y * (χ y * D.μ y) := by
  have hi : Integrable fun y => χ y * D.μ y :=
    (hχ.continuous.mul D.contDiff_μ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_density D).mul_left
  have hn (y : Plane) : 0 ≤ χ y * D.μ y := mul_nonneg (h0 y) (D.nonneg_μ y)
  rcases eq_or_ne (∫ y, χ y * D.μ y) 0 with h | h
  · refine ⟨0, D, fun A b => (zero_mul _).trans (integral_eq_zero_of_ae ?_).symm⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).1 h] with y hy
    exact mul_eq_zero_of_right _ hy
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set c := ∫ y, χ y * D.μ y
  let D' : CylinderData M :=
    { D with
      h := fun w => ψ (D.h w)
      μ := fun y => χ y * D.μ y / c
      contDiff_h := hψ.comp D.contDiff_h
      invariant_h := fun g w hg => congrArg ψ (D.invariant_h g w hg)
      contDiff_μ := (hχ.mul D.contDiff_μ).div_const c
      nonneg_μ := fun y => div_nonneg (hn y) (integral_nonneg hn)
      support_μ := ⟨r, hr, fun y hy => by simp [hμ y hy]⟩
      integral_μ := by rw [integral_div, div_self h] }
  refine ⟨c, D', fun A b => ?_⟩
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 : discVariation e A b D' y =
      deriv ψ (D.h (discData e A b D.q y).1) * discVariation e A b D y :=
    DFunLike.congr_fun ((hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt _
      (D.contDiff_h.differentiable (by simp) _).hasFDerivAt).fderiv _
  simp only [h1, D']
  field_simp

/-- **Functions which are the identity near the values** of a continuous function on small pieces of
the disc, and constant away from these values. -/
private theorem exists_sum_deriv_mul_eq_one {φ : Plane → ℝ} (hφ : Continuous φ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ (n : ℕ) (ψ : Fin n → ℝ → ℝ) (χ : Fin n → Plane → ℝ),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ ContDiff ℝ ∞ (χ i) ∧ ∀ y, 0 ≤ χ i y) ∧
      (∀ y, ‖y‖ ≤ 1 → ∑ i, deriv (ψ i) (φ y) * χ i y = 1) ∧
      ∀ x y, |∑ i, deriv (ψ i) x * χ i y| ≤ 1 ∧
        (ρ < |x - φ y| → ∑ i, deriv (ψ i) x * χ i y = 0) := by
  let V (z : Plane) : Set Plane := {y | |φ y - φ z| < ρ / 4}
  have hV (z : Plane) : IsOpen (V z) := isOpen_lt (hφ.sub continuous_const).abs continuous_const
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : Plane) 1).elim_finite_subcover V hV
    fun y _ => mem_iUnion.2 ⟨y, by simp [V, hρ]⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Plane)
    (Metric.isClosed_closedBall (x := (0 : Plane)) (ε := 1)) (fun z : t => V z) (fun z => hV z)
    (by simpa [iUnion_subtype] using ht)
  let β (z : t) : ContDiffBump (φ z) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hβ (z : t) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ deriv ψ = β z := by
    have h1 (x : ℝ) := ((β z).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
    have h2 := funext fun x => (h1 x).deriv
    refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun x => (h1 x).differentiableAt, ?_⟩, h2⟩
    rw [h2]
    exact (β z).contDiff
  choose ψ hψ hψ' using hβ
  have hf' {z : t} {y : Plane} (h : f z y ≠ 0) : |φ y - φ z| < ρ / 4 := hf z (subset_tsupport _ h)
  let σ := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun i => ψ (σ i), fun i => f (σ i), fun i => ⟨hψ _,
    (f (σ i)).contMDiff.contDiff, f.nonneg (σ i)⟩, fun y hy => ?_, fun x y => ?_⟩
  · have h1 := f.sum_eq_one (mem_closedBall_zero_iff.2 hy)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [σ.sum_comp fun z => deriv (ψ z) (φ y) * f z y]
    refine (Finset.sum_congr rfl fun z _ => ?_).trans h1
    rcases eq_or_ne (f z y) 0 with h | h
    · simp [h]
    · rw [hψ', (β z).one_of_mem_closedBall (by simpa [Real.dist_eq, β] using (hf' h).le), one_mul]
  · rw [σ.sum_comp fun z => deriv (ψ z) x * f z y]
    simp only [hψ']
    refine ⟨?_, fun h => Finset.sum_eq_zero fun z _ => ?_⟩
    · have h1 := f.sum_le_one y
      rw [finsum_eq_sum_of_fintype] at h1
      rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (β z).nonneg (f.nonneg z y))]
      exact (Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_left (f.nonneg z y) (β z).le_one).trans h1
    · by_contra h1
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h1
      have h4 : |x - φ z| < ρ / 2 := not_le.1 fun h4 => h2 ((β z).zero_of_le_dist h4)
      have h5 := abs_sub_le x (φ z) (φ y)
      rw [abs_sub_comm (φ z)] at h5
      linarith [hf' h3]

/-- The integral of a function on a small set by a square integrable bound. -/
private theorem integral_le_of_abs_le {B G : Set Plane} (hB : IsCompact B) (hG : MeasurableSet G)
    (hGB : G ⊆ B) {f d : Plane → ℝ} (hf : Integrable f) (hd : Continuous d) {L C : ℝ} (hC : 0 < C)
    (h0 : ∀ y ∉ G, f y = 0) (h1 : ∀ y, |f y| ≤ L * d y) :
    ∫ y, f y ≤ L ^ 2 * C / 2 * volume.real G + (∫ y in B, d y ^ 2) / (2 * C) := by
  have h2 : IntegrableOn (fun y => d y ^ 2 / (2 * C)) B :=
    ((hd.pow 2).div_const (2 * C)).continuousOn.integrableOn_compact hB
  have h3 : IntegrableOn (fun _ : Plane => L ^ 2 * C / 2) G :=
    integrableOn_const (measure_ne_top_of_subset hGB hB.measure_ne_top)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine (setIntegral_mono_on hf.integrableOn (h3.add (h2.mono_set hGB)) hG fun y _ => ?_).trans ?_
  · refine (le_abs_self _).trans ((h1 y).trans ?_)
    rw [← sub_nonneg]
    have h4 : L ^ 2 * C / 2 + d y ^ 2 / (2 * C) - L * d y = (L * C - d y) ^ 2 / (2 * C) := by
      field_simp
      ring
    exact h4 ▸ by positivity
  · rw [integral_add' h3 (h2.mono_set hGB), setIntegral_const, smul_eq_mul, mul_comm,
      ← integral_div]
    exact add_le_add_right (setIntegral_mono_set h2 (ae_of_all _ fun y => by positivity)
      hGB.eventuallyLE) _

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U}

namespace QuaternionBundle.IsPart

/-- The function of the holonomies is that of the transports round the loops. -/
private theorem loopValue_eq (h : F.IsPart e A₀) (D : CylinderData U)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (b : Form U) (y : Plane) :
    loopValue e A₀ D a y = D.h (discData e (A₀ + onPart U a) b D.q y).1 := by
  have hA := h.isConnection.add (h.isConnection_onPart ha)
  refine (congrArg D.h (funext fun j =>
    InstantonFloer.Closed.holonomy_eq_transport e (D.contMDiff_q j) hA 0 y)).trans ?_
  exact congrArg D.h (loopHolonomy_eq e D hA hA y).1

/-- The function of the holonomies is continuous in the point of the disc. -/
private theorem continuous_loopValue (h : F.IsPart e A₀) (D : CylinderData U)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) :
    Continuous fun y => loopValue e A₀ D a y :=
  (h.hasDerivAt_loopValue D ha.path).1.comp (f := fun y : Plane => ((0 : ℝ), y)) (by fun_prop)

/-- The integrand of the derivative is bounded by the variations of the transports. -/
private theorem exists_abs_discVariation_le (h : F.IsPart e A₀) (D : CylinderData U) :
    ∃ L : ℝ, ∀ (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (b : Form U) (y : Plane),
      F.IsConnection a → |discVariation e (A₀ + onPart U a) b D y * D.μ y| ≤
        L * ‖(discData e (A₀ + onPart U a) b D.q y).2‖ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin D.l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (D.contDiff_h.continuous_fderiv (by simp)).continuousOn
  obtain ⟨m, hm⟩ := D.contDiff_μ.continuous.bounded_above_of_compact_support
    (hasCompactSupport_density D)
  refine ⟨L * m, fun a b y ha => ?_⟩
  have h1 : ‖fderiv ℝ D.h (discData e (A₀ + onPart U a) b D.q y).1‖ ≤ L := by
    refine hL _ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (norm_curveTransport e ((D.contMDiff_q j).comp
      (contDiff_id.prodMk contDiff_const).contMDiff)
      (h.isConnection.add (h.isConnection_onPart ha)) _).le
  rw [abs_mul, mul_right_comm]
  exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (hm y) (abs_nonneg _)
    (mul_nonneg ((norm_nonneg (fderiv ℝ D.h _)).trans h1) (norm_nonneg _))

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Combinations of cylinder functions** over the part are functions of slice terms. -/
private theorem exists_sliceTerm_sum (h : F.IsPart e A₀) {n : ℕ} (c : Fin n → ℝ)
    (D : Fin n → CylinderData U) : ∃ S : SliceTerm F,
      (∀ b, F.IsConnection b → S.function b = ∑ j, c j * (D j).eval e (A₀ + onPart U b)) ∧
        ∀ b v, F.IsConnection b → F.IsConnection v → ∫ x, ⟪S.toFun b x, v x⟫ ∂T.volume =
          ∑ j, c j * ∫ y, discVariation e (A₀ + onPart U b) (onPart U v) (D j) y * (D j).μ y := by
  choose P _ hP using fun j => h.exists_sliceTerm (D j)
  obtain ⟨S, hS⟩ : ∃ S : SliceTerm F, ∀ b, S.function b = ∑ j, c j * (P j).function b := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => exact ⟨0, fun b => by simp [SliceTerm.zero_function]⟩
    | insert i s hi ih =>
      obtain ⟨S, hS⟩ := ih
      exact ⟨c i • P i + S, fun b => by
        rw [Finset.sum_insert hi, SliceTerm.add_function, SliceTerm.smul_function, hS]⟩
  have hS' (b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hb : F.IsConnection b) :
      S.function b = ∑ j, c j * (D j).eval e (A₀ + onPart U b) :=
    (hS b).trans (Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (hP j b hb))
  refine ⟨S, hS', fun b v hb hv => ?_⟩
  have h1 := S.hasDerivAt_function 0 (hb.line hv)
  have h2 (x : X) : deriv (fun s : ℝ => (b + s • v) x) 0 = v x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul ℝ _)
  have h3 : HasDerivAt (fun s : ℝ => ∑ j, c j * (D j).eval e (A₀ + onPart U b + s • onPart U v))
      (∑ j, c j * ∫ y, discVariation e (A₀ + onPart U b) (onPart U v) (D j) y * (D j).μ y) 0 :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_eval_discVariation e (D j)
      (h.isConnection.add (h.isConnection_onPart hb)) (h.isConnection_onPart hv)).const_mul (c j)
  simp only [h2, zero_smul, add_zero] at h1
  refine h1.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
  refine (hS' _ ((hb.line hv).isConnection s)).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (c j * (D j).eval e ·) (add_assoc _ _ _).symm

/-- The gradients of the localised functions, with the factor of the integrand. -/
private theorem exists_factor (h : F.IsPart e A₀) (D : CylinderData U)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (S : SliceTerm F) (κ : ℝ → Plane → ℝ),
      (∃ (n : ℕ) (c : Fin n → ℝ) (D' : Fin n → CylinderData U),
        ∀ b, F.IsConnection b → S.function b = ∑ j, c j * (D' j).eval e (A₀ + onPart U b)) ∧
      (∀ y, ‖y‖ ≤ 1 → κ (loopValue e A₀ D a y) y = 1) ∧
      (∀ x y, |κ x y| ≤ 1 ∧ (ρ < |x - loopValue e A₀ D a y| → κ x y = 0)) ∧
      ∀ b v, F.IsConnection b → F.IsConnection v →
        Integrable (fun y => κ (loopValue e A₀ D b y) y *
          (discVariation e (A₀ + onPart U b) (onPart U v) D y * D.μ y)) ∧
        ∫ x, ⟪S.toFun b x, v x⟫ ∂T.volume = ∫ y, κ (loopValue e A₀ D b y) y *
          (discVariation e (A₀ + onPart U b) (onPart U v) D y * D.μ y) := by
  obtain ⟨n, ψ, χ, h1, h2, h3⟩ := exists_sum_deriv_mul_eq_one (h.continuous_loopValue D ha) hρ
  choose c D' hD' using fun i =>
    exists_integral_discVariation_eq e D (h1 i).1 (h1 i).2.1 (h1 i).2.2
  obtain ⟨S, hS, hS'⟩ := h.exists_sliceTerm_sum c D'
  refine ⟨S, fun x y => ∑ i, deriv (ψ i) x * χ i y, ⟨n, c, D', hS⟩, h2, h3, fun b v hb hv => ?_⟩
  have h4 (i : Fin n) : Integrable fun y => deriv (ψ i) (loopValue e A₀ D b y) *
      discVariation e (A₀ + onPart U b) (onPart U v) D y * (χ i y * D.μ y) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hasCompactSupport_density D).mul_left.mul_left
    exact ((((h1 i).1.continuous_deriv (by simp)).comp (h.continuous_loopValue D hb)).mul
      (continuous_discVariation e D (h.isConnection.add (h.isConnection_onPart hb))
        (h.isConnection_onPart hv))).mul ((h1 i).2.1.continuous.mul D.contDiff_μ.continuous)
  have h5 (y : Plane) : (∑ i, deriv (ψ i) (loopValue e A₀ D b y) * χ i y) *
      (discVariation e (A₀ + onPart U b) (onPart U v) D y * D.μ y) =
        ∑ i, deriv (ψ i) (loopValue e A₀ D b y) *
          discVariation e (A₀ + onPart U b) (onPart U v) D y * (χ i y * D.μ y) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h5]
  refine ⟨integrable_finsetSum _ fun i _ => h4 i, ?_⟩
  rw [hS' b v hb hv, integral_finsetSum _ fun i _ => h4 i]
  simp only [hD', h.loopValue_eq D hb (onPart U v)]

/-- **Localised cylinder functions**: the gradient at the connection `a` is that of the cylinder
function, and the square norm of the gradient at another connection is at most a multiple of the
area on which the two functions of the holonomies are near. -/
theorem exists_localised (h : F.IsPart e A₀) (D : CylinderData U) :
    ∃ C : ℝ, ∀ a, F.IsConnection a → ∀ ρ > 0, ∃ S : SliceTerm F,
      (∃ (n : ℕ) (c : Fin n → ℝ) (D' : Fin n → CylinderData U),
        ∀ b, F.IsConnection b → S.function b = ∑ j, c j * (D' j).eval e (A₀ + onPart U b)) ∧
      (∀ v, F.IsConnection v → ∫ x, ⟪S.toFun a x, v x⟫ ∂T.volume =
        ∫ y, discVariation e (A₀ + onPart U a) (onPart U v) D y * D.μ y) ∧
      ∀ b, F.IsConnection b → ∫ x, ‖S.toFun b x‖ ^ 2 ∂T.volume ≤
        C * volume.real {y ∈ Metric.closedBall (0 : Plane) 1 |
          |loopValue e A₀ D b y - loopValue e A₀ D a y| ≤ ρ} := by
  obtain ⟨C₀, hC₀⟩ := h.exists_integral_discData_le D
  obtain ⟨L, hL⟩ := h.exists_abs_discVariation_le D
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set C := max C₀ 1
  have hC : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨L ^ 2 * C, fun a ha ρ hρ => ?_⟩
  obtain ⟨S, κ, hS, h1, h2, h3⟩ := h.exists_factor D ha hρ
  refine ⟨S, hS, fun v hv => ?_, fun b hb => ?_⟩
  · rw [(h3 a v ha hv).2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · simp only [h1 y hy, one_mul]
    · simp [hμ y (hr.le.trans hy.le)]
  have hv := S.isConnection hb
  obtain ⟨h4, h5⟩ := h3 b _ hb hv
  have hB := isCompact_closedBall (0 : Plane) 1
  set G := {y ∈ Metric.closedBall (0 : Plane) 1 |
    |loopValue e A₀ D b y - loopValue e A₀ D a y| ≤ ρ}
  have hG : MeasurableSet G := (hB.isClosed.inter (isClosed_le ((h.continuous_loopValue D hb).sub
    (h.continuous_loopValue D ha)).abs continuous_const)).measurableSet
  have h6 := integral_le_of_abs_le (L := L) hB hG (sep_subset _ _) h4 (continuous_discData e D
    (h.isConnection.add (h.isConnection_onPart hb)) (h.isConnection_onPart hv)).snd.norm hC
    (fun y hy => ?_) fun y => ?_
  · have h7 := hC₀ b _ hb hv
    simp only [← h5, real_inner_self_eq_norm_sq] at h6
    set N := ∫ x, ‖S.toFun b x‖ ^ 2 ∂T.volume
    have h8 : C₀ * N ≤ C * N := mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
      (integral_nonneg fun x => sq_nonneg _)
    have h9 := (div_le_div_iff₀ (mul_pos two_pos hC) two_pos).2
      ((mul_le_mul_of_nonneg_right (h7.trans h8) zero_le_two).trans_eq (by ring : _ = N * (2 * C)))
    linarith
  · rcases le_or_gt ‖y‖ 1 with hy' | hy'
    · rw [(h2 _ y).2 (not_le.1 fun h7 => hy ⟨mem_closedBall_zero_iff.2 hy', h7⟩), zero_mul]
    · simp [hμ y (hr.le.trans hy'.le)]
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h2 _ y).1).trans (hL b _ y hb)

end QuaternionBundle.IsPart

end FurtherProofs.Orbifold
