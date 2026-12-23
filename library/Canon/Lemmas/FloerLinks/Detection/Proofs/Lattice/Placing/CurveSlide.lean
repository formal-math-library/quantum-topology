/-
Lemmas only: points of the common zeros of two functions slide along them into an open set.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.KnotSuture
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sliding along a curve

The product of the two gradients of a pair of functions spans the tangents of their transversal
common zeros and keeps both functions.  Multiplied by a function that vanishes at one chosen point
of every component, it moves finitely many points of the zeros, in one large time, as near to the
chosen points as wanted.

## Main definitions

* `FloerLinks.Detection.crossVec`

## Main results

* `FloerLinks.Detection.eventually_mem_of_flow_along`
* `FloerLinks.Detection.exists_slide_along_zeros`
-/

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- A time map of a flow carries the field to itself. -/
theorem fderiv_flow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ → E → E}
    {V : E → E} (hθ : ContDiff ℝ ∞ fun p : ℝ × E => θ p.1 p.2) (h0 : ∀ x, θ 0 x = x)
    (hd : ∀ t x, HasDerivAt (fun r => θ r x) (V (θ t x)) t)
    (hadd : ∀ r t x, θ (r + t) x = θ r (θ t x)) (t : ℝ) (x : E) :
    fderiv ℝ (θ t) x (V x) = V (θ t x) := by
  have h1 : HasDerivAt (fun r => θ t (θ r x)) (fderiv ℝ (θ t) x (V x)) 0 :=
    ((hθ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (by simpa only [h0] using hd 0 x) (h0 x).symm
  have h2 : HasDerivAt (fun r => θ t (θ r x)) (V (θ t x)) 0 := by
    have e : (fun r => θ t (θ r x)) = fun r => θ (r + t) x :=
      funext fun r => by rw [← hadd, add_comm]
    rw [e]
    exact HasDerivAt.comp_add_const (f := fun r => θ r x) 0 t (by rw [zero_add]; exact hd t x)
  exact h1.unique h2

/-- **Along a curve to a rest point.**  A flow whose field on a curve is a multiple of the
velocity, positive before a rest point, brings the start in time as near to that point as wanted. -/
theorem eventually_mem_of_flow_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ → E → E} {V : E → E} (hθ : ContDiff ℝ ∞ fun p : ℝ × E => θ p.1 p.2)
    (h0 : ∀ x, θ 0 x = x) (hd : ∀ t x, HasDerivAt (fun r => θ r x) (V (θ t x)) t)
    (hadd : ∀ r t x, θ (r + t) x = θ r (θ t x)) (hrest : ∀ t x, V x = 0 → θ t x = x)
    {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {a b : ℝ} (hab : a < b) (hreg : deriv γ a ≠ 0)
    (hb : V (γ b) = 0) {ν : ℝ → ℝ} (hν : Continuous ν) (hνpos : ∀ r ∈ Ico a b, 0 < ν r)
    (hV : ∀ r ∈ Ico a b, V (γ r) = ν r • deriv γ r) {U : Set E} (hU : IsOpen U) (hbU : γ b ∈ U) :
    ∀ᶠ t in atTop, θ t (γ a) ∈ U := by
  set T : ℝ → ℝ := fun r => ∫ q in a..r, (ν q)⁻¹
  have hint : ∀ r ∈ Ico a b, IntervalIntegrable (fun q => (ν q)⁻¹) volume a r := fun r hr =>
    (hν.continuousOn.inv₀ fun q hq => by
      rw [uIcc_of_le hr.1] at hq
      exact (hνpos q ⟨hq.1, hq.2.trans_lt hr.2⟩).ne').intervalIntegrable
  have hT : ∀ r ∈ Ico a b, HasDerivAt T (ν r)⁻¹ r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right (hint r hr)
      (hν.measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter)
      (hν.continuousAt.inv₀ (hνpos r hr).ne')
  have hT0 : T a = 0 := intervalIntegral.integral_same
  -- the flow follows the curve in the time of the integral
  have hline : ∀ r ∈ Ico a b, θ (T r) (γ a) = γ r := by
    intro r hr
    set g : ℝ → E := fun q => θ (-T q) (γ q)
    have hg : ∀ q ∈ Ico a b, HasDerivAt g 0 q := fun q hq => by
      have hd1 := ((hθ.differentiable (by simp)) (-T q, γ q)).hasFDerivAt
      have h1' : HasDerivAt (fun t => θ t (γ q))
          (fderiv ℝ (fun p : ℝ × E => θ p.1 p.2) (-T q, γ q) (1, 0)) (-T q) :=
        hd1.comp_hasDerivAt (f := fun t : ℝ => (t, γ q)) (-T q)
          ((hasDerivAt_id (-T q)).prodMk (hasDerivAt_const (-T q) (γ q)))
      have h1 := h1'.unique (hd (-T q) (γ q))
      have h2 : ∀ z, fderiv ℝ (fun p : ℝ × E => θ p.1 p.2) (-T q, γ q) (0, z) =
          fderiv ℝ (θ (-T q)) (γ q) z := fun z => by
        have := hd1.comp (γ q) ((hasFDerivAt_const (-T q) (γ q)).prodMk (hasFDerivAt_id (γ q)))
        exact (congrArg (· z) this.fderiv).symm
      have hc := hd1.comp_hasDerivAt q
        (((hT q hq).neg).prodMk ((hγ.differentiable (by simp)) q).hasDerivAt)
      have key : fderiv ℝ (fun p : ℝ × E => θ p.1 p.2) (-T q, γ q) (-(ν q)⁻¹, deriv γ q) = 0 := by
        rw [show ((-(ν q)⁻¹, deriv γ q) : ℝ × E) =
            (-(ν q)⁻¹) • ((1 : ℝ), (0 : E)) + (0, deriv γ q) by simp,
          map_add, map_smul, h1, h2, ← fderiv_flow_apply hθ h0 hd hadd, hV q hq,
          map_smul, smul_smul, neg_mul, inv_mul_cancel₀ (hνpos q hq).ne', neg_smul, one_smul,
          neg_add_cancel]
      rw [← key]
      exact hc
    have hsub : Icc a r ⊆ Ico a b := fun q hq => ⟨hq.1, hq.2.trans_lt hr.2⟩
    have hcon := constant_of_has_deriv_right_zero (f := g)
      (fun q hq => (hg q (hsub hq)).continuousAt.continuousWithinAt)
      (fun q hq => (hg q (hsub (Ico_subset_Icc_self hq))).hasDerivWithinAt) r ⟨hr.1, le_rfl⟩
    simp only [g, hT0, neg_zero, h0] at hcon
    rw [← hcon, ← hadd, add_neg_cancel, h0]
  have hmono : MonotoneOn T (Ico a b) := monotoneOn_of_deriv_nonneg (convex_Ico a b)
    (fun r hr => (hT r hr).continuousAt.continuousWithinAt)
    (fun r hr => ((hT r (interior_subset hr)).differentiableAt).differentiableWithinAt)
    fun r hr => by
      rw [(hT r (interior_subset hr)).deriv]
      exact inv_nonneg.2 (hνpos r (interior_subset hr)).le
  -- the time is not bounded
  have hunb : ∀ M, ∃ r ∈ Ico a b, M < T r := fun M => by
    by_contra! hM
    have hne : Nonempty (Ico a b) := ⟨⟨a, le_rfl, hab⟩⟩
    set T' := sSup (T '' Ico a b)
    have hbdd : BddAbove (T '' Ico a b) := ⟨M, forall_mem_image.2 hM⟩
    have hlim : Tendsto T (𝓝[<] b) (𝓝 T') := by
      refine (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩)
      · obtain ⟨_, ⟨r, hr, rfl⟩, hcr⟩ :=
          exists_lt_of_lt_csSup (s := T '' Ico a b) ⟨T a, mem_image_of_mem T ⟨le_rfl, hab⟩⟩ hc
        filter_upwards [Ioo_mem_nhdsLT hr.2] with q hq
        exact hcr.trans_le (hmono hr ⟨hr.1.trans hq.1.le, hq.2⟩ hq.1.le)
      · filter_upwards [Ioo_mem_nhdsLT hab] with q hq
        exact (le_csSup hbdd (mem_image_of_mem T ⟨hq.1.le, hq.2⟩)).trans_lt hc
    have h1 : Tendsto (fun r => θ (T r) (γ a)) (𝓝[<] b) (𝓝 (θ T' (γ a))) :=
      ((continuous_iff_continuousAt.2 fun t => (hd t (γ a)).continuousAt).tendsto T').comp hlim
    have h2 : Tendsto (fun r => θ (T r) (γ a)) (𝓝[<] b) (𝓝 (γ b)) :=
      ((hγ.continuous.tendsto b).mono_left nhdsWithin_le_nhds).congr'
        (eventually_of_mem (Ioo_mem_nhdsLT hab) fun r hr => (hline r ⟨hr.1.le, hr.2⟩).symm)
    have he : θ T' (γ a) = γ b := tendsto_nhds_unique h1 h2
    have hfix : γ a = γ b := by
      have := congrArg (θ (-T')) he
      rwa [← hadd, neg_add_cancel, h0, hrest _ _ hb] at this
    have hza : ν a • deriv γ a = 0 := by rw [← hV a ⟨le_rfl, hab⟩, hfix, hb]
    exact (hνpos a ⟨le_rfl, hab⟩).ne' ((smul_eq_zero.1 hza).resolve_right hreg)
  obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).1
    (mem_nhdsWithin_of_mem_nhds ((hU.preimage hγ.continuous).mem_nhds hbU))
  set r₀ := max a ((l + b) / 2)
  have hlb : l < b := hl
  have hr₀ : r₀ ∈ Ico a b := ⟨le_max_left _ _, max_lt hab (by linarith)⟩
  filter_upwards [eventually_ge_atTop (T r₀)] with t ht
  obtain ⟨r₁, hr₁, htr⟩ := hunb t
  have hle : r₀ ≤ r₁ := by
    by_contra! hlt
    linarith [hmono hr₁ hr₀ hlt.le]
  obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hle
    (fun q hq => (hT q ⟨hr₀.1.trans hq.1, hq.2.trans_lt hr₁.2⟩).continuousAt.continuousWithinAt)
    ⟨ht, htr.le⟩
  rw [hline q ⟨hr₀.1.trans hq.1, hq.2.trans_lt hr₁.2⟩]
  exact hlU ⟨lt_of_lt_of_le (lt_max_of_lt_right (by linarith)) hq.1, hq.2.trans_lt hr₁.2⟩

/-- The vector product of the vectors of two forms. -/
def crossVec (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

variable {f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}

/-- Both forms kill the product of their vectors. -/
theorem form_crossVec (f g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    f (crossVec (formVector f) (formVector g)) = 0 ∧
      g (crossVec (formVector f) (formVector g)) = 0 := by
  constructor <;> rw [form_apply] <;> simp [crossVec] <;> ring

/-- What two forms kill is a multiple of the product of their vectors. -/
theorem smul_eq_smul_crossVec {u : EuclideanSpace ℝ (Fin 3)} (hf : f u = 0) (hg : g u = 0) :
    formPair f g (formVector f) (formVector g) • u =
      tripleDet u (formVector f) (formVector g) • crossVec (formVector f) (formVector g) := by
  rw [form_apply f u] at hf
  rw [form_apply g u] at hg
  simp only [formPair, form_apply f (formVector f), form_apply g (formVector g),
    form_apply f (formVector g), form_apply g (formVector f)]
  set a := formVector f
  set b := formVector g
  ext j
  fin_cases j <;> simp [crossVec, tripleDet_eq]
  · linear_combination
      (b 0 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) - a 0 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * hg -
      (b 0 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) - a 0 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hf
  · linear_combination
      (b 1 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) - a 1 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * hg -
      (b 1 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) - a 1 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hf
  · linear_combination
      (b 2 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) - a 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * hg -
      (b 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) - a 2 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hf

/-- **Sliding along the zeros.**  A motion that keeps both functions and is still outside a compact
part of a neighbourhood of their zeros takes finitely many of these into an open set that meets
every component. -/
theorem exists_slide_along_zeros {h s : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hs : ContDiff ℝ ∞ s) (hZ : IsCompact {y | h y = 0 ∧ s y = 0})
    (htr : ∀ y, h y = 0 → s y = 0 → Surjective (fderiv ℝ (fun z => (h z, s z)) y))
    {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : X.Finite) (hXZ : X ⊆ {y | h y = 0 ∧ s y = 0})
    {U W : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hW : IsOpen W)
    (hZW : {y | h y = 0 ∧ s y = 0} ⊆ W)
    (hmeet : ∀ y ∈ {y | h y = 0 ∧ s y = 0},
      (connectedComponentIn {y | h y = 0 ∧ s y = 0} y ∩ U).Nonempty) :
    ∃ θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => θ p.1 p.2) ∧ (∀ y, θ 0 y = y) ∧
      (∀ r t y, θ (r + t) y = θ r (θ t y)) ∧ (∀ t y, h (θ t y) = h y ∧ s (θ t y) = s y) ∧
      (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, θ t y = y) ∧ ∀ x ∈ X, θ 1 x ∈ U := by
  set Z := {y | h y = 0 ∧ s y = 0}
  obtain ⟨m, c, hc⟩ := Knot.GordonLitherland.exists_link_of_lineCharts hZ fun y hy =>
    exists_lineChart_zeros hh hs (htr y hy.1 hy.2)
  have hon : ∀ i q, h (c i q) = 0 ∧ s (c i q) = 0 := fun i q =>
    hc.le (Knot.Link.mem_carrier.2 ⟨i, q, rfl⟩)
  -- one rest point in every component, inside the open set
  have hrest : ∀ i, ∃ q, c i q ∈ U := fun i => by
    obtain ⟨y, hy, hyU⟩ := hmeet _ (hon i 0)
    obtain ⟨j, hj⟩ := c.exists_subset_range_of_subset_carrier isPreconnected_connectedComponentIn
      ⟨_, mem_connectedComponentIn (hon i 0)⟩
      ((connectedComponentIn_subset Z (c i 0)).trans hc.ge)
    obtain ⟨q, hq⟩ := hj hy
    obtain ⟨q', hq'⟩ := hj (mem_connectedComponentIn (hon i 0))
    obtain rfl := (c.injective hq').1
    exact ⟨q, hq ▸ hyU⟩
  choose q₀ hq₀ using hrest
  obtain ⟨C, hC, hZC, hCW⟩ := exists_compact_between hZ hW hZW
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := (⊤ : ℕ∞)) hZ.isClosed hZC
  set ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => ∏ i, ‖y - c i (q₀ i)‖ ^ 2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_prod fun i _ =>
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  set a := fun y => formVector (fderiv ℝ h y)
  set b := fun y => formVector (fderiv ℝ s y)
  have hvec : ∀ {Q : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ Q →
      ContDiff ℝ ∞ fun y => formVector (fderiv ℝ Q y) := fun {Q} hQ =>
    (contDiff_formVector (H := fun _ => Q) (hQ.comp contDiff_snd)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun y => ((0 : ℝ), y))
  set τ := fun y => crossVec (a y) (b y)
  have hτ : ContDiff ℝ ∞ τ := by
    have ea : ∀ j, ContDiff ℝ ∞ fun y => a y j := fun j => contDiff_euclidean.1 (hvec hh) j
    have eb : ∀ j, ContDiff ℝ ∞ fun y => b y j := fun j => contDiff_euclidean.1 (hvec hs) j
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [τ, crossVec] using ((ea 1).mul (eb 2)).sub ((ea 2).mul (eb 1))
    · simpa [τ, crossVec] using ((ea 2).mul (eb 0)).sub ((ea 0).mul (eb 2))
    · simpa [τ, crossVec] using ((ea 0).mul (eb 1)).sub ((ea 1).mul (eb 0))
  set V := fun y => (χ y * ρ y) • τ y
  have hV : ContDiff ℝ ∞ V := (χ.contMDiff.contDiff.mul hρ).smul hτ
  have hV0 : ∀ y ∉ C, V y = 0 := fun y hy => by simp [V, hχ0 y hy]
  obtain ⟨θ, hθ, h0, hd, hadd, hfix⟩ :=
    SmoothFlow.exists_contDiff_flow hV (HasCompactSupport.intro hC hV0)
  have hkeep : ∀ {Q : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ Q →
      (∀ y, fderiv ℝ Q y (τ y) = 0) → ∀ t y, Q (θ t y) = Q y := fun {Q} hQ hQτ t y => by
    have hder : ∀ r, HasDerivAt (fun r => Q (θ r y)) 0 r := fun r => by
      have := (hQ.differentiable (by simp) (θ r y)).hasFDerivAt.comp_hasDerivAt r (hd r y)
      simp only [V, map_smul, hQτ, smul_zero] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun r => (hder r).differentiableAt)
      (fun r => (hder r).deriv) t 0
    simpa [h0] using this
  -- along a component the field is a multiple of the velocity
  have hev : ∀ i q, ∀ᶠ t in atTop, θ t (c i q) ∈ U := by
    intro i q
    set p := fun r => formPair (fderiv ℝ h (c i r)) (fderiv ℝ s (c i r)) (a (c i r)) (b (c i r))
    set d := fun r => tripleDet (deriv (c i) r) (a (c i r)) (b (c i r))
    have hsur : ∀ r, Surjective fun v => (fderiv ℝ h (c i r) v, fderiv ℝ s (c i r) v) := fun r => by
      have := htr _ (hon i r).1 (hon i r).2
      rwa [(hh.differentiable (by simp) (c i r)).fderiv_prodMk
        (hs.differentiable (by simp) (c i r))] at this
    have hkill : ∀ {Q : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ Q → (∀ r, Q (c i r) = 0) →
        ∀ r, fderiv ℝ Q (c i r) (deriv (c i) r) = 0 := fun {Q} hQ hz r => by
      have hd := (hQ.differentiable (by simp) (c i r)).hasFDerivAt.comp_hasDerivAt r
        ((c.contDiff i).differentiable (by simp) r).hasDerivAt
      rw [show Q ∘ c i = fun _ => (0 : ℝ) from funext hz] at hd
      exact hd.unique (hasDerivAt_const r 0)
    have hp : ∀ r, 0 < p r := fun r => formPair_pos (hsur r)
    have hd0 : ∀ r, d r ≠ 0 := fun r =>
      tripleDet_formVector_ne_zero (hkill hh (fun r => (hon i r).1) r)
        (hkill hs (fun r => (hon i r).2) r) (c.deriv_ne_zero i r) (hsur r)
    have hcc : ∀ {Q : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ Q →
        Continuous fun r => fderiv ℝ Q (c i r) := fun {Q} hQ =>
      (hQ.continuous_fderiv (by simp)).comp (c.contDiff i).continuous
    have hac := (hvec hh).continuous.comp (c.contDiff i).continuous
    have hbc := (hvec hs).continuous.comp (c.contDiff i).continuous
    have hdc : Continuous d :=
      continuous_tripleDet ((c.contDiff i).continuous_deriv (by simp)) hac hbc
    set ν : ℝ → ℝ := fun r => ρ (c i r) * (p r / d r)
    have hν : Continuous ν := (hρ.continuous.comp (c.contDiff i).continuous).mul
      (((((hcc hh).clm_apply hac).mul ((hcc hs).clm_apply hbc)).sub
        (((hcc hh).clm_apply hbc).mul ((hcc hs).clm_apply hac))).div hdc hd0)
    have hVν : ∀ r, V (c i r) = ν r • deriv (c i) r := fun r => by
      have h1 := smul_eq_smul_crossVec (hkill hh (fun r => (hon i r).1) r)
        (hkill hs (fun r => (hon i r).2) r)
      have hχ : χ (c i r) = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 _ (hon i r)).self_of_nhds
      show (χ (c i r) * ρ (c i r)) • τ (c i r) = (ρ (c i r) * (p r / d r)) • deriv (c i) r
      rw [hχ, one_mul, mul_smul, div_eq_inv_mul, mul_smul, show p r • deriv (c i) r = _ from h1,
        inv_smul_smul₀ (hd0 r)]
    have hzero : ∀ r, ρ (c i r) = 0 → ∃ k : ℤ, r - q₀ i = k * (2 * Real.pi) := fun r hr => by
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hr
      obtain ⟨rfl, k, hk⟩ :=
        c.injective (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hj)))
      exact ⟨k, hk⟩
    have hρnn : ∀ r, 0 ≤ ρ (c i r) := fun r => Finset.prod_nonneg fun j _ => sq_nonneg _
    -- the congruent parameters of the rest point next before and after
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, q < q₀ i + k * (2 * Real.pi) ∧
        q₀ i + (k - 1) * (2 * Real.pi) ≤ q := by
      refine ⟨⌊(q - q₀ i) / (2 * Real.pi)⌋ + 1, ?_, ?_⟩
      · have := Int.lt_floor_add_one ((q - q₀ i) / (2 * Real.pi))
        rw [div_lt_iff₀ Real.two_pi_pos] at this
        push_cast
        linarith
      · have := Int.floor_le ((q - q₀ i) / (2 * Real.pi))
        rw [le_div_iff₀ Real.two_pi_pos] at this
        push_cast
        linarith
    have hper : ∀ k : ℤ, c i (q₀ i + k * (2 * Real.pi)) = c i (q₀ i) := fun k =>
      (c.periodic i).int_mul k (q₀ i)
    have hrest0 : ∀ k : ℤ, V (c i (q₀ i + k * (2 * Real.pi))) = 0 := fun k => by
      rw [hper]
      have : ρ (c i (q₀ i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp [V, this]
    rcases hk2.eq_or_lt with he | hlt
    · refine Eventually.of_forall fun t => ?_
      rw [← he, show ((k : ℝ) - 1) = ((k - 1 : ℤ) : ℝ) by push_cast; ring,
        hfix _ _ (hrest0 (k - 1)), hper]
      exact hq₀ i
    have hρpos : ∀ r, q₀ i + (k - 1) * (2 * Real.pi) < r → r < q₀ i + k * (2 * Real.pi) →
        0 < ρ (c i r) := fun r h1 h2 => (hρnn r).lt_of_ne' fun hr => by
      obtain ⟨n, hn⟩ := hzero r hr
      have e1 : ((k - 1 : ℤ) : ℝ) < n := by
        push_cast
        exact lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
      have e2 : ((n : ℤ) : ℝ) < k := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
      have e1' : k - 1 < n := Int.cast_lt.1 e1
      have e2' : n < k := Int.cast_lt.1 e2
      omega
    have hθt : ∀ t x, V x = 0 → θ t x = x := fun t x hx => hfix t x hx
    have hcd : ContDiff ℝ ∞ (c i) := c.contDiff i
    rcases lt_or_gt_of_ne (hd0 q) with hneg | hpos
    · -- against the parameter
      have hsign : ∀ r, d r < 0 := fun r => by
        by_contra! hle
        obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ q) (mem_univ r)
          hdc.continuousOn (show (0 : ℝ) ∈ Icc (d q) (d r) from ⟨hneg.le, hle⟩)
        exact hd0 u hu
      have hder : ∀ r, deriv (fun r => c i (-r)) r = -deriv (c i) (-r) := fun r =>
        deriv_comp_neg (f := c i) (x := r)
      have := eventually_mem_of_flow_along hθ h0 hd hadd hθt (γ := fun r => c i (-r))
        (hcd.comp contDiff_neg) (a := -q) (b := -(q₀ i + ((k : ℝ) - 1) * (2 * Real.pi)))
        (by linarith) (by rw [hder]; simpa using c.deriv_ne_zero i q)
        (by
          show V (c i (- -_)) = 0
          rw [neg_neg, show ((k : ℝ) - 1) = ((k - 1 : ℤ) : ℝ) by push_cast; ring]
          exact hrest0 _)
        (ν := fun r => -ν (-r)) (hν.comp continuous_neg).neg
        (fun r hr => neg_pos.2 (mul_neg_of_pos_of_neg
          (hρpos (-r) (by linarith [hr.2]) (by linarith [hr.1]))
          (div_neg_of_pos_of_neg (hp _) (hsign _))))
        (fun r _ => by rw [hder, smul_neg, neg_smul, neg_neg]; exact hVν _) hU
        (by
          show c i (- -_) ∈ U
          rw [neg_neg, show ((k : ℝ) - 1) = ((k - 1 : ℤ) : ℝ) by push_cast; ring, hper]
          exact hq₀ i)
      simpa using this
    · have hsign : ∀ r, 0 < d r := fun r => by
        by_contra! hle
        obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ r) (mem_univ q)
          hdc.continuousOn (show (0 : ℝ) ∈ Icc (d r) (d q) from ⟨hle, hpos.le⟩)
        exact hd0 u hu
      exact eventually_mem_of_flow_along hθ h0 hd hadd hθt hcd hk1 (c.deriv_ne_zero i q)
        (hrest0 k) hν
        (fun r hr => mul_pos (hρpos r (hlt.trans_le hr.1) hr.2) (div_pos (hp r) (hsign r)))
        (fun r _ => hVν r) hU (by rw [hper]; exact hq₀ i)
  have hall : ∀ᶠ t in atTop, ∀ x ∈ X, θ t x ∈ U := (eventually_all_finite hX).2 fun x hx => by
    obtain ⟨i, q, rfl⟩ := Knot.Link.mem_carrier.1 (hc.ge (hXZ hx))
    exact hev i q
  obtain ⟨T, hT⟩ := hall.exists
  refine ⟨fun t => θ (T * t), hθ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd),
    fun y => by simp [h0], fun r t y => by simp only [mul_add, hadd], fun t y =>
      ⟨hkeep hh (fun y => (form_crossVec _ _).1) _ y,
        hkeep hs (fun y => (form_crossVec _ _).2) _ y⟩,
    ⟨C, hC, hCW, fun t y hy => hfix _ _ (hV0 y hy)⟩, fun x hx => by simpa using hT x hx⟩

end FloerLinks.Detection

end
