/-
Holomorphic forms of a flat unitary bundle that vanish to high order at a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Sobolev
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Correction
import Mathlib.Analysis.Matrix.Normed

/-!
# The order of holomorphic forms at a point

The holomorphic forms with values in a flat unitary bundle over a closed surface have finite
dimension, so their orders at a point are bounded.  The order is detected by the integrals against
`∂̄` of cut-off poles.

## Main definitions

* `LaszloRoute.polar`, `LaszloRoute.polarBar`: the cut-off poles and their derivatives `∂̄`.

## Main results

* `LaszloRoute.exists_order`: the orders of the holomorphic forms are bounded.
* `LaszloRoute.exists_detecting`: finitely many cut-off poles detect the dual forms.
-/

noncomputable section

open Set Filter Topology MeasureTheory FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff

namespace LaszloRoute

/-- The cut-off pole of order `m + 1` at `q`. -/
def polar (q : ℂ) (m : ℕ) (y : ℂ) : ℂ :=
  (y - q)⁻¹ ^ m * cutPole y q

/-- The derivative `∂̄` of the cut-off pole, off `q`. -/
def polarBar (q : ℂ) (m : ℕ) (y : ℂ) : ℂ :=
  (y - q)⁻¹ ^ m * cutPoleBar y q

variable {q y : ℂ}

/-- Near the pole the derivative vanishes. -/
theorem eventually_cutPoleBar_eq_zero (hq : q ∈ upperHalfPlaneSet) :
    ∀ᶠ y in 𝓝 q, cutPoleBar y q = 0 := by
  have h1 : ∀ᶠ y in 𝓝 q, diagCutoff y q = 1 :=
    (Continuous.prodMk_left q).continuousAt.eventually (eventually_diagCutoff_eq_one hq)
  filter_upwards [h1.eventually_nhds] with y hy
  have e : (fun u => (diagCutoff u q : ℂ)) =ᶠ[𝓝 y] fun _ => 1 := hy.mono fun u hu => congrArg _ hu
  rw [cutPoleBar, (dz_congr e).2]
  simp [dzbar]

/-- The power of the pole is holomorphic off the point. -/
theorem differentiableAt_inv_pow (m : ℕ) (h : y ≠ q) :
    DifferentiableAt ℂ (fun y => (y - q)⁻¹ ^ m) y :=
  ((differentiableAt_id.sub_const q).inv (sub_ne_zero.2 h)).pow m

/-- The derivative of the cut-off pole is smooth. -/
theorem contDiff_polarBar (hq : q ∈ upperHalfPlaneSet) (m : ℕ) : ContDiff ℝ ∞ (polarBar q m) :=
  contDiff_iff_contDiffAt.2 fun y => by
    rcases eq_or_ne y q with rfl | h
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_cutPoleBar_eq_zero hq] with u hu
      rw [polarBar, hu, mul_zero]
    · refine ContDiffAt.mul ?_ ((contDiffAt_cutPoleBar hq).comp y (f := fun y => (y, q))
        (by fun_prop))
      exact ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 h)).pow m

/-- The derivative `∂̄` of the cut-off pole. -/
theorem dzbar_polar (hq : q ∈ upperHalfPlaneSet) (m : ℕ) (h : y ≠ q) :
    ContDiffAt ℝ ∞ (polar q m) y ∧ dzbar (polar q m) y = polarBar q m y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => cutPole y q) y :=
    (contDiffAt_cutPole hq h).comp y (f := fun y => (y, q)) (by fun_prop)
  refine ⟨((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 h)).pow m |>.mul h1, ?_⟩
  exact (dzbar_mul (differentiableAt_inv_pow m h) (h1.differentiableAt (by simp))).trans
    (by rw [dzbar_cutPole hq h, polarBar])

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The cut-off poles vanish outside a compact set. -/
theorem exists_isCompact_polar (hq : q ∈ upperHalfPlaneSet) : ∃ L, IsCompact L ∧
    L ⊆ upperHalfPlaneSet ∧ ∀ m, ∀ y ∉ L, polar q m y = 0 ∧ polarBar q m y = 0 := by
  obtain ⟨L, hL, hLU, hL'⟩ := exists_isCompact_diagCutoff hq
  refine ⟨L, hL, hLU, fun m y hy => ?_⟩
  obtain ⟨h1, h2⟩ := cutPole_eq_zero hq (by_contra fun hn => hy (hL'.self_of_nhds y hn))
  exact ⟨by rw [polar, h1, mul_zero], by rw [polarBar, h2, mul_zero]⟩

/-- The derivative of the cut-off pole in a direction is a test function. -/
theorem isTestFunction_polarBar (hq : q ∈ upperHalfPlaneSet) (m : ℕ) (b : A) :
    IsTestFunction fun y => polarBar q m y • b := by
  obtain ⟨L, hL, hLU, hL'⟩ := exists_isCompact_polar hq
  have hs : tsupport (fun y => polarBar q m y • b) ⊆ L :=
    closure_minimal (fun y hy => by_contra fun hn => hy (by
      simp only [(hL' m y hn).2, zero_smul])) hL.isClosed
  exact ⟨(contDiff_polarBar hq m).smul contDiff_const,
    hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLU⟩

/-- **The integrals against the derivatives of the cut-off poles detect the order** of a holomorphic
function at the pole. -/
theorem exists_eq_pow_mul (hq : q ∈ upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {n : ℕ}
    (h0 : ∀ m < n, ∫ z in upperHalfPlaneSet, g z * polarBar q m z = 0) :
    ∃ k, DifferentiableOn ℂ k upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
      g z = (z - q) ^ n * k z := by
  induction n with
  | zero => exact ⟨g, hg, fun z _ => by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, hgk⟩ := ih fun m hm => h0 m (hm.trans n.lt_succ_self)
    have h1 : k q = 0 := by
      rw [← neg_eq_zero, ← integral_mul_cutPoleBar hk hq, ← h0 n n.lt_succ_self]
      refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
      rcases eq_or_ne z q with rfl | h
      · simp only [polarBar, (eventually_cutPoleBar_eq_zero hq).self_of_nhds, mul_zero]
      · rw [hgk z hz, polarBar, inv_pow]
        field_simp [sub_ne_zero.2 h]
    refine ⟨dslope k q, (Complex.differentiableOn_dslope
      (isOpen_upperHalfPlaneSet.mem_nhds hq)).2 hk, fun z hz => ?_⟩
    have h2 := sub_smul_dslope k q z
    rw [h1, sub_zero, smul_eq_mul] at h2
    rw [hgk z hz, ← h2]
    ring

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Equivariant holomorphic forms with the same square integrable class agree. -/
theorem eqOn_of_holomorphicClass_eq (h : IsProperCocompact ι) {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {f f' : holomorphicForms ι R}
    (hf : hχ.holomorphicClass R f = hχ.holomorphicClass R f') :
    EqOn f.1 f'.1 upperHalfPlaneSet := by
  have hc := f.2.2.continuousOn
  have hc' := f'.2.2.continuousOn
  have hf' : (hχ.memLp hc).toLp f.1 = (hχ.memLp hc').toLp f'.1 := hf
  have h1 : (fun z => χ z • f.1 z) =ᵐ[volume.restrict upperHalfPlaneSet]
      fun z => χ z • f'.1 z := ae_restrict_of_ae (by
    filter_upwards [hχ.smul_toLp_ae hc, hχ.smul_toLp_ae hc'] with z h1 h2
    rw [← h1, ← h2, hf'])
  have h2 := Measure.eqOn_open_of_ae_eq h1 isOpen_upperHalfPlaneSet
    (hχ.contDiff.continuous.continuousOn.smul hc) (hχ.contDiff.continuous.continuousOn.smul hc')
  intro z hz
  obtain ⟨γ, hγ⟩ : ∃ γ, χ (moebius (ι γ) z) ≠ 0 := by
    by_contra! hn
    have h3 := hχ.finsum_smul (V := ℂ) h hz 1
    simp [hn] at h3
  have h3 := smul_right_injective V hγ (h2 (moebius_mem (ι γ) hz))
  exact (R γ).injective (by rw [← f.2.1 γ z hz, ← f'.2.1 γ z hz, h3])

/-- **The orders of the holomorphic forms of a flat unitary bundle** at a point are bounded. -/
theorem exists_order [Group.FG Γ] (h : IsProperCocompact ι) (R : Γ →* (V ≃ₗᵢ[ℂ] V))
    (hq : q ∈ upperHalfPlaneSet) : ∃ n : ℕ, ∀ f ∈ holomorphicForms ι R,
      (∃ k : ℂ → V, DifferentiableOn ℂ k upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
        f z = (z - q) ^ n • k z) → ∀ z ∈ upperHalfPlaneSet, f z = 0 := by
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  have := hχ.finiteDimensional_holomorphic (R := R) h inferInstance
  let S : ℕ → Submodule ℂ (holomorphicForms ι R) := fun n =>
    { carrier := {f | ∃ k : ℂ → V, DifferentiableOn ℂ k upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, f.1 z = (z - q) ^ n • k z}
      add_mem' := fun {f f'} ⟨k, hk, e⟩ ⟨k', hk', e'⟩ => ⟨fun z => k z + k' z, hk.add hk',
        fun z hz => by rw [smul_add, ← e z hz, ← e' z hz]; rfl⟩
      zero_mem' := ⟨fun _ => 0, differentiableOn_const _, fun z _ => by simp⟩
      smul_mem' := fun c f ⟨k, hk, e⟩ => ⟨fun z => c • k z, hk.const_smul c,
        fun z hz => by rw [smul_comm, ← e z hz]; rfl⟩ }
  have hS : Antitone S := antitone_nat_of_succ_le fun n f ⟨k, hk, e⟩ =>
    ⟨fun z => (z - q) • k z, (differentiableOn_id.sub_const q).smul hk, fun z hz => by
      rw [e z hz, pow_succ, mul_smul]⟩
  let c := (hχ.holomorphicClass R).rangeRestrict
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n => OrderDual.toDual ((S n).map c), fun _ _ hab => Submodule.map_mono (hS hab)⟩ :
      ℕ →o (Submodule ℂ (LinearMap.range (hχ.holomorphicClass R)))ᵒᵈ)
  refine ⟨n, fun f hf hk => ?_⟩
  have hord : ∀ k : ℕ, k ≤ analyticOrderAt f q := fun k => by
    have h1 : c ⟨f, hf⟩ ∈ (S (max n k)).map c := by
      have e : (S n).map c = (S (max n k)).map c := hn _ (le_max_left _ _)
      exact e ▸ Submodule.mem_map_of_mem hk
    obtain ⟨f', hf', e⟩ := h1
    obtain ⟨l, hl, e'⟩ := hS (le_max_right n k) hf'
    have h2 := eqOn_of_holomorphicClass_eq h hχ (congrArg Subtype.val e)
    have hn := isOpen_upperHalfPlaneSet.mem_nhds hq
    exact (natCast_le_analyticOrderAt (hf.2.analyticAt hn)).2 ⟨l, hl.analyticAt hn,
      eventually_of_mem hn fun z hz => (h2 hz).symm.trans (e' z hz)⟩
  have h0 := analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 hord)
  exact (hf.2.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hq h0

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The dual of a unitary representation, by isometries. -/
def dualHom (ρ : Γ →* Matrix.unitaryGroup n ℂ) :
    Γ →* (EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp
    { toFun := fun γ => ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n) ((ρ γ).1.map star),
        Unitary.map_mem _ (Matrix.UnitaryGroup.map_star (ρ γ)).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun γ δ => Subtype.ext (by simp [Matrix.map_mul]) }

/-- **Finitely many cut-off poles detect the dual forms** of a flat unitary bundle. -/
theorem exists_detecting [Group.FG Γ] (h : IsProperCocompact ι)
    (ρ : Γ →* Matrix.unitaryGroup n ℂ) {j : Γ → ℂ → Matrix n n ℂ}
    (hj : ∀ γ, ∀ z ∈ upperHalfPlaneSet, j γ z = star (ρ γ).1) (hq : q ∈ upperHalfPlaneSet) :
    ∃ m : ℕ, ∀ φ, IsDualForm ι j φ → (∀ k : Fin m × n × n,
      ∫ z in upperHalfPlaneSet, φ z (polarBar q k.1 z • Matrix.single k.2.1 k.2.2 1) = 0) →
        ∀ z ∈ upperHalfPlaneSet, φ z = 0 := by
  obtain ⟨m, hm⟩ := exists_order h (dualHom ρ) hq
  refine ⟨m, fun φ hφ h0 z hz => ?_⟩
  have hs : ∀ z (M : Matrix n n ℂ), φ z M =
      ∑ c, ∑ d, M c d * φ z (Matrix.single c d 1) := fun z M => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have h1 : ∀ b, ∀ z ∈ upperHalfPlaneSet,
      (WithLp.toLp 2 fun a => φ z (Matrix.single a b 1) : EuclideanSpace ℂ n) = 0 := by
    intro b
    refine hm _ ⟨fun γ z hz => ?_, (differentiableOn_euclidean (𝕜 := ℂ)).2 fun a =>
      hφ.differentiableOn _⟩ ?_
    · refine (WithLp.ofLp_injective 2) (funext fun a => ?_)
      refine (hφ.deriv_mul γ z hz _).trans ?_
      rw [hj γ z hz, hs]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b (fun d _ hd => by
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hd, zero_mul]) (by simp)]
      simp
    · choose k hk hφk using fun a => exists_eq_pow_mul hq (n := m)
        (hφ.differentiableOn (Matrix.single a b 1)) fun k hk => by
          have h2 := h0 ⟨⟨k, hk⟩, a, b⟩
          simpa only [map_smul, smul_eq_mul, mul_comm] using h2
      exact ⟨fun z => WithLp.toLp 2 fun a => k a z, (differentiableOn_euclidean (𝕜 := ℂ)).2 hk,
        fun z hz => WithLp.ofLp_injective 2 (funext fun a => hφk a z hz)⟩
  ext M
  rw [hs]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  rw [show φ z (Matrix.single c d 1) = 0 from congrArg (fun v => v.ofLp c) (h1 d z hz), mul_zero]

end LaszloRoute

end
