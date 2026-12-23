/-
Abel's theorem on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeDecomposition
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.WeakSolution

/-!
# Abel's theorem

On a closed quotient of the half-plane two points are the zero and the pole of a multiplicative
function with unitary phases.  A divisor of degree zero is that of a meromorphic function when the
integrals of the holomorphic one-forms along a chain that it bounds vanish.

## Main results

* `FurtherTheory.Faithful.exists_hasMultiplier_sub`: multiplicative functions with one zero.
* `FurtherTheory.Faithful.hasMultiplier_one`: Abel's theorem.
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge CurveField.Complex
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli QuantumRep.SUn
open scoped ContDiff ComplexConjugate MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

/-- A local solution without `∂̄`-logarithmic derivative is meromorphic. -/
theorem meromorphicAt_of_isLocalSolution {n : ℤ} {F s : ℂ → ℂ} {w : ℂ}
    (h : IsLocalSolution n F s w) (hs : ∀ᶠ z in 𝓝 w, s z = 0) :
    MeromorphicAt F w ∧ meromorphicOrderAt F w = n := by
  obtain ⟨g, h0, hg, hb, hF⟩ := h
  have hga : AnalyticAt ℂ g w := by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [hb, hs, eventually_differentiableAt hg] with z h1 h2 h3
    exact differentiableAt_of_wirtingerBar_eq_zero h3 (by rw [h1, h2, zero_mul])
  have hm : MeromorphicAt F w := (((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow n).smul
    hga.meromorphicAt).congr (hF.mono fun z hz => hz.symm)
  exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hga, h0, hF⟩⟩

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- The phases of the exponential of an integral: `exp (2 i Im ∫ q)`. -/
def periodPhase (q : differentials ι) : Γ →* Circle where
  toFun γ := Circle.exp (2 * (primitive q (moebius (ι γ) I)).im)
  map_one' := by
    have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    rw [map_one, moebius_one hI, primitive_I, zero_im, mul_zero, Circle.exp_zero]
  map_mul' γ δ := by
    have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    rw [map_mul ι, moebius_mul _ _ hI, primitive_moebius q γ (moebius_mem _ hI), add_im, mul_add,
      Circle.exp_add]

/-- **A weak solution is a multiplicative function times a smooth function.**  The phases are those
of the holomorphic one-form whose inner products with the others are given by the solution. -/
theorem IsInvariantSolution.exists_differential (h : IsProperCocompact ι) {D : ℂ → ℤ}
    {f s : ℂ → ℂ} {P : differentials ι → ℂ} (hf : IsInvariantSolution ι D f s P) :
    ∃ q : differentials ι, HasMultiplier ι D (periodPhase q) ∧
      ∀ χ, IsCutoff ι χ → ∀ θ : differentials ι, ∫ z, χ z • (conj (q.1 z) * θ.1 z) = π * P θ := by
  have hU := isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨x, a, hx, ha, hxa⟩ := exists_eq_dz_add h (conjCLE.contDiff.comp_contDiffOn hf.contDiffOn)
    hf.isEquivariantForm
  have hxa : ∀ z ∈ upperHalfPlaneSet, s z = conj (dz x z) + conj (a z) := fun z hz => by
    rw [← map_add, ← hxa z hz]
    exact (conj_conj _).symm
  have hx1 : ContDiffOn ℝ 1 x upperHalfPlaneSet := hx.2.of_le (by norm_num)
  have hxd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ x z := fun z hz =>
    (hx1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  -- the holomorphic part
  have hae : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      a (moebius (ι γ) z) = automorphyFactor (ι γ) z ^ 2 * a z := fun γ z hz => by
    have e1 := hf.isEquivariantForm γ z hz
    have e2 := (hx.1.dz_moebius hx1 γ hz).1
    simp only [hxa _ (moebius_mem (ι γ) hz), hxa z hz, map_add, conj_conj, smul_add, e2] at e1
    have e3 := add_left_cancel e1
    rw [deriv_moebius_eq _ hz, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz))] at e3
    exact e3
  set q : differentials ι := ⟨upperHalfPlaneSet.indicator a, ha.congr fun z hz =>
    indicator_of_mem hz _, fun γ z hz => by
      rw [indicator_of_mem hz, indicator_of_mem (moebius_mem _ hz), hae γ z hz],
    fun z hz => indicator_of_notMem hz _⟩ with hq
  have hqa : ∀ z ∈ upperHalfPlaneSet, q.1 z = a z := fun z hz => indicator_of_mem hz _
  set W := primitive q with hW
  have hWd : ∀ z ∈ upperHalfPlaneSet, HasDerivAt W (a z) z := fun z hz =>
    hqa z hz ▸ hasDerivAt_primitive q hz
  have hWs : ContDiffOn ℝ ∞ W upperHalfPlaneSet := by
    have : DifferentiableOn ℂ W upperHalfPlaneSet := fun z hz =>
      (hWd z hz).differentiableAt.differentiableWithinAt
    exact ((this.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  set u : ℂ → ℂ := fun z => W z + (-1 : ℂ) * conj (W z + x z) with hu
  have hus : ContDiffOn ℝ ∞ u upperHalfPlaneSet :=
    hWs.add (contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn (hWs.add hx.2)))
  have hub : ∀ z ∈ upperHalfPlaneSet, wirtingerBar u z = -s z := fun z hz => by
    have h1 := (hWd z hz).differentiableAt
    have h2 : DifferentiableAt ℝ (fun z => W z + x z) z := (h1.restrictScalars ℝ).add (hxd z hz)
    have h3 : DifferentiableAt ℝ (fun z => conj (W z + x z)) z :=
      conjCLE.differentiableAt.comp z h2
    rw [(wirtinger_add (h1.restrictScalars ℝ) (h3.const_mul (-1))).2,
      (wirtinger_const_mul (-1) h3).2, (wirtinger_conj h2).2,
      (wirtinger_add (h1.restrictScalars ℝ) (hxd z hz)).1, (wirtinger_of_differentiableAt h1).1,
      (wirtinger_of_differentiableAt h1).2, (hWd z hz).deriv, hxa z hz, dz_eq_wirtinger, map_add]
    ring
  have huγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      exp (u (moebius (ι γ) z)) = periodPhase q γ * exp (u z) := fun γ z hz => by
    have e1 := hx.1 γ z hz
    have e2 : W (moebius (ι γ) z) = W (moebius (ι γ) I) + W z := primitive_moebius q γ hz
    rw [Pi.zero_apply, zero_add] at e1
    have e3 : W (moebius (ι γ) I) - conj (W (moebius (ι γ) I)) =
        (2 * (W (moebius (ι γ) I)).im : ℝ) * I := by
      rw [sub_conj]
    rw [show (periodPhase q γ : ℂ) = exp ((2 * (W (moebius (ι γ) I)).im : ℝ) * I) from
      Circle.coe_exp _, ← exp_add, ← e3]
    simp only [hu, e2, e1, map_add]
    congr 1
    rw [show (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) γ (x z) = x z from rfl]
    ring
  have hm : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt (fun z => f z * exp (u z)) z ∧
      meromorphicOrderAt (fun z => f z * exp (u z)) z = D z := fun z hz => by
    have h1 := (hf.isLocal z hz).mul (isLocalSolution_exp (hus.contDiffAt (hU.mem_nhds hz)))
    rw [add_zero] at h1
    exact meromorphicAt_of_isLocalSolution h1 (eventually_of_mem (hU.mem_nhds hz) fun w hw => by
      rw [Pi.add_apply, hub w hw, add_neg_cancel])
  refine ⟨q, ⟨_, fun z hz => (hm z hz).1, fun γ z hz => ?_, fun z hz => (hm z hz).2⟩,
    fun χ hχ θ => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw
    rw [hf.apply_moebius γ w hw, huγ γ w hw]
    ring
  -- the exact part is orthogonal to the holomorphic one-forms
  set k : ℂ → ℂ := fun z => conj (x z) * θ.1 z with hk
  have hθc : ContDiffOn ℝ 1 θ.1 upperHalfPlaneSet :=
    ((θ.2.1.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ
  have hkd : ContDiffOn ℝ 1 k upperHalfPlaneSet := (conjCLE.contDiff.comp_contDiffOn hx1).mul hθc
  have hkb : ∀ z ∈ upperHalfPlaneSet, dzbar k z = conj (dz x z) * θ.1 z := fun z hz => by
    have h1 := θ.2.1.differentiableAt (hU.mem_nhds hz)
    rw [dzbar_eq_wirtingerBar, (wirtinger_mul (f := fun z => conj (x z))
      (conjCLE.differentiableAt.comp z (hxd z hz)) (h1.restrictScalars ℝ)).2,
      (wirtinger_conj (hxd z hz)).2, (wirtinger_of_differentiableAt h1).2, mul_zero, add_zero,
      dz_eq_wirtinger]
  have hst := hχ.integral_dzbar_eq_zero h hkd fun γ z hz => by
    have e1 := hx.1 γ z hz
    rw [Pi.zero_apply, zero_add] at e1
    simp only [hk, e1, θ.2.2.1 γ z hz, deriv_moebius_eq _ hz]
    have := automorphyFactor_ne_zero (ι γ) hz
    rw [show (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) γ (x z) = x z from rfl]
    field_simp
  have hint : ∀ {G : ℂ → ℂ}, ContinuousOn G upperHalfPlaneSet → Integrable fun z => χ z • G z :=
    fun hG => (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul hG) hU ((tsupport_smul_subset_left _ _).trans
        hχ.tsupport_subset)).integrable_of_hasCompactSupport hχ.hasCompactSupport.smul_right
  rw [← hf.integral_eq χ hχ θ]
  have e : ∀ z, χ z • (s z * θ.1 z) = χ z • dzbar k z + χ z • (conj (q.1 z) * θ.1 z) := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · rw [← smul_add, hkb z hz, hxa z hz, hqa z hz, add_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  have hqθ : ContinuousOn (fun z => conj (q.1 z) * θ.1 z) upperHalfPlaneSet :=
    (Complex.continuous_conj.comp_continuousOn q.2.1.continuousOn).mul θ.2.1.continuousOn
  simp only [e]
  rw [integral_add (hint (continuousOn_dz hU hkd).2) (hint hqθ), hst, zero_add]

/-- A holomorphic one-form whose inner product with itself vanishes is zero. -/
theorem eq_zero_of_integral_conj_mul {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {q : differentials ι}
    (h : (∫ z, χ z • (conj (q.1 z) * q.1 z)).re = 0) : q = 0 := by
  have h1 : ∫ z, χ z • (conj (q.1 z) * q.1 z) = ∫ z, ((χ z * ‖q.1 z‖ ^ 2 : ℝ) : ℂ) :=
    integral_congr_ae (.of_forall fun z => by simp [conj_mul'])
  rw [h1, integral_complex_ofReal, ofReal_re] at h
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have := hχ.eq_zero_of_integral (η := fun z => ‖q.1 z‖ ^ 2) (q.2.1.continuousOn.norm.pow 2)
      (fun z _ => sq_nonneg _) (fun γ z hz h0 => by
        have h0 : q.1 (moebius (ι γ) z) = 0 := by simpa using h0
        rw [q.2.2.1 γ z hz] at h0
        simpa [automorphyFactor_ne_zero _ hz] using h0) h hz
    simpa using this
  · exact q.2.2.2 z hz

/-- A weak solution gives a multiplicative function.  Its phases are trivial when the solution is
orthogonal to the holomorphic one-forms. -/
theorem IsInvariantSolution.exists_hasMultiplier (h : IsProperCocompact ι) {D : ℂ → ℤ}
    {f s : ℂ → ℂ} {P : differentials ι → ℂ} (hf : IsInvariantSolution ι D f s P) :
    ∃ F, HasMultiplier ι D F ∧ ((∀ q, P q = 0) → F = 1) := by
  obtain ⟨q, hq, hqP⟩ := hf.exists_differential h
  refine ⟨_, hq, fun hP => ?_⟩
  obtain ⟨χ, hχ₁, hχ₂, hχ₃, hχ₄, hχ₅⟩ := h.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨hχ₁, hχ₂, hχ₃, hχ₄, hχ₅⟩
  rw [eq_zero_of_integral_conj_mul (q := q) hχ (by rw [hqP χ hχ q, hP q, mul_zero, zero_re])]
  refine MonoidHom.ext fun γ => ?_
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h4 : primitive (0 : differentials ι) (moebius (ι γ) I) = 0 :=
    eqOn_of_hasDerivAt (q := fun _ => 0) (G := fun _ => 0)
      (fun z hz => hasDerivAt_primitive (0 : differentials ι) hz) (fun z _ => hasDerivAt_const z 0)
      (primitive_I _) (moebius_mem _ hI)
  show Circle.exp (2 * (primitive (0 : differentials ι) (moebius (ι γ) I)).im) = 1
  rw [h4, zero_im, mul_zero, Circle.exp_zero]

variable (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)

include hfree

/-- **Multiplicative functions with one zero and one pole**: their phases are unitary. -/
theorem exists_hasMultiplier_sub (h : IsProperCocompact ι) {p q : ℂ} (hp : p ∈ upperHalfPlaneSet)
    (hq : q ∈ upperHalfPlaneSet) :
    ∃ F, HasMultiplier ι (orbitDivisor ι p - orbitDivisor ι q) F := by
  obtain ⟨f, s, hf⟩ := exists_isInvariantSolution h hfree hp hq
  obtain ⟨F, hF, -⟩ := hf.exists_hasMultiplier h
  exact ⟨F, hF⟩

/-- **Abel's theorem**: two pairs of points are the zeros and the poles of a meromorphic function on
the quotient when the integrals of the holomorphic one-forms between them add up to zero. -/
theorem hasMultiplier_one (h : IsProperCocompact ι) {p₁ p₂ q₁ q₂ : ℂ}
    (hp₁ : p₁ ∈ upperHalfPlaneSet) (hp₂ : p₂ ∈ upperHalfPlaneSet) (hq₁ : q₁ ∈ upperHalfPlaneSet)
    (hq₂ : q₂ ∈ upperHalfPlaneSet)
    (h0 : ∀ θ : differentials ι, (primitive θ q₁ - primitive θ p₁) +
      (primitive θ q₂ - primitive θ p₂) = 0) :
    HasMultiplier ι (orbitDivisor ι q₁ - orbitDivisor ι p₁ + orbitDivisor ι q₂ -
      orbitDivisor ι p₂) 1 := by
  obtain ⟨f, s, hf⟩ := exists_isInvariantSolution h hfree hq₁ hp₁
  obtain ⟨f', s', hf'⟩ := exists_isInvariantSolution h hfree hq₂ hp₂
  obtain ⟨F, hF, h1⟩ := (hf.mul hf').exists_hasMultiplier h
  rw [h1 h0, ← add_sub_assoc] at hF
  exact hF

end FurtherTheory.Faithful
