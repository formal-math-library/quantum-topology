/-
The series that Garoufalidis, Gu and Mariño print for the figure-eight knot.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Canon.Lemmas.KnotResurgence.RegularPairCriticalPoints

/-!
# The printed series of the figure-eight knot

The two regular ideal tetrahedra of the figure-eight knot complement have two solutions of their
gluing equations, `e^(π i / 3)` and `e^(-π i / 3)`, which form one Galois orbit.  The series printed
by Garoufalidis, Gu and Mariño are a family of expansions of the state integral there, and twice `i`
times the one-loop invariant is the inverse square of their leading coefficients.

* `FurtherNotions.FigureEightSeries.exists_isGaloisFamily`: the family.
* `FurtherNotions.FigureEightSeries.im_action`: the exponents of every family.
-/

noncomputable section

open Complex NeumannZagierDatum NeumannZagierDatum.ConjugateSeries
  NeumannZagierDatum.RegularPairCriticalPoints

open scoped Real

namespace FurtherNotions.FigureEightSeries

/-- The two solutions are both critical points, and the whole Galois orbit. -/
theorem galoisOrbit_regularPair :
    regularPair.galoisOrbit = regularPair.nondegenerateCriticalPoints := by
  rw [nondegenerateCriticalPoints_regularPair]
  refine Set.Subset.antisymm (fun z ⟨σ, hσ⟩ => ?_) ?_
  · rcases map_regularShape σ with h | h
    · exact Or.inl (funext fun t => (hσ t).trans h)
    · exact Or.inr (funext fun t => (hσ t).trans h)
  · rintro z (rfl | rfl)
    exacts [⟨RingHom.id ℂ, fun _ => rfl⟩, ⟨starRingEnd ℂ, fun _ => rfl⟩]

/-- The datum at a conjugate solution depends on the solution alone. -/
theorem conjugate_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    {σ σ' : ℂ →+* ℂ} (h : ∀ t, σ (D.z t) = σ' (D.z t)) : D.conjugate σ = D.conjugate σ' := by
  have : (fun t => σ (D.z t)) = fun t => σ' (D.z t) := funext h
  simp only [conjugate, this]

/-- Twice `i` times the conjugate of the one-loop invariant is `√3` at `e^(-π i / 3)` and `-√3` at
`e^(π i / 3)`. -/
theorem torsion_eq (σ : ℂ →+* ℂ) :
    (σ regularShape = starRingEnd ℂ regularShape → 2 * I * σ regularPair.oneLoop = Real.sqrt 3) ∧
      (σ regularShape = regularShape → 2 * I * σ regularPair.oneLoop = -Real.sqrt 3) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : regularPair.conjugate σ = regularPair.conjugate (starRingEnd ℂ) :=
      conjugate_congr _ fun _ => h
    rw [← oneLoop_conjugate, e, oneLoop_regularPair_conj]
    linear_combination (-(Real.sqrt 3 : ℂ)) * I_sq
  · have e : regularPair.conjugate σ = regularPair.conjugate (RingHom.id ℂ) :=
      conjugate_congr _ fun _ => h
    rw [← oneLoop_conjugate, e, oneLoop_conjugate, RingHom.id_apply, oneLoop_regularPair]
    linear_combination (Real.sqrt 3 : ℂ) * I_sq

/-- The normalised series starts with `1` and `A₁ + n / 24`. -/
theorem coeff_normalisedSeries {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    (n : ℤ) : PowerSeries.coeff 0 (D.normalisedSeries n) = 1 ∧
      PowerSeries.coeff 1 (D.normalisedSeries n) =
        PowerSeries.coeff 1 D.perturbativeSeries + (n : ℂ) / 24 := by
  have h0 : PowerSeries.coeff 0 D.perturbativeSeries = 1 := by
    rw [perturbativeSeries, PowerSeries.coeff_mk, mul_zero,
      coeff_exp_subst _ (constantCoeff_exponentSeries D)]
    simp [MvPolynomial.gaussianAverage]
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
  simp [normalisedSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, PowerSeries.coeff_exp, h0]

/-- **The printed series are a family on the Galois orbit**: at `p = e^(-π i / 3)` the exponent is
`i Vol` and the series `3^(-1/4) (1 + 11 ħ / (72 √-3) + ⋯)`, at `q = e^(π i / 3)` the exponent is
`-i Vol` and the series `i 3^(-1/4) (1 - 11 ħ / (72 √-3) + ⋯)`. -/
theorem exists_isGaloisFamily :
    ∃ (F : Resurgence.ExponentialFamily regularPair.galoisOrbit) (p q : regularPair.galoisOrbit),
      regularPair.IsGaloisFamily F ∧ ((p : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape) ∧
      ((q : Fin 2 → ℂ) = fun _ => regularShape) ∧ p ≠ q ∧ (∀ r, r = p ∨ r = q) ∧
      (F.action p = I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧
        PowerSeries.coeff 0 (F.series p) = (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) ∧
        PowerSeries.coeff 1 (F.series p) = (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) * (2 * π * I) *
          (11 / (72 * (I * Real.sqrt 3)))) ∧
      (F.action q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) ∧
        PowerSeries.coeff 0 (F.series q) = I * (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) ∧
        PowerSeries.coeff 1 (F.series q) = I * (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) * (2 * π * I) *
          -(11 / (72 * (I * Real.sqrt 3)))) ∧
      ∀ (r : regularPair.galoisOrbit) (σ : ℂ →+* ℂ),
        (∀ t, (r : Fin 2 → ℂ) t = σ (regularPair.z t)) →
        PowerSeries.constantCoeff (F.series r) ^ 2 * (2 * I * σ regularPair.oneLoop) = 1 := by
  classical
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) := ⟨_, rfl⟩
  have hr : c ^ 2 * Real.sqrt 3 = 1 := by
    rw [hc, ← ofReal_pow, Real.sq_sqrt (by positivity), ← ofReal_mul, inv_mul_cancel₀ h3.ne',
      ofReal_one]
  simp only [← hc]
  let F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints :=
    { action := fun p => if (p : Fin 2 → ℂ) = fun _ => regularShape then
          -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) else I * (Hyperbolic.figureEightVolume 0 : ℂ)
      series := fun p => if (p : Fin 2 → ℂ) = fun _ => regularShape then
          (I * c) • PowerSeries.rescale (2 * π * I) (regularPair.normalisedSeries 3)
        else c • PowerSeries.rescale (2 * π * I)
          ((regularPair.conjugate (starRingEnd ℂ)).normalisedSeries 3) }
  have hne := conj_regularShape_ne.symm
  obtain ⟨hA, hA'⟩ := coeff_one_regularPair_two
  have hF : regularPair.IsSolutionFamily F := by
    refine ⟨by simp [regularPair, Matrix.det_fin_two], -3, 3, -I, ?_, fun ⟨z, hz⟩ => ?_⟩
    · rw [neg_pow, show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]
      norm_num
    have hz' := hz
    rw [nondegenerateCriticalPoints_regularPair] at hz'
    rcases hz' with rfl | rfl
    · rw [show regularPair.atCriticalPoint hz.1 = regularPair from rfl]
      refine ⟨by simpa [F] using isLeadingValue_regularPair_two.1, I * c, ?_, by simp [F]⟩
      rw [oneLoop_regularPair, mul_pow, I_sq]
      linear_combination (-I) * hr
    · rw [show regularPair.atCriticalPoint hz.1 = regularPair.conjugate (starRingEnd ℂ) from rfl]
      refine ⟨by simpa [F, hne] using isLeadingValue_regularPair_two.2, c, ?_, by simp [F, hne]⟩
      rw [oneLoop_regularPair_conj]
      linear_combination (-I) * hr
  have hle := galoisOrbit_regularPair.le
  let G : Resurgence.ExponentialFamily regularPair.galoisOrbit :=
    ⟨F.action ∘ Set.inclusion hle, F.series ∘ Set.inclusion hle⟩
  let p : regularPair.galoisOrbit :=
    ⟨fun _ => starRingEnd ℂ regularShape, starRingEnd ℂ, fun _ => rfl⟩
  let q : regularPair.galoisOrbit := ⟨fun _ => regularShape, RingHom.id ℂ, fun _ => rfl⟩
  have hpq (r : regularPair.galoisOrbit) : r = p ∨ r = q := by
    have h := hle r.2
    rw [nondegenerateCriticalPoints_regularPair] at h
    exact h.symm.imp Subtype.ext Subtype.ext
  have hp0 : PowerSeries.coeff 0 (G.series p) = c := by
    simp [G, F, p, hne, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  have hq0 : PowerSeries.coeff 0 (G.series q) = I * c := by
    simp [G, F, q, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  refine ⟨G, p, q, ⟨subset_rfl, F, hF, fun r => ⟨hle r.2, rfl, rfl⟩⟩, rfl, rfl,
    fun h => hne (congrArg Subtype.val h), hpq, ⟨?_, hp0, ?_⟩, ⟨?_, hq0, ?_⟩, fun r σ hσ => ?_⟩
  · simp [G, F, p, hne]
  · simp [G, F, p, hne, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).2, hA']
    ring
  · simp [G, F, q]
  · simp [G, F, q, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).2, hA]
    ring
  · rcases hpq r with rfl | rfl
    · rw [(torsion_eq σ).1 (hσ 0).symm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp0, hr]
    · rw [(torsion_eq σ).2 (hσ 0).symm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0]
      linear_combination hr - c ^ 2 * Real.sqrt 3 * I_sq

/-- In every family the growth at `e^(-π i / 3)` is the volume. -/
theorem im_action {F : Resurgence.ExponentialFamily regularPair.galoisOrbit}
    (hF : regularPair.IsGaloisFamily F) (p : regularPair.galoisOrbit)
    (hp : (p : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape) :
    (F.action p).im = Hyperbolic.figureEightVolume 0 := by
  obtain ⟨-, G, ⟨-, m, n, ω, -, h⟩, hF⟩ := hF
  obtain ⟨z, hz⟩ := p
  obtain rfl := hp
  obtain ⟨h', hV, -⟩ := hF ⟨_, hz⟩
  obtain ⟨μ, hμ⟩ := (exists_eq_of_isLeadingValue_regularPair m _).2
    (show (regularPair.conjugate (starRingEnd ℂ)).IsLeadingValue m _ from (h ⟨_, h'⟩).1)
  rw [hV, hμ]
  simp [← ofReal_pow]

/-- The family at the conjugates stays one if all exponents are shifted by one multiple of
`π² / 6`. -/
theorem isGaloisFamily_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}
    {F : Resurgence.ExponentialFamily D.galoisOrbit} (hF : D.IsGaloisFamily F) (j : ℤ) :
    D.IsGaloisFamily ⟨fun p => F.action p + j * (π ^ 2 / 6 : ℝ), F.series⟩ := by
  obtain ⟨hP, G, ⟨hB, m, n, ω, hω, hG⟩, hF⟩ := hF
  refine ⟨hP, ⟨fun p => G.action p + j * (π ^ 2 / 6 : ℝ), G.series⟩,
    ⟨hB, m + j, n, ω, hω, fun p => ?_⟩, fun p => ?_⟩
  · obtain ⟨⟨Z, Z'', h₁, h₂, h₃⟩, h₄⟩ := hG p
    refine ⟨⟨Z, Z'', h₁, h₂, ?_⟩, h₄⟩
    push_cast at h₃ ⊢
    linear_combination h₃
  · obtain ⟨h, h₁, h₂⟩ := hF p
    exact ⟨h, congrArg (· + _) h₁, h₂⟩

end FurtherNotions.FigureEightSeries

end
