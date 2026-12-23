/-
The series of a path that is moved across the cycles.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Cases

/-!
# Independence of the path

The theta functions are quasi-periodic, so that the weighted means at an argument moved by the
periods of some cycles are those of the series moved by these cycles.  Hence the series of the
non-perturbative root does not change if its path is moved across the cycles.

## Main results

* `FurtherTheory.thetaMean_add_period`: the means at an argument moved by periods.
* `FurtherTheory.finitePartSeries_congr`: the series of a chain depends on the integrals of
  one-forms over the chain only.
* `FurtherTheory.IsRamifiedRoot.series_eq`: the series depends on the homology class of the path.
-/

noncomputable section

open Filter Set TopologicalRecursion RiemannSurface
open scoped Real Matrix Topology

namespace FurtherTheory

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (μ ν w : Fin g → ℂ) (m n : Fin g → ℤ)

/-- The terms of the theta function at an argument moved by periods agree with the others up to a
shift and a factor. -/
theorem thetaTerm_add_period (hτ : τ.IsSymm) (p : Fin g → ℤ) :
    thetaTerm τ μ ν (w + ((fun i => (n i : ℂ)) + τ *ᵥ fun i => (m i : ℂ))) p =
      Complex.exp (2 * π * Complex.I * ∑ i, n i * μ i - π * Complex.I *
          ((fun i => (m i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (m i : ℂ)) -
        2 * π * Complex.I * ((w + ν) ⬝ᵥ fun i => (m i : ℂ))) * thetaTerm τ μ ν w (p + m) := by
  set M : Fin g → ℂ := fun i => (m i : ℂ) with hM
  set N : Fin g → ℂ := fun i => (n i : ℂ) with hN
  set x : Fin g → ℂ := fun i => (p i : ℂ) + μ i with hx
  have h0 : (fun i => (((p + m) i : ℤ) : ℂ) + μ i) = x + M := by
    funext i
    simp only [hx, hM, Pi.add_apply, Int.cast_add]
    ring
  have h1 : M ⬝ᵥ τ *ᵥ x = x ⬝ᵥ τ *ᵥ M := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hτ.eq, dotProduct_comm]
  have h2 : N ⬝ᵥ x = ((∑ i, n i * p i : ℤ) : ℂ) + ∑ i, n i * μ i := by
    simp only [hN, hx, dotProduct, Int.cast_sum, ← Finset.sum_add_distrib, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∀ u, thetaTerm τ μ ν u p = Complex.exp
      (π * Complex.I * (x ⬝ᵥ τ *ᵥ x) + 2 * π * Complex.I * ((u + ν) ⬝ᵥ x)) := fun _ => rfl
  have h4 : thetaTerm τ μ ν w (p + m) = Complex.exp (π * Complex.I * ((x + M) ⬝ᵥ τ *ᵥ (x + M)) +
      2 * π * Complex.I * ((w + ν) ⬝ᵥ (x + M))) := by
    rw [← h0]
    rfl
  rw [h3, h4, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ i, n i * p i, ?_⟩
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, h1, h2, dotProduct_comm (τ *ᵥ M) x]
  ring

/-- The means at an argument moved by the periods of cycles are those of the series moved by these
cycles. -/
theorem thetaMean_add_period (hτ : τ.IsSymm) (F : (Fin g → ℂ) → PowerSeries ℂ) :
    thetaMean τ μ ν (w + ((fun i => (n i : ℂ)) + τ *ᵥ fun i => (m i : ℂ))) F =
      thetaMean τ μ ν w fun x => F (x - fun i => (m i : ℂ)) := by
  have h : ∀ p : Fin g → ℤ, (fun i => (p i : ℂ) + μ i) =
      (fun i => (((p + m) i : ℤ) : ℂ) + μ i) - fun i => (m i : ℂ) := fun p => funext fun i => by
    rw [Pi.sub_apply, Pi.add_apply, Int.cast_add]
    ring
  refine congrArg PowerSeries.evalNegHom (PowerSeries.ext fun χ => ?_)
  simp only [PowerSeries.coeff_mk, thetaWithCharacteristic, thetaTerm_add_period μ ν w m n hτ,
    mul_assoc, tsum_mul_left]
  have e : ∀ f : (Fin g → ℤ) → ℂ, ∑' p, f (p + m) = ∑' p, f p := (Equiv.addRight m).tsum_eq
  rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _), e (thetaTerm τ μ ν w), ← e fun p =>
    thetaTerm τ μ ν w p * PowerSeries.coeff χ (F ((fun i => (p i : ℂ) + μ i) - fun i => (m i : ℂ)))]
  simp only [← h]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {S : EynardOrantin.SpectralCurve x ℓ A B}
  {z z' : ℝ → ℂ}

/-- Every form `ω^h_n` of the curve with `2h - 2 + n > 0` is a sum of products of one-forms of the
set `Φ`, off the ramification points. -/
def IsSpannedBy (S : EynardOrantin.SpectralCurve x ℓ A B) (Φ : Set (X → ℂ)) : Prop :=
  ∀ h n, 2 < 2 * h + n → ∃ (N : ℕ) (k : Fin N → ℂ) (φ : Fin N → X → ℂ), (∀ a, φ a ∈ Φ) ∧
    ∀ q : Fin n → X, (∀ i, q i ∉ S.ramification) → S.form h n q = ∑ a, k a * ∏ i, φ a (q i)

/-- The series of a chain depends on the integrals of one-forms over the chain only. -/
theorem finitePartSeries_congr {Φ : Set (X → ℂ)} (hΦ : IsSpannedBy S Φ)
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (hz' : Tendsto z' (𝓝[>] 0) (𝓝[≠] 0))
    {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℂ} {w' : κ → ℂ} {γ : ι → ℝ → X}
    {γ' : κ → ℝ → X} (hγ : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, γ j t ∉ S.ramification)
    (hγ' : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, γ' j t ∉ S.ramification)
    (h : ∀ φ ∈ Φ, ∃ (c : ι → ℂ) (c' : κ → ℂ), (∀ j, HasFinitePart z (formAlong φ (γ j)) (c j)) ∧
      (∀ j, HasFinitePart z' (formAlong φ (γ' j)) (c' j)) ∧ ∑ j, w j * c j = ∑ j, w' j * c' j) :
    finitePartSeries S z w γ = finitePartSeries S z' w' γ' := by
  have key : ∀ l n, 2 < 2 * l + n →
      ∑ e : Fin n → ι, (∏ i, w (e i)) * iteratedFinitePart z n (γ ∘ e) (S.form l n) =
        ∑ e : Fin n → κ, (∏ i, w' (e i)) * iteratedFinitePart z' n (γ' ∘ e) (S.form l n) := by
    intro l n hn
    obtain ⟨N, k, φ, hφ, hS⟩ := hΦ l n hn
    choose c c' hc hc' hcc using fun a => h (φ a) (hφ a)
    rw [sum_iteratedFinitePart hz (fun q hq => hS q fun i => ?_) hc,
      sum_iteratedFinitePart hz' (fun q hq => hS q fun i => ?_) hc']
    · simp only [hcc]
    · obtain ⟨j, t, ht, e⟩ := hq i
      exact e ▸ hγ' j t ht
    · obtain ⟨j, t, ht, e⟩ := hq i
      exact e ▸ hγ j t ht
  rw [finitePartSeries, finitePartSeries]
  congr 3
  funext χ
  split_ifs with hχ
  · rfl
  · exact Finset.sum_congr rfl fun l _ => congrArg _ (key l _ (by omega))

variable {η : Fin g → X → ℂ} {σ : X → X} {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ}
  {vA vB : Fin g → ℝ → ℂ} {γ γ' : ℝ → X} {v v' : ℝ → ℂ} {ħ r r' : ℂ} {T T' : PowerSeries ℂ}

/-- The coordinate tends to `0` at the ramification point, and is not `0` near it. -/
theorem IsRamifiedRoot.tendsto_coordinate
    (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T) (ha : γ 0 ∈ S.ramification) :
    Tendsto z (𝓝[>] 0) (𝓝[≠] 0) := by
  obtain ⟨_, _, _, _, hz, hz2, h0, hr, _⟩ :=
    Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  have h1 : z 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by
    simp [hz2 0 (left_mem_Icc.2 zero_le_one)])
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [← h1]
    exact (hz 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  · filter_upwards [hr.eventually_ne (pow_ne_zero 2 h0)] with s hs
    exact left_ne_zero_of_mul hs

/-- The series of the root depends on the homology class of the path only: it is the same for a
path `γ'` that differs from `γ` by the cycles `∑ i, n i A i + m i B i`, if both are taken together
with their images under the involution. -/
theorem IsRamifiedRoot.series_eq (h : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (h' : IsRamifiedRoot S hη hσ vA vB μ ν γ' v' z' ħ r' T') (ha : γ 0 ∈ S.ramification)
    (ha' : γ' 0 ∈ S.ramification) (hτ : τ.IsSymm)
    {Φ : Set (X → ℂ)} (hΦ : IsSpannedBy S Φ)
    (hB : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, B i t ∉ S.ramification)
    (hγ : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ S.ramification ∧ σ (γ t) ∉ S.ramification)
    (hγ' : ∀ t ∈ Ioc (0 : ℝ) 1, γ' t ∉ S.ramification ∧ σ (γ' t) ∉ S.ramification)
    (hper : ∀ i, integralAlong (η i) γ' + integralAlong (η i) (σ ∘ γ') =
      integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ) + (n i + ∑ j, τ i j * m j))
    (hint : ∀ φ ∈ Φ, ∃ c c' : Fin 2 → ℂ,
      (∀ k, HasFinitePart z (formAlong φ (![γ, σ ∘ γ] k)) (c k)) ∧
      (∀ k, HasFinitePart z' (formAlong φ (![γ', σ ∘ γ'] k)) (c' k)) ∧
      (∀ i, IntervalIntegrable (formAlong φ (B i)) MeasureTheory.volume 0 1) ∧
      c' 0 + c' 1 = c 0 + c 1 + ∑ i, m i * integralAlong φ (B i)) : T' = T := by
  have hz := h.tendsto_coordinate μ ν ha
  have hz' := h'.tendsto_coordinate μ ν ha'
  obtain ⟨_, _, _, _, _, _, _, _, hT, h0⟩ :=
    Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.1 ⟨h, ha⟩
  obtain ⟨_, _, _, _, _, _, _, _, hT', h0'⟩ :=
    Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff.1 ⟨h', ha'⟩
  have ha : (fun i => integralAlong (η i) γ' + integralAlong (η i) (σ ∘ γ')) =
      (fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ)) +
        ((fun i => (n i : ℂ)) + τ *ᵥ fun i => (m i : ℂ)) := funext hper
  have hF : ∀ p : Fin g → ℂ, finitePartSeries S z' (Sum.elim (fun _ => 1) (p - fun i => (m i : ℂ)))
      (Sum.elim ![γ', σ ∘ γ'] B) =
        finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B) := fun p => by
    refine finitePartSeries_congr hΦ hz' hz ?_ ?_ fun φ hφ => ?_
    · rintro (k | i) t ht
      · fin_cases k
        exacts [(hγ' t ht).1, (hγ' t ht).2]
      · exact hB i t ht
    · rintro (k | i) t ht
      · fin_cases k
        exacts [(hγ t ht).1, (hγ t ht).2]
      · exact hB i t ht
    · obtain ⟨c, c', hc, hc', hI, hcc⟩ := hint φ hφ
      refine ⟨Sum.elim c' fun i => integralAlong φ (B i), Sum.elim c fun i => integralAlong φ (B i),
        ?_, ?_, ?_⟩
      · rintro (k | i)
        exacts [hc' k, hasFinitePart_of_intervalIntegrable hz' (hI i)]
      · rintro (k | i)
        exacts [hc k, hasFinitePart_of_intervalIntegrable hz (hI i)]
      · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, one_mul, hcc,
          Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        ring
  rw [thetaQuotient, ha, ← add_assoc, thetaMean_add_period μ ν _ m n hτ, funext hF,
    ← thetaQuotient, ← hT] at hT'
  exact eq_of_sq_eq_sq hT' h0 h0'

end FurtherTheory

end
