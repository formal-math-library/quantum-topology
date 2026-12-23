/-
The surgery formula for the series of a vertex of a plumbing graph.
-/
import Canon.Lemmas.GukovManolescu.Antisymmetrization
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Formula

/-!
# The surgery formula of a plumbing series

Attaching a chain at the vertex `v` of a unimodular negative definite graph turns the series of
`v` into the q-series of the new graph: by the Schur complement the exponent at a label
`(ℓ, η e_end)` is that at `ℓ` minus `r u² / p` up to a constant, with `u = (μ ± 1/r) / 2`,
`μ = (M⁻¹ ℓ)_v`, and the label of the spinᶜ structure is read from the first entry on the chain of
the preimage under the new linking matrix.

* `Plumbing.Graph.antisymmetrization_two_smul`: the series is `F` for `f_m` twice its coefficient.
* `Plumbing.Graph.isTwoPowerIntegral_two_smul`: integrality.
* `Plumbing.Graph.surgery_formula`: the surgery formula.
-/

open Matrix

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s} {v : Fin s} {φ : ℤ → HahnSeries ℚ ℚ} {σ d₀ : ℚ}

/-- The labels of one power and one exponent are finitely many. -/
theorem finite_knotLabels (hneg : Γ.IsNegativeDefinite) (hdet : IsUnit Γ.linkingMatrix.det)
    (d₀ : ℚ) (k : ℤ) (e : ℚ) :
    {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧
      Γ.knotExponent l + d₀ = e}.Finite :=
  (finite_knotExponent_le hneg hdet (e - d₀)).subset fun l hl => by
    show Γ.knotExponent l ≤ e - d₀
    linarith [hl.2.2]

/-- The series of a vertex is odd. -/
theorem plumbingSeries_neg
    (hφ : ∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l) (k : ℤ) :
    φ (-k) = -φ k := by
  ext e
  rw [HahnSeries.coeff_neg, hφ, hφ, ← mul_neg]
  congr 1
  rw [show -(∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧
      Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l) = ∑ᶠ l ∈ {l : Fin s → ℤ |
      Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e},
      -Γ.knotWeight v l by simp only [finsum_neg_distrib]]
  refine finsum_mem_eq_of_bijOn (fun l => -l)
    ⟨fun l hl => ⟨hl.1.neg, by rw [knotPower_neg, hl.2.1, neg_neg], by
      rw [knotExponent_neg]; exact hl.2.2⟩, neg_injective.injOn, fun l hl => ⟨-l, ⟨hl.1.neg, by
      rw [knotPower_neg, hl.2.1], by rw [knotExponent_neg]; exact hl.2.2⟩, neg_neg l⟩⟩ ?_
  intro l _
  rw [knotWeight_neg, neg_neg]

/-- The series of a vertex vanishes at even powers of `x^{1/2}`. -/
theorem plumbingSeries_even (hdet : IsUnit Γ.linkingMatrix.det)
    (hφ : ∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l) {k : ℤ}
    (hk : ¬ Odd k) : φ k = 0 := by
  ext e
  rw [hφ, HahnSeries.coeff_zero, show {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e} = ∅ from
    Set.eq_empty_iff_forall_notMem.2 fun l hl => hk (hl.2.1 ▸ odd_knotPower hdet hl.1)]
  simp

/-- The series of a vertex is `½ ∑ f_m (x^{m/2} - x^{-m/2})` with `f_m` twice its coefficient. -/
theorem antisymmetrization_two_smul (hdet : IsUnit Γ.linkingMatrix.det)
    (hφ : ∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l) :
    GukovManolescu.antisymmetrization (fun m => (2 : ℚ) • φ m) = φ := by
  funext k
  rw [GukovManolescu.antisymmetrization_eq_ite]
  split_ifs with h h'
  · rw [smul_smul]; norm_num
  · show -((1 / 2 : ℚ) • ((2 : ℚ) • φ (-k))) = φ k
    rw [plumbingSeries_neg hφ, smul_smul]; norm_num
  · exact (plumbingSeries_even hdet hφ h).symm

/-- The exponents differ by integers and a power of `2` clears the denominators. -/
theorem isTwoPowerIntegral_two_smul (hneg : Γ.IsNegativeDefinite)
    (hdet : IsUnit Γ.linkingMatrix.det) (hσ : σ = 1 ∨ σ = -1)
    (hφ : ∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l) (m : ℤ) :
    GukovManolescu.IsTwoPowerIntegral s
      (Γ.knotExponent (fun i => (Γ.knotDegree v i : ℤ)) + d₀) ((2 : ℚ) • φ m) := by
  refine GukovManolescu.isTwoPowerIntegral_of_forall fun e he => ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul, hφ] at he
  obtain ⟨l, hl, -⟩ :=
    exists_ne_zero_of_finsum_mem_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul he))
  refine ⟨?_, ?_⟩
  · set l₀ : Fin s → ℤ := fun i => (Γ.knotDegree v i : ℤ) with hl₀
    choose x hx using fun i => Int.modEq_iff_dvd.1 (hl.1 i).symm
    have hlx : l = l₀ + (2 : ℤ) • x := funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, hl₀, smul_eq_mul]
      linarith [hx i]
    have hsymm : x ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ l₀ = l₀ ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, Matrix.transpose_nonsing_inv,
        (linkingMatrix_isSymm Γ).eq]
    refine ⟨-(l₀ ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ x + x ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ x), ?_⟩
    rw [← hl.2.2, hlx]
    simp only [knotExponent, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hsymm, smul_eq_mul]
    push_cast
    ring
  · rw [HahnSeries.coeff_smul, smul_eq_mul, hφ,
      finsum_mem_eq_finite_toFinset_sum _ (finite_knotLabels (v := v) hneg hdet d₀ m e)]
    choose b hb using fun (d : ℕ) (z : ℤ) => exists_int_two_mul_vertexCoeff d z
    have hW : ∀ l, (2 : ℚ) ^ s * Γ.knotWeight v l =
        ((∏ i, b (Γ.knotDegree v i) (l i) : ℤ) : ℚ) := fun l => by
      rw [knotWeight, ← Fin.prod_const s (2 : ℚ), ← Finset.prod_mul_distrib]
      push_cast
      exact Finset.prod_congr rfl fun i _ => hb _ _
    rcases hσ with rfl | rfl
    · refine ⟨2 * ∑ l ∈ (finite_knotLabels (v := v) hneg hdet d₀ m e).toFinset,
        ∏ i, b (Γ.knotDegree v i) (l i), ?_⟩
      rw [one_mul, mul_left_comm, Finset.mul_sum, Finset.sum_congr rfl fun l _ => hW l]
      push_cast
      ring
    · refine ⟨-2 * ∑ l ∈ (finite_knotLabels (v := v) hneg hdet d₀ m e).toFinset,
        ∏ i, b (Γ.knotDegree v i) (l i), ?_⟩
      rw [show (2 : ℚ) ^ s * (2 * (-1 * ∑ l ∈
          (finite_knotLabels (v := v) hneg hdet d₀ m e).toFinset,
          Γ.knotWeight v l)) = -2 * ∑ l ∈ (finite_knotLabels (v := v) hneg hdet d₀ m e).toFinset,
          (2 : ℚ) ^ s * Γ.knotWeight v l by rw [← Finset.mul_sum]; ring,
        Finset.sum_congr rfl fun l _ => hW l]
      push_cast
      ring

open GukovManolescu in
/-- **The surgery formula.**  For a chain `w` that keeps the graph negative definite and has the
surgery coefficient `p / r`, the labels correspond to the residues `β` modulo `p`, and the
q-series is a sign times a power of `q` times the Laplace transform of the series. -/
theorem surgery_formula (_hneg : Γ.IsNegativeDefinite) (hdet : IsUnit Γ.linkingMatrix.det)
    (hσ : σ = 1 ∨ σ = -1)
    (hφ : ∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l)
    {p : ℤ} {r : ℕ} (hp : p ≠ 0) (hr : 0 < r) (hpr : IsCoprime p (r : ℤ)) {n : ℕ}
    (w : Fin (n + 1) → ℤ) (hneg' : (Γ.attachChain v w).IsNegativeDefinite)
    (hcoef : (((p : ℚ) / r : ℚ) : WithTop ℚ) = Γ.seifertCoefficient v w) :
    ∃ (β : (Fin (s + (n + 1)) → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
      (∀ a, (Γ.attachChain v w).IsSpinCLabel a → ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
      (∀ a a', (Γ.attachChain v w).IsSpinCLabel a → (Γ.attachChain v w).IsSpinCLabel a' →
        ((∃ i : ℤ, β a - β a' = p * i) ↔ (Γ.attachChain v w).SameSpinCLabel a a')) ∧
      (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
        ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
      ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
        IsLaplaceDefined p r (β a) (surgerySeries r φ) ∧
        ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
          laplaceCoeff p r (β a) (surgerySeries r φ) (e - e₀) := by
  obtain ⟨ε, e₀, h1, h2, h3, h4⟩ := FurtherTheorems.PlumbedSurgery.surgery_formula_neg hdet hσ hφ hp hr
    hpr w (FurtherTheorems.PlumbedSurgery.isWeaklyNegativeDefinite hneg') hcoef rfl
  exact ⟨_, ε, e₀, h1, h2, h3, h4⟩

end Plumbing.Graph
