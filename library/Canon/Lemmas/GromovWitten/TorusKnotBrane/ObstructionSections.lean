/-
The obstructions of an invariant disc as sections normal to its plane.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscObstructions

/-!
# The obstructions of a disc as sections over the overlap

The obstructions to deforming the disc `f(t) = (t^(Qμ), t^(Pμ), 0)` are classes of sections over the
punctured disc.  With `s = min P Q * μ`, every class is that of exactly one section
`∑ γₙ tⁿ ∂_ζ` over `-s < n < 0`, where `ζ` is the third coordinate.

## Main result

* `GromovWitten.TorusKnotBrane.existsUnique_discH1_mk`
-/

open Complex ComplexConjugate FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.TorusKnotBrane

variable {P Q μ : ℕ}

/-- The obstruction of a section in the third coordinate. -/
theorem obstruction_modeSection_two {κ₀ κ₁ : ℝ} (c : ℤ → ℂ) {k : ℤ}
    (hk : k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ)) (hc : c k = 0) :
    obstruction P Q μ κ₀ κ₁ k (modeSection P Q μ ![0, 0, c]) =
      -(κ₁ + (P ^ 2 + Q ^ 2) / κ₀ : ℝ) * conj (c (-k)) := by
  have hk' : -k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) := by
    rw [Finset.mem_Ioo] at hk ⊢
    exact ⟨by linarith, by linarith⟩
  simp only [obstruction, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sectionMode_modeSection P Q μ _ 0 hk, sectionMode_modeSection P Q μ _ 1 hk,
    sectionMode_modeSection P Q μ _ 2 hk, sectionMode_modeSection P Q μ _ 2 hk']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, hc]
  push_cast
  ring

/-- The modes of the section `∑ γₙ tⁿ ∂_ζ`. -/
def normalModes (P Q μ : ℕ) (γ : Finset.Ioo (-(min P Q * μ : ℤ)) 0 → ℂ) (k : ℤ) : ℂ :=
  if h : k - (P + Q) * μ ∈ Finset.Ioo (-(min P Q * μ : ℤ)) 0 then γ ⟨_, h⟩ else 0

/-- These are its modes. -/
theorem modeSection_normalModes (γ : Finset.Ioo (-(min P Q * μ : ℤ)) 0 → ℂ) {t : ℂ}
    (ht : t ∈ puncturedDisc) : (modeSection P Q μ ![0, 0, normalModes P Q μ γ]).1 t =
      ![0, 0, ∑ n, γ n * t ^ (n : ℤ)] := by
  ext i
  rw [modeSection_apply _ ht]
  fin_cases i
  · simp
  · simp
  · symm
    change ∑ n, γ n * t ^ (n : ℤ) = ∑ k ∈ _, normalModes P Q μ γ k * t ^ (k + -((P + Q) * μ : ℤ))
    refine Finset.sum_of_injOn (fun n => n + (P + Q) * μ) (fun _ _ _ _ h => by simpa using h)
      (fun n _ => ?_) (fun k _ hk => ?_) fun n _ => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 n.2
      have h3 : (min P Q * μ : ℤ) ≤ (P + Q) * μ := by
        exact_mod_cast Nat.mul_le_mul_right μ ((min_le_left P Q).trans (Nat.le_add_right P Q))
      have h4 : (0 : ℤ) ≤ (P + Q) * μ := by positivity
      exact Finset.mem_coe.2 (Finset.mem_Ioo.2 ⟨by linarith, by linarith⟩)
    · rw [normalModes, dif_neg, zero_mul]
      exact fun h => hk ⟨⟨_, h⟩, Finset.mem_coe.2 (Finset.mem_univ _), sub_add_cancel _ _⟩
    · rw [add_neg_cancel_right, normalModes, dif_pos (by rw [add_sub_cancel_right]; exact n.2)]
      congr 3
      exact Subtype.ext (add_sub_cancel_right _ _).symm

/-- **The obstructions of a disc** are the sections `∑ γₙ tⁿ ∂_ζ` over the overlap of the cover, for
the exponents `n` strictly between `-min P Q * μ` and `0`: every class is that of exactly one. -/
theorem existsUnique_discH1_mk (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    (v : discH1 P Q ε μ) : ∃! γ : Finset.Ioo (-(min P Q * μ : ℤ)) 0 → ℂ,
      ∃ s : puncturedSections, (∀ t ∈ puncturedDisc, s.1 t = ![0, 0, ∑ n, γ n * t ^ (n : ℤ)]) ∧
        v = Submodule.Quotient.mk s := by
  obtain ⟨κ₀, h0, κ₁, h1, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hP' : (0 : ℤ) < P * μ := by positivity
  have hQ' : (0 : ℤ) < Q * μ := by positivity
  have hκ : -((κ₁ + (P ^ 2 + Q ^ 2) / κ₀ : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, ofReal_ne_zero]
    positivity
  have hm : (min P Q * μ : ℤ) ≤ P * μ ∧ (min P Q * μ : ℤ) ≤ Q * μ :=
    ⟨by exact_mod_cast Nat.mul_le_mul_right μ (min_le_left P Q),
      by exact_mod_cast Nat.mul_le_mul_right μ (min_le_right P Q)⟩
  have hob (γ : Finset.Ioo (-(min P Q * μ : ℤ)) 0 → ℂ) (n : Finset.Ioo (-(min P Q * μ : ℤ)) 0) :
      obstruction P Q μ κ₀ κ₁ (-(n.1 + (P + Q) * μ))
        (modeSection P Q μ ![0, 0, normalModes P Q μ γ]) =
          -(κ₁ + (P ^ 2 + Q ^ 2) / κ₀ : ℝ) * conj (γ n) := by
    obtain ⟨h2, h3⟩ := Finset.mem_Ioo.1 n.2
    have h4 : normalModes P Q μ γ (-(n.1 + (P + Q) * μ)) = 0 :=
      dif_neg fun h => by linarith [(Finset.mem_Ioo.1 h).1]
    rw [obstruction_modeSection_two _ (Finset.mem_Ioo.2 ⟨by linarith, by linarith⟩) h4, neg_neg,
      normalModes, dif_pos (by rw [add_sub_cancel_right]; exact n.2)]
    congr 3
    simp
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨fun n => conj (obstruction P Q μ κ₀ κ₁ (-(n.1 + (P + Q) * μ)) s /
    -(κ₁ + (P ^ 2 + Q ^ 2) / κ₀ : ℝ)), ⟨_, fun t ht => modeSection_normalModes _ ht, ?_⟩, ?_⟩
  · refine (Submodule.Quotient.eq _).2 (mem_of_obstruction_eq_zero hP hQ hμ h0.ne' hT
      fun k h2 h3 h4 => ?_)
    have h5 : -k - (P + Q) * μ ∈ Finset.Ioo (-(min P Q * μ : ℤ)) 0 := by
      refine Finset.mem_Ioo.2 ⟨?_, by linarith⟩
      rcases le_total P Q with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    have h6 := hob (fun n => conj (obstruction P Q μ κ₀ κ₁ (-(n.1 + (P + Q) * μ)) s /
      -(κ₁ + (P ^ 2 + Q ^ 2) / κ₀ : ℝ))) ⟨_, h5⟩
    rw [map_sub]
    simp only [sub_add_cancel, neg_neg, conj_conj, mul_div_cancel₀ _ hκ] at h6
    rw [h6, sub_self]
  · rintro γ ⟨r, hr, h⟩
    have h2 : r = modeSection P Q μ ![0, 0, normalModes P Q μ γ] := by
      refine Subtype.ext (funext fun t => ?_)
      by_cases ht : t ∈ puncturedDisc
      · rw [hr t ht, modeSection_normalModes γ ht]
      · rw [r.2.2 t ht, (modeSection P Q μ _).2.2 t ht]
    ext n
    obtain ⟨h3, h4⟩ := Finset.mem_Ioo.1 n.2
    have h5 := obstruction_eq_zero (k := -(n.1 + (P + Q) * μ)) h0.ne' hT
      ((Submodule.Quotient.eq _).1 h) (by linarith) (by linarith) (by linarith)
    rw [map_sub, h2, hob, sub_eq_zero] at h5
    rw [h5, mul_div_cancel_left₀ _ hκ, conj_conj]

end GromovWitten.TorusKnotBrane
