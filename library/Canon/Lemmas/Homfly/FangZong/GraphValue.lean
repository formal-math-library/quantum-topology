/-
The sums over all graphs of fixed maps as glued vertices.
-/
import Canon.Lemmas.Homfly.FangZong.GluedAmplitude

/-!
# The sums over all graphs as glued vertices

With the factors of the discs the sum over all graphs of fixed maps with given discs is, in each
degree, the framed function of the discs at `p_k = (1 - q^k) / ς(k)` times the factor without
discs, after `ħ = i x` and up to the constant `∏ (-(-1)^((P+Q) μ) i / μ)`.

## Main results

* `GromovWitten.TorusKnotBrane.disk_mul_coeff_allSeries_eq`: the value in each degree.
-/

noncomputable section

open Finset BipartiteGraphSum MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace GromovWitten.TorusKnotBrane

open TopologicalVertex.Continuation

variable {P Q n : ℕ}

/-- **The sum over all graphs of degree `J`**, given that at both fixed points the Hodge amplitude
is the amplitude of the vertex away from the poles. -/
theorem disk_mul_coeff_allSeries_eq (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (hA₀ : ∀ L : Multiset (Fin 3 × ℕ),
      (∀ p ∈ L, p.1 = 0 ∧ 0 < p.2 ∧ ¬P + Q ∣ p.2 ∨ ∃ μ, 0 < μ ∧ p = (2, Q * μ)) →
        TopologicalVertex.HodgeSide.hodgeAmplitude (tangentWeights P Q 0) L =
          markingAmplitude (framings P Q 0) L)
    (hA₁ : ∀ L : Multiset (Fin 3 × ℕ), (∀ p ∈ L, p.1 = 0 ∧ 0 < p.2) →
      TopologicalVertex.HodgeSide.hodgeAmplitude (tangentWeights P Q 1) L =
        markingAmplitude (framings P Q 1) L)
    (μ : Fin n → ℕ) (hμ : ∀ j, 0 < μ j) {N J : ℕ} (hJ : J ≤ N) :
    HahnSeries.C (algebraMap ℚ ℂ (∏ j, diskFactor P Q (μ j))) *
        PowerSeries.coeff J (PowerSeries.diagonal (allSeries (firstVertex P Q ℂ N)
          (secondVertex P Q ℂ N) (edgeSeries P Q ℂ N) fun j => 1 / (μ j : ℚ))) =
      HahnSeries.C (∏ j, -((-1) ^ ((P + Q) * μ j) * Complex.I / (μ j : ℂ))) *
        LaurentSeries.scaleVariable Complex.I_ne_zero (PowerSeries.coeff J
          (PowerSeries.mk (fun m => completeOfPowerSum
              (fun k => -(pointValues ⊥ k * pointValues ⊥ k : LaurentSeries ℂ)) m) *
            eval₂ PowerSeries.C
              (fun j => PowerSeries.C (pointValues ⊥ (j + 1)) * (1 - PowerSeries.X ^ (j + 1)))
              (discFunction P Q μ))) := by
  classical
  set σ : LaurentSeries ℂ →+* LaurentSeries ℂ :=
    RingHomClass.toRingHom (LaurentSeries.scaleVariable Complex.I_ne_zero)
  change _ = _ * σ _
  have hC : ∀ a : ℂ, σ (HahnSeries.C a) = HahnSeries.C a := fun a => by
    change LaurentSeries.scaleVariable Complex.I_ne_zero _ = _
    rw [HahnSeries.C_apply, LaurentSeries.scaleVariable_single, zpow_zero, one_mul]
  have hq : ∀ q : ℚ, σ (algebraMap ℚ _ q) = algebraMap ℚ _ q := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (σ.comp (algebraMap ℚ (LaurentSeries ℂ))) (algebraMap ℚ _)) q
  have hκ : (∏ j, -((-1) ^ ((P + Q) * μ j) * Complex.I / (μ j : ℂ))) =
      (∏ j, (-1) ^ (P * μ j) * Complex.I / (μ j : ℂ)) * legSign (discParts Q μ) := by
    rw [legSign, discParts, Multiset.map_map, ← prod_eq_multiset_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    obtain ⟨m, hm⟩ : ∃ m, Q * μ j = m + 1 :=
      ⟨Q * μ j - 1, (Nat.sub_add_cancel (Nat.mul_pos hQ (hμ j))).symm⟩
    rw [Function.comp_apply, add_mul, hm, Nat.add_sub_cancel, pow_add, pow_succ]
    ring
  rw [hκ, map_mul, mul_assoc, ← hC (legSign _), ← map_mul σ, ← sum_edges_amplitude_eq hP hQ μ hJ,
    PowerSeries.coeff_diagonal,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun e j => PowerSeries.coeff j (PowerSeries.coeff e
      (allSeries (firstVertex P Q ℂ N) (secondVertex P Q ℂ N) (edgeSeries P Q ℂ N)
        fun j => 1 / (μ j : ℚ)))), mul_sum, map_sum σ, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have he' : e ≤ J := Nat.lt_succ_iff.1 (mem_range.1 he)
  rw [coeff_allSeries_eq_sum, show (algebraMap ℚ (PowerSeries (LaurentSeries ℂ))
      (e.factorial : ℚ)⁻¹) = PowerSeries.C (algebraMap ℚ _ (e.factorial : ℚ)⁻¹) from
        RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (PowerSeries (LaurentSeries ℂ)))
          (PowerSeries.C.comp (algebraMap ℚ (LaurentSeries ℂ)))) _,
    PowerSeries.coeff_C_mul, map_mul σ, hq, map_sum σ, mul_left_comm,
    mul_left_comm _ (algebraMap ℚ (LaurentSeries ℂ) _)]
  refine congrArg (algebraMap ℚ (LaurentSeries ℂ) (e.factorial : ℚ)⁻¹ * ·) ?_
  rw [map_sum, mul_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [sideSum_firstVertex, sideSum_secondVertex, edgeSeries, ← map_mul PowerSeries.C,
    PowerSeries.prod_monomial]
  rw [← map_prod HahnSeries.C, ← map_prod (algebraMap ℚ ℂ), PowerSeries.coeff_mul_C,
    PowerSeries.coeff_monomial]
  have hdeg : J - e = ∑ x, (d x : ℕ) ↔ ∑ x, ((d x : ℕ) + 1) = J := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  by_cases hd : ∑ x, ((d x : ℕ) + 1) = J
  swap
  · rw [if_neg (mt hdeg.1 hd), if_neg hd, zero_mul, mul_zero]
  rw [if_pos (hdeg.2 hd), if_pos hd, ← mul_assoc, ← map_mul, ← map_mul]
  have e₀ : (fun x => Sum.elim id (edgeFlag P Q N 0) (Sum.map (fun j => 1 / (μ j : ℚ)) d x)) =
      Sum.elim (fun j => 1 / (μ j : ℚ))
        fun x => tangentWeights P Q 0 0 / (((d x : ℕ) + 1 : ℕ) : ℚ) := by
    funext x
    rcases x with j | x <;> rfl
  have e₁ : (fun x => edgeFlag P Q N 1 (d x)) =
      fun x => tangentWeights P Q 1 0 / (((d x : ℕ) + 1 : ℕ) : ℚ) := rfl
  rw [e₀, e₁, prod_mul_sides_eq hP hQ hPQ μ hμ (fun x => (d x : ℕ) + 1) (fun x => Nat.succ_pos _)
    (fun hdvd => hA₀ _ fun p hp => ?_) (hA₁ _ fun p hp => ?_), map_mul σ, hC, map_mul, mul_assoc]
  · rfl
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
    rcases x with j | x
    · exact Or.inr ⟨μ j, hμ j, rfl⟩
    · exact Or.inl ⟨rfl, Nat.succ_pos _, hdvd x⟩
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨rfl, Nat.succ_pos _⟩

end GromovWitten.TorusKnotBrane

end
