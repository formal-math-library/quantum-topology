/-
The choice of the coefficients of a combination of peak functions.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Coefficients
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Covers
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.NearbyJets
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Neighbours
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.OwnCoefficient

/-!
# The choice of the coefficients

Some coefficients make the jets of a combination of peak functions large at finitely many points of
the boundary and of the walls of the charts.

## Main results

* `FurtherProofs.ContactClass.Stein.eventually_exists_lt_norm_jet`: these coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook Finset

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace (ℂ × ℂ) V]
  {ρ : V → ℝ} {c : ℝ} {A : PotentialAtlas ρ c} {N : Finset (ℂ × ℂ)} {R T t : ℝ}

open Classical in
/-- The coefficients of the terms near the term `p`. -/
def nearPart (A : PotentialAtlas ρ c) (R t : ℝ) (p : Fin A.card × N)
    (q : Fin A.card × N → Fin 3 → ℂ) (r : Fin A.card × N) : Fin 3 → ℂ :=
  if IsNear A R t p r then q r else 0

/-- Two jets of the near part are linear in the coefficients. -/
theorem exists_linearMap_jet (hT : 1 ≤ T) (p : Fin A.card × N) {b : ℂ × ℂ}
    (hb : b ∈ closedBall 0 4) (α α' : ℂ) (v v' : ℂ × ℂ) :
    ∃ L : (Fin A.card × N → Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), ∀ q,
      L q = ![jet A R p.1 b (combination A R T (nearPart A R t p q)) α v,
        jet A R p.1 b (combination A R T (nearPart A R t p q)) α' v'] := by
  have key : ∀ (α : ℂ) (v : ℂ × ℂ), ∃ L : (Fin A.card × N → Fin 3 → ℂ) →ₗ[ℂ] ℂ, ∀ q,
      L q = jet A R p.1 b (combination A R T (nearPart A R t p q)) α v := fun α v => by
    refine ⟨{ toFun := fun q => jet A R p.1 b (combination A R T (nearPart A R t p q)) α v
              map_add' := fun q q' => ?_, map_smul' := fun d q => ?_ }, fun q => rfl⟩
    · simp only [jet_combination hT _ p.1 hb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [nearPart]
      split_ifs <;> simp [add_mul]
    · simp only [jet_combination hT _ p.1 hb, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [nearPart]
      split_ifs <;> simp [mul_assoc]
  obtain ⟨L, hL⟩ := key α v
  obtain ⟨L', hL'⟩ := key α' v'
  refine ⟨LinearMap.pi ![L, L'], fun q => ?_⟩
  ext k
  fin_cases k
  · exact hL q
  · exact hL' q

omit [T2Space V] in
/-- The near part of a single term. -/
theorem nearPart_single (hR : 0 < R) (ht : 0 ≤ t) (hN : IsNet R N) (p : Fin A.card × N)
    (d : Fin 3 → ℂ) : nearPart A R t p (Pi.single p d) = Pi.single p d := by
  have hp := mem_closedBall_zero_iff.2 ((hN.norm_le _ p.2.2).trans (by norm_num : (1 : ℝ) ≤ 4))
  have h : IsNear A R t p p := ⟨p.2, mem_closedBall_self (by positivity),
    (A.chart p.1).map_target (A.subset_target p.1 hp), by
      rw [(A.chart p.1).right_inv (A.subset_target p.1 hp), sub_self, norm_zero]
      positivity⟩
  funext r
  by_cases hr : r = p
  · subst hr
    simp [nearPart, h]
  · simp [nearPart, hr]

omit [T2Space V] in
/-- The combination with a single coefficient. -/
theorem combination_single (p : Fin A.card × N) (d : Fin 3 → ℂ) :
    combination A R T (Pi.single p d) = basicTerm A R T p d := by
  funext x
  rw [combination_eq_sum, Finset.sum_eq_single p]
  · simp
  · intro r _ hr
    rw [Pi.single_eq_of_ne hr, basicTerm_eq_sum]
    simp
  · simp

/-- The sum over a fibre of a disjoint union. -/
theorem sum_filter_sigma_fst {Q : Type*} [Fintype Q] [DecidableEq Q] {β : Q → Type*}
    [∀ q, Fintype (β q)] (f : (Σ q, β q) → ℝ) (q : Q) :
    ∑ z with z.1 = q, f z = ∑ w, f ⟨q, w⟩ := by
  have h : (Finset.univ.filter fun z : Σ q, β q => z.1 = q) =
      Finset.univ.map ⟨Sigma.mk q, sigma_mk_injective⟩ := by
    ext ⟨p, w⟩
    constructor
    · intro hz
      obtain rfl : p = q := (Finset.mem_filter.1 hz).2
      simp
    · intro hz
      obtain ⟨w', -, hw'⟩ := Finset.mem_map.1 hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg Sigma.fst hw').symm⟩
  rw [h, Finset.sum_map]
  rfl

open Classical in
/-- **The choice of the coefficients.**  Two families of finitely many tests near the centres of the
terms are avoided by some coefficients if the tests are few. -/
theorem exists_forall_lt_norm_jet (hN : IsNet R N) (hR : 0 < R) (hT : 1 ≤ T) (ht : 0 ≤ t)
    {κ : Type*} [Fintype κ] (Z : κ → Fin A.card × N → Finset (ℂ × ℂ))
    (hZ : ∀ k p, ∀ z ∈ Z k p, z ∈ closedBall (0 : ℂ × ℂ) 4) (α α' : κ → ℂ)
    (v v' : κ → Fin A.card × N → ℂ × ℂ → ℂ × ℂ) {K : ℝ} (hK : 1 ≤ K)
    (hown : ∀ k p, ∀ z ∈ Z k p, ∃ m : Fin 3, ∀ d : Fin 3 → ℂ, d m = 0 →
      ‖d‖ ≤ K * ‖![jet A R p.1 z (basicTerm A R T p d) (α k) (v k p z),
        jet A R p.1 z (basicTerm A R T p d) (α' k) (v' k p z)]‖)
    (η : κ → ℝ) (hη : ∀ k, 0 < η k) {D P : ℝ}
    (hD : ∀ p : Fin A.card × N,
      ((Finset.univ.filter fun r => ∃ s, IsNear A R t p s ∧ IsNear A R t r s).card : ℝ) ≤ D)
    (hP : ∀ p, ∑ k, (#(Z k p) : ℝ) * (16 * K * η k) ^ 4 ≤ P) (hPD : 4 * P * (D + 1) ≤ 1) :
    ∃ q : Fin A.card × N → Fin 3 → ℂ, (∀ p, ‖q p‖ ≤ 2) ∧ ∀ k p, ∀ z ∈ Z k p, η k <
      ‖![jet A R p.1 z (combination A R T (nearPart A R t p q)) (α k) (v k p z),
        jet A R p.1 z (combination A R T (nearPart A R t p q)) (α' k) (v' k p z)]‖ := by
  choose L hL using fun z : Σ p : Fin A.card × N, Σ k, Z k p => exists_linearMap_jet (R := R)
    (t := t) hT z.1 (hZ _ _ _ z.2.2.2) (α z.2.1) (α' z.2.1) (v z.2.1 z.1 z.2.2) (v' z.2.1 z.1 z.2.2)
  rcases isEmpty_or_nonempty (Fin A.card × N) with hempty | ⟨⟨p₀⟩⟩
  · exact ⟨fun p => 0, fun p => by simp, fun k p => (hempty.false p).elim⟩
  have hP0 : 0 ≤ P := (Finset.sum_nonneg fun k _ => by positivity).trans (hP p₀)
  have hD0 : 0 ≤ D := (Nat.cast_nonneg _).trans (hD p₀)
  obtain ⟨q, hq, hq'⟩ := exists_coefficients (Z := Σ p : Fin A.card × N, Σ k, Z k p) Sigma.fst L
    (fun z => η z.2.1) (fun z => hη _) hK (fun p => Finset.univ.filter fun r => IsNear A R t p r)
    (fun z q q' h => by
      have e : nearPart A R t z.1 q = nearPart A R t z.1 q' := by
        funext r
        simp only [nearPart]
        split_ifs with hr
        · exact h r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
        · rfl
      rw [hL, hL, e])
    (fun z => by
      obtain ⟨m, hm⟩ := hown z.2.1 z.1 z.2.2 z.2.2.2
      refine ⟨m, fun d hd => ?_⟩
      rw [hL, nearPart_single hR ht hN, combination_single]
      exact hm d hd)
    (D := ⌊D⌋₊) (fun p => Nat.le_floor ((Nat.cast_le.2 (Finset.card_le_card fun r hr => by
      obtain ⟨s, hs, hs'⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hr).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s, (Finset.mem_filter.1 hs).2,
        (Finset.mem_filter.1 hs').2⟩)).trans (hD p)))
    (fun p => by
      rw [sum_filter_sigma_fst]
      refine le_trans (le_of_eq ?_) (hP p)
      rw [Fintype.sum_sigma]
      simp) (by nlinarith) (by nlinarith [Nat.floor_le hD0])
  exact ⟨q, hq, fun k p z hz => by simpa only [hL] using hq' ⟨p, k, z, hz⟩⟩

/-- The coefficients away from the term `p`. -/
theorem jet_nearPart (hT : 1 ≤ T) (p : Fin A.card × N) (q : Fin A.card × N → Fin 3 → ℂ)
    {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4) (α : ℂ) (v : ℂ × ℂ) :
    jet A R p.1 b (combination A R T (nearPart A R t p q)) α v =
      jet A R p.1 b (combination A R T q) α v -
        jet A R p.1 b (combination A R T (q - nearPart A R t p q)) α v := by
  simp only [jet_combination hT _ p.1 hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.sub_apply]
  ring

variable (A) in
/-- **The choice of the coefficients, with parameters.** -/
theorem eventually_exists_lt_norm_jet (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ N : Finset (ℂ × ℂ), IsNet ((ℓ : ℝ) ^ 40) N ∧
      ∃ q : Fin A.card × N → Fin 3 → ℂ, (∀ p, ‖q p‖ ≤ 2) ∧ ∀ᶠ q' in 𝓝 q, ∀ p : Fin A.card × N,
        (∀ b : ℂ × ℂ, ‖b - p.2‖ ≤ 1 / (ℓ : ℝ) ^ 40 → ρ ((A.chart p.1).symm b) = c →
          ∃ z, ‖b - z‖ ≤ ((ℓ : ℝ) ^ 77)⁻¹ ∧ ((ℓ : ℝ) ^ 30)⁻¹ <
            ‖![jet A (ℓ ^ 40) p.1 z
                (combination A (ℓ ^ 40) (ℓ ^ 320) (nearPart A (ℓ ^ 40) ℓ p q')) 1 0,
              jet A (ℓ ^ 40) p.1 z (combination A (ℓ ^ 40) (ℓ ^ 320)
                (nearPart A (ℓ ^ 40) ℓ p q')) 0 (complexTangent A p.1 z)]‖) ∧
        ∀ (j : Fin A.card) (b : ℂ × ℂ), ‖b - p.2‖ ≤ 1 / (ℓ : ℝ) ^ 40 →
          (A.chart p.1).symm b ∈ (A.chart j).source →
          |sqNorm (A.chart j ((A.chart p.1).symm b)) - 4| ≤ 2 / (ℓ : ℝ) ^ 320 →
          ∃ z, ‖b - z‖ ≤ ((ℓ : ℝ) ^ 247)⁻¹ ∧ ((ℓ : ℝ) ^ 160)⁻¹ <
            ‖![jet A (ℓ ^ 40) p.1 z (combination A (ℓ ^ 40) (ℓ ^ 320)
                (nearPart A (ℓ ^ 40) ℓ p q')) 0 (1, 0),
              jet A (ℓ ^ 40) p.1 z (combination A (ℓ ^ 40) (ℓ ^ 320)
                (nearPart A (ℓ ^ 40) ℓ p q')) 0 (0, 1)]‖ := by
  classical
  obtain ⟨C₁, hC₁, hb⟩ := exists_finset_boundary A hρ
  obtain ⟨C₂, hC₂, hw⟩ := exists_finset_wall A
  obtain ⟨C₃, hC₃, hn⟩ := exists_card_isNear_le A
  obtain ⟨K₁, hK₁, ho₁⟩ := exists_le_norm_jet_boundary A hρ
  obtain ⟨K₂, hK₂, ho₂⟩ := exists_le_norm_jet_wall A hρ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C₁ ^ 3 * (16 * (K₁ + K₂)) ^ 4 +
    A.card * C₂ ^ 3 * (16 * (K₁ + K₂)) ^ 4 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  filter_upwards [eventually_ge_atTop ⌈C₁ + C₂ + C₃ + K₁ + K₂ + 8 * Q * C₃ + 1⌉₊] with ℓ hℓ
  obtain ⟨t, htℓ⟩ : ∃ t : ℝ, t = ℓ := ⟨_, rfl⟩
  have ht : C₁ + C₂ + C₃ + K₁ + K₂ + 8 * Q * C₃ + 1 ≤ t := htℓ ▸ (Nat.ceil_le.1 hℓ)
  have hQC : 0 ≤ 8 * Q * C₃ := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hpow : ∀ n : ℕ, n ≠ 0 → t ≤ t ^ n := fun n hn => le_self_pow₀ ht1 hn
  obtain ⟨N, hN⟩ : ∃ N : Finset (ℂ × ℂ), IsNet (t ^ 40) N := by
    have hℓ0 : 0 < ℓ := by
      have : (0 : ℝ) < ℓ := htℓ ▸ ht0
      exact_mod_cast this
    obtain ⟨N, h1, h2, h3⟩ := exists_net (ℓ ^ 40) (pow_pos hℓ0 40)
    refine ⟨N, ⟨h1, ?_, ?_⟩⟩
    · rw [htℓ]
      exact_mod_cast h2
    · rw [htℓ]
      exact_mod_cast h3
  simp only [← htℓ]
  refine ⟨N, hN, ?_⟩
  have hR0 : 0 < t ^ 40 := by positivity
  have hRt : t ≤ t ^ 40 := hpow 40 (by norm_num)
  have hT1 : 1 ≤ t ^ 320 := one_le_pow₀ ht1
  have hR1 : 1 / t ^ 40 ≤ 1 := (div_le_one hR0).2 (one_le_pow₀ ht1)
  have hinv : ∀ m n : ℕ, m ≤ n → (t ^ n)⁻¹ ≤ 1 / t ^ m := fun m n hmn => by
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 hmn)
  -- the test points
  choose Z₁ hZ₁ hZ₁c hZ₁n using fun p : Fin A.card × N => hb (R := t ^ 40) (s := (t ^ 77)⁻¹)
    (by linarith) (by positivity) (hinv 40 77 (by norm_num)) p.1 p.2 (hN.norm_le _ p.2.2)
  choose Z₂ hZ₂ hZ₂c hZ₂n using fun (p : Fin A.card × N) (j : Fin A.card) =>
    hw (R := t ^ 40) (T := t ^ 320) (s := (t ^ 247)⁻¹) (by linarith) (by positivity)
      (hinv 40 247 (by norm_num)) (by
        rw [div_inv_eq_mul]
        calc C₂ * t ^ 247 ≤ t * t ^ 247 := by gcongr; linarith
          _ = t ^ 248 := by ring
          _ ≤ t ^ 320 := pow_le_pow_right₀ ht1 (by norm_num)) p.1 j p.2 (hN.norm_le _ p.2.2)
  let Z : Bool → Fin A.card × N → Finset (ℂ × ℂ) := fun k p =>
    cond k (Z₁ p) (Finset.univ.biUnion (Z₂ p))
  have hZball : ∀ k p, ∀ z ∈ Z k p, ‖z - p.2‖ ≤ 1 / t ^ 40 := fun k p z hz => by
    cases k
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hz
      exact hZ₂ p j z hj
    · exact (hZ₁ p z hz).1
  have hZ4 : ∀ k p, ∀ z ∈ Z k p, z ∈ closedBall (0 : ℂ × ℂ) 4 := fun k p z hz => by
    have h := norm_le_norm_add_norm_sub' z (p.2 : ℂ × ℂ)
    have h' := hN.norm_le _ p.2.2
    exact mem_closedBall_zero_iff.2 (by linarith [hZball k p z hz])
  obtain ⟨q, hq, hq'⟩ := exists_forall_lt_norm_jet (t := t) (A := A) hN hR0 hT1 ht0.le Z hZ4
    (fun k => cond k 1 0) (fun _ => 0) (fun k _ _ => cond k 0 (1, 0))
    (fun k p z => cond k (complexTangent A p.1 z) (0, 1)) (K := K₁ + K₂)
        (le_add_of_le_of_nonneg hK₁ (zero_le_one.trans hK₂))
    (fun k p z hz => by
      cases k
      · obtain ⟨m, hm⟩ := ho₂ (R := t ^ 40) (T := t ^ 320) (by linarith) hT1 p
          (hN.norm_le _ p.2.2) z (hZball false p z hz)
        exact ⟨m, fun d hd => (hm d hd).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hK₁))
              (norm_nonneg _))⟩
      · obtain ⟨m, hm⟩ := ho₁ (R := t ^ 40) (T := t ^ 320) (by linarith) hT1 p
          (hN.norm_le _ p.2.2) z (hZball true p z hz) (hZ₁ p z hz).2
        exact ⟨m, fun d hd => (hm d hd).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hK₂))
              (norm_nonneg _))⟩)
    (fun k => cond k (t ^ 30)⁻¹ (t ^ 160)⁻¹) (fun k => by cases k <;> simp <;> positivity)
    (D := C₃ * t ^ 8) (P := Q * (t ^ 9)⁻¹) (hn hN ht1 (by
      calc C₃ * t ≤ t * t := by gcongr; linarith
        _ = t ^ 2 := by ring
        _ ≤ t ^ 40 := pow_le_pow_right₀ ht1 (by norm_num))) (fun p => by
      have h1 : (#(Z₁ p) : ℝ) ≤ (C₁ * t ^ 37) ^ 3 := (hZ₁c p).trans_eq (by field_simp)
      have h2 : (#(Finset.univ.biUnion (Z₂ p)) : ℝ) ≤ A.card * (C₂ * t ^ 207) ^ 3 := by
        refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        refine (Finset.sum_le_sum fun j _ => (hZ₂c p j).trans_eq (by field_simp)).trans_eq
          (b := ∑ _j : Fin A.card, (C₂ * t ^ 207) ^ 3) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fintype.sum_bool]
      calc (#(Z₁ p) : ℝ) * (16 * (K₁ + K₂) * (t ^ 30)⁻¹) ^ 4 +
            #(Finset.univ.biUnion (Z₂ p)) * (16 * (K₁ + K₂) * (t ^ 160)⁻¹) ^ 4
          ≤ (C₁ * t ^ 37) ^ 3 * (16 * (K₁ + K₂) * (t ^ 30)⁻¹) ^ 4 +
            A.card * (C₂ * t ^ 207) ^ 3 * (16 * (K₁ + K₂) * (t ^ 160)⁻¹) ^ 4 := by gcongr
        _ = C₁ ^ 3 * (16 * (K₁ + K₂)) ^ 4 * (t ^ 9)⁻¹ +
            A.card * C₂ ^ 3 * (16 * (K₁ + K₂)) ^ 4 * (t ^ 19)⁻¹ := by field_simp
        _ ≤ C₁ ^ 3 * (16 * (K₁ + K₂)) ^ 4 * (t ^ 9)⁻¹ +
            A.card * C₂ ^ 3 * (16 * (K₁ + K₂)) ^ 4 * (t ^ 9)⁻¹ := by
            gcongr
            · norm_num
        _ = Q * (t ^ 9)⁻¹ := by rw [hQ]; ring) (by
      have h1 : 1 ≤ C₃ * t ^ 8 := one_le_mul_of_one_le_of_one_le hC₃ (one_le_pow₀ ht1)
      calc 4 * (Q * (t ^ 9)⁻¹) * (C₃ * t ^ 8 + 1) ≤ 4 * (Q * (t ^ 9)⁻¹) * (2 * (C₃ * t ^ 8)) := by
            gcongr
            exact (add_le_add le_rfl h1).trans_eq (two_mul _).symm
        _ = 8 * Q * C₃ / t := by field_simp; ring
        _ ≤ 1 := (div_le_one ht0).2 (by linarith))
  refine ⟨q, hq, ?_⟩
  have hev : ∀ k p, ∀ z ∈ Z k p, ∀ᶠ q' in 𝓝 q, cond k (t ^ 30)⁻¹ (t ^ 160)⁻¹ <
      ‖![jet A (t ^ 40) p.1 z (combination A (t ^ 40) (t ^ 320) (nearPart A (t ^ 40) t p q'))
          (cond k 1 0) (cond k 0 (1, 0)),
        jet A (t ^ 40) p.1 z (combination A (t ^ 40) (t ^ 320) (nearPart A (t ^ 40) t p q')) 0
          (cond k (complexTangent A p.1 z) (0, 1))]‖ := fun k p z hz => by
    obtain ⟨L, hL⟩ := exists_linearMap_jet (R := t ^ 40) (t := t) hT1 p (hZ4 k p z hz)
      (cond k 1 0) 0 (cond k 0 (1, 0)) (cond k (complexTangent A p.1 z) (0, 1))
    simp only [← hL]
    refine (L.continuous_of_finiteDimensional.norm.tendsto q).eventually_const_lt ?_
    rw [hL]
    exact hq' k p z hz
  have hev' : ∀ᶠ q' in 𝓝 q, ∀ k p, ∀ z ∈ Z k p, cond k (t ^ 30)⁻¹ (t ^ 160)⁻¹ <
      ‖![jet A (t ^ 40) p.1 z (combination A (t ^ 40) (t ^ 320) (nearPart A (t ^ 40) t p q'))
          (cond k 1 0) (cond k 0 (1, 0)),
        jet A (t ^ 40) p.1 z (combination A (t ^ 40) (t ^ 320) (nearPart A (t ^ 40) t p q')) 0
          (cond k (complexTangent A p.1 z) (0, 1))]‖ :=
    eventually_all.2 fun k => eventually_all.2 fun p => (eventually_all_finset _).2 (hev k p)
  filter_upwards [hev'] with q' h p
  refine ⟨fun b hb hbc => ?_, fun j b hb hbj hbs => ?_⟩
  · obtain ⟨z, hz, hbz⟩ := hZ₁n p b hb hbc
    exact ⟨z, hbz, h true p z hz⟩
  · obtain ⟨z, hz, hbz⟩ := hZ₂n p j b hb hbj hbs
    exact ⟨z, hbz, h false p z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)⟩

end FurtherProofs.ContactClass.Stein
