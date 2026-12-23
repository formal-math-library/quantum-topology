/-
Thermodynamic limit of the spectral flow.
-/
import Canon.Lemmas.LatticeDynamics.EvolutionLimit
import Canon.Lemmas.LatticeDynamics.FlowLocality

/-!
# Convergence of the finite-volume spectral flows

The commutator of a flowed local observable with the piece of centre `x` and radius `k` of a
generator is at most a summable weight of `(x, k)`, uniformly in the volume; as each piece
converges in the volume, so do the flows.

* `LatticeDynamics.tendsto_logDampedExponent`: the decay exponent grows without bound.
* `LatticeDynamics.exists_norm_commutator_flow_sub_le`: far parts of the generators almost
  commute with a flowed local observable.
* `LatticeDynamics.exists_norm_flow_sub_le`: the flows of a local observable are a Cauchy sequence,
  uniformly for parameters in the unit interval.
-/

open MeasureTheory Real Finset Filter
open scoped Topology

namespace LatticeDynamics

/-- The exponent of stretched exponential decay tends to infinity. -/
theorem tendsto_logDampedExponent : Tendsto logDampedExponent atTop atTop := by
  obtain ⟨δ, hδ, h⟩ := exists_mul_rpow_le_logDampedExponent
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sqrt_atTop.const_mul_atTop hδ)
  filter_upwards [eventually_ge_atTop (exp 1)] with r hr using h r hr

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

omit [DecidableEq V] in
/-- A stretched exponential of the radius and one of the distance between a ball and a fixed ball,
summed over the two balls, give a summable weight of centre and radius. -/
theorem exists_min_le_pieceWeight {c₁ c : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) (x₀ : V) (R₀ : ℕ) :
    ∃ c' K, 0 < c' ∧ 0 < K ∧ ∀ (x : V) (k : ℕ) (X Y : Finset V),
      X ⊆ G.ball x₀ R₀ → Y ⊆ G.ball x k →
        exp (-(c₁ * logDampedExponent k)) *
            min 1 (∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y)))) ≤
          K * exp (-(c' * logDampedExponent (G.dist x₀ x))) * ((1 + k : ℝ) ^ 2)⁻¹ := by
  obtain ⟨A₁, hA₁, hp⟩ :=
    exists_one_add_pow_mul_exp_neg_le (G.dim + 2) (show 0 < c₁ / 4 by positivity)
  set c' := min (c₁ / 4) (c / 2)
  have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  set B₀ := exp (c₁ / 2 * logDampedExponent R₀)
  set B₁ := G.growth * (1 + R₀ : ℝ) ^ G.dim * G.growth
  have hg := G.growth_nonneg
  refine ⟨c', A₁ * (B₀ + B₁ + 1), hc', by positivity, fun x k X Y hX hY => ?_⟩
  set u := logDampedExponent (k : ℝ)
  have hu : 0 ≤ u := logDampedExponent_nonneg k.cast_nonneg
  set D := logDampedExponent (G.dist x₀ x : ℝ)
  have hD : 0 ≤ D := logDampedExponent_nonneg (Nat.cast_nonneg _)
  have hE : exp (-(c₁ / 4 * u)) * (1 + k : ℝ) ^ G.dim ≤ A₁ * ((1 + k : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add, mul_comm]
    exact hp _ k.cast_nonneg
  have hE' : exp (-(c₁ / 4 * u)) ≤ A₁ * ((1 + k : ℝ) ^ 2)⁻¹ :=
    (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (by simp))).trans hE
  rcases le_or_gt (G.dist x₀ x) (2 * (k + R₀)) with hd | hd
  · calc exp (-(c₁ * u)) * min 1 _ ≤ exp (-(c₁ * u)) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le
      _ ≤ B₀ * exp (-(c' * D)) * exp (-(c₁ / 4 * u)) := by
          rw [mul_one, ← exp_add, ← exp_add, exp_le_exp]
          have hDk : D ≤ 2 * u + 2 * logDampedExponent R₀ := by
            refine (logDampedExponent_le_logDampedExponent (Nat.cast_nonneg _)
              (show (G.dist x₀ x : ℝ) ≤ (k + k : ℝ) + (R₀ + R₀ : ℝ) by
                exact_mod_cast hd.trans_eq (by ring))).trans ?_
            refine (logDampedExponent_add_le (by positivity) (by positivity)).trans ?_
            have h1 := logDampedExponent_add_le k.cast_nonneg (k.cast_nonneg (α := ℝ))
            have h2 := logDampedExponent_add_le R₀.cast_nonneg (R₀.cast_nonneg (α := ℝ))
            linarith
          nlinarith [mul_le_mul_of_nonneg_right (min_le_left (c₁ / 4) (c / 2)) hD,
            mul_le_mul_of_nonneg_left hDk hc₁.le]
      _ ≤ B₀ * exp (-(c' * D)) * (A₁ * ((1 + k : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hE' (by positivity)
      _ ≤ (B₀ + B₁ + 1) * exp (-(c' * D)) * (A₁ * ((1 + k : ℝ) ^ 2)⁻¹) := by
          gcongr; linarith [show 0 ≤ B₁ by positivity]
      _ = _ := by ring
  · have hfar : ∀ z ∈ X, ∀ y ∈ Y,
        exp (-(c * logDampedExponent (G.dist z y))) ≤ exp (-(c' * D)) := by
      intro z hz y hy
      have h1 := (G.mem_ball _ _ _).1 (hX hz)
      have h2 := (G.mem_ball _ _ _).1 (hY hy)
      have h3 := G.dist_triangle x₀ x z
      have h4 := G.dist_triangle z x y
      have h5 := G.dist_comm y x
      have h6 : (G.dist x₀ x : ℝ) / 2 ≤ G.dist z y := by
        rw [div_le_iff₀ two_pos]
        exact_mod_cast (show G.dist x₀ x ≤ G.dist z y * 2 by omega)
      have h7 : D ≤ 2 * logDampedExponent (G.dist z y) := by
        have h8 := logDampedExponent_mul_ge (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (Nat.cast_nonneg (α := ℝ) (G.dist x₀ x))
        rw [min_eq_right (by norm_num)] at h8; simp only [one_div_mul_eq_div] at h8
        linarith [logDampedExponent_le_logDampedExponent
          (div_nonneg (Nat.cast_nonneg _) two_pos.le) h6]
      rw [exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right (c₁ / 4) (c / 2)) hD,
        mul_le_mul_of_nonneg_left h7 hc.le]
    have hsum : ∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y))) ≤
        B₁ * (1 + k : ℝ) ^ G.dim * exp (-(c' * D)) := by
      refine (sum_le_sum fun z hz => sum_le_sum fun y hy => hfar z hz y hy).trans ?_
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      calc (X.card : ℝ) * Y.card
          ≤ G.growth * (1 + R₀ : ℝ) ^ G.dim * (G.growth * (1 + k : ℝ) ^ G.dim) :=
            mul_le_mul (G.card_le x₀ R₀ X fun z hz => (G.mem_ball _ _ _).1 (hX hz))
              (G.card_le x k Y fun z hz => (G.mem_ball _ _ _).1 (hY hz)) (Nat.cast_nonneg _)
              (by positivity)
        _ = _ := by ring
    calc exp (-(c₁ * u)) * min 1 _
        ≤ exp (-(c₁ * u)) * (B₁ * (1 + k : ℝ) ^ G.dim * exp (-(c' * D))) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hsum) (exp_pos _).le
      _ ≤ exp (-(c₁ / 4 * u)) * (B₁ * (1 + k : ℝ) ^ G.dim * exp (-(c' * D))) := by
          refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
          nlinarith
      _ = B₁ * exp (-(c' * D)) * (exp (-(c₁ / 4 * u)) * (1 + k : ℝ) ^ G.dim) := by ring
      _ ≤ (B₀ + B₁ + 1) * exp (-(c' * D)) * (A₁ * ((1 + k : ℝ) ^ 2)⁻¹) := by
          gcongr; linarith [show 0 ≤ B₀ by positivity]
      _ = _ := by ring

/-- A summable weight of centre and radius has small sums outside a finite set. -/
theorem exists_sum_pieceWeight_le {c : ℝ} (hc : 0 < c) (x₀ : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset V) (L : ℕ), ∀ F : Finset (V × ℕ), (∀ p ∈ F, p ∉ s ×ˢ range L) →
      ∑ p ∈ F, exp (-(c * logDampedExponent (G.dist x₀ p.1))) * ((1 + p.2 : ℝ) ^ 2)⁻¹ ≤ ε := by
  obtain ⟨S₁, hS₁, hs₁⟩ := exists_sum_exp_neg_le (d := G.dist) G.growth_nonneg G.card_le
    (half_pos hc)
  have hsum : Summable fun n : ℕ => ((1 + n : ℝ) ^ 2)⁻¹ := by
    simpa [add_comm] using
      (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two)
  set S₂ := ∑' n : ℕ, ((1 + n : ℝ) ^ 2)⁻¹
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun _ => by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, exp (-(c / 2 * logDampedExponent ρ)) * (S₁ * S₂) ≤ ε / 2 := by
    refine Eventually.exists (f := atTop) (Tendsto.eventually ?_
      (eventually_le_nhds (half_pos hε)))
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_logDampedExponent.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (half_pos hc))).mul_const (S₁ * S₂)
    simpa [Function.comp_def] using h
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (∑' n : ℕ, ((1 + (n + L : ℕ) : ℝ) ^ 2)⁻¹) * S₁ ≤ ε / 2 := by
    refine Eventually.exists (f := atTop) (Tendsto.eventually ?_
      (eventually_le_nhds (half_pos hε)))
    simpa using (tendsto_sum_nat_add fun n : ℕ => ((1 + n : ℝ) ^ 2)⁻¹).mul_const S₁
  refine ⟨G.ball x₀ ρ, L, fun F hF => ?_⟩
  set g : V → ℝ := fun x => exp (-(c * logDampedExponent (G.dist x₀ x)))
  set f : ℕ → ℝ := fun n => ((1 + n : ℝ) ^ 2)⁻¹
  have hg0 : ∀ x, 0 ≤ g x := fun x => (exp_pos _).le
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hgle : ∀ x, g x ≤ exp (-(c / 2 * logDampedExponent (G.dist x₀ x))) := fun x => exp_le_exp.2
    (by nlinarith [logDampedExponent_nonneg (Nat.cast_nonneg (α := ℝ) (G.dist x₀ x))])
  rw [← sum_filter_add_sum_filter_not F fun p => p.1 ∈ G.ball x₀ ρ, ← add_halves ε]
  refine add_le_add (le_trans ?_ hL) (le_trans ?_ hρ)
  · set a := (F.filter fun p => p.1 ∈ G.ball x₀ ρ)
    have hsub : a ⊆ a.image Prod.fst ×ˢ a.image Prod.snd := fun p hp =>
      mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    have hbig : ∀ n ∈ a.image Prod.snd, L ≤ n := fun n hn => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨hpF, hpb⟩ := Finset.mem_filter.1 hp
      exact not_lt.1 fun hlt => hF p hpF (mem_product.2 ⟨hpb, mem_range.2 hlt⟩)
    calc ∑ p ∈ a, g p.1 * f p.2 ≤ ∑ p ∈ a.image Prod.fst ×ˢ a.image Prod.snd, g p.1 * f p.2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hg0 _) (hf0 _)
      _ = (∑ n ∈ a.image Prod.snd, f n) * ∑ x ∈ a.image Prod.fst, g x := by
          rw [sum_product, mul_comm, sum_mul_sum]
      _ ≤ (∑' n : ℕ, f (n + L)) * S₁ := by
          refine mul_le_mul ?_ ((sum_le_sum fun x _ => hgle x).trans (hs₁ x₀ _))
            (sum_nonneg fun x _ => hg0 x) (tsum_nonneg fun n => hf0 _)
          calc ∑ n ∈ a.image Prod.snd, f n
              = ∑ n ∈ (a.image Prod.snd).image fun n => n - L, f (n + L) := by
                refine (sum_congr rfl fun n hn => ?_).trans
                  (sum_image fun i hi j hj (hij : i - L = j - L) => ?_).symm
                · rw [Nat.sub_add_cancel (hbig n hn)]
                · have := hbig i hi; have := hbig j hj; omega
            _ ≤ _ := ((summable_nat_add_iff L).2 hsum).sum_le_tsum _ fun n _ => hf0 _
      _ = _ := by simp [f]
  · set a := (F.filter fun p => p.1 ∉ G.ball x₀ ρ)
    have hsub : a ⊆ a.image Prod.fst ×ˢ a.image Prod.snd := fun p hp =>
      mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    have hfar : ∀ x ∈ a.image Prod.fst, g x ≤ exp (-(c / 2 * logDampedExponent ρ)) *
        exp (-(c / 2 * logDampedExponent (G.dist x₀ x))) := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      have h1 : (ρ : ℝ) ≤ G.dist x₀ p.1 := by
        exact_mod_cast le_of_not_ge fun h => (Finset.mem_filter.1 hp).2 ((G.mem_ball _ _ _).2 h)
      rw [← exp_add, exp_le_exp]
      nlinarith [logDampedExponent_le_logDampedExponent ρ.cast_nonneg h1]
    calc ∑ p ∈ a, g p.1 * f p.2 ≤ ∑ p ∈ a.image Prod.fst ×ˢ a.image Prod.snd, g p.1 * f p.2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hg0 _) (hf0 _)
      _ = (∑ x ∈ a.image Prod.fst, g x) * ∑ n ∈ a.image Prod.snd, f n := by
          rw [sum_product, sum_mul_sum]
      _ ≤ (exp (-(c / 2 * logDampedExponent ρ)) * S₁) * S₂ := by
          refine mul_le_mul ((sum_le_sum hfar).trans ?_) (hsum.sum_le_tsum _ fun n _ => hf0 n)
            (sum_nonneg fun n _ => hf0 n) (by positivity)
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hs₁ x₀ _) (exp_pos _).le
      _ = _ := by ring

variable {κ : Type*} [DecidableEq κ] (E : VolumeSequence G κ) {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A}

/-- **Far parts of the generators almost commute with a flowed local observable**: for large
volumes, uniformly in the parameters and for all interactions with the same bounds. -/
theorem exists_norm_commutator_flow_sub_le (hP : IsLocalNet P) {M : ℝ} (hM : 0 ≤ M) {W : ℝ → ℝ}
    {K η : ℝ} (hη : 0 < η) (hW : Integrable W)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) (X : Finset V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ h a : κ → ℝ → A,
      (∀ i r, h i r ∈ P (E.supp i)) → (∀ i r, IsSelfAdjoint (h i r)) → (∀ i r, ‖h i r‖ ≤ M) →
      (∀ i r, a i r ∈ P (E.supp i)) → (∀ i r, IsSelfAdjoint (a i r)) → (∀ i r, ‖a i r‖ ≤ M) →
      (∀ i, Continuous (h i)) → (∀ i, Continuous (a i)) →
      ∀ U : ℝ → ℝ → A, (∀ s, U s s = 1) → (∀ s t, U s t ∈ unitary A) →
      (∀ s t, HasDerivAt (U s) (generatorField (fun r => smearedEvolution W
        (volumeHamiltonian G E (fun i => h i r) m) (volumeHamiltonian G E (fun i => a i r) m))
        t (U s t)) t) →
      ∀ b ∈ P X, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(smearedEvolution W (volumeHamiltonian G E (fun i => h i r) n)
              (volumeHamiltonian G E (fun i => a i r) n) -
            smearedEvolution W (volumeHamiltonian G E (fun i => h i r) m)
              (volumeHamiltonian G E (fun i => a i r) m)) * (star (U r t) * b * U r t) -
          star (U r t) * b * U r t *
            (smearedEvolution W (volumeHamiltonian G E (fun i => h i r) n)
              (volumeHamiltonian G E (fun i => a i r) n) -
            smearedEvolution W (volumeHamiltonian G E (fun i => h i r) m)
              (volumeHamiltonian G E (fun i => a i r) m))‖ ≤ ε * ‖b‖ := by
  classical
  have hHsa : ∀ (h : κ → A), (∀ i, IsSelfAdjoint (h i)) → ∀ j,
      IsSelfAdjoint (volumeHamiltonian G E h j) := fun h hsa j => by
    simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  obtain ⟨v, Cp, hv, hCp, hpiece⟩ := exists_norm_generatorPiece_le G E.range E.mult hM hW
  obtain ⟨c₁, C₁, hc₁, hC₁, hdecay⟩ := exists_pieceBound_le_exp hη hv hW hdec
  obtain ⟨c, C, hc, hC, hlr⟩ := exists_norm_commutator_flow_le G E.range E.mult hM hη hW hdec
  obtain ⟨s₀, L₀, Kg, hKg, hweight, htail⟩ : ∃ (s₀ : Finset V) (L₀ : ℕ) (g : V × ℕ → ℝ),
      (∀ p, 0 ≤ g p) ∧
      (∀ (x : V) (k : ℕ) (Y : Finset V), Y ⊆ G.ball x k →
        2 * (Cp * C₁ * exp (-(c₁ * logDampedExponent k))) *
            ((C + 2) * min 1 (∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y))))) ≤
          g (x, k)) ∧
      ∀ F : Finset (V × ℕ), (∀ p ∈ F, p ∉ s₀ ×ˢ range L₀) → ∑ p ∈ F, g p ≤ ε / 2 := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
    · exact ⟨∅, 0, 0, fun _ => le_rfl, fun x => isEmptyElim x,
        fun F _ => by simp [half_pos hε |>.le]⟩
    obtain ⟨R₀, hR₀⟩ := G.exists_subset_ball X x₀
    obtain ⟨c', K', hc', hK', hmin⟩ := exists_min_le_pieceWeight G hc₁ hc x₀ R₀
    set K'' := 2 * Cp * C₁ * (C + 2) * K'
    have hK'' : 0 < K'' := by positivity
    obtain ⟨s₀, L₀, hs₀⟩ := exists_sum_pieceWeight_le G hc' x₀
      (show 0 < ε / 2 / K'' by positivity)
    refine ⟨s₀, L₀, fun p => K'' *
      (exp (-(c' * logDampedExponent (G.dist x₀ p.1))) * ((1 + p.2 : ℝ) ^ 2)⁻¹),
      fun p => by positivity, fun x k Y hY => ?_, fun F hF => ?_⟩
    · calc _ = 2 * Cp * C₁ * (C + 2) * (exp (-(c₁ * logDampedExponent k)) *
            min 1 (∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y))))) := by ring
        _ ≤ 2 * Cp * C₁ * (C + 2) *
            (K' * exp (-(c' * logDampedExponent (G.dist x₀ x))) * ((1 + k : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (hmin x k X Y hR₀ hY) (by positivity)
        _ = _ := by simp only [K'']; ring
    · rw [← mul_sum]
      calc _ ≤ K'' * (ε / 2 / K'') := mul_le_mul_of_nonneg_left (hs₀ F hF) hK''.le
        _ = ε / 2 := by field_simp
  set δ := ε / 4 / ((s₀ ×ˢ range L₀).card + 1)
  have hδ : 0 < δ := by positivity
  choose f hf using fun p : V × ℕ => exists_norm_generatorPiece_sub_le G E hP hM hW p.1 p.2 hδ
  refine ⟨(s₀ ×ˢ range L₀).sup f, fun m n hm hmn h a hmem hsa hnorm hamem hasa hanorm hhc hac
    U hU1 hUu hU b hb r hrI t ht => ?_⟩
  set D : ℕ → ℝ → A := fun j r => smearedEvolution W (volumeHamiltonian G E (fun i => h i r) j)
    (volumeHamiltonian G E (fun i => a i r) j)
  show ‖(D n r - D m r) * _ - _ * (D n r - D m r)‖ ≤ ε * ‖b‖
  set b' := star (U r t) * b * U r t
  set Φ : ℕ → V × ℕ → A := fun j p => generatorPiece G hP W (E.volume j)
    (fun i : E.terms j => E.anchor i.1) (volumeHamiltonian G E (fun i => h i r) j)
    (fun i : E.terms j => a i.1 r) p.1 p.2 with hΦ
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ x ∈ E.volume n, E.volume n ⊆ G.ball x N₁ :=
    ⟨(E.volume n).sup fun x => (E.volume n).sup (G.dist x), fun x hx z hz =>
      (G.mem_ball _ _ _).2 ((le_sup (f := G.dist x) hz).trans
        (le_sup (f := fun x => (E.volume n).sup (G.dist x)) hx))⟩
  set I := E.volume n ×ˢ range (N₁ + 1)
  have hanc : ∀ (j : ℕ) (i : E.terms j), E.anchor i.1 ∈ E.volume j := fun j i =>
    (E.mem_terms j i).1 i.2 (E.anchor_mem i)
  have hdecomp : ∀ j ≤ n, D j r = ∑ p ∈ I, Φ j p := by
    intro j hj
    rw [sum_product]
    have h1 := sum_generatorPiece G (hP := hP) (Λ := E.volume j) hW
      (hHsa _ (fun i => hsa i r) j) (a := fun i : E.terms j => a i.1 r) (hanc j)
      (fun x hx => (E.volume_mono hj).trans (hN₁ x (E.volume_mono hj hx)))
    refine h1.symm.trans (sum_subset (E.volume_mono hj) fun x _ hx =>
      sum_eq_zero fun k _ => ?_)
    exact sum_eq_zero fun i hi => absurd ((Finset.mem_filter.1 hi).2 ▸ hanc j i) hx
  have hΦmem : ∀ j p, Φ j p ∈ P (G.ball p.1 p.2) := fun j p =>
    hP.mono inter_subset_right (generatorPiece_mem G hW (hHsa _ (fun i => hsa i r) j)
      (show volumeHamiltonian G E (fun i => h i r) j ∈ P (E.volume j) from
        sum_mem fun (i : E.terms j) _ => hP.mono ((E.mem_terms j i).1 i.2) (hmem i r))
      (fun i : E.terms j => hP.mono ((E.mem_terms j i).1 i.2) (hamem i r)) p.1 p.2)
  have hΦnorm : ∀ j p, ‖Φ j p‖ ≤ Cp * C₁ * exp (-(c₁ * logDampedExponent p.2)) := fun j p =>
    (hpiece hP (fun i : E.terms j => E.supp i) (fun i : E.terms j => E.anchor i.1)
      (fun i : E.terms j => h i.1 r) (fun i : E.terms j => a i.1 r) (E.volume j)
      (fun i => E.supp_subset i) (E.card_anchor_le j)
      (fun i => hmem i r) (fun i => hsa i r) (fun i => hnorm i r) (fun i => hamem i r)
      (fun i => hanorm i r) p.1 p.2).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdecay _) hCp.le)
  have hb'norm : ‖b'‖ ≤ ‖b‖ := norm_star_mul_mul_le (hUu r t) b
  have hLR : ∀ (Y : Finset V), ∀ B ∈ P Y, ‖B * b' - b' * B‖ ≤ ‖b‖ * ‖B‖ *
      ((C + 2) * min 1 (∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y))))) := by
    intro Y B hB
    rw [norm_sub_rev]
    rcases min_choice 1 (∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y))))
      with heq | heq <;> rw [heq]
    · refine (norm_commutator_le _ _).trans ?_
      calc 2 * ‖b'‖ * ‖B‖ ≤ 2 * ‖b‖ * ‖B‖ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg B)) hC.le]
    · have hlr' := hlr hP (fun i : E.terms m => E.supp i) (fun i : E.terms m => E.anchor i.1)
        (fun i : E.terms m => h i.1) (fun i : E.terms m => a i.1) (E.volume m) (fun i => E.supp_subset i)
        (fun i => (E.mem_terms m i).1 i.2) (hanc m) (E.card_anchor_le m)
        (fun i r => hmem i r) (fun i r => hsa i r) (fun i r => hnorm i r)
        (fun i r => hamem i r) (fun i r => hasa i r) (fun i r => hanorm i r)
        (fun i => hhc i) (fun i => hac i) (U r) r (hU1 r) (hUu r) (hU r)
        X Y b hb B hB t (abs_sub_le_of_le_of_le ht.1 ht.2 hrI.1 hrI.2 |>.trans_eq (sub_zero 1))
      have hS : 0 ≤ ∑ z ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist z y))) :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg B)) hS]
  rw [hdecomp n le_rfl, hdecomp m hmn, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le_of_le I (n := fun p => ‖b‖ *
    if p ∈ s₀ ×ˢ range L₀ then 2 * δ else Kg p) fun p _ => ?_).trans ?_
  · split_ifs with hp
    · have h1 : ‖Φ n p - Φ m p‖ ≤ δ :=
        hf p m n ((le_sup hp).trans hm) hmn (fun i => h i r) (fun i => a i r) (fun i => hmem i r)
          (fun i => hsa i r) (fun i => hnorm i r) (fun i => hamem i r) (fun i => hanorm i r)
      calc _ ≤ 2 * ‖Φ n p - Φ m p‖ * ‖b'‖ := norm_commutator_le _ _
        _ ≤ 2 * δ * ‖b‖ := by gcongr
        _ = _ := mul_comm _ _
    · refine ((hLR (G.ball p.1 p.2) _ (sub_mem (hΦmem n p) (hΦmem m p))).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg b)
      refine le_trans (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (hΦnorm n p) (hΦnorm m p))) ?_) ?_
      · refine mul_nonneg (by linarith) (le_min zero_le_one ?_)
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      · rw [← two_mul]
        exact hweight p.1 p.2 _ subset_rfl
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg b)
  rw [sum_ite]
  have h2 : ∑ p ∈ I.filter (fun p => p ∉ s₀ ×ˢ range L₀), Kg p ≤ ε / 2 :=
    htail _ fun p hp => (Finset.mem_filter.1 hp).2
  have h1 : ((I.filter (fun p => p ∈ s₀ ×ˢ range L₀)).card : ℝ) * (2 * δ) ≤ ε / 2 := by
    calc _ ≤ ((s₀ ×ˢ range L₀).card + 1 : ℝ) * (2 * δ) := by
          refine mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (Nat.cast_le.2
            (card_le_card fun p hp => (Finset.mem_filter.1 hp).2)) zero_le_one) (by positivity)
      _ = ε / 2 := by simp only [δ]; field_simp; ring
  rw [sum_const, nsmul_eq_mul]
  linarith

/-- **The spectral flows of a local observable are a Cauchy sequence** in the volume, uniformly
for parameters in the unit interval and for all interactions with the same bounds. -/
theorem exists_norm_flow_sub_le (hP : IsLocalNet P) {M : ℝ} (hM : 0 ≤ M) {W : ℝ → ℝ} {K η : ℝ}
    (hη : 0 < η) (hW : Integrable W)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) (X : Finset V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ h a : κ → ℝ → A,
      (∀ i r, h i r ∈ P (E.supp i)) → (∀ i r, IsSelfAdjoint (h i r)) → (∀ i r, ‖h i r‖ ≤ M) →
      (∀ i r, a i r ∈ P (E.supp i)) → (∀ i r, IsSelfAdjoint (a i r)) → (∀ i r, ‖a i r‖ ≤ M) →
      (∀ i, Continuous (h i)) → (∀ i, Continuous (a i)) →
      ∀ U : ℕ → ℝ → ℝ → A, (∀ j s, U j s s = 1) → (∀ j s t, U j s t ∈ unitary A) →
      (∀ j s t, HasDerivAt (U j s) (generatorField (fun r => smearedEvolution W
        (volumeHamiltonian G E (fun i => h i r) j) (volumeHamiltonian G E (fun i => a i r) j))
        t (U j s t)) t) →
      (∀ j r s t, U j r t * U j s r = U j s t) →
      ∀ b ∈ P X, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖star (U n s t) * b * U n s t - star (U m s t) * b * U m s t‖ ≤ ε * ‖b‖ := by
  classical
  have hHsa : ∀ (h : κ → A), (∀ i, IsSelfAdjoint (h i)) → ∀ j,
      IsSelfAdjoint (volumeHamiltonian G E h j) := fun h hsa j => by
    simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  obtain ⟨N, hN⟩ := exists_norm_commutator_flow_sub_le G E hP hM hη hW hdec X hε
  refine ⟨N, fun m n hm hmn h a hmem hsa hnorm hamem hasa hanorm hhc hac
    U hU1 hUu hU hUm b hb s hs t ht => ?_⟩
  set D : ℕ → ℝ → A := fun j r => smearedEvolution W (volumeHamiltonian G E (fun i => h i r) j)
    (volumeHamiltonian G E (fun i => a i r) j)
  have hHc : ∀ (g : κ → ℝ → A), (∀ i, Continuous (g i)) → ∀ j,
      Continuous fun r => volumeHamiltonian G E (fun i => g i r) j := fun g hg j =>
    continuous_finsetSum _ fun i _ => hg i
  have hDc : ∀ j, Continuous (D j) := fun j =>
    continuous_smearedEvolution hW (hHc h hhc j) (fun r => hHsa _ (fun i => hsa i r) j)
      (hHc a hac j)
  have hDsa : ∀ j r, IsSelfAdjoint (D j r) := fun j r =>
    isSelfAdjoint_smearedEvolution W (hHsa _ (fun i => hsa i r) j) (hHsa _ (fun i => hasa i r) j)
  have hmain : ∀ r ∈ Set.uIcc s t,
      ‖(D n r - D m r) * (star (U m r t) * b * U m r t)
        - (star (U m r t) * b * U m r t) * (D n r - D m r)‖ ≤ ε * ‖b‖ := fun r hr =>
    hN m n hm hmn h a hmem hsa hnorm hamem hasa hanorm hhc hac (U m) (hU1 m) (hUu m) (hU m) b hb r
      (Set.uIcc_subset_Icc hs ht hr) t ht
  have hconj := norm_conj_sub_le (D := D n) (D' := D m) (hDc n) (hDc m) (hDsa n) (hDsa m)
    (hU1 n) (hUu n) (hU n) (hU1 m) (hUu m) (hU m) (hUm m) b s t (fun _ => ε * ‖b‖)
    continuous_const hmain
  rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul] at hconj
  refine hconj.trans ?_
  rw [abs_of_nonneg (show 0 ≤ ε * ‖b‖ by positivity)]
  exact mul_le_of_le_one_left (by positivity)
    ((abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2).trans_eq (sub_zero 1))

end LatticeDynamics
