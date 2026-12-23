/-
Perturbed commuting projections are exponentially close to a scalar below a uniform gap.
-/
import Canon.Lemmas.FurtherTheorems.TorusSplitting.Compression
import Canon.Lemmas.FurtherTheorems.TorusSplitting.LightCone

/-!
# The Hamiltonian below a uniform gap

Take a sum of commuting projections of a fixed range whose ground projection compresses the
observables of large balls to scalars, and suppose that all small exponentially decaying
perturbations keep a gap. For an observable of a ball, the perturbation inside a concentric larger
ball keeps the compression below the gap scalar, and the terms that leave the larger ball change it
by an exponentially small amount. So the perturbed Hamiltonian is exponentially close to a scalar
below its gap.

* `FurtherTheorems.TorusSplitting.exists_compression_sub_le`: the compressions of observables.
* `FurtherTheorems.TorusSplitting.exists_mul_gapProjection_sub_le`: the Hamiltonian.
-/

open LatticeDynamics Finset Real

namespace FurtherTheorems.TorusSplitting

/-- A scalar compression of an element is one by a scalar of at most its norm. -/
theorem exists_norm_le_of_compression {A : Type*} [CStarAlgebra A] {P O : A}
    (hP : IsStarProjection P) {z : ℂ} (h : P * O * P = z • P) :
    ∃ z' : ℂ, ‖z'‖ ≤ ‖O‖ ∧ P * O * P = z' • P := by
  by_cases hP0 : P = 0
  · exact ⟨0, by simp, by simp [hP0]⟩
  · have h1 : ‖P‖ ≤ 1 := norm_projection_le_one hP
    have h2 : 0 < ‖P‖ := norm_pos_iff.2 hP0
    refine ⟨z, le_of_mul_le_mul_right ?_ h2, h⟩
    rw [← norm_smul, ← h]
    refine norm_mul₃_le.trans ?_
    calc ‖P‖ * ‖O‖ * ‖P‖ ≤ 1 * ‖O‖ * ‖P‖ := by gcongr
      _ = ‖O‖ * ‖P‖ := by rw [one_mul]

/-- **Compressions below a uniform gap are exponentially close to scalars.** -/
theorem exists_compression_sub_le (growth : ℝ) (hgr : 0 ≤ growth) (dim r : ℕ) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {A : Type} [CStarAlgebra A] [FiniteDimensional ℂ A] {X : Type}
      [Fintype X] [DecidableEq X] (G : SiteGeometry X), G.growth = growth → G.dim = dim →
      ∀ {P : Finset X → StarSubalgebra ℂ A}, IsLocalNet P →
      ∀ {q : X → A}, (∀ x, IsStarProjection (q x)) → (∀ x y, Commute (q x) (q y)) →
      (∀ x, q x ∈ P (G.ball x r)) →
      ∀ {lev : A → ℝ}, (∀ a b, IsSelfAdjoint a → IsSelfAdjoint b → |lev a - lev b| ≤ ‖a - b‖) →
      ∀ (N : ℕ) (b : ℕ → ℝ), (∀ n, b n ≤ exp (-(μ * n))) →
      (∀ w : X → ℕ → A, (∀ x, ∀ n < N, IsSelfAdjoint (w x n) ∧ w x n ∈ P (G.ball x n) ∧
          ‖w x n‖ ≤ b n) → ∀ H, H = (∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n →
        spectrum ℝ H ∩ Set.Ioo (lev H) (lev H + γ) = ∅) →
      (∀ x, q x * gapProjection (∑ x, q x) (lev (∑ x, q x)) = 0) →
      ∀ (x₀ : X) (m l : ℕ),
      (∀ a ∈ P (G.ball x₀ (m + 2 * l + 2 * r)), ∃ c : ℂ,
        gapProjection (∑ x, q x) (lev (∑ x, q x)) * a * gapProjection (∑ x, q x) (lev (∑ x, q x)) =
          c • gapProjection (∑ x, q x) (lev (∑ x, q x))) →
      ∀ w : X → ℕ → A, (∀ x, ∀ n < N, IsSelfAdjoint (w x n) ∧ w x n ∈ P (G.ball x n) ∧
          ‖w x n‖ ≤ b n) → ∀ H, H = (∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n →
      ∀ O ∈ P (G.ball x₀ m), ∃ z : ℂ,
        ‖gapProjection H (lev H) * O * gapProjection H (lev H) - z • gapProjection H (lev H)‖ ≤
          C * (Fintype.card X ^ 3 * N) * (1 + l) * exp (-(κ * l)) * ‖O‖ := by
  obtain ⟨Cf, v, α, hCf, hv, hα, hfar⟩ := exists_norm_commutator_far_le growth hgr dim r hμ
  obtain ⟨W, hW, -, -, -, hF⟩ := exists_odd_filter_fourier_eq_neg_I_div hγ
  set I := ∫ t, |W t|
  have hI : 0 ≤ I := MeasureTheory.integral_nonneg fun t => abs_nonneg _
  set a := 2 * exp 1 * (I + 1) with ha
  have ha0 : 0 < a := by positivity
  have haI : 2 * I / a ≤ exp (-1) := by
    rw [div_le_iff₀ ha0, ha, exp_neg]
    field_simp
    linarith
  set v' := v + 1
  have hv' : 0 < v' := by positivity
  refine ⟨α * Cf + 8 * exp 1 * I, min (α / 2) (α / (2 * v' * a)), by positivity, by positivity, ?_⟩
  intro A _ _ X _ _ G hG1 hG2 P hP q hq hqc hqmem lev hlev N b hb hgap hqp x₀ m l hscal w hw H hH O
    hO
  classical
  have h₀ : IsSelfAdjoint (∑ x, q x) := isSelfAdjoint_sum _ fun x _ => (hq x).isSelfAdjoint
  -- the terms inside the larger ball with the coefficient `s`, the others with the coefficient `t`
  set wc : ℝ → ℝ → X → ℕ → A :=
    fun s t x n => (if G.ball x n ⊆ G.ball x₀ (m + 2 * l) then s else t) • w x n with hwc
  set V := ∑ x, ∑ n ∈ range N, wc 1 0 x n with hV
  set F := ∑ x, ∑ n ∈ range N, wc 0 1 x n with hF'
  have hlin : ∀ s t : ℝ, ∑ x, ∑ n ∈ range N, wc s t x n = s • V + t • F := fun s t => by
    simp only [hV, hF', smul_sum, ← sum_add_distrib, hwc, smul_smul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hwcb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∀ n < N,
      IsSelfAdjoint (wc s t x n) ∧ wc s t x n ∈ P (G.ball x n) ∧ ‖wc s t x n‖ ≤ b n :=
    fun s hs t ht x n hn => by
    obtain ⟨h1, h2, h3⟩ := hw x n hn
    have hy : (if G.ball x n ⊆ G.ball x₀ (m + 2 * l) then s else t) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> assumption
    simp only [hwc]
    generalize (if G.ball x n ⊆ G.ball x₀ (m + 2 * l) then s else t) = y at hy
    refine ⟨IsSelfAdjoint.smul (IsSelfAdjoint.all y) h1,
      (P (G.ball x n)).toSubalgebra.toSubmodule.smul_of_tower_mem y h2, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hy.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hy.2).trans h3
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hVsa : IsSelfAdjoint V := isSelfAdjoint_sum _ fun x _ => isSelfAdjoint_sum _ fun n hn =>
    (hwcb 1 h11 0 h01 x n (mem_range.1 hn)).1
  have hFsa : IsSelfAdjoint F := isSelfAdjoint_sum _ fun x _ => isSelfAdjoint_sum _ fun n hn =>
    (hwcb 0 h01 1 h11 x n (mem_range.1 hn)).1
  have hlevc : ∀ {H₀ F : A}, IsSelfAdjoint H₀ → IsSelfAdjoint F →
      ContinuousOn (fun t : ℝ => lev (H₀ + t • F)) (Set.Icc 0 1) := fun {H₀ F} h₀ hF => by
    refine (LipschitzWith.of_dist_le_mul (K := ‖F‖₊) fun x y => ?_).continuous.continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    refine (hlev _ _ (isSelfAdjoint_segment h₀ hF x) (isSelfAdjoint_segment h₀ hF y)).trans ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm, coe_nnnorm]
  -- the near terms
  have hVP : V ∈ P (G.ball x₀ (m + 2 * l)) := sum_mem fun x _ => sum_mem fun n hn => by
    simp only [hwc]
    split_ifs with h
    · rw [one_smul]
      exact hP.mono h (hw x n (mem_range.1 hn)).2.1
    · rw [zero_smul]
      exact zero_mem _
  have hball : ∀ x, ¬Disjoint (G.ball x r) (G.ball x₀ (m + 2 * l)) →
      G.ball x r ⊆ G.ball x₀ (m + 2 * l + 2 * r) := fun x hx z hz => by
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 hx
    rw [G.mem_ball] at hy hy' hz ⊢
    have e1 := G.dist_triangle x₀ z y
    have e2 := G.dist_triangle y z x
    rw [G.dist_comm y x] at e2
    omega
  obtain ⟨K, hCK, hqK, hK⟩ := exists_subalgebra_compression hP.mono hP.commute
    (fun x => (hq x).isSelfAdjoint) hqc hqmem hqp
    (G.ball_mono x₀ (by omega : m + 2 * l ≤ m + 2 * l + 2 * r)) hball hscal
  have hOV : O ∈ P (G.ball x₀ (m + 2 * l)) :=
    hP.mono (G.ball_mono x₀ (by omega : m ≤ m + 2 * l)) hO
  obtain ⟨z₀, hz₀⟩ := exists_compression_of_near (K := K) hγ h₀ hVsa (sum_mem fun x _ => hqK x)
    (hCK hVP) (hlevc h₀ hVsa) (fun s hs => hgap (wc s 0) (hwcb s hs 0 h01) _
      (by rw [hlin, zero_smul, add_zero])) (fun X hX => by
        simpa only [zero_smul, add_zero] using hK X hX) (hCK hOV)
  rw [one_smul] at hz₀
  set H₁ := (∑ x, q x) + V with hH₁
  have h₁ : IsSelfAdjoint H₁ := h₀.add hVsa
  obtain ⟨z, hz, hPz⟩ := exists_norm_le_of_compression
    (isStarProjection_gapProjection H₁ (finite_spectrum_real _) _) hz₀
  refine ⟨z, ?_⟩
  -- the far terms
  have hHF : H₁ + F = H := by
    rw [hH, hH₁, add_assoc]
    congr 1
    have h := hlin 1 1
    rw [one_smul, one_smul] at h
    rw [← h]
    exact sum_congr rfl fun x _ => sum_congr rfl fun n _ => by simp [hwc]
  set n := ⌊α * l / (2 * v' * a)⌋₊ with hn
  have hn1 : (n : ℝ) * a * v' ≤ α * l / 2 := by
    have h := Nat.floor_le (show 0 ≤ α * l / (2 * v' * a) by positivity)
    rw [← hn, le_div_iff₀ (by positivity)] at h
    linarith
  have hn2 : α * l / (2 * v' * a) ≤ n + 1 := (Nat.lt_floor_add_one _).le
  set g := Cf * (Fintype.card X ^ 3 * N) * exp (-(α / 2 * l)) * ‖O‖ with hg
  have hg0 : 0 ≤ g := by positivity
  have hcomm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖windowGenerator a (H₁ + t • F) n F * (O - z • 1) -
      (O - z • 1) * windowGenerator a (H₁ + t • F) n F‖ ≤ n * a * g := fun t ht => by
    let T : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip O - ContinuousLinearMap.mul ℝ A O
    have hT : ∀ x, T x = x * O - O * x := fun x => rfl
    have h1 := norm_map_windowGenerator_le ha0 (isSelfAdjoint_segment h₁ hFsa t) T n (F := F)
      (g := g) fun s hs => by
        rw [hT]
        have h2 := hfar G hG1 hG2 hP hq hqmem N (wc 1 t)
          (fun x n hn => ⟨(hwcb 1 h11 t ht x n hn).1, (hwcb 1 h11 t ht x n hn).2.1,
            (hwcb 1 h11 t ht x n hn).2.2.trans (hb n)⟩) (wc 0 1)
          (fun x n hn => ⟨(hwcb 0 h01 1 h11 x n hn).2.1,
            (hwcb 0 h01 1 h11 x n hn).2.2.trans (hb n)⟩)
          x₀ m l (fun x n _ hsub => by simp only [hwc, if_pos hsub, zero_smul]) hO s
        rw [hlin, one_smul, ← add_assoc] at h2
        refine h2.trans ?_
        have h3 : v * |s| - α * l ≤ -(α / 2 * l) := by
          have h4 : v * |s| ≤ v' * (n * a) := by
            rw [abs_of_nonneg hs.1]
            exact mul_le_mul (by simp [v']) hs.2 hs.1 hv'.le
          linarith
        rw [hg]
        gcongr
    refine le_trans (le_of_eq ?_) h1
    rw [hT]
    congr 1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have hP₁ : IsStarProjection (gapProjection H₁ (lev H₁)) :=
    isStarProjection_gapProjection H₁ (finite_spectrum_real _) _
  have hPH : IsStarProjection (gapProjection H (lev H)) :=
    isStarProjection_gapProjection H (finite_spectrum_real _) _
  have hcomp : ∀ {p : A}, IsStarProjection p → p * (O - z • 1) * p = p * O * p - z • p :=
    fun {p} hp => by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hp.isIdempotentElem.eq]
  have key := norm_compression_le_of_far (O := O - z • 1) hW hγ hF h₁ hFsa (hlevc h₁ hFsa)
    (fun t ht => hgap (wc 1 t) (hwcb 1 h11 t ht) _ (by rw [hlin, one_smul, ← add_assoc])) ha0 n
    hcomm (by rw [zero_smul, add_zero, hcomp hP₁, hPz, sub_self])
  rw [one_smul, hHF, hcomp hPH] at key
  refine key.trans ?_
  set κ := min (α / 2) (α / (2 * v' * a))
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x₀⟩
  have hna : (n : ℝ) * a ≤ α * (1 + l) := by
    have h1 : (n : ℝ) * a ≤ n * a * v' := le_mul_of_one_le_right (by positivity) (by simp [v', hv])
    nlinarith
  have he1 : exp (-(α / 2 * l)) ≤ exp (-(κ * l)) := exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hl))
  have he2 : (2 * I / a) ^ n ≤ exp 1 * exp (-(κ * l)) := by
    refine (pow_le_pow_left₀ (by positivity) haI n).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have h1 : κ * l ≤ α / (2 * v' * a) * l := mul_le_mul_of_nonneg_right (min_le_right _ _) hl
    have h2 : α / (2 * v' * a) * l = α * l / (2 * v' * a) := by ring
    linarith
  have hFn : ‖F‖ ≤ Fintype.card X ^ 3 * N := by
    have h1 : ‖F‖ ≤ ∑ _x : X, ∑ _n ∈ range N, (1 : ℝ) :=
      norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun k hk =>
        ((hwcb 0 h01 1 h11 x k (mem_range.1 hk)).2.2.trans (hb k)).trans
          (exp_le_one_iff.2 (by simp; positivity))
    refine h1.trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Finset.card_univ]
    gcongr
    exact le_self_pow₀ hcard (by norm_num)
  have hOz : ‖O - z • 1‖ ≤ 2 * ‖O‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, two_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_right (norm_nonneg _) norm_one_le).trans hz)
  set S : ℝ := Fintype.card X ^ 3 * N
  have hS : 0 ≤ S := by positivity
  calc n * a * g + 4 * ((2 * I / a) ^ n * (I * ‖F‖)) * ‖O - z • 1‖
      ≤ α * (1 + l) * (Cf * S * exp (-(κ * l)) * ‖O‖) +
        4 * (exp 1 * exp (-(κ * l)) * (I * S)) * (2 * ‖O‖) := by
        rw [hg]
        gcongr
    _ ≤ α * (1 + l) * (Cf * S * exp (-(κ * l)) * ‖O‖) +
        4 * (exp 1 * exp (-(κ * l)) * (I * S)) * (2 * ‖O‖) * (1 + l) :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (by linarith))
    _ = _ := by ring

/-- **The Hamiltonian is exponentially close to a scalar below a uniform gap.** -/
theorem exists_mul_gapProjection_sub_le (growth : ℝ) (hgr : 0 ≤ growth) (dim r : ℕ) {μ γ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {A : Type} [CStarAlgebra A] [FiniteDimensional ℂ A] {X : Type}
      [Fintype X] [DecidableEq X] (G : SiteGeometry X), G.growth = growth → G.dim = dim →
      ∀ {P : Finset X → StarSubalgebra ℂ A}, IsLocalNet P →
      ∀ {q : X → A}, (∀ x, IsStarProjection (q x)) → (∀ x y, Commute (q x) (q y)) →
      (∀ x, q x ∈ P (G.ball x r)) →
      ∀ {lev : A → ℝ}, (∀ a b, IsSelfAdjoint a → IsSelfAdjoint b → |lev a - lev b| ≤ ‖a - b‖) →
      ∀ (N : ℕ) (b : ℕ → ℝ), (∀ n, b n ≤ exp (-(μ * n))) →
      (∀ w : X → ℕ → A, (∀ x, ∀ n < N, IsSelfAdjoint (w x n) ∧ w x n ∈ P (G.ball x n) ∧
          ‖w x n‖ ≤ b n) → ∀ H, H = (∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n →
        spectrum ℝ H ∩ Set.Ioo (lev H) (lev H + γ) = ∅) →
      (∀ x, q x * gapProjection (∑ x, q x) (lev (∑ x, q x)) = 0) →
      ∀ l : ℕ, r ≤ l → (∀ x₀, ∀ a ∈ P (G.ball x₀ (3 * l + 2 * r)), ∃ c : ℂ,
        gapProjection (∑ x, q x) (lev (∑ x, q x)) * a * gapProjection (∑ x, q x) (lev (∑ x, q x)) =
          c • gapProjection (∑ x, q x) (lev (∑ x, q x))) →
      ∀ w : X → ℕ → A, (∀ x, ∀ n < N, IsSelfAdjoint (w x n) ∧ w x n ∈ P (G.ball x n) ∧
          ‖w x n‖ ≤ b n) → ∀ H, H = (∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n →
        ∃ e : ℂ, ‖H * gapProjection H (lev H) - e • gapProjection H (lev H)‖ ≤
          C * (Fintype.card X ^ 4 * (1 + N) ^ 2) * (1 + l) * exp (-(κ * l)) := by
  obtain ⟨C, κ, hC, hκ, hloc⟩ := exists_compression_sub_le growth hgr dim r hμ hγ
  refine ⟨C + 1, min κ μ, by positivity, by positivity, ?_⟩
  intro A _ _ X _ _ G hG1 hG2 P hP q hq hqc hqmem lev hlev N b hb hgap hqp l hrl hscal w hw H hH
  set p := gapProjection H (lev H)
  set δ : ℝ := (C + 1) * (Fintype.card X ^ 3 * (1 + N)) * (1 + l) * exp (-(min κ μ * l)) with hδ
  have hp : IsStarProjection p := isStarProjection_gapProjection H (finite_spectrum_real _) _
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hterm : ∀ x, ∀ O ∈ P (G.ball x l), ‖O‖ ≤ 1 → ∃ z : ℂ, ‖p * O * p - z • p‖ ≤ δ :=
    fun x O hO hO1 => by
    obtain ⟨z, hz⟩ := hloc G hG1 hG2 hP hq hqc hqmem hlev N b hb hgap hqp x l l
      (by simpa [show l + 2 * l = 3 * l by ring] using hscal x) w hw H hH O hO
    refine ⟨z, hz.trans ?_⟩
    have h1 : exp (-(κ * l)) ≤ exp (-(min κ μ * l)) := exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hl))
    calc C * (Fintype.card X ^ 3 * N) * (1 + l) * exp (-(κ * l)) * ‖O‖
        ≤ (C + 1) * (Fintype.card X ^ 3 * (1 + N)) * (1 + l) * exp (-(min κ μ * l)) * 1 := by
          gcongr <;> linarith
      _ = δ := mul_one _
  choose zq hzq using fun x => hterm x (q x) (hP.mono (G.ball_mono x hrl) (hqmem x))
    (norm_projection_le_one (hq x))
  have hzw' : ∀ x n, ∃ z : ℂ, n < N → ‖p * w x n * p - z • p‖ ≤ δ := fun x n => by
    by_cases hn : n < N
    · obtain ⟨-, hwP, hwn⟩ := hw x n hn
      have hwe := hwn.trans (hb n)
      rcases le_or_gt n l with hnl | hnl
      · obtain ⟨z, hz⟩ := hterm x (w x n) (hP.mono (G.ball_mono x hnl) hwP)
          (hwe.trans (exp_le_one_iff.2 (by simp; positivity)))
        exact ⟨z, fun _ => hz⟩
      · refine ⟨0, fun _ => ?_⟩
        have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
        have h1 : exp (-(μ * n)) ≤ exp (-(min κ μ * l)) := exp_le_exp.2 (neg_le_neg
          (mul_le_mul (min_le_right _ _) (by exact_mod_cast hnl.le) hl hμ.le))
        have h2 : (1 : ℝ) ≤ (C + 1) * (Fintype.card X ^ 3 * (1 + N)) * (1 + l) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcard) (by simp))) (by linarith)
        rw [zero_smul, sub_zero]
        refine norm_mul₃_le.trans ?_
        calc ‖p‖ * ‖w x n‖ * ‖p‖ ≤ 1 * exp (-(min κ μ * l)) * 1 := by
              gcongr
              exacts [norm_projection_le_one hp, hwe.trans h1, norm_projection_le_one hp]
          _ = 1 * exp (-(min κ μ * l)) := mul_one _
          _ ≤ δ := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    · exact ⟨0, fun h => absurd h hn⟩
  choose zw hzw using hzw'
  refine ⟨∑ x, zq x + ∑ x, ∑ n ∈ range N, zw x n, ?_⟩
  have hHp : H * p = p * H * p := by
    have h1 : Commute p H := (Commute.refl H).cfc_real _
    rw [h1.eq, mul_assoc, hp.isIdempotentElem.eq]
  have hsplit : H * p - (∑ x, zq x + ∑ x, ∑ n ∈ range N, zw x n) • p =
      ∑ x, (p * q x * p - zq x • p) + ∑ x, ∑ n ∈ range N, (p * w x n * p - zw x n • p) := by
    rw [hHp, hH]
    simp only [mul_add, add_mul, mul_sum, sum_mul, add_smul, sum_smul, sum_sub_distrib]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ fun x _ => hzq x)
    (norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun n hn =>
      hzw x n (mem_range.1 hn))).trans_eq ?_)
  simp only [sum_const, card_range, nsmul_eq_mul, Finset.card_univ]
  rw [hδ]
  ring

end FurtherTheorems.TorusSplitting
