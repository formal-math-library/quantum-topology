/-
Solutions of quadratic equations whose coefficients move and which are partly bounded.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Moving
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Rellich
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Smallness

/-!
# Quadratic equations with a bounded part

Let functions solve quadratic equations of Dirac type in dimension four whose coefficients converge
and whose right sides converge.  If a part of the functions is bounded, every term of second order
contains this part, and the functions are bounded in square mean, then they are bounded with one
derivative, and a subsequence converges with all derivatives on compact sets.

## Main results

* `FurtherProofs.MonopoleKnot.exists_subseq_of_moving`: convergence of a subsequence.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Bounded functions which are small in `L²` are small in `L⁴`. -/
private theorem eLpNorm_four_le {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] {f : X → F} {C : ℝ≥0} (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ C) :
    eLpNorm f 4 μ ≤ (C * eLpNorm f 2 μ) ^ (2⁻¹ : ℝ) := by
  have h1 := eLpNorm_norm_rpow (p := 2) (μ := μ) f (two_pos (α := ℝ))
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [h2] at h1
  rw [ENNReal.le_rpow_inv_iff two_pos, ← h1]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (h.mono fun x hx ↦ ?_) 2
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_two, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : V →L[ℝ] V}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A product in which one factor is in the image of the projection. -/
private theorem apply_eq_add (hP : ∀ p, P (P p) = P p) {b : V →L[ℝ] V →L[ℝ] W}
    (hb : ∀ p p', P p = 0 → P p' = 0 → b p p' = 0) (p p' : V) :
    b p p' = b (P p) p' + b (p - P p) (P p') := by
  have h (p : V) : P (p - P p) = 0 := by rw [map_sub, hP, sub_self]
  have h1 := hb _ _ (h p) (h p')
  rw [map_sub (b (p - P p)), sub_eq_zero] at h1
  rw [← h1, ← _root_.add_apply, ← map_add, add_sub_cancel]

omit [FiniteDimensional ℝ V] in
/-- Products of functions with a bounded part, one of which is small in `L²`. -/
private theorem sobolevSize_product_le (hP : ∀ p, P (P p) = P p) (hK : IsCompact K)
    {b : M → V →L[ℝ] V →L[ℝ] W} (hb : ∀ x p p', P p = 0 → P p' = 0 → b x p p' = 0) {B C D : ℝ≥0}
    (hB : ∀ x ∈ K, ‖b x‖₊ ≤ B) {d w : M → V} (hbc : Continuous b) (hd : Continuous d)
    (hw : Continuous w) (hPd : ∀ x ∈ K, ‖P (d x)‖₊ ≤ C) (hPw : ∀ x ∈ K, ‖P (w x)‖₊ ≤ C)
    (hw4 : eLpNorm w 4 ((frameVolume e).restrict K) ≤ D) :
    sobolevSize e K 0 (fun x ↦ b x (d x) (w x)) ≤
      B * D * (C * ‖P‖₊ * sobolevSize e K 0 d) ^ (2⁻¹ : ℝ) +
        B * (1 + ‖P‖₊) * C * sobolevSize e K 0 d := by
  set μ := (frameVolume e).restrict K
  have hPc := P.continuous
  have hbB {f g : M → V} {h : M → ℝ} {c : ℝ≥0} (hfg : ∀ x ∈ K, ‖f x‖₊ * ‖g x‖₊ ≤ c * ‖h x‖₊) :
      eLpNorm (fun x ↦ b x (f x) (g x)) 2 μ ≤ B * c * eLpNorm h 2 μ := by
    rw [← ENNReal.coe_mul]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((ae_restrict_iff'
      hK.measurableSet).2 (ae_of_all _ fun x hx ↦ ?_)) 2
    have h1 : ‖b x (f x) (g x)‖₊ ≤ ‖b x‖₊ * ‖f x‖₊ * ‖g x‖₊ := (b x).le_opNorm₂ _ _
    rw [mul_assoc] at h1 ⊢
    exact h1.trans (mul_le_mul' (hB x hx) (hfg x hx))
  have h1 : eLpNorm (fun x ↦ b x (P (d x)) (w x)) 2 μ ≤
      B * D * (C * ‖P‖₊ * eLpNorm d 2 μ) ^ (2⁻¹ : ℝ) := by
    have h2 := SobolevEmbedding.eLpNorm_bilin_coeff_le (ν := μ) (C := 1)
      (B := fun _ : M ↦ ContinuousLinearMap.mul ℝ ℝ) (fun _ ↦ ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
      (hPc.comp hd).norm.aestronglyMeasurable hw.norm.aestronglyMeasurable
    simp only [Real.toNNReal_one, ENNReal.coe_one, one_mul, eLpNorm_norm] at h2
    have h3 : eLpNorm (fun x ↦ P (d x)) 4 μ ≤ (C * ‖P‖₊ * eLpNorm d 2 μ) ^ (2⁻¹ : ℝ) := by
      refine (eLpNorm_four_le ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hPd))).trans ?_
      rw [mul_assoc]
      gcongr
      exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (ae_of_all _ fun x ↦ P.le_opNNNorm (d x)) 2
    calc _ ≤ B * (1 : ℝ≥0) * eLpNorm (fun x ↦ ContinuousLinearMap.mul ℝ ℝ ‖P (d x)‖ ‖w x‖) 2 μ :=
          hbB fun x _ ↦ by simp
      _ ≤ B * (1 : ℝ≥0) * ((C * ‖P‖₊ * eLpNorm d 2 μ) ^ (2⁻¹ : ℝ) * D) := by
          gcongr
          exact h2.trans (mul_le_mul' h3 hw4)
      _ = _ := by push_cast; ring
  have h2 : eLpNorm (fun x ↦ b x (d x - P (d x)) (P (w x))) 2 μ ≤
      B * (1 + ‖P‖₊) * C * eLpNorm d 2 μ := by
    refine (hbB (h := fun x ↦ ‖d x‖) (c := (1 + ‖P‖₊) * C) fun x hx ↦ ?_).trans_eq (by
      rw [eLpNorm_norm]
      push_cast
      ring)
    rw [mul_right_comm, nnnorm_norm]
    refine mul_le_mul' ((nnnorm_sub_le _ _).trans ?_) (hPw x hx)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (P.le_opNNNorm _)
  simp only [apply_eq_add hP (hb _) (d _)]
  refine (eLpNorm_add_le ?_ ?_ one_le_two).trans (add_le_add h1 h2)
  · exact ((hbc.clm_apply (hPc.comp hd)).clm_apply hw).aestronglyMeasurable
  · exact ((hbc.clm_apply (hd.sub (hPc.comp hd))).clm_apply (hPc.comp hw)).aestronglyMeasurable

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [DecidableEq ι] {γ : ι → V →L[ℝ] W}

/-- Operators whose coefficients tend to those of an operator of Dirac type gain one derivative. -/
private theorem exists_sobolevSize_one_le_of_moving (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ) (hK : IsCompact K)
    (hK' : IsCompact K') (h : K ⊆ interior K') {A : ℕ → ι → M → V →L[ℝ] W}
    (hA : ∀ n i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A n i))
    (hAγ : ∀ i, Tendsto (fun n ↦ supSize e K' 0 (fun x ↦ A n i x - γ i)) atTop (𝓝 0)) :
    ∃ (N : ℕ) (C : ℝ≥0), ∀ n ≥ N, ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v →
      sobolevSize e K 1 v ≤ C * (sobolevSize e K' 0 v +
        sobolevSize e K' 0 fun x ↦ ∑ i, A n i x (frameDeriv e i v x)) := by
  obtain ⟨ε, hε, C, hC⟩ := exists_sobolevSize_succ_le_of_near hE he hγ (0 : ℝ →L[ℝ] V →L[ℝ] W)
    hK hK' h (S := {fun _ ↦ 0}) (by simpa using contMDiff_const)
    (fun x _ ε _ ↦ ⟨univ, univ_mem, by simp⟩) 0 (D := 0) (by simp [sobolevSize_fun_zero])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦
    (hAγ i).eventually_le_const (ENNReal.coe_pos.2 hε))
  refine ⟨N, C, fun n hn v hv ↦ ?_⟩
  simpa using hC (A n) (hA n) (hN n hn) _ rfl v hv

section Sequence

variable (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ)
  {U : Set M} (hU : IsOpen U) {A : ℕ → ι → M → V →L[ℝ] W} {Z : ℕ → M → V →L[ℝ] W}
  {q : ℕ → M → V →L[ℝ] V →L[ℝ] W} (hA : ∀ n i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A n i))
  (hZ : ∀ n, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (Z n))
  (hq : ∀ n, ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ (q n))
  (hAγ : ∀ k, ∀ K ⊆ U, IsCompact K → ∀ i,
    Tendsto (fun n ↦ supSize e K k (fun x ↦ A n i x - γ i)) atTop (𝓝 0))
  (hZ' : ∀ k, ∀ K ⊆ U, IsCompact K → IsSupCauchy e K k Z)
  (hq' : ∀ k, ∀ K ⊆ U, IsCompact K → IsSupCauchy e K k q) (hP : ∀ p, P (P p) = P p)
  (hPq : ∀ n x p p', P p = 0 → P p' = 0 → q n x p p' = 0) {v : ℕ → M → V} {s : ℕ → M → W}
  (hv : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (v n))
  (hs : ∀ n x, s n x = ∑ i, A n i x (frameDeriv e i (v n) x) + Z n x (v n x) +
    q n x (v n x) (v n x))
  (hs' : ∀ k, ∀ K ⊆ U, IsCompact K →
    Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (s p.1 - s p.2)) atTop (𝓝 0))
  (hPv : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ n, ∀ x ∈ K, ‖P (v n x)‖₊ ≤ C)
  (h0 : ∀ K ⊆ U, IsCompact K → ∃ D : ℝ≥0, ∀ n, sobolevSize e K 0 (v n) ≤ D)
include hE he hγ hU hA hZ hq hAγ hZ' hq' hP hPq hv hs hs' hPv h0

set_option maxSynthPendingDepth 3 in
/-- The functions are bounded with one derivative. -/
private theorem exists_sobolevSize_one_le_of_bounded (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (N : ℕ) (D : ℝ≥0), ∀ n ≥ N, sobolevSize e K 1 (v n) ≤ D := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  have hsm (n : ℕ) : ContMDiff I 𝓘(ℝ, W) ∞ (s n) := by
    rw [funext (hs n)]
    exact ((contMDiff_finsetSum fun i _ ↦ contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA n i)
      (contMDiff_frameDeriv (hei i) (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ n)
        (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin
          (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq n) (hv n)) (hv n))
  obtain ⟨N, C, hC⟩ := exists_sobolevSize_one_le_of_moving hE he hγ hK hK' hKK' hA
    (hAγ 0 K' hK'U hK')
  obtain ⟨S, hS⟩ := exists_sobolevSize_le_of_tendsto he hK' hsm (hs' 0 K' hK'U hK')
  obtain ⟨z, hz⟩ := (hZ' 0 K' hK'U hK').exists_le he hZ hK'
  obtain ⟨b, hb⟩ := (hq' 0 K' hK'U hK').exists_le he hq hK'
  obtain ⟨c, hc⟩ := hPv K' hK'U hK'
  obtain ⟨D, hD⟩ := h0 K' hK'U hK'
  refine ⟨N, C * (D + (S + (z * D + b * (2 + ‖P‖₊) * c * D))), fun n hn ↦ ?_⟩
  have h1 : (fun x ↦ ∑ i, A n i x (frameDeriv e i (v n) x)) =
      fun x ↦ s n x - (Z n x (v n x) + q n x (v n x) (v n x)) := funext fun x ↦ by
    rw [hs, add_assoc, add_sub_cancel_right]
  have h2 := hC n hn (v n) (hv n)
  rw [h1] at h2
  have h3 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ Z n x (v n x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ n) (hv n)
  have h4 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ q n x (v n x) (v n x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq n) (hv n))
      (hv n)
  refine h2.trans ?_
  push_cast
  refine mul_le_mul' le_rfl (add_le_add (hD n) ((sobolevSize_sub_le he (hsm n) (h3.add h4)).trans
    (add_le_add (hS n) ((sobolevSize_add_le he h3 h4).trans (add_le_add ?_ ?_)))))
  · exact (sobolevSize_apply_le he hK' (hZ n) (hv n)).trans (mul_le_mul' (hz n) (hD n))
  · refine le_trans (b := ((b * (2 + ‖P‖₊) * c : ℝ≥0) : ℝ≥0∞) * sobolevSize e K' 0 (v n)) ?_ (by
      push_cast
      gcongr
      exact hD n)
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((ae_restrict_iff'
      hK'.measurableSet).2 (ae_of_all _ fun x hx ↦ ?_)) 2
    have h5 : ‖q n x‖₊ ≤ b := ENNReal.coe_le_coe.1 ((enorm_le_supSize (k := 0) hx).trans (hb n))
    have h6 (p p' : V) : ‖q n x p p'‖₊ ≤ b * (‖p‖₊ * ‖p'‖₊) :=
      (show ‖q n x p p'‖₊ ≤ ‖q n x‖₊ * ‖p‖₊ * ‖p'‖₊ from (q n x).le_opNorm₂ p p').trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul' h5 le_rfl))
    rw [apply_eq_add hP (hPq n x)]
    calc _ ≤ b * (c * ‖v n x‖₊) + b * ((‖v n x‖₊ + ‖P‖₊ * ‖v n x‖₊) * c) := by
          refine (nnnorm_add_le _ _).trans (add_le_add ((h6 _ _).trans ?_) ((h6 _ _).trans ?_))
          · gcongr
            exact hc n x hx
          · gcongr
            exacts [(nnnorm_sub_le _ _).trans (add_le_add le_rfl (P.le_opNNNorm _)), hc n x hx]
      _ = _ := by ring

set_option maxSynthPendingDepth 3 in
/-- A subsequence converges with one derivative. -/
private theorem exists_subseq_sobolevSize_one (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K 1 (v (φ p.1) - v (φ p.2))) atTop (𝓝 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨K₂, hK₂, hKK₂, hK₂U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₃, hK₃, hK₂K₃, hK₃U⟩ := exists_compact_between hK₂ hU hK₂U
  obtain ⟨N, D, hD⟩ := exists_sobolevSize_one_le_of_bounded hE he hγ hU hA hZ hq hAγ hZ' hq' hP hPq
    hv hs hs' hPv h0 hK₃ hK₃U
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_sobolevSize he hK₂ hK₃ hK₂K₃ (f := fun n ↦ v (n + N))
    (fun n ↦ hv _) fun n ↦ hD _ (Nat.le_add_left N n)
  set ψ : ℕ → ℕ := fun n ↦ φ n + N
  have hψ : StrictMono ψ := hφ.add_const N
  have hψ' := hψ.tendsto_atTop.prod_atTop hψ.tendsto_atTop
  refine ⟨ψ, hψ, ?_⟩
  have hsm (n : ℕ) : ContMDiff I 𝓘(ℝ, W) ∞ (s n) := by
    rw [funext (hs n)]
    exact ((contMDiff_finsetSum fun i _ ↦ contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA n i)
      (contMDiff_frameDeriv (hei i) (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ n)
        (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin
          (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq n) (hv n)) (hv n))
  obtain ⟨N₁, C₁, hC₁⟩ := exists_sobolevSize_one_le_of_moving hE he hγ hK hK₂ hKK₂ hA
    (hAγ 0 K₂ hK₂U hK₂)
  obtain ⟨C₂, hC₂⟩ := exists_sobolevSize_terms_le (V := V) (W := W) hE he hK₂ hK₃ hK₂K₃ 0 D
  obtain ⟨C₄, hC₄⟩ := exists_eLpNorm_four_le V hE he hK₂ hK₃ hK₂K₃
  obtain ⟨z, hz⟩ := (hZ' 0 K₂ hK₂U hK₂).exists_le he hZ hK₂
  obtain ⟨b, hb⟩ := (hq' 0 K₂ hK₂U hK₂).exists_le he hq hK₂
  obtain ⟨c, hc⟩ := hPv K₂ hK₂U hK₂
  set δ : ℕ × ℕ → ℝ≥0∞ := fun p ↦ sobolevSize e K₂ 0 (v (ψ p.1) - v (ψ p.2))
  have hδ : Tendsto δ atTop (𝓝 0) := hlim
  let Q : ℝ≥0∞ → ℝ≥0∞ := fun t ↦ b * (C₄ * D : ℝ≥0) * ((2 * c : ℝ≥0) * ‖P‖₊ * t) ^ (2⁻¹ : ℝ) +
    b * (1 + ‖P‖₊) * (2 * c : ℝ≥0) * t
  have hQ : Tendsto (fun p ↦ Q (δ p)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := (2 * c : ℝ≥0) * (‖P‖₊ : ℝ≥0∞)) hδ
      (.inr (by finiteness))
    have h2 := ENNReal.Tendsto.const_mul (a := b * (C₄ * D : ℝ≥0)) ((ENNReal.continuous_rpow_const
      (y := 2⁻¹)).tendsto _ |>.comp h1) (.inr (by finiteness))
    have h3 := ENNReal.Tendsto.const_mul (a := b * (1 + ‖P‖₊) * (2 * c : ℝ≥0)) hδ
      (.inr (by finiteness))
    simpa [Q] using h2.add h3
  have hAs (i : ι) : Tendsto (fun p : ℕ × ℕ ↦ supSize e K₃ 1 (A (ψ p.1) i - A (ψ p.2) i)) atTop
      (𝓝 0) := (IsSupClose.isSupCauchy he (fun n ↦ hA n i) (g := fun _ ↦ γ i) contMDiff_const
        (hAγ 1 K₃ hK₃U hK₃ i)).comp hψ.tendsto_atTop
  have hZs : Tendsto (fun p : ℕ × ℕ ↦ supSize e K₃ 1 (Z (ψ p.1) - Z (ψ p.2))) atTop (𝓝 0) :=
    (hZ' 1 K₃ hK₃U hK₃).comp hψ.tendsto_atTop
  have hqs : Tendsto (fun p : ℕ × ℕ ↦ supSize e K₃ 1 (q (ψ p.1) - q (ψ p.2))) atTop (𝓝 0) :=
    (hq' 1 K₃ hK₃U hK₃).comp hψ.tendsto_atTop
  have hT := hδ.add (((hs' 0 K₂ hK₂U hK₂).comp hψ').add ((ENNReal.Tendsto.const_mul
    (a := (C₂ : ℝ≥0∞)) (((tendsto_finsetSum Finset.univ fun i _ ↦ hAs i).add hZs).add hqs)
      (.inr ENNReal.coe_ne_top)).add ((ENNReal.Tendsto.const_mul (a := (z : ℝ≥0∞)) hδ
        (.inr ENNReal.coe_ne_top)).add (hQ.add hQ))))
  simp only [Finset.sum_const_zero, add_zero, mul_zero] at hT
  refine tendsto_zero_of_le_mul (C := C₁) ENNReal.coe_ne_top hT ?_
  filter_upwards [eventually_ge_atTop (N₁, 0)] with p hp
  have hpN : N₁ ≤ ψ p.1 := hp.1.trans hψ.le_apply
  set m := ψ p.1
  set n := ψ p.2
  have hvv : ContMDiff I 𝓘(ℝ, V) ∞ (v m - v n) := (hv m).sub (hv n)
  refine (hC₁ m hpN _ hvv).trans (mul_le_mul' le_rfl (add_le_add le_rfl ?_))
  have h2 : (fun x ↦ ∑ i, A m i x (frameDeriv e i (v m - v n) x)) =
      fun x ↦ (s m - s n) x - ((∑ i, (A m i - A n i) x (frameDeriv e i (v n) x) +
        (Z m - Z n) x (v n x) + (q m - q n) x (v n x) (v n x)) + (Z m x ((v m - v n) x) +
          (q m x ((v m - v n) x) (v m x) + (q m x).flip ((v m - v n) x) (v n x)))) :=
    funext fun x ↦ by
      have h3 (i : ι) : frameDeriv e i (v m - v n) x =
          frameDeriv e i (v m) x - frameDeriv e i (v n) x :=
        congrFun (foldr_frameDeriv_sub he (hv m) (hv n) [i]) x
      simp only [h3, Pi.sub_apply, hs, map_sub, Finset.sum_sub_distrib, _root_.sub_apply,
        ContinuousLinearMap.flip_apply]
      abel
  rw [h2]
  have hD' (l : ℕ) : sobolevSize e K₃ 1 (v (ψ l)) ≤ D := hD _ (Nat.le_add_left N _)
  obtain ⟨h4, h5⟩ := hC₂ (fun i ↦ A m i - A n i) (Z m - Z n) (q m - q n) (v n)
    (fun i ↦ (hA _ i).sub (hA _ i)) ((hZ _).sub (hZ _)) ((hq _).sub (hq _)) (hv _) (hD' _)
  have h6 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ Z m x ((v m - v n) x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ m) hvv
  have h7 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ q m x ((v m - v n) x) (v m x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq m) hvv)
      (hv m)
  have h8 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ (q m x).flip ((v m - v n) x) (v n x) := by
    simp only [ContinuousLinearMap.flip_apply]
    exact contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq m)
      (hv n)) hvv
  have h9 (l : ℕ) (x : M) (hx : x ∈ K₂) : ‖P (v l x)‖₊ ≤ 2 * c :=
    (hc l x hx).trans (le_mul_of_one_le_left' one_le_two)
  have h10 (x : M) (hx : x ∈ K₂) : ‖P ((v m - v n) x)‖₊ ≤ 2 * c := by
    rw [Pi.sub_apply, map_sub, two_mul]
    exact (nnnorm_sub_le _ _).trans (add_le_add (hc m x hx) (hc n x hx))
  have h11 (l : ℕ) : eLpNorm (v (ψ l)) 4 ((frameVolume e).restrict K₂) ≤ (C₄ * D : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (hC₄ _ (hv _)).trans (mul_le_mul' le_rfl (hD' l))
  have h12 (x : M) (hx : x ∈ K₂) : ‖q m x‖₊ ≤ b :=
    ENNReal.coe_le_coe.1 ((enorm_le_supSize (k := 0) hx).trans (hb m))
  refine (sobolevSize_sub_le he ((hsm m).sub (hsm n)) (h4.add (h6.add (h7.add h8)))).trans
    (add_le_add le_rfl ((sobolevSize_add_le he h4 (h6.add (h7.add h8))).trans (add_le_add h5
      ((sobolevSize_add_le he h6 (h7.add h8)).trans (add_le_add ?_ ((sobolevSize_add_le he h7
        h8).trans (add_le_add ?_ ?_)))))))
  · exact (sobolevSize_apply_le he hK₂ (hZ m) hvv).trans (mul_le_mul' (hz m) le_rfl)
  · exact sobolevSize_product_le hP hK₂ (hPq m) h12 (hq m).continuous hvv.continuous
      (hv m).continuous h10 (h9 m) (h11 p.1)
  · exact sobolevSize_product_le hP hK₂ (b := fun x ↦ (q m x).flip)
      (fun x p p' h h' ↦ hPq m x p' p h' h)
      (fun x hx ↦ by simpa [← NNReal.coe_le_coe] using h12 x hx)
      ((ContinuousLinearMap.flipₗᵢ ℝ V V W).continuous.comp (hq m).continuous) hvv.continuous
      (hv n).continuous h10 (h9 n) (h11 p.2)

/-- **Convergence of solutions with a bounded part**: a subsequence converges in every order. -/
theorem exists_subseq_of_moving (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (v (φ p.1) - v (φ p.2))) atTop (𝓝 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_sobolevSize_one hE he hγ hU hA hZ hq hAγ hZ' hq' hP hPq
    hv hs hs' hPv h0 hK₁ hK₁U
  have hφ' := hφ.tendsto_atTop
  have hsub {L : Set M} (hL : L ⊆ interior K₁) : L ⊆ U := hL.trans (interior_subset.trans hK₁U)
  have hlim' {L : Set M} (hL : L ⊆ interior K₁) : Tendsto (fun p : ℕ × ℕ ↦
      sobolevSize e L 1 ((v ∘ φ) p.1 - (v ∘ φ) p.2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun _ ↦ sobolevSize_mono (hL.trans interior_subset)
  refine ⟨φ, hφ, fun k ↦ tendsto_sobolevSize_of_moving hE he hγ isOpen_interior (A := A ∘ φ)
    (Z := Z ∘ φ) (q := q ∘ φ) (v := v ∘ φ) (s := s ∘ φ) (fun n ↦ hA _) (fun n ↦ hZ _) (fun n ↦ hq _)
    (fun k L hL hL' i ↦ (hAγ k L (hsub hL) hL' i).comp hφ')
    (fun k L hL hL' ↦ (hZ' k L (hsub hL) hL').comp hφ')
    (fun k L hL hL' ↦ (hq' k L (hsub hL) hL').comp hφ') (fun n ↦ hv _) (fun n ↦ hs _)
    (fun L hL hL' ↦ isEquiSmall_of_tendsto hE he hK₁ (fun n ↦ hv _) hlim hL)
    (fun L hL hL' ↦ exists_sobolevSize_le_of_tendsto he hL' (fun n ↦ hv _) (hlim' hL))
    (fun L hL hL' ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim' hL)
      (fun _ ↦ zero_le) fun _ ↦ sobolevSize_le_succ)
    (fun k L hL hL' ↦ (hs' k L (hsub hL) hL').comp (hφ'.prod_atTop hφ')) k hK hKK₁⟩

end Sequence

end FurtherProofs.MonopoleKnot
