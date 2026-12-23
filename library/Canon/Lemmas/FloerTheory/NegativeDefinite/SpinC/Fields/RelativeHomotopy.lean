/-
Maps with matching spinor lifts on two closed sets are homotopic there off finitely many points.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.PointZeros
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Topology.TietzeExtension

/-!
# Homotopies on a closed part of a closed three-manifold

On a closed subset of a closed three-manifold a continuous family of non-zero points of four-space
is near one that has no zero on the whole manifold, as a smooth map from three dimensions to four
misses some small value.  So two maps without zeros to `ℝ × ℂ` that lift to spinors on two closed
sets with one transition factor are homotopic on the union of the two sets without zeros off
finitely many instants, which avoid any given set without interior.  This is how fields of two
manifolds are compared on a common exterior.

## Main results

* `FloerTheory.NegativeDefinite.exists_ne_zero_segment`: the family without zeros.
* `FloerTheory.NegativeDefinite.exists_homotopy_off_finite_of_lifts`: the homotopy.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Spinors of a pair are spinors of its non-negative multiples. -/
theorem isSpinor_nonneg_smul {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) {r : ℝ} (hr : 0 ≤ r) :
    IsSpinor (r • v) s := by
  have hl : len (r • v) = r * len v := by
    simp only [len, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rw [← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  obtain ⟨h1, h2⟩ := h
  constructor <;> rw [hl]
  · calc conj (r • v).2 * s.2 = (r : ℂ) * (conj v.2 * s.2) := by simp [mul_assoc]
      _ = _ := by rw [h1]; simp; ring
  · calc (r • v).2 * s.1 = (r : ℂ) * (v.2 * s.1) := by simp [mul_assoc]
      _ = _ := by rw [h2]; simp; ring

/-- A rotation carries the spinors of a vector to those of the rotated one. -/
theorem isSpinor_spinorRotation {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0)
    (g : ℂ × ℂ) : IsSpinor (spinorRotation g v)
      (g.1 * s.1 - conj g.2 * s.2, g.2 * s.1 + conj g.1 * s.2) := by
  have hv : v = (len v / (Complex.normSq s.1 + Complex.normSq s.2)) •
      spinorRotation s (1, 0) := by
    rw [div_eq_inv_mul, mul_smul, spinorRotation_north h, smul_smul,
      inv_mul_cancel₀ (normSq_add_pos hs).ne', one_smul]
  have hnorth : ∀ t : ℂ × ℂ, IsSpinor (spinorRotation t (1, 0)) t := fun t => by
    have e : spinorRotation t (1, 0) =
        (Complex.normSq t.1 - Complex.normSq t.2, 2 * (conj t.1 * t.2)) := by
      simp [spinorRotation_apply]
    have hl : len (spinorRotation t (1, 0)) = Complex.normSq t.1 + Complex.normSq t.2 := by
      rw [e, len, norm_mul, norm_mul, Complex.norm_conj,
        Real.sqrt_eq_iff_eq_sq (by positivity)
          (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_ofNat]
      ring
    constructor <;> rw [hl, e] <;> simp [← Complex.mul_conj, map_ofNat] <;> ring
  rw [hv, map_smul, spinorRotation_comp]
  exact isSpinor_nonneg_smul (hnorth _) (div_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))

/-- The rotated spinor of a non-zero pair is not zero. -/
theorem rotated_spinor_ne_zero {g s : ℂ × ℂ} (hg : g ≠ 0) (hs : s ≠ 0) :
    ((g.1 * s.1 - conj g.2 * s.2, g.2 * s.1 + conj g.1 * s.2) : ℂ × ℂ) ≠ 0 := fun e => by
  have e1 : g.1 * s.1 - conj g.2 * s.2 = 0 := congrArg Prod.fst e
  have e2 : g.2 * s.1 + conj g.1 * s.2 = 0 := congrArg Prod.snd e
  refine hs (Prod.ext ((mul_eq_zero.1 ?_).resolve_left (sum_conj_ne_zero hg))
    ((mul_eq_zero.1 ?_).resolve_left (sum_conj_ne_zero hg)))
  · linear_combination conj g.1 * e1 + conj g.2 * e2
  · linear_combination g.1 * e2 - g.2 * e1

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A family of non-zero points of four-space on a closed set is joined by segments without zeros
to one without zeros on the manifold. -/
theorem exists_ne_zero_segment {X : Set M} (hX : IsClosed X)
    {G : M → ℝ × EuclideanSpace ℝ (Fin 3)} (hG : ContinuousOn G X) (hG0 : ∀ x ∈ X, G x ≠ 0) :
    ∃ P : M → ℝ × EuclideanSpace ℝ (Fin 3), Continuous P ∧ (∀ x, P x ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, (1 - t) • G x + t • P x ≠ 0 := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨G', hG'⟩ := ContinuousMap.exists_restrict_eq hX ⟨_, hG.domRestrict⟩
  have hG'X : ∀ x ∈ X, G' x = G x := fun x hx => DFunLike.congr_fun hG' ⟨x, hx⟩
  obtain ⟨δ, hδ, hδX⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ X, δ ≤ ‖G' x‖ := by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨x, hx, hmin⟩ := hX.isCompact.exists_isMinOn hne G'.continuous.norm.continuousOn
    exact ⟨‖G' x‖, norm_pos_iff.2 (by rw [hG'X x hx]; exact hG0 x hx), fun y hy => hmin hy⟩
  obtain ⟨Q, hQ, -⟩ := G'.continuous.exists_contMDiff_approx (𝓡 3) ⊤
    (continuous_const (y := δ / 2)) fun _ => half_pos hδ
  have hd : Dense (Q '' univ)ᶜ := Manifold.dense_compl_image_of_contMDiffOn (I := 𝓡 3) isOpen_univ
    (Q.contMDiff.contMDiffOn.of_le (by simp)) (by simp)
  obtain ⟨c, hc, hcQ⟩ := hd.exists_dist_lt 0 (half_pos hδ)
  rw [dist_zero_left] at hcQ
  refine ⟨fun x => Q x - c, Q.contMDiff.continuous.sub continuous_const,
    fun x h => hc ⟨x, mem_univ _, sub_eq_zero.1 h⟩, fun t ht x hx h => ?_⟩
  have h1 : G' x = t • (G' x - (Q x - c)) := by
    rw [smul_sub, eq_sub_iff_add_eq, ← sub_eq_zero]
    refine Eq.trans ?_ h
    rw [hG'X x hx]
    module
  have h2 : ‖G' x - (Q x - c)‖ < δ := by
    have := hQ x
    rw [dist_eq_norm, norm_sub_rev] at this
    calc ‖G' x - (Q x - c)‖ = ‖(G' x - Q x) + c‖ := by congr 1; abel
      _ ≤ ‖G' x - Q x‖ + ‖c‖ := norm_add_le _ _
      _ < δ := by linarith
  have h3 : ‖G' x‖ ≤ ‖G' x - (Q x - c)‖ := by
    conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  linarith [hδX x hx]

/-- **One transition factor, one homotopy class off finitely many points.**  Two maps without
zeros on the union of two closed sets that lift to spinors on each, with one transition factor,
are homotopic there without zeros off finitely many instants, which avoid any given set without
interior, and the homotopy lifts on the first set from the one lift to the other. -/
theorem exists_homotopy_off_finite_of_lifts {S : Set M} (hS : interior S = ∅) {K₁ K₂ : Set M}
    (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) {n n' : M → ℝ × ℂ} (hn : ContinuousOn n (K₁ ∪ K₂))
    (hn' : ContinuousOn n' (K₁ ∪ K₂)) (hn0 : ∀ x ∈ K₁ ∪ K₂, n x ≠ 0)
    (hn0' : ∀ x ∈ K₁ ∪ K₂, n' x ≠ 0) {s₁ s₂ t₁ t₂ : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ K₁)
    (hs₂ : ContinuousOn s₂ K₂) (ht₁ : ContinuousOn t₁ K₁) (ht₂ : ContinuousOn t₂ K₂)
    (l₁ : ∀ x ∈ K₁, IsSpinor (n x) (s₁ x) ∧ s₁ x ≠ 0)
    (l₂ : ∀ x ∈ K₂, IsSpinor (n x) (s₂ x) ∧ s₂ x ≠ 0)
    (l₁' : ∀ x ∈ K₁, IsSpinor (n' x) (t₁ x) ∧ t₁ x ≠ 0)
    (l₂' : ∀ x ∈ K₂, IsSpinor (n' x) (t₂ x) ∧ t₂ x ≠ 0)
    (hgl : ∀ x ∈ K₁ ∩ K₂, spinorFactor (s₁ x) (s₂ x) = spinorFactor (t₁ x) (t₂ x)) :
    ∃ (P : Set (ℝ × M)) (H : ℝ → M → ℝ × ℂ), P.Finite ∧
      (∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S) ∧
      ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Icc 0 1 ×ˢ (K₁ ∪ K₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁ ∪ K₂, (t, x) ∉ P → H t x ≠ 0) ∧
      (∀ x ∈ K₁ ∪ K₂, H 0 x = n x ∧ H 1 x = n' x) ∧
      ∃ U : ℝ × M → ℂ × ℂ, ContinuousOn U (Icc 0 1 ×ˢ K₁) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁, (t, x) ∉ P → IsSpinor (H t x) (U (t, x)) ∧ U (t, x) ≠ 0) ∧
        ∀ x ∈ K₁, U (0, x) = s₁ x ∧ U (1, x) = t₁ x := by
  classical
  let L : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3) := fun p =>
    (p.1.re, !₂[p.1.im, p.2.re, p.2.im])
  let R : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ × ℂ := fun p =>
    ((p.1 : ℂ) + (p.2 0 : ℂ) * Complex.I, (p.2 1 : ℂ) + (p.2 2 : ℂ) * Complex.I)
  have hRL : ∀ p, R (L p) = p := fun p => by
    simp [R, L, Complex.re_add_im]
  have hR0 : ∀ p, R p = 0 → p = 0 := fun p hp => by
    have h1 := congrArg (fun a : ℂ × ℂ => a.1.re) hp
    have h2 := congrArg (fun a : ℂ × ℂ => a.1.im) hp
    have h3 := congrArg (fun a : ℂ × ℂ => a.2.re) hp
    have h4 := congrArg (fun a : ℂ × ℂ => a.2.im) hp
    simp [R] at h1 h2 h3 h4
    refine Prod.ext h1 ?_
    ext i
    fin_cases i <;> simp [h2, h3, h4]
  let G : M → ℂ × ℂ := fun x =>
    if x ∈ K₁ then relativePair (s₁ x) (t₁ x) else relativePair (s₂ x) (t₂ x)
  have hG₂ : ∀ x ∈ K₂, G x = relativePair (s₂ x) (t₂ x) := fun x hx => by
    by_cases hx₁ : x ∈ K₁
    · have e := eq_spinorFactor (hn0 x (Or.inl hx₁)) (l₁ x hx₁).1 (l₁ x hx₁).2 (l₂ x hx).1
      have e' := eq_spinorFactor (hn0' x (Or.inl hx₁)) (l₁' x hx₁).1 (l₁' x hx₁).2 (l₂' x hx).1
      rw [show G x = relativePair (s₁ x) (t₁ x) from if_pos hx₁, e, e', ← hgl x ⟨hx₁, hx⟩]
      refine (relativePair_mul fun hμ => (l₂ x hx).2 ?_).symm
      rw [e, hμ]
      simp
    · exact if_neg hx₁
  have hG : ContinuousOn G (K₁ ∪ K₂) :=
    ((continuousOn_relativePair hs₁ ht₁ fun x hx => (l₁ x hx).2).congr fun x hx =>
      if_pos hx).union_of_isClosed
      ((continuousOn_relativePair hs₂ ht₂ fun x hx => (l₂ x hx).2).congr hG₂) h₁ h₂
  -- the pair carries the one map to a positive multiple of the other
  have hk : ∀ x ∈ K₁ ∪ K₂, G x ≠ 0 ∧ ∃ k : ℝ, 0 < k ∧ spinorRotation (G x) (n x) = k • n' x := by
    intro x hx
    obtain ⟨s, t, a, b, c, d, hGx⟩ : ∃ s t, IsSpinor (n x) s ∧ s ≠ 0 ∧ IsSpinor (n' x) t ∧
        t ≠ 0 ∧ G x = relativePair s t := by
      rcases hx with hx | hx
      · exact ⟨_, _, (l₁ x hx).1, (l₁ x hx).2, (l₁' x hx).1, (l₁' x hx).2, if_pos hx⟩
      · exact ⟨_, _, (l₂ x hx).1, (l₂ x hx).2, (l₂' x hx).1, (l₂' x hx).2, hG₂ x hx⟩
    rw [hGx]
    exact ⟨relativePair_ne_zero (hn0 x hx) (hn0' x hx) a b c d, _,
      div_pos (mul_pos (len_pos (hn0 x hx)) (normSq_add_pos d))
        (mul_pos (len_pos (hn0' x hx)) (normSq_add_pos b)),
      spinorRotation_relativePair (hn0 x hx) (hn0' x hx) a b c⟩
  obtain ⟨P, hP, hP0, hPseg⟩ := exists_ne_zero_segment (h₁.union h₂) (G := fun x => L (G x))
    ((show Continuous L by fun_prop).comp_continuousOn hG) fun x hx e =>
      (hk x hx).1 (by rw [← hRL (G x), e]; simp [R])
  obtain ⟨Z, Hz, hZ, hHz, hHz01, hHz0⟩ := exists_homotopy_one_off_finite hP hP0
  obtain ⟨Q, Hc, hQ, hQS, hHc, hHc0, hHcz⟩ := exists_homotopy_point_zeros hZ hS hHz.continuousOn
    (fun x => ⟨(hHz01 x).1.trans_ne (hP0 x), (hHz01 x).2.trans_ne (by simp)⟩) hHz0
  have hHc01 : ∀ x, Hc (0, x) = P x ∧ Hc (1, x) = (1, 0) := fun x =>
    ⟨(hHcz x).1.trans (hHz01 x).1, (hHcz x).2.trans (hHz01 x).2⟩
  -- the pairs between `(1, 0)` and the given ones
  let A : ℝ → M → ℝ × EuclideanSpace ℝ (Fin 3) := fun t x =>
    if t ≤ 1 / 2 then (1 - 2 * t) • L (G x) + (2 * t) • P x else Hc (2 * t - 1, x)
  have hA : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (Icc 0 1 ×ˢ (K₁ ∪ K₂)) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨-, hp⟩
      have hp' : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp
      rw [hp']
      norm_num [(hHc01 p.2).1]
    · exact (((by fun_prop : Continuous fun p : ℝ × M => 1 - 2 * p.1).continuousOn.smul
        ((show Continuous L by fun_prop).comp_continuousOn (hG.comp continuous_snd.continuousOn
          fun p hp => hp.2))).add ((by fun_prop : Continuous fun p : ℝ × M =>
            (2 * p.1) • P p.2).continuousOn)).mono inter_subset_left
    · refine hHc.comp (by fun_prop : Continuous fun p : ℝ × M =>
        (2 * p.1 - 1, p.2)).continuousOn ?_
      rintro p ⟨⟨hp₁, -⟩, hp⟩
      have hp' : (1 / 2 : ℝ) ≤ p.1 := by
        refine closure_minimal ?_ (isClosed_le continuous_const continuous_fst) hp
        exact fun q (hq : ¬ q.1 ≤ 1 / 2) => (not_le.1 hq).le
      exact ⟨⟨by linarith, by linarith [hp₁.2]⟩, mem_univ _⟩
  have hA0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁ ∪ K₂, (2 * t - 1, x) ∉ Q → A t x ≠ 0 :=
    fun t ht x hx hQ' => by
    simp only [A]
    split_ifs with h
    · exact hPseg _ ⟨by linarith [ht.1], by linarith⟩ x hx
    · exact hHc0 _ ⟨⟨⟨by linarith [not_le.1 h], by linarith [ht.2]⟩, mem_univ _⟩, hQ'⟩
  have hA01 : ∀ x, A 0 x = L (G x) ∧ A 1 x = (1, 0) := fun x =>
    ⟨by simp [A], by norm_num [A, (hHc01 x).2]⟩
  -- turn the one map, then shrink the multiple
  let H : ℝ → M → ℝ × ℂ := fun t x =>
    if t ≤ 1 / 2 then spinorRotation (R (A (1 - 2 * t) x)) (n x)
    else (2 - 2 * t) • spinorRotation (G x) (n x) + (2 * t - 1) • n' x
  have hone : ∀ p : ℝ × ℂ, spinorRotation (R (1, 0)) p = p := fun p => by
    simp [R, spinorRotation_apply]
  let U : ℝ × M → ℂ × ℂ := fun p =>
    if p.1 ≤ 1 / 2 then
      ((R (A (1 - 2 * p.1) p.2)).1 * (s₁ p.2).1 - conj (R (A (1 - 2 * p.1) p.2)).2 * (s₁ p.2).2,
        (R (A (1 - 2 * p.1) p.2)).2 * (s₁ p.2).1 + conj (R (A (1 - 2 * p.1) p.2)).1 * (s₁ p.2).2)
    else t₁ p.2
  have hU1 : ∀ x ∈ K₁, ((R (A 0 x)).1 * (s₁ x).1 - conj (R (A 0 x)).2 * (s₁ x).2,
      (R (A 0 x)).2 * (s₁ x).1 + conj (R (A 0 x)).1 * (s₁ x).2) = t₁ x := fun x hx => by
    have hN := sum_conj_ne_zero (l₁ x hx).2
    rw [(hA01 x).1, hRL, show G x = relativePair (s₁ x) (t₁ x) from if_pos hx]
    simp only [relativePair, map_div₀, map_sub, map_add, map_mul, Complex.conj_conj]
    refine Prod.ext ?_ ?_ <;>
    · simp only []
      rw [show conj (s₁ x).1 * (s₁ x).1 + conj (s₁ x).2 * (s₁ x).2 =
        (s₁ x).1 * conj (s₁ x).1 + (s₁ x).2 * conj (s₁ x).2 by ring,
        div_mul_eq_mul_div, div_mul_eq_mul_div]
      first | rw [← sub_div] | rw [← add_div]
      rw [div_eq_iff hN]
      ring
  refine ⟨(fun p : ℝ × M => ((1 - p.1) / 4, p.2)) '' Q, H, hQ.image _, ?_, ?_,
    fun t ht x hx hP' => ?_, fun x hx => ⟨?_, ?_⟩, U, ?_, fun t ht x hx hP' => ?_,
    fun x hx => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨by linarith [(hQS p hp).1.2], by linarith [(hQS p hp).1.1]⟩, (hQS p hp).2⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨-, hp⟩
      have hp' : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp
      rw [hp']
      norm_num [(hA01 p.2).1, hRL]
    · refine (continuousOn_spinorRotation ((show Continuous R by fun_prop).comp_continuousOn
        (hA.comp (f := fun p : ℝ × M => (1 - 2 * p.1, p.2)) (by fun_prop) ?_))).clm_apply
          ((hn.comp continuous_snd.continuousOn fun p hp => hp.1.2))
      rintro p ⟨⟨hp₁, hp₂⟩, hp⟩
      rw [closure_eq_iff_isClosed.2 (isClosed_le continuous_fst continuous_const)] at hp
      have hp' : p.1 ≤ 1 / 2 := hp
      exact ⟨⟨by linarith, by linarith [hp₁.1]⟩, hp₂⟩
    · refine ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
        ((continuousOn_spinorRotation (hG.comp continuous_snd.continuousOn
          fun p hp => hp.1.2)).clm_apply (hn.comp continuous_snd.continuousOn
            fun p hp => hp.1.2))).add (((continuous_const.mul continuous_fst).sub
              continuous_const).continuousOn.smul
                (hn'.comp continuous_snd.continuousOn fun p hp => hp.1.2))
  · simp only [H]
    split_ifs with h
    · intro e
      refine hn0 x hx (injective_spinorRotation (fun e' => ?_) (e.trans (map_zero _).symm))
      refine hA0 _ ⟨by linarith, by linarith [ht.1]⟩ x hx (fun hq => hP' ?_) (hR0 _ e')
      exact ⟨_, hq, Prod.ext (by ring) rfl⟩
    · obtain ⟨k, hk0, hk⟩ := (hk x hx).2
      rw [hk, smul_smul, ← add_smul]
      refine smul_ne_zero (ne_of_gt ?_) (hn0' x hx)
      nlinarith [mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 2 - 2 * t) hk0.le, not_le.1 h]
  · simp only [H]
    rw [if_pos (by norm_num), mul_zero, sub_zero, (hA01 x).2, hone]
  · norm_num [H]
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨hp₀, hp⟩
      have hp' : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp
      rw [hp', show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, hU1 _ hp₀.2]
    · have hr : ContinuousOn (fun p : ℝ × M => R (A (1 - 2 * p.1) p.2))
          (Icc 0 1 ×ˢ K₁ ∩ closure {p : ℝ × M | p.1 ≤ 1 / 2}) := by
        refine (show Continuous R by fun_prop).comp_continuousOn
          (hA.comp (f := fun p : ℝ × M => (1 - 2 * p.1, p.2)) (by fun_prop) ?_)
        rintro p ⟨⟨hp₁, hp₂⟩, hp⟩
        rw [closure_eq_iff_isClosed.2 (isClosed_le continuous_fst continuous_const)] at hp
        have hp' : p.1 ≤ 1 / 2 := hp
        exact ⟨⟨by linarith, by linarith [hp₁.1]⟩, Or.inl hp₂⟩
      have hs : ContinuousOn (fun p : ℝ × M => s₁ p.2)
          (Icc 0 1 ×ˢ K₁ ∩ closure {p : ℝ × M | p.1 ≤ 1 / 2}) :=
        hs₁.comp continuous_snd.continuousOn fun p hp => hp.1.2
      exact ((hr.fst.mul hs.fst).sub ((Complex.continuous_conj.comp_continuousOn hr.snd).mul
        hs.snd)).prodMk ((hr.snd.mul hs.fst).add
          ((Complex.continuous_conj.comp_continuousOn hr.fst).mul hs.snd))
    · exact ht₁.comp continuous_snd.continuousOn fun p hp => hp.1.2
  · simp only [H, U]
    split_ifs with h
    · refine ⟨isSpinor_spinorRotation (l₁ x hx).1 (l₁ x hx).2 _,
        rotated_spinor_ne_zero (fun e' => ?_) (l₁ x hx).2⟩
      refine hA0 _ ⟨by linarith, by linarith [ht.1]⟩ x (Or.inl hx) (fun hq => hP' ?_) (hR0 _ e')
      exact ⟨_, hq, Prod.ext (by ring) rfl⟩
    · obtain ⟨k, hk0, hk⟩ := (hk x (Or.inl hx)).2
      rw [hk, smul_smul, ← add_smul]
      exact ⟨isSpinor_nonneg_smul (l₁' x hx).1 (by nlinarith [not_le.1 h, ht.2]), (l₁' x hx).2⟩
  · simp only [U]
    rw [if_pos (by norm_num), mul_zero, sub_zero, (hA01 x).2]
    simp [R]
  · norm_num [U]

end FloerTheory.NegativeDefinite
