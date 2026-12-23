/-
Dilations of the product of a line and a tube.
-/
import Canon.Lemmas.Analysis.SupportedLinearisation
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Dilations of the product of a line and a tube

In the product of a line and a 3-manifold with a tube there are diffeomorphisms which stretch a
neighbourhood of the core at the time zero by any factor.  They move the points of the line times
the tube along the rays from the core, and only in a compact set.

## Main results

* `FurtherProofs.InstantonKnot.exists_tubeDilation`: the diffeomorphisms.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A radial diffeomorphism which is linear near zero and the identity far out. -/
private theorem exists_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R l : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ l) : ∃ f : E ≃ₘ[ℝ] E,
      (∃ m : ℝ → ℝ, (∀ t, 0 < m t) ∧ ∀ x, f x = m ‖x‖ • x) ∧
      (∀ x, ‖x‖ ≤ R → f x = l • x) ∧ ∃ n, ∀ x, n ≤ ‖x‖ → f x = x := by
  have hl0 : 0 < l := one_pos.trans_le hl
  obtain ⟨Q, a, h1, h2, h3⟩ := SupportedLinearisation.exists_radial_shrink (E := E)
    (inv_pos.2 hl0) (inv_le_one_of_one_le₀ hl) (mul_nonneg hl0.le hR) (lt_add_one (l * R))
  have h0 : Q 0 = 0 := (h1 0).trans (smul_zero _)
  have hi : Function.Injective Q := Q.injective
  have ha (y : E) (hy : y ≠ 0) : 0 < a ‖y‖ := by
    by_contra ha
    have hy' := norm_pos_iff.2 hy
    have hc : Continuous fun t : ℝ => inner ℝ (Q (t • y)) y :=
      (Q.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const
    obtain ⟨t, ht, h4⟩ : (0 : ℝ) ∈ (fun t : ℝ => inner ℝ (Q (t • y)) y) ''
        Icc (1 : ℝ) (max 1 ((l * R + 1) / ‖y‖)) := by
      refine intermediate_value_Icc (le_max_left _ _) hc.continuousOn ⟨?_, ?_⟩
      · simp only [one_smul, h1, real_inner_smul_left]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ha) real_inner_self_nonneg
      · have h5 : 0 < max 1 ((l * R + 1) / ‖y‖) := one_pos.trans_le (le_max_left _ _)
        rw [h3, real_inner_smul_left]
        · exact mul_nonneg h5.le real_inner_self_nonneg
        · rw [norm_smul, Real.norm_of_nonneg h5.le, ← div_le_iff₀ hy']
          exact le_max_right _ _
    have ht0 : t ≠ 0 := (one_pos.trans_le ht.1).ne'
    simp only [h1, real_inner_smul_left, mul_eq_zero, inner_self_eq_zero, hy, ht0, or_false] at h4
    refine smul_ne_zero ht0 hy (hi ?_)
    rw [h1, h4, zero_smul, h0]
  have hm (x : E) : ∃ m : ℝ, 0 < m ∧ Q.symm x = m • x := by
    obtain ⟨y, rfl⟩ : ∃ y, Q y = x := ⟨Q.symm x, Q.apply_symm_apply x⟩
    rw [Q.symm_apply_apply]
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨1, one_pos, by rw [h0, smul_zero]⟩
    · exact ⟨(a ‖y‖)⁻¹, inv_pos.2 (ha y hy), by rw [h1, inv_smul_smul₀ (ha y hy).ne']⟩
  choose m hm0 hm using hm
  refine ⟨Q.symm, ⟨fun t => m (Classical.epsilon fun x => ‖x‖ = t), fun t => hm0 _, fun x => ?_⟩,
    fun x hx => ?_, l * R + 1, fun x hx => ?_⟩
  · have h4 : ‖Classical.epsilon fun y : E => ‖y‖ = ‖x‖‖ = ‖x‖ :=
      Classical.epsilon_spec (p := fun y : E => ‖y‖ = ‖x‖) ⟨x, rfl⟩
    set z := Classical.epsilon fun y : E => ‖y‖ = ‖x‖
    show Q.symm x = m z • x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [smul_zero, hm, smul_zero]
    have hz : z ≠ 0 := norm_ne_zero_iff.1 (h4 ▸ norm_ne_zero_iff.2 hx)
    refine hi ?_
    have h5 : a ‖m z • z‖ * m z = 1 := by
      refine smul_left_injective ℝ hz ?_
      dsimp only
      rw [mul_smul, ← h1, ← hm, Q.apply_symm_apply, one_smul]
    rw [Q.apply_symm_apply, h1, smul_smul, norm_smul, ← h4, ← norm_smul, h5, one_smul]
  · refine hi ?_
    rw [Q.apply_symm_apply, h2, inv_smul_smul₀ hl0.ne']
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    exact mul_le_mul_of_nonneg_left hx hl0.le
  · refine hi ?_
    rw [Q.apply_symm_apply, h3 x hx]

/-- A radial diffeomorphism of the line times the plane which is linear near zero and the identity
far out. -/
private theorem exists_dilation {R l : ℝ} (hR : 0 ≤ R) (hl : 1 ≤ l) :
    ∃ f : (ℝ × ℂ) ≃ₘ[ℝ] (ℝ × ℂ),
      (∃ m : ℝ × ℝ → ℝ, (∀ x, 0 < m x) ∧ ∀ x, f x = m (x.1, ‖x.2‖) • x) ∧
      (∀ x, ‖x‖ ≤ R → f x = l • x) ∧ ∃ n, ∀ x, n ≤ ‖x‖ → f x = x := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ
  obtain ⟨F, ⟨m, hm, h1⟩, h2, n, h3⟩ := exists_radial (E := WithLp 2 (ℝ × ℂ)) (R := 2 * R)
    (by positivity) hl
  have hn (x : ℝ × ℂ) : ‖x‖ ≤ ‖e.symm x‖ ∧ ‖e.symm x‖ ≤ 2 * ‖x‖ := by
    have h4 : ‖e.symm x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have h5 := norm_fst_le x
    have h6 := norm_snd_le x
    constructor
    · exact max_le (le_of_sq_le_sq (h4.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
        (norm_nonneg _)) (le_of_sq_le_sq (h4.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
          (norm_nonneg _))
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [h4]
      nlinarith [norm_nonneg x.1, norm_nonneg x.2]
  refine ⟨(e.symm.toDiffeomorph.trans F).trans e.toDiffeomorph,
    ⟨fun x => m √(x.1 ^ 2 + x.2 ^ 2), fun x => hm _, fun x => ?_⟩, fun x hx => ?_, n,
    fun x hx => ?_⟩
  · have h4 : ‖e.symm x‖ = √(x.1 ^ 2 + ‖x.2‖ ^ 2) :=
      (WithLp.prod_norm_eq_of_L2 _).trans (by rw [Real.norm_eq_abs, sq_abs]; rfl)
    exact (congrArg e ((h1 _).trans (congrArg (fun t => m t • e.symm x) h4))).trans
      ((map_smul e _ _).trans (congrArg _ (e.apply_symm_apply x)))
  · exact (congrArg e (h2 (e.symm x) ((hn x).2.trans (by linarith)))).trans
      ((map_smul e _ _).trans (congrArg _ (e.apply_symm_apply x)))
  · exact (congrArg e (h3 _ (hx.trans (hn x).1))).trans (e.apply_symm_apply x)

theorem notMem_tubeBox {Y : Type*} {τ : Circle × ℂ → Y} {b s : ℝ} {y : Y} (hy : y ∉ range τ) :
    (s, y) ∉ tubeBox τ b :=
  fun ⟨_, p, _, hp⟩ => hy ⟨p, hp⟩

variable {Y : Type} [TopologicalSpace Y] {τ : Circle × ℂ → Y}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

theorem IsTube.isClosed_tubeBox [T2Space Y] (hτ : IsTube τ) (b : ℝ) : IsClosed (tubeBox τ b) := by
  have h1 : IsCompact (τ '' (univ ×ˢ Metric.closedBall 0 b)) :=
    (isCompact_univ.prod (isCompact_closedBall 0 b)).image
      hτ.isLocalDiffeomorph.contMDiff.continuous
  have h2 : IsClosed {s : ℝ | |s| ≤ b} := isClosed_le continuous_abs continuous_const
  refine (congrArg IsClosed (Set.ext fun q => and_congr_right fun _ => ?_)).mpr
    (h2.prod h1.isClosed)
  exact exists_congr fun p => and_congr_left fun _ => by simp

theorem IsTube.mem_tubeBox_iff (hτ : IsTube τ) {b s : ℝ} {a : Circle} {w : ℂ} :
    (s, τ (a, w)) ∈ tubeBox τ b ↔ ‖(s, w)‖ ≤ b :=
  ⟨fun ⟨h1, _, h2, h3⟩ => max_le h1 ((congrArg (fun p => ‖p.2‖) (hτ.injective h3)).ge.trans h2),
    fun h => ⟨(le_max_left _ _).trans h, _, (le_max_right _ _).trans h, rfl⟩⟩

/-- **The dilation** in the line times a tube. -/
theorem exists_tubeDilation [IsManifold (𝓡 3) ∞ Y] [T2Space Y] (hτ : IsTube τ) {R l : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ l) :
    ∃ δ : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
      (∀ b ≤ R, ∀ q, δ q ∈ tubeBox τ (l * b) ↔ q ∈ tubeBox τ b) ∧
      (∃ m : ℝ × ℝ → ℝ, (∀ x, 0 < m x) ∧ ∀ s a w,
        δ (s, τ (a, w)) = (m (s, ‖w‖) * s, τ (a, m (s, ‖w‖) * w))) ∧
      (∃ n, ∀ q, (q.2 ∉ range τ ∨ n ≤ |q.1| ∨ ∃ a w, n ≤ ‖w‖ ∧ q.2 = τ (a, w)) → δ q = q) ∧
      ∀ o : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), o.Preserves o δ := by
  obtain ⟨f, ⟨m, hm, h1⟩, h2, n, h3⟩ := exists_dilation hR hl
  let I := 𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))
  let F (f : ℝ × ℂ → ℝ × ℂ) (q : ℝ × (Circle × ℂ)) : ℝ × (Circle × ℂ) :=
    ((f (q.1, q.2.2)).1, (q.2.1, (f (q.1, q.2.2)).2))
  have hF (f : ℝ × ℂ → ℝ × ℂ) (hf : ContDiff ℝ ∞ f) : ContMDiff I I ∞ (F f) := by
    have h6 : ContMDiff I 𝓘(ℝ, ℝ × ℂ) ∞ fun q : ℝ × (Circle × ℂ) => (q.1, q.2.2) :=
      contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
    have h7 := hf.contMDiff.comp h6
    exact (contDiff_fst.contMDiff.comp h7).prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      (contDiff_snd.contMDiff.comp h7))
  let G : Diffeomorph I I (ℝ × (Circle × ℂ)) (ℝ × (Circle × ℂ)) ∞ :=
    ⟨⟨F f, F f.symm, fun q => by simp [F], fun q => by simp [F]⟩, hF f f.contDiff,
      hF f.symm f.symm.contDiff⟩
  have hj : IsLocalDiffeomorph I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map (id : ℝ → ℝ) τ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap hτ.isLocalDiffeomorph
  have hj' : Function.Injective (Prod.map (id : ℝ → ℝ) τ) :=
    Function.injective_id.prodMap hτ.injective
  have hC : IsCompact (Icc (-n) n ×ˢ ((univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) n)) :=
    isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  obtain ⟨Φ, -, h6, -, h7⟩ := exists_diffeomorph_family_extend (P := ℝ)
    (.of_continuous_injective_isOpenMap hj.contMDiff.continuous hj' hj.isOpenMap) hj.contMDiff
    (fun q => by
      rw [← (hj q).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hj q).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := fun _ => G) (G.contMDiff.comp contMDiff_snd) (fun _ => G.bijective)
    (fun _ q => by
      rw [← (G.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((G.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).bijective) hC
    fun _ q hq => by
      have h8 : f (q.1, q.2.2) = (q.1, q.2.2) := h3 _ (le_of_not_ge fun h8 => hq
        ⟨abs_le.1 ((le_max_left _ _).trans h8), trivial,
          mem_closedBall_zero_iff.2 ((le_max_right _ _).trans h8)⟩)
      show ((f (q.1, q.2.2)).1, (q.2.1, (f (q.1, q.2.2)).2)) = q
      rw [h8]
  have h8 (s a w) : Φ 0 (s, τ (a, w)) = ((f (s, w)).1, τ (a, (f (s, w)).2)) := h6 0 (s, (a, w))
  have h9 (q : ℝ × Y) (hq : q.2 ∉ range τ ∨ n ≤ |q.1| ∨ ∃ a w, n ≤ ‖w‖ ∧ q.2 = τ (a, w)) :
      Φ 0 q = q := by
    obtain ⟨s, y⟩ := q
    by_cases hy : y ∈ range τ
    · obtain ⟨⟨a, w⟩, rfl⟩ := hy
      have h10 : n ≤ ‖(s, w)‖ := by
        obtain hq | hq | ⟨a', w', hq, hq'⟩ := hq
        · exact absurd (mem_range_self _) hq
        · exact hq.trans (le_max_left _ _)
        · exact hq.trans ((congrArg (fun p => ‖p.2‖) (hτ.injective hq')).ge.trans
            (le_max_right _ _))
      rw [h8, h3 _ h10]
    · refine h7 _ _ ?_
      rintro ⟨q, -, hq⟩
      exact hy ⟨q.2, congrArg Prod.snd hq⟩
  refine ⟨Φ 0, fun b hb q => ?_, ⟨m, hm, fun s a w => ?_⟩, ⟨n, h9⟩, fun o q => ?_⟩
  · have hl0 : 0 < l := one_pos.trans_le hl
    obtain ⟨s, y⟩ := q
    by_cases hy : y ∈ range τ
    · obtain ⟨⟨a, w⟩, rfl⟩ := hy
      rw [h8, hτ.mem_tubeBox_iff, hτ.mem_tubeBox_iff]
      constructor
      · intro h10
        have h11 : ‖l⁻¹ • f (s, w)‖ ≤ b := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_le_iff₀ hl0]
          exact h10
        have h12 := h2 _ (h11.trans hb)
        rw [smul_inv_smul₀ hl0.ne'] at h12
        exact (congrArg norm (f.injective h12)).ge.trans h11
      · intro h10
        refine (congrArg norm (h2 _ (h10.trans hb))).trans_le ?_
        rw [norm_smul, Real.norm_of_nonneg hl0.le]
        exact mul_le_mul_of_nonneg_left h10 hl0.le
    · rw [h9 _ (Or.inl hy)]
      exact iff_of_false (notMem_tubeBox hy) (notMem_tubeBox hy)
  · rw [h8, h1]
    rfl
  · have h10 : IsPreconnected (range fun s : ℝ => (s, q.2)) :=
      isPreconnected_range (Continuous.prodMk_left q.2)
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h10
      (fun q _ => (Φ 0).isLocalDiffeomorph q) (mem_range_self (|n| + 1)) ?_ ⟨q.1, rfl⟩
    refine (o.preservesAt_id _).congr_of_eventuallyEq ?_
    have h11 : IsOpen {q : ℝ × Y | n < |q.1|} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h11.mem_nhds (show n < |(|n| + 1)| by
      rw [abs_of_pos (by positivity)]
      linarith [le_abs_self n])] with q hq
    exact (h9 q (Or.inr (Or.inl (le_of_lt hq)))).symm

end FurtherProofs.InstantonKnot
