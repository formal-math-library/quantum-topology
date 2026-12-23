/-
Steep spun walls are trisections of the four-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.HandlebodyForm
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SpunPieces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.SoftPieces

/-!
# Spun trisections

If both sides of a regular level of a function of the three-sphere are handlebodies of genus `g`,
steep spun walls of this function are a trisection of the four-sphere of genus `g` with one
parameter `g` and the other two zero.

## Main results

* `HandleCalculus.Trisect.exists_isTrisection_spun`: this trisection.
-/

noncomputable section

open Set Filter Metric Canon Trisection.SphereTrisection
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

theorem softMax_comm (ε x y : ℝ) : softMax ε x y = softMax ε y x := by
  rw [softMax, softMax, show (x - y) / 2 = -((y - x) / 2) by ring, softAbs_neg, add_comm x y]

/-- Steep spun walls of a splitting of genus `g` are a trisection. -/
theorem exists_isTrisection_spun {A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) (hreg : ∀ q, A q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q ≠ 0)
    {g : ℕ} (h₁ : Manifold3.IsSmoothHandlebody g {q | A q ≤ 0})
    (h₂ : Manifold3.IsSmoothHandlebody g {q | 0 ≤ A q}) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b, b₀ ≤ b → IsTrisection g (Pi.single 0 g)
      (pairWalls b (spun A) fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4).piece := by
  obtain ⟨f, U, l, hU, hKU, hinj, hf, hl, hform, himg⟩ := exists_defect_form hA hreg h₁
  have hregn : ∀ q, -A q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => -A q) q ≠ 0 := fun q hq e => by
    refine hreg q (by linarith) ?_
    rw [show (fun q => -A q) = -A from rfl,
      ((hA q).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv] at e
    exact neg_eq_zero.1 e
  have h₂' : Manifold3.IsSmoothHandlebody g {q | -A q ≤ 0} := by simpa using h₂
  obtain ⟨f', U', l', hU', hKU', hinj', hf', -, hform', himg'⟩ :=
    exists_defect_form hA.neg hregn h₂'
  obtain ⟨b₁, hb₁, hregW⟩ := exists_isCarried_spun (F := spun A) (contMDiff_spun hA)
    (fun q => spun_meridian A q (by norm_num)) hreg
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuous.continuousOn
  have hK' : ∀ q, |A q| ≤ |K| := fun q => (hK q trivial).trans (le_abs_self K)
  refine ⟨max b₁ (2 * |K| + 1), lt_of_lt_of_le hb₁ (le_max_left _ _), fun b hb => ?_⟩
  have hb' : 2 * |K| + 1 ≤ b := (le_max_right _ _).trans hb
  have hb0 : 0 < b := by linarith [abs_nonneg K]
  set W := pairWalls b (spun A) fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4 with hWdef
  have hW : W.IsRegular :=
    (hregW b ((le_max_left _ _).trans hb) (Manifold.sphereOrientation 4)).2.1
  have hlast : ∀ p, W.right p = 0 → W.top p = 0 → W.left p = 0 := fun p hr ht => by
    rw [hWdef, pairWalls_top_eq] at ht
    rw [hWdef] at hr ⊢
    linarith
  have hgraph : ∀ q, |(-b⁻¹) * A q| < 1 / 2 ∧ |b⁻¹ * A q| < 1 / 2 := fun q => by
    rw [neg_mul, abs_neg, and_self, abs_mul, abs_of_pos (inv_pos.2 hb0), inv_mul_lt_iff₀ hb0]
    linarith [hK' q, abs_nonneg K]
  have hsmall : ∀ p : S4, |b * (p : EuclideanSpace ℝ (Fin 5)) 4| = |spun A p| →
      |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1 / 2 := fun p hp => by
    rw [abs_mul, abs_of_pos hb0] at hp
    nlinarith [abs_spun_le hK' p, abs_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 4), abs_nonneg K]
  have hsurf : {p : S4 | (p : EuclideanSpace ℝ (Fin 5)) 4 = 0 ∧ A (sphereRay p) = 0} =
      W.surface := by
    rw [hWdef, surface_pairWalls hb0.ne']
    ext p
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨by rw [spun_eq_of_abs_le A (by simp [h0])]; exact h, h0⟩
    · rintro ⟨h, h0⟩
      exact ⟨h0, by rw [← spun_eq_of_abs_le A (by simp [h0])]; exact h⟩
  refine hW.isTrisection hlast isStraight_pairWalls (fun c => ?_) fun c => ?_
  · fin_cases c
    · obtain ⟨h, V, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := exists_map_graph hU hKU hinj hf hA hform himg
        (k := -b⁻¹) fun q => (hgraph q).1
      refine ⟨h, V, k₁, k₂, k₃, k₄, k₅, ?_, k₇.trans hsurf⟩
      show h '' _ = W.piece 2 ∩ W.piece 0
      rw [k₆, hW.piece_two_inter_zero]
      ext p
      simp only [hWdef, pairWalls, mem_ofPred_eq]
      constructor
      · rintro ⟨hp, hle, he⟩
        rw [spun_eq_of_abs_le A hp.le, he]
        field_simp
        constructor <;> linarith
      · rintro ⟨he, hr⟩
        have hp := hsmall p (by rw [show spun A p = -(b * _) from eq_neg_of_add_eq_zero_left he,
          abs_neg])
        rw [spun_eq_of_abs_le A hp.le] at he hr
        refine ⟨hp, by linarith, ?_⟩
        field_simp
        linarith
    · obtain ⟨h, V, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := exists_map_graph hU hKU hinj hf hA hform himg
        (k := b⁻¹) fun q => (hgraph q).2
      refine ⟨h, V, k₁, k₂, k₃, k₄, k₅, ?_, k₇.trans hsurf⟩
      show h '' _ = W.piece 0 ∩ W.piece 1
      rw [k₆, hW.piece_zero_inter_one]
      ext p
      simp only [hWdef, pairWalls, mem_ofPred_eq]
      constructor
      · rintro ⟨hp, hle, he⟩
        rw [spun_eq_of_abs_le A hp.le, he]
        field_simp
        constructor <;> linarith
      · rintro ⟨he, hl'⟩
        have hp := hsmall p (by rw [show spun A p = b * _ from sub_eq_zero.1 he])
        rw [spun_eq_of_abs_le A hp.le] at he hl'
        refine ⟨hp, by linarith, ?_⟩
        field_simp
        linarith
    · obtain ⟨h, V, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := exists_map_graph hU' hKU' hinj' hf' hA.neg
        hform' himg' (k := 0) fun q => by norm_num
      refine ⟨h, V, k₁, k₂, k₃, k₄, k₅, ?_, ?_⟩
      · show h '' _ = W.piece 1 ∩ W.piece 2
        rw [k₆, hW.piece_one_inter_two]
        ext p
        simp only [hWdef, pairWalls, mem_ofPred_eq, zero_mul]
        constructor
        · rintro ⟨-, hle, he⟩
          rw [spun_eq_of_abs_le A (by simp [he]), he]
          constructor <;> linarith
        · rintro ⟨he, hl'⟩
          have h0 : (p : EuclideanSpace ℝ (Fin 5)) 4 = 0 :=
            (mul_eq_zero.1 he).resolve_left (by positivity)
          rw [spun_eq_of_abs_le A (by simp [h0]), h0] at hl'
          refine ⟨by simp [h0], by linarith, h0⟩
      · rw [k₇, ← hsurf]
        simp
  · refine Eventually.frequently ?_
    fin_cases c
    · obtain ⟨G, hG, hGi, hGimg⟩ := exists_map_doubled hU hKU hinj hf hl hform himg hK'
        (show 4 * |K| < 4 * |K| + 1 by linarith)
      obtain ⟨ε₀, hε₀, hdiff⟩ := exists_diffeomorph_doubled hA hreg hK' (b := b)
        (by linarith) (show 4 * |K| < 4 * |K| + 1 by linarith)
      filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
      obtain ⟨Ψ, hΨ⟩ := hdiff ε hε
      simp only [Fin.zero_eta, Pi.single_eq_same]
      refine ⟨Ψ.symm ∘ G, fun x => IsLocalDiffeomorphAt.comp (𝓡 4) S4 (hG x)
        (Ψ.symm.isLocalDiffeomorph _), fun x hx y hy e => hGi hx hy (Ψ.symm.injective e), ?_⟩
      rw [image_comp, hGimg, ← hΨ, image_image]
      have he : ∀ p : S4, softMax ε (W.pieceForm 0 p).1 (W.pieceForm 0 p).2 =
          spun A p + softAbs ε (b * (p : EuclideanSpace ℝ (Fin 5)) 4) := fun p => by
        simp [WallTriple.pieceForm, hWdef, pairWalls, softMax]
      simp [WallTriple.softPiece, he]
    all_goals filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with ε hε
    all_goals simp only [Fin.mk_one, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.single_eq_of_ne]
    · obtain ⟨G, hG, hGi, hGimg⟩ := exists_map_hemisphere hA hK' (.inl rfl)
        (show 2 * |K| + 8 * ε < b by linarith [hε.2]) hε.1
      refine ⟨G, hG, hGi, hGimg.trans ?_⟩
      ext p
      simp [WallTriple.softPiece, WallTriple.pieceForm, hWdef, pairWalls]
      ring_nf
    · obtain ⟨G, hG, hGi, hGimg⟩ := exists_map_hemisphere hA hK' (.inr rfl)
        (show 2 * |K| + 8 * ε < b by linarith [hε.2]) hε.1
      refine ⟨G, hG, hGi, hGimg.trans ?_⟩
      ext p
      simp [WallTriple.softPiece, WallTriple.pieceForm, hWdef, pairWalls]
      rw [softMax_comm]
      ring_nf

end HandleCalculus.Trisect

end
