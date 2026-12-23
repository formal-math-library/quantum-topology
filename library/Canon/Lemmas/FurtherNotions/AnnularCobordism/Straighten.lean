/-
A dotted surface that is transversal to a slice of a window is isotopic to a product near it.
-/
import Canon.Lemmas.Manifold.ZeroSetFamily
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Relations
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a surface near a slice

Let a dotted surface be, in a window, the zero set of a function `G` on `ℂ × ℝ`.  If the slice
`s = 0` is regular for `G`, and outside a compact part of the slice the surface is a product near
the slice, then an isotopy near the compact part makes it a product near the whole slice.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isSupportedFamily_straighten`: the isotopy.
* `FurtherNotions.AnnularCobordism.exists_straighten`: the dotted surface at its end.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- **The isotopy that straightens a surface near a slice.** -/
theorem exists_isSupportedFamily_straighten {S : Set (ℂ × ℝ)} {X : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow S e) {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hGX : ∀ q, e q ∈ X ↔ G q = 0)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hout : ∀ x ∉ K, ∀ s, |s| < ε → (G (x, s) = 0 ↔ G (x, 0) = 0))
    (htr : ∀ x ∈ K, G (x, 0) = 0 → fderiv ℝ (fun x => G (x, 0)) x ≠ 0)
    {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hKO : K ×ˢ {0} ⊆ O) :
    ∃ (R : ℝ → ℂ × ℝ → ℂ × ℝ) (δ : ℝ), IsSupportedFamily (e '' O) R ∧ 0 < δ ∧
      ∀ x s, |s| < δ → (e (x, s) ∈ R 1 '' X ↔ G (x, 0) = 0) := by
  -- the field that crosses the slice of the surface
  have hG0 : ContDiff ℝ ∞ fun x : ℂ => G (x, 0) := hG.comp (contDiff_id.prodMk contDiff_const)
  set dG : ℂ → ℂ →L[ℝ] ℝ := fderiv ℝ fun x => G (x, 0) with hdG
  have hdGs : ContDiff ℝ ∞ dG := hG0.fderiv_right (by simp)
  set u : ℂ → ℂ := fun x => dG x 1 + dG x Complex.I * Complex.I with hu
  have hus : ContDiff ℝ ∞ u :=
    (Complex.ofRealCLM.contDiff.comp (hdGs.clm_apply contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (hdGs.clm_apply contDiff_const)).mul contDiff_const)
  have hlin : ∀ (L : ℂ →L[ℝ] ℝ) (a b : ℝ), L (a + b * Complex.I) = a * L 1 + b * L Complex.I := by
    intro L a b
    have h1 : (a : ℂ) = a • (1 : ℂ) := by simp
    have h2 : (b : ℂ) * Complex.I = b • Complex.I := by simp
    rw [map_add, h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcross : ∀ x ∈ K, G (x, 0) = 0 → dG x (u x) ≠ 0 := fun x hx h0 h => by
    rw [hu, hlin] at h
    have h1 : dG x 1 = 0 := by nlinarith [sq_nonneg (dG x 1), sq_nonneg (dG x Complex.I)]
    have h2 : dG x Complex.I = 0 := by nlinarith [sq_nonneg (dG x 1), sq_nonneg (dG x Complex.I)]
    refine htr x hx h0 (ContinuousLinearMap.ext fun v => ?_)
    have := hlin (dG x) v.re v.im
    rw [Complex.re_add_im, h1, h2] at this
    simpa using this
  obtain ⟨U₁, U₂, -, hU₂, hKU, h0U, hUU⟩ := generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨δ₁, hδ₁, hδU⟩ := Metric.isOpen_iff.1 hU₂ 0 (h0U rfl)
  -- the height up to which the field crosses the surface
  have hdG' : Continuous fun q : ℂ × ℝ => fderiv ℝ G q (u q.1, 0) :=
    (hG.continuous_fderiv (by simp)).clm_apply
      ((hus.continuous.comp continuous_fst).prodMk continuous_const)
  have hpart : ∀ x, dG x (u x) = fderiv ℝ G (x, 0) (u x, 0) := fun x => by
    have h1 : HasFDerivAt (fun x : ℂ => (x, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) x :=
      hasFDerivAt_prodMk_left x 0
    have h2 := ((hG.differentiable (by simp) (x, 0)).hasFDerivAt.comp x h1).fderiv
    exact DFunLike.congr_fun h2 (u x)
  have hN : IsCompact (K ×ˢ Icc (-1 : ℝ) 1 ∩
      ({q | G q = 0} ∩ {q : ℂ × ℝ | fderiv ℝ G q (u q.1, 0) = 0})) :=
    (hK.prod isCompact_Icc).inter_right
      ((isClosed_eq hG.continuous continuous_const).inter (isClosed_eq hdG' continuous_const))
  obtain ⟨δ₂, hδ₂, hN'⟩ := hN.exists_forall_le' (f := fun q : ℂ × ℝ => |q.2|) (a := 0)
    continuous_snd.abs.continuousOn fun q hq => by
      obtain ⟨x, s⟩ := q
      rw [abs_pos]
      rintro rfl
      exact hcross x hq.1.1 hq.2.1 ((hpart x).trans hq.2.2)
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ ∧ δ < ε ∧ δ ≤ 1 := by
    refine ⟨min (min (δ₁ / 2) (δ₂ / 2)) (min (ε / 2) 1), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (lt_min (half_pos hε) one_pos)
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  -- the heights are pushed to the slice
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let lam : ℝ → ℝ → ℝ := fun σ s => s * (1 - Real.smoothTransition σ * χ s)
  have hlam : ContDiff ℝ ∞ fun p : ℝ × ℝ => lam p.1 p.2 := contDiff_snd.mul
    (contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (χ.contDiff.comp contDiff_snd)))
  have hlam_le : ∀ σ s, |lam σ s| ≤ |s| := fun σ s => by
    have h1 := mul_nonneg (Real.smoothTransition.nonneg σ) (χ.nonneg (x := s))
    have h2 := mul_le_one₀ (Real.smoothTransition.le_one σ) χ.nonneg (χ.le_one (x := s))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hlam_out : ∀ σ s, δ ≤ |s| → lam σ s = s := fun σ s hs => by
    have : χ s = 0 := χ.zero_of_le_dist (by simpa [χ] using hs)
    simp only [lam, this, mul_zero, sub_zero, mul_one]
  have hlam_zero : ∀ s, lam 0 s = s := fun s => by simp [lam]
  have hlam_one : ∀ s, |s| < δ / 2 → lam 1 s = 0 := fun s hs => by
    have : χ s = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hs.le)
    simp only [lam, this, Real.smoothTransition.one, mul_one, sub_self, mul_zero]
  obtain ⟨Θ, hΘ, hzero⟩ := exists_isSupportedFamily_zeroSet
    (G := fun σ (q : ℂ × ℝ) => G (q.1, lam σ q.2)) (O := O)
    (C := K ×ˢ Icc (-δ) δ) (v := fun q => (u q.1, 0))
    (hG.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (hlam.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))))
    hO (hK.prod isCompact_Icc)
    (fun q hq => hUU ⟨hKU hq.1, hδU (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs]
      exact (abs_le.2 hq.2).trans_lt hδ1)⟩)
    (fun σ _ q hq => by
      obtain ⟨x, s⟩ := q
      by_cases hs : |s| ≤ δ
      · by_cases hx : x ∈ K
        · exact Or.inl ⟨hx, abs_le.1 hs⟩
        · refine Or.inr fun τ => ?_
          rw [hout x hx _ ((hlam_le τ s).trans_lt (hs.trans_lt hδ3))]
          exact (hout x hx _ ((hlam_le σ s).trans_lt (hs.trans_lt hδ3))).1 hq
      · refine Or.inr fun τ => ?_
        have h1 : δ ≤ |s| := (not_le.1 hs).le
        have h2 : G (x, lam σ s) = 0 := hq
        rw [hlam_out σ s h1] at h2
        show G (x, lam τ s) = 0
        rwa [hlam_out τ s h1])
    ((hus.comp contDiff_fst).prodMk contDiff_const)
    (fun σ _ q hq h0 hd => by
      obtain ⟨x, s⟩ := q
      have h1 : |lam σ s| ≤ δ := (hlam_le σ s).trans (abs_le.2 hq.2)
      have h6 : HasFDerivAt (lam σ) (fderiv ℝ (lam σ) s) s :=
        ((hlam.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℂ × ℝ => (q.1, lam σ q.2))
          ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((fderiv ℝ (lam σ) s).comp
            (ContinuousLinearMap.snd ℝ ℂ ℝ))) (x, s) :=
        hasFDerivAt_fst.prodMk (HasFDerivAt.comp (f := Prod.snd) (x, s) h6 hasFDerivAt_snd)
      have h3 := ((hG.differentiable (by simp) (x, lam σ s)).hasFDerivAt.comp (x, s) h2).fderiv
      have h4 : fderiv ℝ (fun q : ℂ × ℝ => G (q.1, lam σ q.2)) (x, s) (u x, 0) =
          fderiv ℝ G (x, lam σ s) (u x, 0) := by
        refine (DFunLike.congr_fun h3 (u x, 0)).trans ?_
        simp
      have h5 := hN' (x, lam σ s) ⟨⟨hq.1, abs_le.1 (h1.trans hδ4)⟩, h0, h4.symm.trans hd⟩
      exact absurd h5 (not_le.2 (h1.trans_lt hδ2)))
  obtain ⟨R, hR, hRe⟩ := hΘ.exists_conj hO he.contDiff.contDiffOn he.injective.injOn
    fun q _ => he.bijective_fderiv q
  have hRe' : ∀ q, R 1 (e q) = e (Θ 1 q) := fun q => by
    by_cases hq : q ∈ O
    · exact hRe 1 q hq
    · rw [hΘ.eq_of_notMem 1 hq, hR.eq_of_notMem 1 fun ⟨y, hy, hyq⟩ => hq (he.injective hyq ▸ hy)]
  refine ⟨R, δ / 2, hR, half_pos hδ, fun x s hs => ?_⟩
  obtain ⟨y, hy⟩ := (hΘ.bijective 1).2 (x, s)
  have h1 := hzero 1 ⟨zero_le_one, le_rfl⟩ y
  rw [hy] at h1
  simp only [hlam_one s hs, hlam_zero] at h1
  rw [← hy, ← hRe' y]
  exact ((hR.bijective 1).1.mem_set_image).trans ((hGX y).trans h1.symm)

/-- Dots off a slice keep away from it. -/
theorem exists_forall_notMem_dots {S : Set (ℂ × ℝ)} (W : DottedSurface C D) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow S e) (hdots : ∀ x, e (x, 0) ∉ W.dots) :
    ∃ η : ℝ, 0 < η ∧ ∀ x s, |s| < η → e (x, s) ∉ W.dots := by
  obtain ⟨η, hη, hηd⟩ := ((W.finite_dots.preimage he.injective.injOn).image
    Prod.snd).isClosed.isOpen_compl.mem_nhds (show (0 : ℝ) ∈ _ from fun ⟨q, hq, hq0⟩ =>
      hdots q.1 (by rw [← hq0]; exact hq)) |> Metric.mem_nhds_iff.1
  refine ⟨η, hη, fun x s hs h => hηd ?_ ⟨(x, s), h, rfl⟩⟩
  rwa [Metric.mem_ball, Real.dist_0_eq_abs]

/-- **Straightening near a slice.** -/
theorem exists_straighten (W : DottedSurface C D) {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e)
    {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hGW : ∀ q, e q ∈ W.carrier ↔ G q = 0)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hout : ∀ x ∉ K, ∀ s, |s| < ε → (G (x, s) = 0 ↔ G (x, 0) = 0))
    (htr : ∀ x ∈ K, G (x, 0) = 0 → fderiv ℝ (fun x => G (x, 0)) x ≠ 0)
    (hdots : ∀ x, e (x, 0) ∉ W.dots) :
    ∃ (V : DottedSurface C D) (δ : ℝ), 0 < δ ∧ cls k V = cls k W ∧
      ∀ x s, |s| < δ → (e (x, s) ∈ V.carrier ↔ G (x, 0) = 0) ∧ e (x, s) ∉ V.dots := by
  have hO : IsOpen (e ⁻¹' W.dotsᶜ) :=
    W.finite_dots.isClosed.isOpen_compl.preimage he.contDiff.continuous
  obtain ⟨R, δ, hR, hδ, hX⟩ := exists_isSupportedFamily_straighten he hG hGW hK hε hout htr hO
    fun q hq => by
      obtain ⟨x, s⟩ := q
      obtain rfl : s = 0 := hq.2
      exact hdots x
  have hRM : IsSupportedFamily (slab M) R :=
    hR.mono ((image_subset_range _ _).trans he.range_subset)
  have hd : (W.move hRM).dots = W.dots := (image_congr fun p hp =>
    hR.eq_of_notMem 1 fun ⟨y, hy, hyp⟩ => hy (by rw [hyp]; exact hp)).trans (image_id _)
  obtain ⟨η, hη, hηd⟩ := exists_forall_notMem_dots W he hdots
  refine ⟨W.move hRM, min δ η, lt_min hδ hη, cls_move W hRM, fun x s hs =>
    ⟨hX x s (hs.trans_le (min_le_left _ _)), ?_⟩⟩
  rw [hd]
  exact hηd x s (hs.trans_le (min_le_right _ _))

end FurtherNotions.AnnularCobordism
