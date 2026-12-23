/-
The sheet of annuli in a closure that is cut open along its surface reaches the sutures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Shell
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The annuli between a sutured manifold and the product piece reach the sutures

On the edge of a closure that is cut open along its surface each circle of the annuli has a suture
next to it.  The way leads along the rims of the auxiliary surface: there the map to the circle is
constant and the function of the depth is monotone.

## Main results

* `MonopoleKnot.Sides.IsOpened.hasReachingRim`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (Piece)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ} {δ r η C : ℝ}
  {P : Piece S.Y}

/-- The path along the rims of the auxiliary surface is continuous. -/
private theorem continuousOn_band (S : Seam B E E' h) (i : Fin γ.numAnnuli) (z : Circle) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    ContinuousOn (fun t => S.jW (B.jB (d.band i (z, t), θ))) (Ioo 0 (1 / 2)) := fun t ht => by
  refine ContinuousAt.continuousWithinAt ?_
  refine (S.isLocalDiffeomorph_jW _).contMDiffAt.continuousAt.comp
    ((B.isLocalDiffeomorphAt_jB (d.band i (z, t), θ)
      ⟨d.band_mem_punctured i ht.2, hθ⟩).contMDiffAt.continuousAt.comp
      (f := fun t => (d.band i (z, t), θ)) ?_)
  exact ((d.isLocalDiffeomorphAt_band i (p := (z, t)) ht.2).contMDiffAt.continuousAt.comp
    (f := fun t => (z, t)) (by fun_prop)).prodMk continuousAt_const

/-- **The sheet reaches the sutures** on both sides. -/
theorem IsOpened.hasReachingRim (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ)
    (H : IsSide S k F δ) (hT : γ.tori = ∅) (hr : r < π / 2) : P.HasReachingRim (sheetMap κ) := by
  have hπ := Real.pi_pos
  have hr0 := A.mem_Ioo.1
  have hs0 := Real.sin_pos_of_pos_of_lt_pi A.mem_Ioo.1 A.mem_Ioo.2
  have hC : 0 < C := pos_of_mul_pos_left (one_pos.trans hP.one_lt_mul_sin) hs0.le
  have hrπ : r / π ∈ Ioo 0 (1 / 2) := ⟨by positivity, by rw [div_lt_iff₀ hπ]; linarith⟩
  -- the rim and the edge
  have hrim : ∀ y, sheetMap κ y = 1 → κ y = 0 := fun y h1 => by
    have h2 := congrArg Complex.re h1
    have h3 := A.mem_Icc y
    rw [sheetMap, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [h3.1]) (by nlinarith [h3.2])] at h2
    exact (mul_eq_zero.1 h2).resolve_left hπ.ne'
  have hedge : ∀ y ∈ P.edge, (F y).re = Real.cos r ∧ (F y).im ^ 2 = Real.sin r ^ 2 :=
    fun y (hy : P.height y = 0) => by
      rw [hP.height_eq, sub_eq_zero] at hy
      have h1 := Complex.normSq_apply (F y)
      rw [Complex.normSq_eq_norm_sq, H.norm_eq_one] at h1
      rw [← hy] at h1
      exact ⟨hy.symm, by linarith [Real.sin_sq_add_cos_sq r]⟩
  intro a ha W hW ⟨x, hx⟩ hsign
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have him : ∀ y ∈ P.edge, a * (F y).im < 0 → a * (F y).im = -Real.sin r := fun y hy h1 => by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left fun h2 => hs0.not_ge (h2.ge.trans h1.le)
    rw [mul_pow, (hedge y hy).2, sq, haa, one_mul]
  have hx0 : a * (F x).im < 0 := by
    have h1 := hsign x hx
    rw [hP.sign_eq, hrim x (hW.1 hx).2, mul_zero, Real.sin_zero] at h1
    nlinarith
  refine ⟨x, hx, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, |κ y| < r / π ∧ a * (F y).im < 0 := by
    refine (A.contMDiff.continuous.abs.continuousAt.eventually_lt_const ?_).and
      ((continuous_const.mul (Complex.continuous_im.comp
        H.contMDiff.continuous)).continuousAt.eventually_lt_const hx0)
    simpa only [hrim x (hW.1 hx).2, abs_zero] using hrπ.1
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hy'
  obtain ⟨hye, hya⟩ := hy'
  have hκ := abs_lt.1 hy.1
  obtain ⟨i, z, ρ, hρ, θ, hθ, rfl⟩ := A.exists_band H hT
    ⟨(neg_le_neg (hrπ.2.le.trans (by norm_num))).trans_lt hκ.1, hκ.2.trans_le
        (hrπ.2.le.trans (by norm_num))⟩ (hedge y hye).1.le
  have hsθ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  -- the way along the rim of the auxiliary surface
  obtain ⟨p, hp⟩ : ∃ p : ℝ → S.Y, p = fun t => S.jW (B.jB (d.band i (z, t), θ)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => sideLevel (Real.sinh t * Real.sin θ / η) := ⟨_, rfl⟩
  have hfp : ∀ t ∈ Ioo 0 (1 / 2), κ (p t) = f t := fun t ht => by
    rw [hp, hf]
    exact A.apply_band i z ht hθ
  have hfm : Monotone f := fun t t' htt => by
    rw [hf]
    exact monotone_sideLevel (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sinh_le_sinh.2 htt) hsθ.le) A.pos.le)
  have hfc : Continuous f := by
    rw [hf]
    exact contDiff_sideLevel.continuous.comp
      ((Real.continuous_sinh.mul continuous_const).div_const _)
  obtain ⟨c, -, hc⟩ := H.exists_map_eq
  have hFp : ∀ t ∈ Ioo 0 (1 / 2), f t < 1 → F (p t) = wind c θ := fun t ht h1 => by
    have h2 := A.neg_of_lt_one H ((hfp t ht).trans_lt h1)
    rw [hp] at h2 ⊢
    exact hc _ (d.band_mem_punctured i ht.2) θ hθ h2
  have hpρ : S.jW (B.jB (d.band i (z, ρ), θ)) = p ρ := by rw [hp]
  rw [hpρ] at hy hye hya hκ ⊢
  rw [hfp ρ hρ] at hκ
  have hf0 : f 0 = -1 := by
    rw [hf]
    exact sideLevel_of_le (by simp)
  have hf1 : f (1 / 2) = 1 := by
    obtain ⟨q, hq⟩ : d.body.Nonempty := by
      have := d.isOfType_body.connectedSpace.toNonempty
      exact nonempty_coe_sort.1 this
    have h1 := A.lt_sinh_mul_sin H hq i hθ (by
      rw [hc _ (d.body_subset_punctured hq) θ hθ (A.neg_of_lt_one H (by
        rw [A.apply_body hq hθ]; norm_num)), ← hFp ρ hρ
            (hκ.2.trans_le (hrπ.2.le.trans (by norm_num)))]
      exact (hedge _ hye).1.le)
    rw [hf]
    refine sideLevel_of_ge ?_
    rw [le_div_iff₀ A.pos]
    exact (mul_le_mul_of_nonneg_right (by norm_num) A.pos.le).trans h1.le
  obtain ⟨t, ht, hft⟩ : ∃ t ∈ Ioo 0 (1 / 2), f t = -a * (r / π) := by
    have h1 : -a * (r / π) ∈ Ioo (-1) 1 := by
      rcases ha with rfl | rfl <;> constructor <;> linarith [hrπ.1, hrπ.2]
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (a := 0) (b := 1 / 2) (by norm_num)
      hfc.continuousOn ⟨hf0.le.trans h1.1.le, h1.2.le.trans hf1.ge⟩
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, hft⟩ <;> rintro rfl
    · exact h1.1.ne (hf0.symm.trans hft)
    · exact h1.2.ne (hft.symm.trans hf1)
  have hsin : ∀ u, a * Real.sin (π * u) = Real.sin (π * (a * u)) := fun u => by
    rcases ha with rfl | rfl <;> simp
  have hfρ : a * f ρ < 0 := by
    rw [sheetMap, Complex.exp_ofReal_mul_I_im, hfp ρ hρ, hsin] at hya
    by_contra! h1
    have h2 : a * f ρ ≤ 1 := by rcases ha with rfl | rfl <;> linarith [hrπ.2]
    exact (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (mul_le_of_le_one_right hπ.le h2)).not_gt hya
  have hseg : ∀ s ∈ uIcc ρ t, s ∈ Ioo 0 (1 / 2) ∧ a * f s ∈ Ico (-(r / π)) 0 := fun s hs => by
    refine ⟨ordConnected_Ioo.uIcc_subset hρ ht hs, ?_⟩
    have h1 := hfm.mapsTo_uIcc hs
    rcases ha with rfl | rfl
    · rw [uIcc_of_ge (by linarith)] at h1
      constructor <;> linarith [h1.1, h1.2]
    · rw [uIcc_of_le (by linarith)] at h1
      constructor <;> linarith [h1.1, h1.2]
  have hsgn : ∀ s ∈ uIcc ρ t, P.height (p s) = 0 ∧
      a * P.sign (p s) = C * (Real.sin (π * (a * f s)) + Real.sin r) := fun s hs => by
    obtain ⟨h1, h2⟩ := hseg s hs
    have h3 : F (p s) = F (p ρ) := by
      rw [hFp s h1, hFp ρ hρ (hκ.2.trans_le (hrπ.2.le.trans (by norm_num)))]
      rcases ha with rfl | rfl <;> linarith [h2.1, h2.2, hrπ.2]
    refine ⟨by rw [hP.height_eq, h3, (hedge _ hye).1, sub_self], ?_⟩
    rw [hP.sign_eq, h3, hfp s h1, ← hsin]
    linear_combination -C * him _ hye hy.2
  have hmem : ∀ s ∈ uIcc ρ t, p s ∈ {y ∈ P.edge | 0 ≤ a * P.sign y} \ W := fun s hs => by
    obtain ⟨h1, h2⟩ := hseg s hs
    refine ⟨⟨(hsgn s hs).1, ?_⟩, fun h3 => ?_⟩
    · rw [(hsgn s hs).2]
      refine mul_nonneg hC.le ?_
      have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -r) (y := π * (a * f s))
        (neg_le_neg hr.le)
            (((mul_nonpos_of_nonneg_of_nonpos hπ.le h2.2.le).trans hr0.le).trans hr.le)
        ((div_le_iff₀' hπ).1 ((neg_div _ _).trans_le h2.1))
      rw [Real.sin_neg] at h3
      exact neg_le_iff_add_nonneg.1 h3
    · have h4 := hrim _ (hW.1 h3).2
      rw [hfp s h1] at h4
      rw [h4, mul_zero] at h2
      exact h2.2.ne rfl
  refine ⟨p t, ⟨(hsgn t right_mem_uIcc).1, ?_⟩, ?_⟩
  · have h1 := (hsgn t right_mem_uIcc).2
    rw [hft, show π * (a * (-a * (r / π))) = -(a * a * (r / π * π)) by ring, haa, one_mul,
      div_mul_cancel₀ _ hπ.ne', Real.sin_neg, neg_add_cancel, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left fun h2 => by
      rw [h2] at haa
      norm_num at haa
  · have h1 := ((convex_uIcc ρ t).isPathConnected ⟨ρ, left_mem_uIcc⟩).image'
      (f := p) (by
        rw [hp]
        exact (continuousOn_band S i z hθ).mono fun s hs => (hseg s hs).1)
    exact (h1.joinedIn _ (mem_image_of_mem _ left_mem_uIcc) _
      (mem_image_of_mem _ right_mem_uIcc)).mono (image_subset_iff.2 hmem)

end FurtherProofs.MonopoleKnot.Sides
