/-
The layer of annuli round a sutured manifold in a closure that is cut open along its surface.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Rescale
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamSide
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The annuli between a sutured manifold and the product piece

Cut open along its surface, a closure of `M` consists of `M` and of the product of the auxiliary
surface and an interval.  They meet in annuli.  A function of the depth in `M` is zero on these
annuli, `-1` on the product further out and `1` on `M` further in.  It is so steep that its values
between `-1` and `1` only lie over the annuli of `M`.

## Main definitions

* `MonopoleKnot.Sides.wind`: the map to the circle on the product piece.
* `MonopoleKnot.Sides.IsShell`: the function of the depth.
* `MonopoleKnot.Sides.IsOpened`: the closure cut open, with flipped annuli.

## Main results

* `MonopoleKnot.Sides.IsSide.exists_isShell`: it exists.
* `MonopoleKnot.Sides.IsShell.exists_slab`: what it does not put into `M` is in the product piece.
* `MonopoleKnot.Sides.IsShell.exists_rates`: it and the map to the circle are independent.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (Piece rateAlong turnRate)
open Complex (exp I)
open Manifold (halfLineCoord halfLineMk)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The height of the seam grows where it is not constant. -/
theorem hasDerivAt_seamHeight (u : ℝ) : ∃ D ≥ 0, HasDerivAt seamHeight D u ∧
    (seamHeight u ∈ Ioo 0 2 → 0 < D) := by
  have hst : ∀ x, ∃ s ≥ 0, HasDerivAt Real.smoothTransition s x ∧ (x < 0 ∨ 1 < x → s = 0) :=
    fun x => by
      refine ⟨deriv Real.smoothTransition x, Real.smoothTransition.monotone.deriv_nonneg,
        (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero x).hasDerivAt, ?_⟩
      rintro (hx | hx)
      · have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := (gt_mem_nhds hx).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [h1.deriv_eq, deriv_const]
      · have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := (lt_mem_nhds hx).mono fun y hy =>
          Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [h1.deriv_eq, deriv_const]
  obtain ⟨a, ha, hda, ha0⟩ := hst (2 - 4 * u ^ 2)
  obtain ⟨b, hb, hdb, -⟩ := hst (u + 1 / 2)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.smoothTransition (2 - 4 * u ^ 2) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.smoothTransition (u + 1 / 2) := ⟨_, rfl⟩
  have h1 : HasDerivAt (fun u : ℝ => Real.smoothTransition (2 - 4 * u ^ 2)) (a * -(4 * (2 * u)))
      u := HasDerivAt.comp (h := fun u : ℝ => 2 - 4 * u ^ 2) u hda (by
    simpa using (((hasDerivAt_id u).fun_pow 2).const_mul 4).const_sub 2)
  have h2 : HasDerivAt (fun u : ℝ => Real.smoothTransition (u + 1 / 2)) (b * 1) u :=
    HasDerivAt.comp (h := fun u : ℝ => u + 1 / 2) u hdb ((hasDerivAt_id' u).add_const _)
  have h3 := (((hasDerivAt_id u).fun_mul h1).fun_add
    ((h1.const_sub 1).fun_mul ((h2.const_mul 2).sub_const 1))).const_add 1
  have hσ0 : 0 ≤ σ := hσ ▸ Real.smoothTransition.nonneg _
  have hσ1 : σ ≤ 1 := hσ ▸ Real.smoothTransition.le_one _
  have h4 : 0 ≤ a * (u * (2 * τ - 1) - u ^ 2) := by
    rcases lt_or_ge |u| (1 / 2) with h5 | h5
    · rw [ha0 (.inr (by nlinarith [abs_lt.1 h5, sq_abs u, abs_nonneg u])), zero_mul]
    rcases lt_or_ge 1 |u| with h6 | h6
    · rw [ha0 (.inl (by nlinarith [sq_abs u, abs_nonneg u])), zero_mul]
    refine mul_nonneg ha ?_
    rcases le_total 0 u with h7 | h7
    · rw [abs_of_nonneg h7] at h5 h6
      rw [hτ, Real.smoothTransition.one_of_one_le (sub_le_iff_le_add.1 (le_trans (by norm_num) h5))]
      nlinarith
    · rw [abs_of_nonpos h7] at h5 h6
      rw [hτ, Real.smoothTransition.zero_of_nonpos (by linarith)]
      nlinarith
  have h5 : σ ≤ σ + 2 * (1 - σ) * b + 8 * (a * (u * (2 * τ - 1) - u ^ 2)) := by
    have := mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hσ1)) hb
    linarith
  refine ⟨σ + 2 * (1 - σ) * b + 8 * (a * (u * (2 * τ - 1) - u ^ 2)), hσ0.trans h5, ?_, fun h6 => ?_⟩
  · refine h3.congr_deriv ?_
    simp only [id, ← hσ, ← hτ]
    ring
  · refine lt_of_lt_of_le (hσ0.lt_of_ne fun h7 => ?_) h5
    rw [seamHeight, ← hσ, ← h7, ← hτ] at h6
    rw [hσ, eq_comm, Real.smoothTransition.zero_iff_nonpos] at h7
    rcases le_total 0 u with h8 | h8
    · rw [hτ, Real.smoothTransition.one_of_one_le (by nlinarith)] at h6
      norm_num at h6
    · rw [hτ, Real.smoothTransition.zero_of_nonpos (by nlinarith)] at h6
      norm_num at h6

/-- The level of a side grows where it is not constant. -/
theorem hasDerivAt_sideLevel (t : ℝ) : ∃ D ≥ 0, HasDerivAt sideLevel D t ∧
    (sideLevel t ∈ Ioo (-1) 1 → 0 < D) := by
  obtain ⟨D, hD, h1, h2⟩ := hasDerivAt_seamHeight (2 * (t - 1))
  refine ⟨D * 2, by positivity, ?_, fun h3 => ?_⟩
  · refine (HasDerivAt.comp (h₂ := seamHeight) (h := fun t : ℝ => 2 * (t - 1)) t h1 ?_).sub_const 1
    simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
  · have := h2 ⟨by linarith [h3.1, show sideLevel t = _ - 1 from rfl],
      by linarith [h3.2, show sideLevel t = _ - 1 from rfl]⟩
    positivity

/-- The level of a side does not decrease. -/
theorem monotone_sideLevel : Monotone sideLevel :=
  monotone_of_deriv_nonneg (contDiff_sideLevel.differentiable (by simp)) fun t => by
    obtain ⟨D, hD, h1, -⟩ := hasDerivAt_sideLevel t
    rwa [h1.deriv]

/-- The map that turns outside a side, at the angle `θ` of the product piece. -/
def wind (c θ : ℝ) : ℂ := cutMap 0 c (exp ((-2 * θ : ℝ) * I))

private theorem normSq_exp_sub_one (θ : ℝ) :
    Complex.normSq (exp ((-2 * θ : ℝ) * I) - 1) = 4 * Real.sin θ ^ 2 := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, neg_mul, Real.cos_neg,
    Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination 4 * (Real.cos θ ^ 2 - 1) * Real.sin_sq_add_cos_sq θ

/-- The real part. -/
theorem re_wind (c θ : ℝ) : (wind c θ).re =
    (c ^ 2 * Real.cos θ ^ 2 - Real.sin θ ^ 2) / (c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  have hz := Complex.norm_exp_ofReal_mul_I (-2 * θ)
  rw [wind, re_cutMap hz, normSq_cutRoot hz, normSq_exp_sub_one, Complex.exp_ofReal_mul_I_re,
    neg_mul, Real.cos_neg, Real.cos_two_mul, eq_comm, ← mul_div_mul_left _ _ four_ne_zero]
  congr 1 <;> ring

/-- The imaginary part. -/
theorem im_wind (c θ : ℝ) : (wind c θ).im =
    -(2 * c * Real.sin θ * Real.cos θ) / (c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  have hz := Complex.norm_exp_ofReal_mul_I (-2 * θ)
  rw [wind, im_cutMap hz, normSq_cutRoot hz, normSq_exp_sub_one, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg, Real.cos_two_mul, Real.sin_neg,
    Real.sin_two_mul, eq_comm, ← mul_div_mul_left _ _ four_ne_zero]
  congr 1 <;> ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S}

omit [CompactSpace M] [T2Space M] in
/-- Interior points of the collar have a positive depth. -/
theorem exists_lift_of_mem_range (K : BoundaryCollar M) {m : M} (hm : m ∈ (𝓡∂ 3).interior M)
    (hmr : m ∈ range K.toFun) : ∃ t > 0, ∃ m', K.lift (t, m') = m := by
  obtain ⟨⟨p, m⟩, rfl⟩ := hmr
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ halfLineMk t = p :=
    ⟨_, Manifold.halfLineCoord_nonneg p, Manifold.halfLineMk_coord p⟩
  refine ⟨t, ht.lt_of_ne fun e => ?_, m, rfl⟩
  subst e
  exact ((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hm m.2 (K.apply_zero m)

/-- The product piece near the rims of the auxiliary surface, in the collar of `M`. -/
theorem jA_lift_eq_jB (B : Bulk K γ d) (i : Fin γ.numAnnuli) (z : Circle) {ρ θ : ℝ}
    (hρ : ρ ∈ Ioo 0 (1 / 2)) (hθ : θ ∈ Ioo 0 π) : B.jA (K.lift (Real.sinh ρ * Real.sin θ,
      γ.collarToBoundary i (z, Real.cosh ρ * Real.cos θ))) = B.jB (d.band i (z, ρ), θ) :=
  (B.eq_iff _ (K.lift_mem_interior (elliptic_fst_pos hρ.1 hθ)) (_, θ)
    ⟨d.band_mem_punctured i hρ.2, hθ⟩).2 ⟨i, (z, ρ), hρ, rfl, rfl⟩

/-- The map to the circle that is `1` where the function `κ` is zero. -/
def sheetMap {N : Type} (κ : N → ℝ) (y : N) : ℂ := exp ((π * κ y : ℝ) * I)

/-- The piece is the complement of the part `|arg F| < r` of a closed three-manifold.  The sutures
on its edge are flipped where `|sin (π κ)|` is large. -/
structure IsOpened {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (P : Piece N) (F : N → ℂ) (κ : N → ℝ) (r C : ℝ) : Prop where
  height_eq : ∀ y, P.height y = Real.cos r - (F y).re
  sign_eq : ∀ y, P.sign y = C * (Real.sin (π * κ y) - (F y).im)
  filled_eq : P.filled = ∅
  one_lt_mul_sin : 1 < C * Real.sin r
  one_lt_mul_sub : 1 < C * (1 - Real.sin r)

/-- The function `κ` of the depth is zero at the depth `η`.  Where it is not `1`, the points over
`R(γ)` are next to the surface of the closure. -/
structure IsShell (S : Seam B E E' h) (F : S.Y → ℂ) (δ r η : ℝ) (κ : S.Y → ℝ) : Prop where
  mem_Ioo : r ∈ Ioo 0 π
  pos : 0 < η
  two_mul_le : 2 * η ≤ δ
  le : η ≤ 1 / 16
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ
  apply_lift : ∀ t, 0 < t → ∀ m, κ (S.jW (B.jA (K.lift (t, m)))) = sideLevel (t / η)
  apply_interior : ∀ m ∈ (𝓡∂ 3).interior M, m ∉ range K.toFun → κ (S.jW (B.jA m)) = 1
  apply_of_notMem : ∀ y ∉ (fun m => S.jW (B.jA m)) '' (𝓡∂ 3).interior M, κ y = -1
  lt_re : ∀ t ∈ Ioc 0 (2 * η), ∀ m : (𝓡∂ 3).boundary M, (m : M) ∈ γ.surfaceR →
    Real.cos r < (F (S.jW (B.jA (K.lift (t, m))))).re

variable {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ} {δ r η : ℝ}

/-- Outside the side the map to the circle is a function of the angle of the product piece. -/
theorem IsSide.exists_map_eq (H : IsSide S k F δ) : ∃ c > 0, ∀ q ∈ d.punctured, ∀ θ ∈ Ioo 0 π,
    k (S.jW (B.jB (q, θ))) < 0 → F (S.jW (B.jB (q, θ))) = wind c θ := by
  obtain ⟨c, hc, h1⟩ := H.exists_cutMap
  refine ⟨c, hc, fun q hq θ hθ hk => ?_⟩
  rw [h1 _ hk, turn_jB S (q := (q, θ)) ⟨hq, hθ⟩, wind]

/-- **The function of the depth exists** for every width `r` of the cut. -/
theorem IsSide.exists_isShell [CompactSpace S.Y] (H : IsSide S k F δ) (hT : γ.tori = ∅)
    (hr : r ∈ Ioo 0 π) : ∃ η κ, IsShell S F δ r η κ := by
  have hbc : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  have hcos : Real.cos r < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hr.2.le hr.1
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ∀ t ∈ Ioo 0 ε, ∀ m : (𝓡∂ 3).boundary M, (m : M) ∈ γ.surfaceR →
      Real.cos r < (F (S.jW (B.jA (K.lift (t, m))))).re := by
    have hV : IsOpen {x : M | Real.cos r < (F (S.inclM x)).re} := isOpen_lt continuous_const
      (Complex.continuous_re.comp (H.contMDiff.continuous.comp (S.continuous_inclM hT)))
    obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ))) (((γ.isClosed_rPlus.union γ.isClosed_rMinus).preimage
        (continuous_subtype_val (p := (· ∈ (𝓡∂ 3).boundary M)))).isCompact)
      (hV.preimage K.continuous_lift) (by
        rintro ⟨_, m⟩ ⟨rfl, hm⟩
        have h1 : F (S.inclM m) = 1 := (H.eq_one_iff _).2 ((turn_eq_one_iff S).2
          (hm.elim (fun hm => ⟨_, (S.inclM_rPlus hm).symm⟩)
            fun hm => ⟨_, (S.inclM_rMinus hm).symm⟩))
        rw [mem_preimage, K.lift_zero, mem_ofPred_eq, h1, Complex.one_re]
        exact hcos)
    obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
    refine ⟨ε, hε, fun t ht m hm => ?_⟩
    rw [← S.inclM_interior (K.lift_mem_interior ht.1)]
    exact huv ⟨hεu (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]
                       exact ht.2), hv hm⟩
  obtain ⟨η, hη, hηδ, hη1, hηε⟩ : ∃ η > 0, 2 * η ≤ δ ∧ η ≤ 1 / 16 ∧ 2 * η < ε := by
    refine ⟨min (δ / 2) (min (1 / 16) (ε / 3)), lt_min (half_pos H.pos) (by positivity), ?_, ?_, ?_⟩
    · linarith [min_le_left (δ / 2) (min (1 / 16) (ε / 3))]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right (δ / 2) _).trans (min_le_right (1 / 16) (ε / 3))]
  obtain ⟨K', hK'⟩ := exists_rescaledCollar K (contMDiff_const (c := η)) fun _ => hη
  obtain ⟨κ, s, e, hκ, -, h1, h2, h3, -⟩ := exists_isSideCopy (γ := γ) (oY := S.orientation) K' hT
    (j := fun m => S.jW (B.jA m))
    (fun m hm => (B.isLocalDiffeomorphAt_jA m hm).comp _ _ (S.isLocalDiffeomorph_jW _))
    (fun a ha b hb e => B.injOn_jA ha hb (S.isOpenEmbedding_jW.injective e))
    fun m hm => (S.preserves_jW _).comp (B.preservesAt_jA m hm)
      ((S.isLocalDiffeomorph_jW _).contMDiffAt.mdifferentiableAt (by simp))
      ((B.isLocalDiffeomorphAt_jA m hm).contMDiffAt.mdifferentiableAt (by simp))
  refine ⟨η, κ, hr, hη, hηδ, hη1, hκ.contMDiff, fun t ht m => ?_, fun m hm hmK => h2 m hm ?_, h3,
    fun t ht => hεr t ⟨ht.1, ht.2.trans_lt hηε⟩⟩
  · have h4 := h1 (t / η) (div_pos ht hη) m
    rwa [hK' _ (div_pos ht hη).le, div_mul_cancel₀ _ hη.ne'] at h4
  · rintro ⟨⟨p, m⟩, rfl⟩
    have h4 := hK' _ (Manifold.halfLineCoord_nonneg p) m
    refine hmK ⟨(halfLineMk (halfLineCoord p * η), m), h4.symm.trans ?_⟩
    exact congrArg K'.toFun (Prod.ext (Manifold.halfLineMk_coord p) rfl)

namespace IsShell

/-- The function on the body of the auxiliary surface. -/
theorem apply_body (A : IsShell S F δ r η κ) {q : Surface.standard g} (hq : q ∈ d.body) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) : κ (S.jW (B.jB (q, θ))) = -1 := by
  refine A.apply_of_notMem _ fun ⟨m, hm, e⟩ => ?_
  obtain ⟨i, p, hp, rfl, -⟩ := (B.eq_iff m hm (q, θ) ⟨d.body_subset_punctured hq, hθ⟩).1
    (S.isOpenEmbedding_jW.injective e)
  exact d.band_notMem_body i hp hq

/-- The function near the rims of the auxiliary surface. -/
theorem apply_band (A : IsShell S F δ r η κ) (i : Fin γ.numAnnuli) (z : Circle) {ρ θ : ℝ}
    (hρ : ρ ∈ Ioo 0 (1 / 2)) (hθ : θ ∈ Ioo 0 π) :
    κ (S.jW (B.jB (d.band i (z, ρ), θ))) = sideLevel (Real.sinh ρ * Real.sin θ / η) := by
  rw [← jA_lift_eq_jB B i z hρ hθ]
  exact A.apply_lift _ (elliptic_fst_pos hρ.1 hθ) _

/-- The points where the function is not `1`. -/
theorem exists_lift_or_notMem (A : IsShell S F δ r η κ) {y : S.Y} (hy : κ y < 1) :
    (∃ t ∈ Ioo 0 (2 * η), ∃ m, S.jW (B.jA (K.lift (t, m))) = y) ∨
      y ∉ (fun m => S.jW (B.jA m)) '' (𝓡∂ 3).interior M := by
  refine or_iff_not_imp_right.2 fun h1 => ?_
  obtain ⟨m, hm, rfl⟩ := not_not.1 h1
  by_cases hmr : m ∈ range K.toFun
  swap
  · exact absurd (A.apply_interior m hm hmr) hy.ne
  obtain ⟨t, ht0, m, rfl⟩ := exists_lift_of_mem_range K hm hmr
  refine ⟨t, ⟨ht0, not_le.1 fun h2 => hy.ne ((A.apply_lift t ht0 m).trans ?_)⟩, m, rfl⟩
  refine sideLevel_of_ge ?_
  rw [le_div_iff₀ A.pos]
  linarith [A.pos]

/-- The function has values between `-1` and `1`. -/
theorem mem_Icc (A : IsShell S F δ r η κ) (y : S.Y) : κ y ∈ Icc (-1) 1 := by
  by_cases hy : y ∈ (fun m => S.jW (B.jA m)) '' (𝓡∂ 3).interior M
  swap
  · rw [A.apply_of_notMem y hy]
    norm_num
  obtain ⟨m, hm, rfl⟩ := hy
  by_cases hmr : m ∈ range K.toFun
  swap
  · dsimp only
    rw [A.apply_interior m hm hmr]
    norm_num
  obtain ⟨t, ht, m, rfl⟩ := exists_lift_of_mem_range K hm hmr
  have h1 := seamHeight_mem (2 * (t / η - 1))
  rw [A.apply_lift t ht, sideLevel]
  exact ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) h1.1), sub_le_iff_le_add.2
      (h1.2.trans (by norm_num))⟩

/-- They are outside the side. -/
theorem neg_of_lt_one (A : IsShell S F δ r η κ) (H : IsSide S k F δ) {y : S.Y} (hy : κ y < 1) :
    k y < 0 := by
  rcases A.exists_lift_or_notMem hy with ⟨t, ht, m, rfl⟩ | h1
  · exact (H.height_lift t ht.1 m).2 (ht.2.trans_le A.two_mul_le)
  · exact H.height_of_notMem y h1

/-- What the function does not put into `M` is in the product piece. -/
theorem exists_slab (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅) {y : S.Y}
    (hy : κ y < 1) (hr : (F y).re ≤ Real.cos r) :
    ∃ q ∈ d.punctured, ∃ θ ∈ Ioo 0 π, S.jW (B.jB (q, θ)) = y := by
  rcases A.exists_lift_or_notMem hy with ⟨x, hx, m, rfl⟩ | h1
  swap
  · rcases S.cover y with ⟨w, rfl⟩ | ⟨x, rfl⟩
    · rcases B.cover w with ⟨m, hm, rfl⟩ | ⟨q, hq, rfl⟩
      · exact absurd ⟨m, hm, rfl⟩ h1
      · exact ⟨q.1, hq.1, q.2, hq.2, rfl⟩
    · rw [(H.eq_one_iff _).2 ((turn_eq_one_iff S).2 ⟨x, rfl⟩), Complex.one_re] at hr
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl A.mem_Ioo.2.le A.mem_Ioo.1
      rw [Real.cos_zero] at this
      exact absurd hr this.not_ge
  have hm : (m : M) ∉ γ.surfaceR := fun hm =>
    (A.lt_re x ⟨hx.1, hx.2.le⟩ m hm).not_ge hr
  rcases Seam.point_cases hT (m : M) with hi | hp | hp | ⟨i, z, t, ht, e⟩
  · exact absurd rfl (((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hi m.2)
  · exact absurd (Or.inl hp) hm
  · exact absurd (Or.inr hp) hm
  obtain rfl : γ.collarToBoundary i (z, t) = m := Subtype.ext e
  obtain ⟨⟨ρ, θ⟩, hv⟩ : ∃ v, v = ellipticInv (x, t) := ⟨_, rfl⟩
  have h2 := elliptic_ellipticInv hx.1.le t
  have h3 := ellipticInv_mem (x, t)
  rw [← hv] at h2 h3
  obtain ⟨h4, h5⟩ : Real.sinh ρ * Real.sin θ = x ∧ Real.cosh ρ * Real.cos θ = t := Prod.mk.inj h2
  have h6 : 0 < Real.sinh ρ * Real.sin θ := h4 ▸ hx.1
  have h7 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc h3.2
  have h8 : 0 < Real.sinh ρ := pos_of_mul_pos_left h6 h7
  have h9 : 0 < Real.sin θ := (pos_iff_pos_of_mul_pos h6).1 h8
  have hθ : θ ∈ Ioo 0 π := ⟨h3.2.1.lt_of_ne fun (e : 0 = θ) => h9.ne' (by rw [← e, Real.sin_zero]),
    h3.2.2.lt_of_ne fun (e : θ = π) => h9.ne' (by rw [e, Real.sin_pi])⟩
  have hρ : ρ < 1 / 2 := by
    by_contra! h10
    have h11 : 1 / 2 ≤ Real.sinh ρ := h10.trans (Real.self_le_sinh_iff.2
        (le_trans (by norm_num) h10))
    have h12 := Real.cosh_sq ρ
    have h13 := Real.sin_sq_add_cos_sq θ
    have h14 : Real.sinh ρ * Real.sin θ < 1 / 8 := by linarith [hx.2, A.le]
    have h15 : Real.sin θ < 1 / 4 := by nlinarith
    have h16 : (Real.cosh ρ * Real.cos θ) ^ 2 < 1 := by
      rw [h5]
      nlinarith [ht.1, ht.2]
    rw [mul_pow, h12] at h16
    nlinarith [sq_nonneg (Real.sinh ρ - 1 / 2), mul_self_nonneg (Real.cos θ)]
  refine ⟨d.band i (z, ρ), d.band_mem_punctured i hρ, θ, hθ, ?_⟩
  rw [← jA_lift_eq_jB B i z ⟨Real.sinh_pos_iff.1 h8, hρ⟩ hθ, h4, h5]

/-- The function becomes `1` inside the product piece, wherever that is not next to the surface. -/
theorem lt_sinh_mul_sin (A : IsShell S F δ r η κ) (H : IsSide S k F δ) {q : Surface.standard g}
    (hq : q ∈ d.body) (i : Fin γ.numAnnuli) {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hr : (F (S.jW (B.jB (q, θ)))).re ≤ Real.cos r) :
    2 * η < Real.sinh (1 / 2) * Real.sin θ := by
  obtain ⟨c, -, hc⟩ := H.exists_map_eq
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hρ : (2 / 5 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ Real.sinh (1 / 2) := Real.self_le_sinh_iff.2 (by norm_num)
  by_contra! h0
  have h2 : Real.sinh (2 / 5) * Real.sin θ < 2 * η :=
    (mul_lt_mul_of_pos_right (Real.sinh_lt_sinh.2 hρ.2) hs).trans_le h0
  have h3 : (γ.collarToBoundary i (1, Real.cosh (2 / 5) * Real.cos θ) : M) ∉ γ.surfaceR := by
    intro h3
    have h4 := A.lt_re _ ⟨elliptic_fst_pos hρ.1 hθ, h2.le⟩ _ h3
    have h5 := (H.height_lift _ (elliptic_fst_pos hρ.1 hθ)
      (γ.collarToBoundary i (1, Real.cosh (2 / 5) * Real.cos θ))).2 (h2.trans_le A.two_mul_le)
    change k (S.jW (B.jA (K.lift (Real.sinh (2 / 5) * Real.sin θ, _)))) < 0 at h5
    change _ < (F (S.jW (B.jA (K.lift (Real.sinh (2 / 5) * Real.sin θ, _))))).re at h4
    rw [jA_lift_eq_jB B i 1 hρ hθ] at h4 h5
    rw [hc _ (d.band_mem_punctured i hρ.2) θ hθ h5, ← hc _ (d.body_subset_punctured hq) θ hθ
      (A.neg_of_lt_one H (by rw [A.apply_body hq hθ]; norm_num))] at h4
    exact h4.not_ge hr
  have h4 : |Real.cosh (2 / 5) * Real.cos θ| < 1 := abs_lt.2
    ⟨not_le.1 fun h4 => h3 (.inr ((γ.mem_rMinus_iff i (1, _)).2 h4)),
      not_le.1 fun h4 => h3 (.inl ((γ.mem_rPlus_iff i (1, _)).2 h4))⟩
  have h5 := Real.cosh_sq (2 / 5)
  have h6 : (2 / 5 : ℝ) ≤ Real.sinh (2 / 5) := Real.self_le_sinh_iff.2 (by norm_num)
  have h7 := (sq_lt_one_iff_abs_lt_one _).2 h4
  have h8 : Real.sin θ ≤ 1 / 4 := by nlinarith [A.le]
  have h9 : 4 / 25 ≤ Real.sinh (2 / 5) ^ 2 := by nlinarith
  rw [mul_pow, h5] at h7
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg (sub_nonneg.2 h9) (sq_nonneg (Real.cos θ))]

/-- Where the function is not constant, the product piece is near a rim. -/
theorem exists_band (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅) {y : S.Y}
    (hy : κ y ∈ Ioo (-1) 1) (hr : (F y).re ≤ Real.cos r) : ∃ (i : Fin γ.numAnnuli) (z : Circle),
      ∃ ρ ∈ Ioo (0 : ℝ) (1 / 2), ∃ θ ∈ Ioo 0 π, S.jW (B.jB (d.band i (z, ρ), θ)) = y := by
  obtain ⟨q, hq, θ, hθ, rfl⟩ := A.exists_slab H hT hy.2 hr
  rcases d.mem_body_or_band hq with h1 | ⟨i, ⟨z, ρ⟩, hρ, rfl⟩
  · exact absurd (A.apply_body h1 hθ) hy.1.ne'
  · exact ⟨i, z, ρ, hρ, θ, hθ, rfl⟩

/-- **The function and the map to the circle are independent** where they are not constant. -/
theorem exists_rates (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅) {y : S.Y}
    (hy : κ y ∈ Ioo (-1) 1) (hr : (F y).re ≤ Real.cos r) (a b : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) F y = a ∧ rateAlong (fun _ => v) κ y = b := by
  obtain ⟨i, z, ρ, hρ, θ, hθ, rfl⟩ := A.exists_band H hT hy hr
  obtain ⟨c, -, hc⟩ := H.exists_map_eq
  let u : ℝ → S.Y := fun t => S.jW (B.jB (d.band i (z, ρ + t), θ))
  have hρt : ∀ᶠ t : ℝ in 𝓝 0, ρ + t ∈ Ioo (0 : ℝ) (1 / 2) :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show ρ + id 0 ∈ Ioo (0 : ℝ) (1 / 2) by rwa [id, add_zero]))
  have hu : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ u 0 := by
    refine (S.isLocalDiffeomorph_jW _).contMDiffAt.comp _
      ((B.isLocalDiffeomorphAt_jB (d.band i (z, ρ), θ)
        ⟨d.band_mem_punctured i hρ.2, hθ⟩).contMDiffAt.comp_of_eq ?_ (by rw [add_zero]))
    refine ContMDiffAt.prodMk ?_ contMDiffAt_const
    exact (d.isLocalDiffeomorphAt_band i (p := (z, ρ)) hρ.2).contMDiffAt.comp_of_eq
      (contMDiffAt_const.prodMk (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
      (by simp)
  have hu0 : u 0 = S.jW (B.jB (d.band i (z, ρ), θ)) := by simp only [u, add_zero]
  obtain ⟨v, hv, hv'⟩ := exists_velocity (hu.mdifferentiableAt (by simp))
  rw [← hu0] at hy ⊢
  have hκ : ∀ᶠ t in 𝓝 0, κ (u t) < 1 :=
    (A.contMDiff.continuous.continuousAt.comp hu.continuousAt).eventually_lt_const hy.2
  have h1 : turnRate (fun _ => v) F (u 0) = 0 := by
    refine hv (H.contMDiff.mdifferentiableAt (by simp)) (H.norm_eq_one _) ?_
    filter_upwards [hρt, hκ] with t ht ht'
    rw [hc _ (d.band_mem_punctured i ht.2) θ hθ (A.neg_of_lt_one H ht'), hu0,
      hc _ (d.band_mem_punctured i hρ.2) θ hθ (A.neg_of_lt_one H (hu0 ▸ hy.2))]
    simp
  obtain ⟨L, hL, h2⟩ : ∃ L > 0, rateAlong (fun _ => v) κ (u 0) = L := by
    obtain ⟨D, -, hD, hD'⟩ := hasDerivAt_sideLevel (Real.sinh ρ * Real.sin θ / η)
    have h3 : 0 < D := hD' (by
      rw [← A.apply_band i z hρ hθ, ← hu0]
      exact hy)
    have h4 := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have h5 := A.pos
    refine ⟨D * (Real.cosh ρ * Real.sin θ / η), by positivity,
      hv' (A.contMDiff.mdifferentiableAt (by simp)) ?_⟩
    have h6 : HasDerivAt (fun t => Real.sinh (ρ + t) * Real.sin θ / η)
        (Real.cosh ρ * Real.sin θ / η) 0 := by
      have h7 : HasDerivAt (fun t => ρ + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add ρ
      simpa using ((h7.sinh).mul_const (Real.sin θ)).div_const η
    refine (HasDerivAt.comp (h₂ := sideLevel) 0 (by simpa using hD) h6).congr_of_eventuallyEq ?_
    filter_upwards [hρt] with t ht
    exact A.apply_band i z ht hθ
  obtain ⟨w, hw, -⟩ := H.exists_turn _ (A.neg_of_lt_one H hy.2).le
  obtain ⟨x, hx1⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => x) F (u 0) = a := by
    refine ⟨v + (a / turnRate (fun _ => w) F (u 0)) • w, ?_⟩
    rw [Canon.Sutured.turnRate_add_smul (fun _ => v) (fun _ => w) (fun _ => _), h1, zero_add,
      div_mul_cancel₀ _ hw.ne']
  refine ⟨x + ((b - rateAlong (fun _ => x) κ (u 0)) / L) • v, ?_, ?_⟩
  · rw [Canon.Sutured.turnRate_add_smul (fun _ => x) (fun _ => v) (fun _ => _), h1, mul_zero,
      add_zero, hx1]
  · rw [Canon.Sutured.rateAlong_add_smul_right (fun _ => x) (fun _ => v) (fun _ => _), h2,
      div_mul_cancel₀ _ hL.ne', add_sub_cancel]

end IsShell

end FurtherProofs.MonopoleKnot.Sides
