/-
A height function of a four-manifold over a cell of dimension three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelTube
import Canon.Lemmas.Manifold.OddFunction
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Height functions over a cell

Let a map to a closed four-manifold be standard over the outer part of a cell of dimension three.
The normal coordinate of the cell is, after a small change over the inner part, a smooth function
with regular zeros.  Its zeros form a closed three-manifold, which has a collar.

## Main results

* `HandleCalculus.Gompf.exists_height`: the height function.
* `HandleCalculus.Gompf.exists_zeroCollar`: the zeros of a function and their collar.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour exists_levelCollar_of_regular)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)} {φ : CellModel 3 1 → N.carrier}

/-- The part of the model between two cylinders. -/
private def shell (a b c : ℝ) : Set (CellModel 3 1) := {p | a ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ b ∧ ‖p.2‖ ≤ c}

/-- The open part between two cylinders. -/
private def openShell (a b c : ℝ) : Set (CellModel 3 1) :=
  {p | a < ‖p.1‖ ∧ ‖p.1‖ < b ∧ ‖p.2‖ < c}

/-- The points over a shell form a closed set. -/
private theorem isClosed_shell (hφ : IsCellTube N φ) (a b c : ℝ) :
    IsClosed (f ⁻¹' (φ '' shell a b c)) := by
  refine (IsCompact.isClosed ?_).preimage f.continuous
  refine IsCompact.image ?_ hφ.isLocalDiffeomorph.contMDiff.continuous
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) b).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) c)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const))) fun p hp => ?_
  exact ⟨mem_closedBall_zero_iff.2 hp.2.1, mem_closedBall_zero_iff.2 hp.2.2⟩

/-- The points over an open shell form an open set. -/
private theorem isOpen_openShell (hφ : IsCellTube N φ) (a b c : ℝ) :
    IsOpen (f ⁻¹' (φ '' openShell a b c)) :=
  (hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
    ((isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)))).preimage f.continuous

/-- The normal coordinate, extended to a continuous function. -/
private theorem exists_normal (hφ : IsCellTube N φ) :
    ∃ s : C(N.carrier, ℝ), (∀ q, |s q| ≤ 2) ∧ ∀ p, ‖p.1‖ ≤ 5 → ‖p.2‖ ≤ 2 → s (φ p) = p.2 0 := by
  have hC : IsClosed (φ '' (closedBall 0 5 ×ˢ closedBall 0 2)) :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed
  obtain ⟨s, hs, he⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    (s := φ '' (closedBall 0 5 ×ˢ closedBall 0 2)) (t := Icc (-2) 2)
    ⟨fun q => (invFun φ q).2 0, continuousOn_iff_continuous_domRestrict.1 <|
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn (hφ.continuousOn_invFun.mono (image_subset_range _ _)))⟩
    (by
      rintro ⟨_, p, hp, rfl⟩
      refine abs_le.1 ?_
      show |(invFun φ (φ p)).2 0| ≤ 2
      rw [leftInverse_invFun hφ.injective p]
      exact (by simpa using PiLp.norm_apply_le p.2 0 : |p.2 0| ≤ ‖p.2‖).trans
        (mem_closedBall_zero_iff.1 hp.2)) ⟨0, by norm_num⟩ hC
  refine ⟨s, fun q => abs_le.2 (hs q), fun p h1 h2 => ?_⟩
  have h := DFunLike.congr_fun he ⟨φ p, p, ⟨mem_closedBall_zero_iff.2 h1,
    mem_closedBall_zero_iff.2 h2⟩, rfl⟩
  refine Eq.trans h ?_
  show (invFun φ (φ p)).2 0 = _
  rw [leftInverse_invFun hφ.injective p]

/-- The normal coordinate is regular where the map is a local diffeomorphism. -/
private theorem regular_normal (hφ : IsCellTube N φ) {y : M.carrier}
    (hy : f y ∈ range φ) (hd : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (fun z => (invFun φ (f z)).2 0) y ∧
      mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun z => (invFun φ (f z)).2 0) y ≠ 0 := by
  obtain ⟨p, hp⟩ := hy
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ (invFun φ ∘ f) y :=
    hd.comp _ _ (hp ▸ hφ.isLocalDiffeomorphAt_invFun p)
  let π : CellModel 3 1 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ _ _)
  have hπ : HasMFDerivAt ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℝ) (fun q : CellModel 3 1 => q.2 0)
      ((invFun φ ∘ f) y) π := by
    refine HasMFDerivAt.comp (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) _
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasMFDerivAt (hasMFDerivAt_snd _)
  refine ⟨ContMDiffAt.comp (g := fun q : CellModel 3 1 => q.2 0) y
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp contMDiff_snd) _)
    h1.contMDiffAt, fun h0 => ?_⟩
  have h2 := hπ.comp y (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨v, hv⟩ := (h1.mfderivToContinuousLinearEquiv (by simp)).surjective
    ((0, EuclideanSpace.single 0 1) : CellModel 3 1)
  have h3 := DFunLike.congr_fun (h2.mfderiv.symm.trans h0) v
  have h4 : π (mfderiv (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) (invFun φ ∘ f) y v) = 0 := h3
  rw [show mfderiv (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) (invFun φ ∘ f) y v =
    ((0, EuclideanSpace.single 0 1) : CellModel 3 1) from hv] at h4
  simp [π] at h4

/-- **A height over a cell.**  If a map is standard over a thick tube about the outer part of a
cell, some smooth function has regular zeros, differs little from the normal coordinate near the
closed ball of radius three, and is equal to it over the outer part. -/
theorem exists_height (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 5 ∧ ‖p.2‖ ≤ 2})) :
    ∃ g : M.carrier → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, |g y| < 3) ∧
      (∀ y, g y = 0 → mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g y ≠ 0) ∧
      ∀ y p, f y = φ p → ‖p.1‖ ≤ 3 → ‖p.2‖ ≤ 1 →
        |g y - p.2 0| < 1 / 2 ∧ (4 / 3 ≤ ‖p.1‖ → g y = p.2 0) := by
  obtain ⟨s, hs2, hsφ⟩ := exists_normal hφ
  have hmono : ∀ {a b c a' b' c' : ℝ}, a ≤ a' → b' ≤ b → c' ≤ c →
      f ⁻¹' (φ '' openShell a' b' c') ⊆ f ⁻¹' (φ '' shell a b c) := fun ha hb hc =>
    preimage_mono (image_mono fun p hp =>
      ⟨ha.trans hp.1.le, hp.2.1.le.trans hb, hp.2.2.le.trans hc⟩)
  have hlt : ∀ {a b c a' b' c' : ℝ}, a < a' → b' < b → c' < c →
      f ⁻¹' (φ '' shell a' b' c') ⊆ f ⁻¹' (φ '' openShell a b c) := fun ha hb hc =>
    preimage_mono (image_mono fun p hp =>
      ⟨ha.trans_le hp.1, hp.2.1.trans_lt hb, hp.2.2.trans_lt hc⟩)
  -- the normal coordinate near the points over the shell
  have hreg : ∀ y ∈ f ⁻¹' (φ '' openShell 1 5 2), ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (s ∘ f) y ∧
      mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) (s ∘ f) y ≠ 0 := fun y hy => by
    have h1 : (s ∘ f) =ᶠ[𝓝 y] fun z => (invFun φ (f z)).2 0 := by
      filter_upwards [(isOpen_openShell hφ 1 5 2).mem_nhds hy] with z ⟨p, hp, hz⟩
      rw [comp_apply, ← hz, hsφ p hp.2.1.le hp.2.2.le, leftInverse_invFun hφ.injective p]
    obtain ⟨p, hp, hy⟩ := hy
    obtain ⟨h2, h3⟩ := regular_normal hφ (hy ▸ mem_range_self p)
      (hs.isLocalDiffeomorphAt ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, hy⟩)
    exact ⟨h2.congr_of_eventuallyEq h1, by rwa [h1.mfderiv_eq]⟩
  -- a smooth function near it
  have hS : f ⁻¹' (φ '' openShell 1 5 2) ∈ 𝓝ˢ (f ⁻¹' (φ '' shell (6 / 5) 4 (3 / 2))) :=
    (isOpen_openShell hφ 1 5 2).mem_nhdsSet.2 (hlt (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨g₀, hg₀, hg₀S, -⟩ := (s.continuous.comp f.continuous).exists_contMDiff_approx_and_eqOn
    (𝓡∂ 4) (⊤ : ℕ∞) (continuous_const (y := (1 / 4 : ℝ))) (fun _ => by norm_num)
    (isClosed_shell hφ (6 / 5) 4 (3 / 2)) hS fun y hy => (hreg y hy).1.contMDiffWithinAt
  have hg₀' : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g₀ := g₀.contMDiff
  -- a cut-off function
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡∂ 4)
    (isClosed_shell (f := f) hφ (4 / 3) 3 1)
    (isOpen_openShell hφ (5 / 4) (7 / 2) (5 / 4)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (hlt (by norm_num) (by norm_num) (by norm_num)))
  have hχ' : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  obtain ⟨U, hU, hUc, hU1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hF : ∀ y : M.carrier, (𝓡∂ 4).IsInteriorPoint y := fun _ =>
    BoundarylessManifold.isInteriorPoint
  -- a small multiple of it makes the zeros regular
  obtain ⟨η, hη, hstab⟩ := Manifold.exists_pos_forall_abs_lt_regular_of_isCompact hF hg₀' hχ'
    (isClosed_shell (f := f) hφ (5 / 4) (7 / 2) (5 / 4)).isCompact fun y hy _ => by
      have hy' := hlt (a := 6 / 5) (b := 4) (c := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
        hy
      have he : g₀ =ᶠ[𝓝 y] s ∘ f := eventually_of_mem
        ((isOpen_openShell hφ (6 / 5) 4 (3 / 2)).mem_nhds hy') fun z hz =>
          hg₀S (hmono le_rfl le_rfl le_rfl hz)
      rw [he.mfderiv_eq]
      exact (hreg y (hlt (by norm_num) (by norm_num) (by norm_num) hy)).2
  have hm : 0 < min (1 / 4) η := lt_min (by norm_num) hη
  obtain ⟨v, hv, hvreg⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero hF hg₀'
    (neg_lt_zero.2 hm)
  have hv' : |-v| < min (1 / 4) η := by
    rw [abs_neg, abs_lt]
    exact ⟨hv.1, hv.2.trans hm⟩
  have hd : ∀ y, |g₀ y + -v * χ y - s (f y)| < 1 / 2 := fun y => by
    have h1 : |g₀ y - s (f y)| < 1 / 4 := hg₀ y
    have h2 : |-v * χ y| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (hχ y).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ y).2).trans (hv'.le.trans (min_le_left _ _))
    rw [show g₀ y + -v * χ y - s (f y) = (g₀ y - s (f y)) + -v * χ y by ring]
    exact (abs_add_le _ _).trans_lt (by linarith)
  refine ⟨fun y => g₀ y + -v * χ y, hg₀'.add (contMDiff_const.mul hχ'), fun y => ?_,
    fun y hy => ?_, fun y p hp h3 h1 => ⟨?_, fun h4 => ?_⟩⟩
  · have := abs_sub_abs_le_abs_sub (g₀ y + -v * χ y) (s (f y))
    linarith [hd y, hs2 (f y)]
  · by_cases hyQ : y ∈ f ⁻¹' (φ '' shell (5 / 4) (7 / 2) (5 / 4))
    · exact hstab (-v) (hv'.trans_le (min_le_right _ _)) y hyQ hy
    · exact Manifold.mfderiv_add_mul_ne_zero_of_plateau hg₀' hU hU1
        (fun x hx => hvreg x (by rw [hx, neg_neg]))
        (hUc fun h => hyQ (hmono le_rfl le_rfl le_rfl h)) (hF y) hy
  · rw [← hsφ p (by linarith) (by linarith), ← hp]
    exact hd y
  · have hy : ∀ {a b c : ℝ}, a ≤ 4 / 3 → 3 ≤ b → 1 ≤ c → y ∈ f ⁻¹' (φ '' shell a b c) :=
      fun ha hb hc => ⟨p, ⟨ha.trans h4, h3.trans hb, h1.trans hc⟩, hp.symm⟩
    show g₀ y + -v * χ y = _
    rw [hχ0.self_of_nhdsSet y (hy le_rfl le_rfl le_rfl), mul_zero, add_zero,
      show g₀ y = s (f y) from hg₀S (hy (by norm_num) (by norm_num) (by norm_num)), hp,
      hsφ p (by linarith) (by linarith)]

/-- **The zero set of a function** with regular zeros is a closed oriented manifold with a positive
collar on which the function is the height. -/
theorem exists_zeroCollar {g : M.carrier → ℝ} (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g)
    (hg3 : ∀ y, |g y| < 3) (h0 : ∀ y, g y = 0 → mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g y ≠ 0) :
    ∃ (δ : ℝ) (P : BordismB.ClosedOrientedManifold 3) (c : ℝ × P.carrier → M.carrier), 0 < δ ∧
      (∀ p : ℝ × P.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p ∧
        (Manifold.lineOrientation.prod P.orientation).PreservesAt M.orientation c p ∧
        g (c p) = p.1) ∧
      InjOn c {p | |p.1| < δ} ∧ ∀ y, |g y| < δ → ∃ x, c (g y, x) = y := by
  have hexp : ∀ y t, |t| < 1 → Circle.exp (g y) = Circle.exp t → g y = t := fun y t ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 := abs_lt.1 (hg3 y)
    have h2 := abs_lt.1 ht
    have hpi := Real.pi_gt_three
    have h3 : m < 1 := by
      by_contra! h3
      have : (1 : ℝ) ≤ m := by exact_mod_cast h3
      nlinarith
    have h4 : -1 < m := by
      by_contra! h4
      have : (m : ℝ) ≤ -1 := by exact_mod_cast h4
      nlinarith
    obtain rfl : m = 0 := by omega
    simpa using hm
  obtain ⟨δ, P, c, hδ, hδ1, hc, hi, hs⟩ := exists_levelCollar_of_regular (θ₀ := 1)
    (contMDiff_circleExp.comp hg) fun y hy => by
      have hy0 : g y = 0 := hexp y 0 (by simp) (by simpa using hy)
      have h1 : (fun y => ((Circle.exp ∘ g) y : ℂ).im) = Real.sin ∘ g := funext fun y => by
        simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rw [h1, mfderiv_comp y (Real.contDiff_sin.contMDiff.mdifferentiableAt (n := 1) (by simp))
        (hg.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
        (Real.hasDerivAt_sin _).hasFDerivAt.fderiv, hy0, Real.cos_zero]
      intro h
      refine h0 y hy0 (ContinuousLinearMap.ext fun v => ?_)
      exact (mul_one (M := ℝ) _).symm.trans (DFunLike.congr_fun h v)
  refine ⟨δ, P, c, hδ, fun p hp => ⟨(hc p hp).1, (hc p hp).2.1, ?_⟩, hi, fun y hy => ?_⟩
  · exact hexp _ _ (hp.trans hδ1) (by simpa using (hc p hp).2.2)
  · exact hs y (g y) hy (by simp)

end HandleCalculus.Gompf
