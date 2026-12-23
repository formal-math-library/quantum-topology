/-
A crossing bent along the circle it crosses.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Pole
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Strip
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Periodic
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Banded

/-!
# A bent crossing

The tube which crosses a circle in a strip is moved to the far side through the strip, lifted a
little along the circle while it passes.  So it can pass off any given point of the circle, and a
crossing over a circle through infinity keeps the diagram read up to isotopy.

## Main definitions

* `HandleCalculus.bendMap`: the moving piece in the coordinates of the strip.
* `HandleCalculus.bentFamily`: the tubes with this piece put in.

## Main results

* `HandleCalculus.isCores_bentFamily`, `HandleCalculus.areReadRelated_of_poleCrossing`
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- The crossing piece at the time `u`, lifted by at most `δ` while it passes. -/
def bendMap (δ u : ℝ) (q : ℝ × ℂ) : Model :=
  ((16 * q.1, -3 + smoothTransition u * (slideGraph (16 * q.1) + 3) +
      (squeezeMix 0 (1 / 4) q.2).re / 8),
    δ * (smoothTransition u * (1 - smoothTransition u)) * bump (16 * q.1) +
      (squeezeMix 0 (1 / 4) q.2).im / 8)

/-- The quarter squeeze is smooth. -/
theorem contDiff_quarterSqueeze : ContDiff ℝ ∞ (squeezeMix 0 (1 / 4)) :=
  contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 / 4 : ℝ)))).prodMk contDiff_id)

/-- The quarter squeeze lands in the unit disc. -/
theorem norm_quarterSqueeze_le (w : ℂ) : ‖squeezeMix 0 (1 / 4) w‖ ≤ 1 :=
  (norm_squeezeMix_zero_lt (by norm_num) w).le.trans (by norm_num)

/-- The moving piece is smooth in all variables. -/
theorem contDiff_bendMap (δ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => bendMap δ q.1 q.2 := by
  have h16 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => 16 * q.2.1 := by fun_prop
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hv : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => squeezeMix 0 (1 / 4) q.2.2 :=
    contDiff_quarterSqueeze.comp (contDiff_snd.comp contDiff_snd)
  exact (h16.prodMk ((contDiff_const.add (hs.mul ((contDiff_slideGraph.comp h16).add
    contDiff_const))).add ((Complex.reCLM.contDiff.comp hv).div_const 8))).prodMk
    (((contDiff_const.mul (hs.mul (contDiff_const.sub hs))).mul (contDiff_bump.comp h16)).add
      ((Complex.imCLM.contDiff.comp hv).div_const 8))

/-- Far from the middle the piece is the line. -/
theorem bendMap_of_large (δ u : ℝ) {X : ℝ} (h : 4 ≤ |X|) (w : ℂ) :
    bendMap δ u (X / 16, w) =
      ((X, -3 + (squeezeMix 0 (1 / 4) w).re / 8), (squeezeMix 0 (1 / 4) w).im / 8) := by
  simp only [bendMap, mul_div_cancel₀ X (show (16 : ℝ) ≠ 0 by norm_num)]
  rw [slideGraph_of_large (by nlinarith [sq_abs X]), bump_eq_zero (by linarith)]
  norm_num

/-- At the time `0` the piece is the line. -/
theorem bendMap_zero (δ X : ℝ) (w : ℂ) : bendMap δ 0 (X / 16, w) =
    ((X, -3 + (squeezeMix 0 (1 / 4) w).re / 8), (squeezeMix 0 (1 / 4) w).im / 8) := by
  simp [bendMap, smoothTransition.zero, mul_div_cancel₀ X (show (16 : ℝ) ≠ 0 by norm_num)]

/-- At the time `1` the piece is the graph. -/
theorem bendMap_one (δ X : ℝ) (w : ℂ) : bendMap δ 1 (X / 16, w) =
    ((X, slideGraph X + (squeezeMix 0 (1 / 4) w).re / 8), (squeezeMix 0 (1 / 4) w).im / 8) := by
  simp [bendMap, smoothTransition.one, mul_div_cancel₀ X (show (16 : ℝ) ≠ 0 by norm_num)]

variable {δ : ℝ}

/-- The middle line of the piece runs in the box. -/
theorem bendMap_mem_stripCube (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (u : ℝ) {X : ℝ} (hX : |X| < 8) :
    bendMap δ u (X / 16, 0) ∈ stripCube := by
  have hs0 := smoothTransition.nonneg u
  have hs1 := smoothTransition.le_one u
  obtain ⟨a1, a2⟩ := slideGraph_mem X
  obtain ⟨b0, b1⟩ := bump_mem_Icc X
  simp only [bendMap, mul_div_cancel₀ X (show (16 : ℝ) ≠ 0 by norm_num)]
  refine ⟨hX, ?_, ?_⟩
  · simp only [squeezeMix, smul_zero, Complex.zero_re, zero_div, add_zero]
    rw [abs_lt]
    constructor <;> nlinarith
  · simp only [squeezeMix, smul_zero, Complex.zero_im, zero_div, add_zero]
    have h2 : 0 ≤ smoothTransition u * (1 - smoothTransition u) := mul_nonneg hs0 (by linarith)
    have h3 : smoothTransition u * (1 - smoothTransition u) ≤ 1 := by nlinarith
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0 h2) b0)]
    calc δ * _ * bump X ≤ 1 / 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul h1 h3 h2 (by norm_num)) b1 b0 (by norm_num)
      _ < 1 := by norm_num

/-- Where the middle line meets the circle it is lifted by a positive share of `δ`. -/
theorem exists_bendMap_of_axis (u t : ℝ) (h : (bendMap δ u (t, 0)).1 = (0, 0)) :
    ∃ s ∈ Ioc (0 : ℝ) 1, (bendMap δ u (t, 0)).2 = δ * s := by
  simp only [bendMap, squeezeMix, smul_zero, Complex.zero_re, Complex.zero_im, zero_div, add_zero,
    Prod.mk.injEq] at h ⊢
  obtain ⟨ht, hg⟩ := h
  rw [ht] at hg ⊢
  have hs0 := smoothTransition.nonneg u
  have hs1 := smoothTransition.le_one u
  have hne0 : smoothTransition u ≠ 0 := fun e => by rw [e] at hg; norm_num at hg
  have hne1 : smoothTransition u ≠ 1 := fun e => by
    rw [e] at hg
    have := profile_slideGraph.one_lt 0
    rw [show slideGraph 0 = 0 by linarith] at this
    norm_num at this
  have hlt0 : 0 < smoothTransition u := lt_of_le_of_ne hs0 (Ne.symm hne0)
  have hlt1 : smoothTransition u < 1 := lt_of_le_of_ne hs1 hne1
  exact ⟨_, ⟨mul_pos hlt0 (sub_pos.2 hlt1), by nlinarith⟩, by
    rw [bump_eq_one (show |(0 : ℝ)| ≤ 1 by simp), mul_one]⟩

/-- Along its middle line the piece is immersed. -/
theorem injective_fderiv_bendMap (u t : ℝ) : Injective (fderiv ℝ (bendMap δ u) (t, 0)) := by
  have hnear : bendMap δ u =ᶠ[𝓝 (t, (0 : ℂ))] fun q : ℝ × ℂ => ((16 * q.1,
      -3 + smoothTransition u * (slideGraph (16 * q.1) + 3) + q.2.re * (1 / 32)),
      δ * (smoothTransition u * (1 - smoothTransition u)) * bump (16 * q.1) +
        q.2.im * (1 / 32)) := by
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show ‖(0 : ℂ)‖ < 1 by simp)] with q hq
    simp only [bendMap, squeezeMix_zero, squeeze_of_norm_le hq.le, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring_nf
  set gr : ℝ → ℝ := fun X => -3 + smoothTransition u * (slideGraph X + 3)
  set ht : ℝ → ℝ := fun X => δ * (smoothTransition u * (1 - smoothTransition u)) * bump X
  have hgd : Differentiable ℝ gr := ((contDiff_const.add (contDiff_const.mul
    (contDiff_slideGraph.add contDiff_const))) : ContDiff ℝ ∞ gr).differentiable (by simp)
  have hhd : Differentiable ℝ ht := ((contDiff_const.mul contDiff_bump) :
    ContDiff ℝ ∞ ht).differentiable (by simp)
  have hA : HasFDerivAt (fun q : ℝ × ℂ => 16 * q.1) ((16 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ)
      (t, (0 : ℂ)) := hasFDerivAt_fst.const_mul _
  have hd := (hA.prodMk (((hgd _).hasDerivAt.comp_hasFDerivAt _ hA).add
    ((Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_snd).mul_const (1 / 32 : ℝ)))).prodMk
      (((hhd _).hasDerivAt.comp_hasFDerivAt _ hA).add
        ((Complex.imCLM.hasFDerivAt.comp _ hasFDerivAt_snd).mul_const (1 / 32 : ℝ)))
  rw [(hd.congr_of_eventuallyEq hnear).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  simp [Prod.ext_iff] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  simp only [h1, mul_zero, zero_add] at h2 h3
  refine Prod.ext h1 (Complex.ext ?_ ?_) <;> simp_all

variable {Y : ClosedOrientedManifold 3} {m k : ℕ} {T T' : Fin m → ℝ × ℂ → Y.carrier}
  {γ : Fin k → ℝ × ℂ → Y.carrier} {a : Fin k} {θ₀ ε : ℝ} {c : ℂ} {j₀ : ℂ → ℂ} {i : Fin m}

/-- A map is bijective on tangent spaces where it is the box of a crossing after a piece of the
moving tube. -/
theorem bijective_mfderiv_bend (hγ : IsTubes γ) (hc : c ≠ 0) (hε : ε ≠ 0)
    (hj₀ : j₀ = id ∨ j₀ = starRingEnd ℂ) {K : ℝ × ℂ → Y.carrier} {u x p : ℝ}
    (h : K =ᶠ[𝓝 (x, (0 : ℂ))]
      fun q => stripModel (γ a) θ₀ ε c j₀ (bendMap δ u (q.1 - p, q.2))) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) K (x, 0)) := by
  set f : ℝ × ℂ → Model := fun q => bendMap δ u (q.1 - p, q.2)
  have hb : DifferentiableAt ℝ (bendMap δ u) (x - p, 0) :=
    (((contDiff_bendMap δ).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  have hsub : HasFDerivAt (fun q : ℝ × ℂ => (q.1 - p, q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (x, 0) :=
    ((hasFDerivAt_fst.sub_const p).prodMk hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
  have hd : HasFDerivAt f (fderiv ℝ (bendMap δ u) (x - p, 0)) (x, 0) := by
    exact (hb.hasFDerivAt.comp (x, (0 : ℂ)) hsub).congr_fderiv (ContinuousLinearMap.comp_id _)
  set S : Model → Y.carrier := stripModel (γ a) θ₀ ε c j₀
  have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S ∘ f) (x, 0)) := by
    rw [mfderiv_comp _ ((contMDiff_stripModel hγ hc hε hj₀ a).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    exact (injective_mfderiv_stripModel hγ hc hε hj₀ a _).comp (injective_fderiv_bendMap u _)
  rw [(show K =ᶠ[𝓝 (x, (0 : ℂ))] S ∘ f from h).mfderiv_eq, ← modelWithCornersSelf_prod,
    chartedSpaceSelf_prod]
  let D : ℝ × ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S ∘ f) (x, 0)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, Complex.finrank_real_complex]) (f := D.toLinearMap)).1 hi⟩

/-- Every parameter lies in the window about a multiple of the period or far from all of them. -/
theorem exists_window_or_far (x : ℝ) :
    (∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π)) ∨
      ∀ n : ℤ, 8 / 16 ≤ |x - n * (2 * π)| := by
  by_cases h : ∃ n : ℤ, |x - n * (2 * π)| < 8 / 16
  · obtain ⟨n, hn⟩ := h
    refine Or.inl ⟨16 * (x - n * (2 * π)), n, ?_, by ring⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  · exact Or.inr fun n => not_lt.1 fun hn => h ⟨n, hn⟩

/-- The tubes with the tube `i` replaced in its window by the moving piece in the box `S`. -/
def bentFamily (S : Model → Y.carrier) (T : Fin m → ℝ × ℂ → Y.carrier) (i : Fin m) (δ u : ℝ)
    (l : Fin m) : ℝ × ℂ → Y.carrier :=
  if l = i then periodize fun q =>
    if |q.1| < 6 / 16 then S (bendMap δ u q) else shrink (1 / 4) T i q
  else shrink (1 / 4) T l

/-- The other tubes are only shrunk. -/
theorem bentFamily_of_ne (S : Model → Y.carrier) (δ u : ℝ) {l : Fin m} (hl : l ≠ i) :
    bentFamily S T i δ u l = shrink (1 / 4) T l :=
  if_neg hl

section Family

variable {S : Model → Y.carrier} (hT : IsTubes T)
  (hlin : ∀ (X : ℝ) w, |X| < 8 → shrink (1 / 4) T i (X / 16, w) =
    S ((X, -3 + (squeezeMix 0 (1 / 4) w).re / 8), (squeezeMix 0 (1 / 4) w).im / 8))

include hlin in
/-- In the window the moved tube is the piece. -/
theorem bentFamily_window (u : ℝ) {X : ℝ} (n : ℤ) (w : ℂ) (hX : |X| < 8) :
    bentFamily S T i δ u i (X / 16 + n * (2 * π), w) = S (bendMap δ u (X / 16, w)) := by
  have hmem : X / 16 ∈ Ioc (-π) π := by
    rw [abs_lt] at hX
    constructor <;> linarith [pi_gt_three]
  rw [bentFamily, if_pos rfl, periodize_eq _ n hmem]
  simp only
  split_ifs with h
  · rfl
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), not_lt,
      div_le_div_iff_of_pos_right (by norm_num)] at h
    rw [hlin X w hX, bendMap_of_large δ u (by linarith)]

include hT hlin in
/-- Away from the window nothing moves. -/
theorem bentFamily_out (u : ℝ) {x : ℝ} (w : ℂ) (hx : ∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|) :
    bentFamily S T i δ u i (x, w) = shrink (1 / 4) T i (x, w) := by
  obtain ⟨t, n, ht', rfl⟩ := exists_eq_add_int x
  have hrep : shrink (1 / 4) T i (t + n * (2 * π), w) = shrink (1 / 4) T i (t, w) :=
    apply_add_int (fun t w => hT.periodic i t w) n t _
  by_cases h : |t| < 6 / 16
  · have h4 := hx n
    rw [add_sub_cancel_right] at h4
    have hX : |16 * t| < 8 ∧ 4 ≤ |16 * t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      constructor <;> linarith
    have e : t = 16 * t / 16 := by ring
    rw [hrep]
    conv_lhs => rw [e, bentFamily_window hlin u n w hX.1]
    conv_rhs => rw [e, hlin _ w hX.1]
    rw [bendMap_of_large δ u hX.2]
  · rw [bentFamily, if_pos rfl, periodize_eq _ n ht']
    simp only [if_neg h]
    exact hrep.symm

include hlin in
/-- Near the window the moved tube is the piece. -/
theorem bentFamily_eventuallyEq_window (u : ℝ) {X : ℝ} (n : ℤ) (w : ℂ) (hX : |X| < 8) :
    (fun q : ℝ × ℝ × ℂ => bentFamily S T i δ q.1 i q.2) =ᶠ[𝓝 (u, X / 16 + n * (2 * π), w)]
      fun q => S (bendMap δ q.1 (q.2.1 - n * (2 * π), q.2.2)) := by
  have hev : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (u, X / 16 + n * (2 * π), w),
      |16 * (q.2.1 - n * (2 * π))| < 8 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      show |16 * (X / 16 + n * (2 * π) - n * (2 * π))| < 8
      rwa [add_sub_cancel_right, mul_div_cancel₀ X (show (16 : ℝ) ≠ 0 by norm_num)])
  filter_upwards [hev] with q hq
  have := bentFamily_window (δ := δ) hlin q.1 n q.2.2 hq
  rwa [mul_div_cancel_left₀ _ (show (16 : ℝ) ≠ 0 by norm_num), sub_add_cancel] at this

include hT hlin in
/-- Far from the window nothing moves nearby. -/
theorem bentFamily_eventuallyEq_out (u : ℝ) {x : ℝ} (w : ℂ)
    (hx : ∀ n : ℤ, 8 / 16 ≤ |x - n * (2 * π)|) :
    (fun q : ℝ × ℝ × ℂ => bentFamily S T i δ q.1 i q.2) =ᶠ[𝓝 (u, x, w)]
      fun q => shrink (1 / 4) T i q.2 := by
  have hev : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (u, x, w), |q.2.1 - x| < 4 / 16 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hev] with q hq
  exact bentFamily_out hT hlin q.1 q.2.2 fun n => by
    linarith [hx n, abs_sub_le x q.2.1 (n * (2 * π)), abs_sub_comm x q.2.1]

include hT hlin in
/-- The moved tubes form a smooth family. -/
theorem contMDiff_bentFamily (hS : ContMDiff 𝓘(ℝ, Model) (𝓡 3) ∞ S) (l : Fin m) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => bentFamily S T i δ q.1 l q.2 := by
  have hsh : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (shrink (1 / 4) T l) := fun l =>
    (hT.contMDiff l).comp (contMDiff_prod_of_contDiff
      (contDiff_fst.prodMk (contDiff_quarterSqueeze.comp contDiff_snd)))
  by_cases hl : l = i
  · rw [hl]
    rintro ⟨u, x, w⟩
    rcases exists_window_or_far x with ⟨X, n, hX, rfl⟩ | hx
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (bentFamily_eventuallyEq_window hlin u n w hX)
      have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
          fun q : ℝ × ℝ × ℂ => q :=
        contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
          (contMDiff_snd.comp contMDiff_snd))
      exact hS.contMDiffAt.comp _ ((((contDiff_bendMap δ).comp (contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
          (contDiff_snd.comp contDiff_snd)))).contMDiff.comp hid) _)
    · exact ((hsh i).comp contMDiff_snd _).congr_of_eventuallyEq
        (bentFamily_eventuallyEq_out hT hlin u w hx)
  · simp only [bentFamily_of_ne S δ _ hl]
    exact (hsh l).comp contMDiff_snd

include hT hlin in
/-- A core point either stays or is on the piece. -/
theorem bentFamily_core (u : ℝ) (l : Fin m) (x : ℝ) :
    bentFamily S T i δ u l (x, 0) = T l (x, 0) ∨
      ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ l = i ∧ x = X / 16 + n * (2 * π) ∧
        bentFamily S T i δ u l (x, 0) = S (bendMap δ u (X / 16, 0)) := by
  have hc : ∀ l, shrink (1 / 4) T l (x, 0) = T l (x, 0) := fun l => by simp [shrink, squeezeMix]
  rcases eq_or_ne l i with hl | hl
  · subst hl
    rcases exists_window_or_far x with ⟨X, n, hX, rfl⟩ | hx
    · exact Or.inr ⟨X, n, hX, rfl, rfl, bentFamily_window hlin u n 0 hX⟩
    · exact Or.inl ((bentFamily_out hT hlin u 0 fun n => le_trans (by norm_num) (hx n)).trans
        (hc _))
  · exact Or.inl (by rw [bentFamily_of_ne S δ u hl, hc])

end Family

variable (hγ : IsTubes γ) (hε : ε ≠ 0) (hc : c ≠ 0) (hj₀ : j₀ = id ∨ j₀ = starRingEnd ℂ)
  (hT : IsTubes T)
  (hlin : ∀ (X : ℝ) w, |X| < 8 → shrink (1 / 4) T i (X / 16, w) = stripModel (γ a) θ₀ ε c j₀
    ((X, -3 + (squeezeMix 0 (1 / 4) w).re / 8), (squeezeMix 0 (1 / 4) w).im / 8))

include hγ hε hc hj₀ hT hlin in
/-- The cores of the moved tubes stay embedded. -/
theorem isCores_bentFamily (hε1 : |ε| ≤ 1) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hdis : ∀ l, l ≠ i → Disjoint (stripMap (γ a) θ₀ ε c j₀ '' stripBox) (tubeSet T l))
    (hin : ∀ x w, ‖w‖ ≤ 1 → T i (x, w) ∈ stripMap (γ a) θ₀ ε c j₀ '' stripBox →
      ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π)) (u : ℝ) :
    IsCores (bentFamily (stripModel (γ a) θ₀ ε c j₀) T i δ u) := by
  set S : Model → Y.carrier := stripModel (γ a) θ₀ ε c j₀
  have hSinj : InjOn S stripCube := injOn_stripModel hγ hc hε hε1 hj₀ a
  have hsmooth := contMDiff_bentFamily (δ := δ) hT hlin (contMDiff_stripModel hγ hc hε hj₀ a)
  have hTline : ∀ X : ℝ, |X| < 8 → T i (X / 16, 0) = S ((X, -3), 0) := fun X hX => by
    simpa [shrink, squeezeMix] using hlin X 0 hX
  have hclash : ∀ (X : ℝ) l t, |X| < 8 → T l (t, 0) = S (bendMap δ u (X / 16, 0)) →
      l = i ∧ ∃ n' : ℤ, t = X / 16 + n' * (2 * π) := fun X l t hX e => by
    have hp := bendMap_mem_stripCube h0 h1 u hX
    have hbox : S (bendMap δ u (X / 16, 0)) ∈ stripMap (γ a) θ₀ ε c j₀ '' stripBox :=
      ⟨_, planeModel_mem_stripBox hp, rfl⟩
    have hl : l = i := by
      by_contra hl
      exact disjoint_left.1 (hdis l hl) hbox ⟨(t, 0), ⟨mem_univ _, by simp⟩, e⟩
    refine ⟨hl, ?_⟩
    subst hl
    obtain ⟨X', n', hX', rfl⟩ := hin t 0 (by simp) (e ▸ hbox)
    rw [apply_add_int (hT.periodic _), hTline X' hX'] at e
    have := congrArg (fun p : Model => p.1.1)
      (hSinj (x₁ := ((X', -3), 0)) ⟨hX', by norm_num, by simp⟩ hp e)
    simp only [bendMap, mul_div_cancel₀ X (show (16 : ℝ) ≠ 0 by norm_num)] at this
    exact ⟨n', by rw [this]⟩
  have hslice : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) ∞
      fun q : ℝ × ℂ => (u, q) := contMDiff_const.prodMk contMDiff_id
  refine ⟨fun l => ?_, fun l t w => ?_,
    fun l x => ?_, fun l j s t e => ?_⟩
  · have := (hsmooth l).comp hslice
    simpa [comp_def] using this
  · by_cases hl : l = i
    · rw [hl, bentFamily, if_pos rfl]
      exact periodize_add _ t w
    · rw [bentFamily_of_ne S δ u hl]
      exact hT.periodic l t _
  · have hsh : IsTubes (shrink (1 / 4) T) :=
      isTubes_squeezeMix hT.contMDiff hT.periodic (S := univ)
        (fun l s w _ => hT.mfderiv_bijective l (s, w))
        (fun l j s t w _ w' _ => hT.injective l j s t w w') le_rfl (by norm_num) (by norm_num)
        fun _ => mem_univ _
    by_cases hl : l = i
    · rw [hl]
      rcases exists_window_or_far x with ⟨X, n, hX, rfl⟩ | hx
      · exact bijective_mfderiv_bend (u := u) (p := n * (2 * π)) hγ hc hε hj₀
          (((continuous_const.prodMk continuous_id).tendsto _).eventually
            (bentFamily_eventuallyEq_window hlin u n 0 hX))
      · have hev : bentFamily S T i δ u i =ᶠ[𝓝 (x, (0 : ℂ))] shrink (1 / 4) T i :=
          ((continuous_const.prodMk continuous_id).tendsto _).eventually
            (bentFamily_eventuallyEq_out hT hlin u 0 hx)
        rw [hev.mfderiv_eq]
        exact hsh.mfderiv_bijective _ _
    · rw [bentFamily_of_ne S δ u hl]
      exact hsh.mfderiv_bijective _ _
  · rcases bentFamily_core (δ := δ) hT hlin u l s with es | ⟨X, n, hX, rfl, rfl, es⟩
    · rcases bentFamily_core (δ := δ) hT hlin u j t with et | ⟨X', n', hX', rfl, rfl, et⟩ <;>
        rw [es, et] at e
      · exact ⟨(hT.injective l j s t 0 0 e).1, (hT.injective l j s t 0 0 e).2.2⟩
      · obtain ⟨rfl, n, rfl⟩ := hclash X' l s hX' e
        exact ⟨rfl, n - n', by push_cast; ring⟩
    · rcases bentFamily_core (δ := δ) hT hlin u j t with et | ⟨X', n', hX', hj, rfl, et⟩ <;>
        rw [es, et] at e
      · obtain ⟨rfl, n', rfl⟩ := hclash X j t hX e.symm
        exact ⟨rfl, n - n', by push_cast; ring⟩
      · have := congrArg (fun p : Model => p.1.1)
          (hSinj (bendMap_mem_stripCube h0 h1 u hX) (bendMap_mem_stripCube h0 h1 u hX') e)
        simp only [bendMap, mul_div_cancel₀ _ (show (16 : ℝ) ≠ 0 by norm_num)] at this
        exact ⟨hj.symm, n - n', by subst this; push_cast; ring⟩

include hT hlin in
/-- At the start the tubes are only shrunk. -/
theorem bentFamily_zero :
    bentFamily (stripModel (γ a) θ₀ ε c j₀) T i δ 0 = shrink (1 / 4) T := by
  funext l q
  rcases eq_or_ne l i with rfl | hl
  · rcases exists_window_or_far q.1 with ⟨X, n, hX, hx⟩ | hx
    · rw [← Prod.mk.eta (p := q), hx, bentFamily_window hlin 0 n q.2 hX, bendMap_zero,
        ← hlin X q.2 hX]
      exact (apply_add_int (fun t w => hT.periodic _ t w) n (X / 16) _).symm
    · exact bentFamily_out hT hlin 0 q.2 fun n => le_trans (by norm_num) (hx n)
  · rw [bentFamily_of_ne _ δ 0 hl]

variable {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- **A crossing over a circle through infinity**, away from the new cores, keeps the diagram
read up to isotopy. -/
theorem areReadRelated_of_poleCrossing (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hγ : IsTubes γ) {θP : ℝ} (hP : γ a (θP, 0) = ψ SphereThree.northPole)
    (hσ : ∀ p b t, γ a p ≠ σ b (t, 0)) (hT : IsTubes T) (hT' : IsTubes T') (hε : ε ≠ 0)
    (hε1 : |ε| ≤ 1) (hc : c ≠ 0) (hj₀ : j₀ = id ∨ j₀ = starRingEnd ℂ)
    (hkeep : ∀ l, l ≠ i → T' l = T l)
    (hdis : ∀ l, l ≠ i → Disjoint (stripMap (γ a) θ₀ ε c j₀ '' stripBox) (tubeSet T l))
    (hin : ∀ x w, ‖w‖ ≤ 1 → T i (x, w) ∈ stripMap (γ a) θ₀ ε c j₀ '' stripBox →
      ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π))
    (hline : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
      T i (X / 16, w) = stripMap (γ a) θ₀ ε c j₀ (⟨X, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (X / 16, w) = stripMap (γ a) θ₀ ε c j₀ (⟨X, slideGraph X + w.re / 8⟩, w.im / 8))
    (hfar : ∀ x w, ‖w‖ ≤ 1 → (∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|) → T' i (x, w) = T i (x, w)) :
    AreReadRelated g T T' := by
  classical
  intro hr hr'
  obtain ⟨δ, h0, h1, hδ⟩ : ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 2 ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ n : ℤ, θ₀ + ε * (δ * s) - θP ≠ n * (2 * π) := by
    by_cases h : ∃ n : ℤ, θ₀ - θP = n * (2 * π)
    · obtain ⟨n₁, hn₁⟩ := h
      refine ⟨1 / 2, by norm_num, le_rfl, fun s hs n e => ?_⟩
      have hk : ε * (1 / 2 * s) = ((n - n₁ : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
      have hne : ε * (1 / 2 * s) ≠ 0 := mul_ne_zero hε (by linarith [hs.1])
      have hn : n - n₁ ≠ 0 := fun h => hne (by rw [hk, h]; simp)
      have hb : |ε * (1 / 2 * s)| < 2 := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 * s by linarith [hs.1])]
        nlinarith [abs_nonneg ε, hs.1, hs.2]
      have hint : (1 : ℝ) ≤ |((n - n₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rw [hk, abs_mul, abs_of_pos two_pi_pos] at hb
      nlinarith [pi_gt_three]
    · exact ⟨0, le_rfl, by norm_num, fun s _ n e => h ⟨n, by simpa using e⟩⟩
  set S : Model → Y.carrier := stripModel (γ a) θ₀ ε c j₀
  have hlin : ∀ (X : ℝ) w, |X| < 8 → shrink (1 / 4) T i (X / 16, w) =
      S ((X, -3 + (squeezeMix 0 (1 / 4) w).re / 8), (squeezeMix 0 (1 / 4) w).im / 8) :=
    fun X w hX => (hline X _ hX (norm_quarterSqueeze_le w)).1.trans
      (by simp [S, stripModel, planeModel_apply])
  have e1 : bentFamily S T i δ 1 = shrink (1 / 4) T' := by
    funext l q
    rcases eq_or_ne l i with rfl | hl
    · rcases exists_window_or_far q.1 with ⟨X, n, hX, hx⟩ | hx
      · rw [← Prod.mk.eta (p := q), hx, bentFamily_window hlin 1 n q.2 hX]
        refine Eq.trans ?_ (apply_add_int (fun t w => hT'.periodic _ t w) n (X / 16) _).symm
        rw [(hline X _ hX (norm_quarterSqueeze_le q.2)).2, bendMap_one]
        simp [S, stripModel, planeModel_apply]
      · rw [bentFamily_out hT hlin 1 q.2 fun n => le_trans (by norm_num) (hx n)]
        exact (hfar q.1 _ (norm_quarterSqueeze_le q.2) fun n => le_trans (by norm_num) (hx n)).symm
    · rw [bentFamily_of_ne S δ 1 hl]
      simp [shrink, hkeep l hl]
  have hread : ∀ u, IsReadable F ψ (bentFamily S T i δ u) := fun u =>
    ⟨isCores_bentFamily hγ hε hc hj₀ hT hlin hε1 h0 h1 hdis hin u, fun l x => by
    rcases bentFamily_core (δ := δ) hT hlin u l x with e | ⟨X, n, -, -, -, e⟩
    · rw [e]
      exact hr.mem l x
    rw [e]
    refine mem_exteriorImage_of g (fun e' => ?_) fun b s => hσ _ b s
    rw [← hP] at e'
    simp only [S, stripModel, planeModel_apply, stripMap] at e'
    obtain ⟨-, hz, n, hn⟩ := hγ.injective _ _ _ _ _ _ e'
    have hz' : (⟨(bendMap δ u (X / 16, 0)).1.1, (bendMap δ u (X / 16, 0)).1.2⟩ : ℂ) = 0 := by
      rcases hj₀ with rfl | rfl
      exacts [(mul_eq_zero.1 hz).resolve_left hc,
        (map_eq_zero (starRingEnd ℂ)).1 ((mul_eq_zero.1 hz).resolve_left hc)]
    obtain ⟨s, hs, hs2⟩ := exists_bendMap_of_axis u (X / 16)
      (Prod.ext (congrArg Complex.re hz' :) (congrArg Complex.im hz' :))
    rw [hs2] at hn
    exact hδ s hs n hn⟩
  have hfam := areReadRelated_of_family g
    (contMDiff_bentFamily hT hlin (contMDiff_stripModel hγ hc hε hj₀ a)) hread
  have e0 := bentFamily_zero (δ := δ) hT hlin
  rw [e0, e1] at hfam
  exact ((areReadRelated_shrink g hT (by norm_num)).trans g (e0 ▸ hread 0)
    (hfam.trans g (e1 ▸ hread 1) (areReadRelated_shrink g hT' (by norm_num)).symm)) hr hr'

end HandleCalculus

end
