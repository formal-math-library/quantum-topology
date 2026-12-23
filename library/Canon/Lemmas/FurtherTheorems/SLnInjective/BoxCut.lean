/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxFraming
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarNet
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebStars
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The part of a web in a box

A web that crosses the bottom of a box transversely and has no vertices above it is, above the
bottom, made up of circles and of edges with their ends on the bottom.

## Main definitions

* `FurtherTheorems.SLnInjective.boxHeight`: the height above the bottom of a box.

## Main results

* `FurtherTheorems.SLnInjective.exists_isNet_box`: the circles and edges.
-/

open Set Filter Skein Skein.SLnCut
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The velocity of a curve in the coordinates of a box. -/
theorem IsBoxCoord.hasDerivWithinAt (hφ : IsBoxCoord φ)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ} 
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t)
    (hr : (F t).proj ∈ range φ) :
    HasDerivWithinAt (fun t => boxInv φ (F t).proj)
      (boxVec φ ⟨(F t).proj, curveVelocity F s t⟩) s t := by
  have h1 := ((hφ.contMDiffAt_boxInv hr).mdifferentiableAt (by simp)).hasMFDerivAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (boxInv φ) (F t).proj).comp
      (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t)
  have h3 : HasFDerivWithinAt (fun t => boxInv φ (F t).proj) L s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (h1.comp_hasMFDerivWithinAt t hF.hasMFDerivWithinAt)
  exact h3.hasDerivWithinAt

variable (φ) in
open Classical in
/-- The height of a point above the bottom of a box, or `-1` outside the box. -/
def boxHeight (p : S × ℝ) : ℝ :=
  if p ∈ range φ then boxInv φ p 0 else -1


omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem IsBoxCoord.boxHeight_apply (hφ : IsBoxCoord φ) (q : EuclideanSpace ℝ (Fin 3)) :
    boxHeight φ (φ q) = q 0 := by
  rw [boxHeight, if_pos ⟨q, rfl⟩, hφ.boxInv_apply]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points above the bottom have a height that is not negative. -/
theorem IsBoxCoord.boxHeight_nonneg_iff (hφ : IsBoxCoord φ) {p : S × ℝ} :
    0 ≤ boxHeight φ p ↔ p ∈ φ '' {q | 0 ≤ q 0} := by
  constructor
  · intro h
    by_cases hp : p ∈ range φ
    · obtain ⟨q, rfl⟩ := hp
      exact ⟨q, by rwa [hφ.boxHeight_apply] at h, rfl⟩
    · rw [boxHeight, if_neg hp] at h
      norm_num at h
  · rintro ⟨q, hq, rfl⟩
    rwa [hφ.boxHeight_apply]

variable {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE} {t₀ r : ℝ}
  {N : Set (S × ℝ)}

/-- The part of length `r` of a framed curve that ends at the time `t₀`, or begins there. -/
def halfStrand (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (t₀ r : ℝ) (b : Bool) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  subArc F (if b then t₀ - r else t₀) (if b then t₀ else t₀ + r)

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem halfStrand_apply (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (t₀ r : ℝ)
    (b : Bool) (t : ℝ) : halfStrand F t₀ r b t = F (t₀ + r * (t - endTime b)) := by
  cases b <;> simp only [halfStrand, subArc, affineTime, endTime] <;> congr 1 <;> simp <;> ring

section Window

variable (hW : IsStrandWindow c e κ t₀ r N)
include hW

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The closed window consists of times of the strand. -/
theorem Icc_subset_strandTimes : Icc (t₀ - r) (t₀ + r) ⊆ strandTimes κ := by
  rcases κ with i | j
  · exact subset_univ _
  · obtain ⟨h1, h2⟩ := hW.inside j rfl
    exact Icc_subset_Icc (by linarith) (by linarith)

/-- A strand is embedded in a window. -/
theorem injOn_window (hp : IsWebParam n c e) :
    InjOn (fun t => (strandCurve c e κ t).proj) (Icc (t₀ - r) (t₀ + r)) := by
  intro t ht t' ht' h
  have hr := hW.lt_half
  rcases κ with i | j
  · obtain ⟨-, k, hk⟩ := hp.2.2.1 i i t t' h
    have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.1, ht.2, ht'.1, ht'.2],
      by linarith [ht.1, ht.2, ht'.1, ht'.2]⟩
    have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hk, h2]
    simp
  · have hs := Icc_subset_strandTimes hW
    obtain ⟨h1, h2⟩ := hW.inside j rfl
    rcases hp.2.2.2.2.1 j j t (hs ht) t' (hs ht') h with h3 | ⟨h3, -, -⟩
    · exact h3.2
    · rcases h3 with rfl | rfl
      · linarith [ht.1]
      · linarith [ht.2]

variable (hp : IsWebParam n c e)
include hp

/-- In a window a web consists of the framed points of the strand. -/
theorem mem_webFrames_window {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x.1 ∈ N) :
    x ∈ webFrames c e ↔ ∃ t ∈ Ioo (t₀ - r) (t₀ + r),
      x ∈ framedPointsAt (strandCurve c e κ) (strandTimes κ) t := by
  rw [mem_webFrames_iff_exists_strand]
  constructor
  · rintro ⟨κ', t, ht, hx'⟩
    have h1 : x.1 = (strandCurve c e κ' t).proj := by
      obtain ⟨a, b, d, -, -, rfl⟩ := hx'
      rfl
    obtain ⟨rfl, h2⟩ := hW.only κ' t ht (h1 ▸ hx)
    obtain ⟨h4, h5⟩ := abs_lt.1 h2
    refine ⟨t₀ + strandOffset κ' t₀ t, ⟨by linarith, by linarith⟩, ?_⟩
    have h3 : strandPair c e κ' (t₀ + strandOffset κ' t₀ t) = strandPair c e κ' t := by
      rcases κ' with i | j
      · have := strandPair_add_int hp i t (-round (t - t₀))
        rw [← this]
        congr 1
        simp only [strandOffset, Sum.elim_inl]
        push_cast
        ring
      · simp [strandOffset]
    obtain ⟨a, b, d, ha, hb, rfl⟩ := hx'
    refine ⟨a, b, d, ha, hb, ?_⟩
    exact (congrArg (fun y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (⟨y.1, a • y.2.1, b • y.2.2 + d • y.2.1⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) h3).symm
  · rintro ⟨t, ht, hx'⟩
    exact ⟨κ, t, Icc_subset_strandTimes hW (Ioo_subset_Icc_self ht), hx'⟩

/-- **The star of a half of a web.**  If a web is cut at a point of a strand by a function that is
increasing along the strand, or decreasing, the part where the function is not negative has one arc
at the point. -/
theorem exists_star_of_cut (hr : 0 < r) (hN : N ∈ 𝓝 (strandCurve c e κ t₀).proj) {g : S × ℝ → ℝ}
    {b : Bool} (hg : ∀ t ∈ Icc (t₀ - r) (t₀ + r), 0 ≤ g (strandCurve c e κ t).proj ↔
      if b then t ≤ t₀ else t₀ ≤ t) :
    ∃ s : Star {x ∈ webFrames c e | 0 ≤ g x.1} (strandCurve c e κ t₀).proj,
      s.num = 1 ∧ ∀ k, s.side k = b ∧ s.arm k = halfStrand (strandCurve c e κ) t₀ r b := by
  have hlt : (if b then t₀ - r else t₀) < if b then t₀ else t₀ + r := by
    cases b <;> simp [hr]
  have hsub : Icc (if b then t₀ - r else t₀) (if b then t₀ else t₀ + r) ⊆
      Icc (t₀ - r) (t₀ + r) := by
    intro t ht
    cases b <;> simp at ht <;> constructor <;> linarith
  have hsub' := hsub.trans (Icc_subset_strandTimes hW)
  refine ⟨⟨1, fun _ => b, fun _ => halfStrand (strandCurve c e κ) t₀ r b,
    fun _ => isRegularCurve_subArc (isFramedCurve_strandCurve hp κ) hlt hsub', fun _ => ?_,
    fun _ _ => rfl, fun k k' t ht t' ht' h => .inl ⟨Subsingleton.elim _ _, ?_⟩, ?_⟩,
    rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [halfStrand_apply, sub_self, mul_zero, add_zero]
  · exact injOn_subArc (injOn_window hW hp) hlt hsub ht ht' h
  · filter_upwards [hN] with q hqN x hx
    have hgx : ∀ t, x ∈ framedPointsAt (strandCurve c e κ) (strandTimes κ) t →
        x.1 = (strandCurve c e κ t).proj := by
      rintro t ⟨a, b, d, -, -, rfl⟩
      rfl
    have hiff := mem_framedPoints_subArc (x := x) (isFramedCurve_strandCurve hp κ) hlt hsub'
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx', h0⟩
      obtain ⟨t, ht, h⟩ := (mem_webFrames_window hW hp (hx ▸ hqN)).1 hx'
      refine ⟨0, hiff.2 ⟨t, ?_, h⟩⟩
      rw [hgx t h, hg t (Ioo_subset_Icc_self ht)] at h0
      cases b <;> simp at h0 ⊢ <;> constructor <;> linarith [ht.1, ht.2]
    · rintro ⟨-, h⟩
      obtain ⟨t, ht, h⟩ := hiff.1 h
      refine ⟨mem_webFrames_iff_exists_strand.2 ⟨κ, t, hsub' ht, h⟩, ?_⟩
      rw [hgx t h, hg t (hsub ht)]
      cases b <;> simp at ht ⊢ <;> linarith

end Window

/-- **A web near the bottom of a box.**  Let a strand of a web cross the bottom of a box
transversely.  Then the part of the web above the bottom has one arc at this point, and there are no
other points of the web on the bottom nearby. -/
theorem exists_star_bottom [T2Space S] (hφ : IsBoxCoord φ) (hp : IsWebParam n c e)
    (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1)
    (h0 : boxHeight φ (strandCurve c e κ t₀).proj = 0)
    (h1 : boxVec φ ⟨(strandPair c e κ t₀).1, (strandPair c e κ t₀).2.1⟩ 0 ≠ 0) :
    (∃ N ∈ 𝓝 (strandCurve c e κ t₀).proj, ∀ x ∈ webFrames c e, x.1 ∈ N → boxHeight φ x.1 = 0 →
      x.1 = (strandCurve c e κ t₀).proj) ∧
    ∃ s : Star {x ∈ webFrames c e | 0 ≤ boxHeight φ x.1} (strandCurve c e κ t₀).proj,
      s.num = 1 := by
  have hr : (strandCurve c e κ t₀).proj ∈ range φ := by
    by_contra hr
    rw [boxHeight, if_neg hr] at h0
    norm_num at h0
  have htimes : strandTimes κ ∈ 𝓝 t₀ := by
    rcases κ with i | j
    · exact univ_mem
    · exact Icc_mem_nhds (ht₀ j rfl).1 (ht₀ j rfl).2
  have hF := isFramedCurve_strandCurve hp κ
  have hcont : ContinuousAt (fun t => (strandCurve c e κ t).proj) t₀ :=
    (hF.1.continuousOn t₀ (mem_of_mem_nhds htimes)).continuousAt htimes
  have hrange : ∀ᶠ t in 𝓝 t₀, (strandCurve c e κ t).proj ∈ range φ :=
    hcont.eventually (hφ.isOpen_range.mem_nhds hr)
  set v : ℝ := boxVec φ ⟨(strandPair c e κ t₀).1, (strandPair c e κ t₀).2.1⟩ 0
  have hd : HasDerivAt (fun t => boxHeight φ (strandCurve c e κ t).proj) v t₀ := by
    have h2 := (hφ.hasDerivWithinAt ((hF.1 t₀ (mem_of_mem_nhds htimes)).mdifferentiableWithinAt
      (by simp)) hr).hasDerivAt htimes
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      (x := boxInv φ (strandCurve c e κ t₀).proj)).comp_hasDerivAt t₀ h2
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hrange] with t ht
    exact if_pos ht
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ᶠ t in 𝓝 t₀, (0 ≤ boxHeight φ (strandCurve c e κ t).proj ↔
      if b then t ≤ t₀ else t₀ ≤ t) ∧ (boxHeight φ (strandCurve c e κ t).proj = 0 → t = t₀) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · refine ⟨true, (eventually_nhdsWithin_sign_eq_of_deriv_neg (x₀ := t₀)
        (f := fun t => boxHeight φ (strandCurve c e κ t).proj) (by rwa [hd.deriv]) h0).mono
        fun t ht => ⟨?_, fun h2 => ?_⟩⟩
      · rw [← sign_nonneg_iff, ht, sign_nonneg_iff, sub_nonneg]
        rfl
      · rw [h2, sign_zero, eq_comm, sign_eq_zero_iff, sub_eq_zero] at ht
        exact ht.symm
    · refine ⟨false, (eventually_nhdsWithin_sign_eq_of_deriv_pos (x₀ := t₀)
        (f := fun t => boxHeight φ (strandCurve c e κ t).proj) (by rwa [hd.deriv]) h0).mono
        fun t ht => ⟨?_, fun h2 => ?_⟩⟩
      · rw [← sign_nonneg_iff, ht, sign_nonneg_iff, sub_nonneg]
        rfl
      · rw [h2, sign_zero, eq_comm, sign_eq_zero_iff, sub_eq_zero] at ht
        exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨r, ⟨⟨N, hNo, hN, hW⟩, hrε⟩, hr0⟩ := ((exists_isStrandWindow
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)) hp κ ht₀).and
      ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  have hr0 : 0 < r := hr0
  have hI : ∀ t ∈ Icc (t₀ - r) (t₀ + r), dist t t₀ < ε := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨⟨N, hNo.mem_nhds hN, fun x hx hxN hx0 => ?_⟩, ?_⟩
  · obtain ⟨t, ht, a, b, d, -, -, rfl⟩ := (mem_webFrames_window hW hp hxN).1 hx
    rw [(hball (hI t (Ioo_subset_Icc_self ht))).2 hx0]
  · obtain ⟨s, hs, -⟩ := exists_star_of_cut hW hp hr0 (hNo.mem_nhds hN) (g := boxHeight φ) (b := b)
      fun t ht => (hball (hI t ht)).1
    exact ⟨s, hs⟩

/-- **The part of a web in a box.**  Let a web cross the bottom of a box transversely and have no
vertices above it.  The part of the web above the bottom consists of circles and edges whose ends
are the points on the bottom. -/
theorem exists_isNet_box [T2Space S] (hφ : IsBoxCoord φ) (W : FramedWeb (𝓡∂ 2) S n)
    (hv : ∀ p ∈ W.vertices, boxHeight φ p < 0)
    (htr : ∀ x ∈ W.frames, boxHeight φ x.1 = 0 → boxVec φ ⟨x.1, x.2.1⟩ 0 ≠ 0) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)), IsNet c e ∧
      webFrames c e = {x ∈ W.frames | 0 ≤ boxHeight φ x.1} ∧
      Function.Injective (fun x => (endFrame e x).proj) ∧
      ∀ p ∈ W.carrier, boxHeight φ p = 0 ↔ ∃ x, (endFrame e x).proj = p := by
  obtain ⟨nC₀, nE₀, c₀, e₀, s₀, hp, hf, hv₀, -⟩ := W.exists_param
  set A := {x ∈ W.frames | 0 ≤ boxHeight φ x.1} with hA
  have hrange : ∀ p, 0 ≤ boxHeight φ p → p ∈ range φ := fun p h => by
    by_contra hr
    rw [boxHeight, if_neg hr] at h
    norm_num at h
  have hopen : IsOpen {p | 0 < boxHeight φ p} := by
    have h : {p | 0 < boxHeight φ p} = φ '' {q | 0 < q 0} := by
      ext p
      constructor
      · intro h
        obtain ⟨q, rfl⟩ := hrange p (show 0 < boxHeight φ p from h).le
        exact ⟨q, by rwa [mem_ofPred_eq, hφ.boxHeight_apply] at h, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        rwa [mem_ofPred_eq, hφ.boxHeight_apply]
    rw [h]
    exact hφ.isLocalDiffeomorph.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  have hclosed : IsClosed {p | 0 ≤ boxHeight φ p} := by
    simp only [hφ.boxHeight_nonneg_iff]
    exact hφ.isClosed_image 0 le_rfl
  have hbot : ∀ p ∈ W.carrier, boxHeight φ p = 0 → (∃ N ∈ 𝓝 p, ∀ x ∈ W.frames, x.1 ∈ N →
      boxHeight φ x.1 = 0 → x.1 = p) ∧ ∃ s : Star A p, s.num = 1 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    rw [hf] at hx
    obtain ⟨κ, t, ht, hxt⟩ := mem_webFrames_iff_exists_strand.1 hx
    have hx1 : x.1 = (strandCurve c₀ e₀ κ t).proj := by
      obtain ⟨a, b, d, -, -, rfl⟩ := hxt
      rfl
    have ht₀ : ∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1 := by
      rintro j rfl
      rcases mem_Ioo_or_eq_endTime ht with h | ⟨b, rfl⟩
      · exact h
      · have h1 : x.1 ∈ W.vertices := by
          rw [hv₀]
          obtain ⟨q, hq⟩ := hrange _ h0.ge
          exact ⟨hq ▸ hφ.fst_mem_interior q, (j, b), hx1.symm⟩
        exact absurd (hv _ h1) (by rw [h0]; exact lt_irrefl _)
    have h1 := exists_star_bottom hφ hp ht₀ (hx1 ▸ h0)
      (htr _ (hf ▸ strandPair_mem_webFrames κ ht) ((congrArg (boxHeight φ) hx1).symm.trans h0))
    rw [hA, hf, hx1]
    exact h1
  have hstar : ∀ p : Sigma.fst '' A, ∃ s : Star A p.1, (boxHeight φ p.1 = 0 → s.num = 1) ∧
      (boxHeight φ p.1 ≠ 0 → s.IsJoint) := by
    rintro ⟨p, x, hx, rfl⟩
    by_cases h0 : boxHeight φ x.1 = 0
    · obtain ⟨s, hs⟩ := (hbot x.1 ⟨x, hx.1, rfl⟩ h0).2
      exact ⟨s, fun _ => hs, fun h => absurd h0 h⟩
    · have hpos : 0 < boxHeight φ x.1 := lt_of_le_of_ne hx.2 (Ne.symm h0)
      obtain ⟨q, hq⟩ := hrange _ hx.2
      have hint : x.1.1 ∈ (𝓡∂ 2).interior S := hq ▸ hφ.fst_mem_interior q
      obtain ⟨s, hs⟩ := (isWebAt_framedWeb W ⟨x, hx.1, rfl⟩).exists_star
      have hs' : s.IsJoint := by
        rcases hs with ⟨-, -, h | h⟩ | ⟨h, -⟩
        · exact h.2
        · exact absurd (hv _ h.1) hpos.le.not_gt
        · exact absurd h (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hint)
      have hAW : AgreeNear W.frames A x.1 := by
        filter_upwards [hopen.mem_nhds hpos] with p hp y hy
        exact ⟨fun h => ⟨h, hy ▸ (show 0 < boxHeight φ p from hp).le⟩, fun h => h.1⟩
      exact ⟨s.congr hAW, fun h => absurd h h0, fun _ => ⟨hs'.bijective, hs'.smooth⟩⟩
  choose s hs1 hs2 using hstar
  set V : Set (S × ℝ) := {p ∈ W.carrier | boxHeight φ p = 0} with hV
  have hVA : V ⊆ Sigma.fst '' A := by
    rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0.ge⟩, rfl⟩
  have hcpt : IsCompact (Sigma.fst '' A) := by
    have h : Sigma.fst '' A = W.carrier ∩ {p | 0 ≤ boxHeight φ p} := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, h⟩, rfl⟩
    rw [h]
    exact (isCompact_carrier W).inter_right hclosed
  have hVcpt : IsCompact V := by
    have h : V = W.carrier ∩ ({p | 0 ≤ boxHeight φ p} ∩ {p | 0 < boxHeight φ p}ᶜ) := by
      ext p
      simp only [hV, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      exact and_congr_right fun _ => ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
    rw [h]
    exact (isCompact_carrier W).inter_right (hclosed.inter hopen.isClosed_compl)
  have hVfin : V.Finite := by
    choose! N hN hNV using fun p (hp : p ∈ V) => (hbot p hp.1 hp.2).1
    obtain ⟨t, htV, ht⟩ := hVcpt.elim_nhds_subcover N hN
    refine t.finite_toSet.subset fun p hp => ?_
    obtain ⟨p', hp', hpN⟩ := mem_iUnion₂.1 (ht hp)
    obtain ⟨⟨x, hx, rfl⟩, h0⟩ := hp
    rw [hNV p' (htV p' hp') x hx hpN h0]
    exact hp'
  obtain ⟨nC, nE, c, e, σ, hnet, hfr, hσ⟩ := exists_isNet_of_star hcpt s hVfin hVA
    fun p hpV => hs2 p fun h0 => hpV (by
      obtain ⟨_, x, hx, rfl⟩ := p
      exact ⟨⟨x, hx.1, rfl⟩, h0⟩)
  have hproj : ∀ x, (endFrame e x).proj = (σ x).1.1.1 := fun x => by
    rw [(hσ x).2.1]
    have := (s (σ x).1.1).proj_end (σ x).2
    rwa [(hσ x).1] at this
  refine ⟨nC, nE, c, e, hnet, hfr, fun x y hxy => ?_, fun p hp => ⟨fun h0 => ?_, ?_⟩⟩
  · have h1 : (σ x).1 = (σ y).1 :=
      Subtype.ext (Subtype.ext ((hproj x).symm.trans (hxy.trans (hproj y))))
    refine σ.injective ?_
    have h2 := hs1 (σ x).1.1 (σ x).1.2.2
    generalize σ x = g, σ y = g' at h1 h2
    obtain ⟨q, k⟩ := g
    obtain ⟨q', k'⟩ := g'
    obtain rfl : q = q' := h1
    have h3 : (s q.1).num = 1 := h2
    exact congrArg (Sigma.mk q) (Fin.ext (by have := k.isLt; have := k'.isLt; omega))
  · have hpV : p ∈ V := ⟨hp, h0⟩
    set q : {p : Sigma.fst '' A // p.1 ∈ V} := ⟨⟨p, hVA hpV⟩, hpV⟩
    have h2 := hs1 q.1 h0
    refine ⟨σ.symm ⟨q, ⟨0, by omega⟩⟩, ?_⟩
    rw [hproj, Equiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [hproj]
    exact (σ x).1.2.2

end FurtherTheorems.SLnInjective
