/-
Thickened planar surfaces in space.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.SpaceSide
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Thickened planar surfaces

A compact domain with smooth edge in a plane of space is given by a function that does not change in
a direction across the plane.  Thickened across the plane and rounded at the rim it is a compact
side from whose complement every point escapes along lines across the plane.

## Main definitions

* `FurtherProofs.SmoothIsotopy.IsPlanarDomain`: the function `u`, constant in the direction `e`,
  bounds a compact domain with smooth edge in the plane `π = c`;
* `FurtherProofs.SmoothIsotopy.thick`: the function that cuts out the thickened domain.

## Main results

* `FurtherProofs.SmoothIsotopy.IsPlanarDomain.isCompactSide_thick`;
* `FurtherProofs.SmoothIsotopy.IsPlanarDomain.spheresBoundBalls_thick`;
* `FurtherProofs.SmoothIsotopy.exists_isPlanarDomain`.
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.SmoothIsotopy

open Canon Canon.Chartwise

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The function `u` does not change in the direction `e` and cuts out a compact domain `0 ≤ u` with
smooth edge in the plane `π = c`; it bounds a compact domain at the height `-κ` as well, over which
it is at most one. -/
structure IsPlanarDomain (e : E3) (π : E3 →L[ℝ] ℝ) (c κ : ℝ) (u : E3 → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  apply_add_smul : ∀ p (t : ℝ), u (p + t • e) = u p
  fderiv_ne_zero : ∀ p, u p = 0 → fderiv ℝ u p ≠ 0
  add_le_one : ∀ p, u p + κ ≤ 1
  isCompact : IsCompact {p | -κ ≤ u p ∧ π p = c}

/-- The thickened domain is where this function is not negative. -/
def thick (π : E3 →L[ℝ] ℝ) (c δ : ℝ) (u : E3 → ℝ) (p : E3) : ℝ := u p - ((π p - c) / δ) ^ 2

variable {e : E3} {π : E3 →L[ℝ] ℝ} {c κ δ : ℝ} {u : E3 → ℝ}

/-- One of the two directions of a line leads away from a given point. -/
theorem exists_sign (x : ℝ) : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ s * x := by
  rcases le_total 0 x with h | h
  exacts [⟨1, by simp, by simpa using h⟩, ⟨-1, by simp, by linarith⟩]

/-- Half-lines are unbounded. -/
theorem not_isBounded_ray (he : π e = 1) (p : E3) {s : ℝ} (hs : |s| = 1) :
    ¬ Bornology.IsBounded ((fun t : ℝ => p + (s * t) • e) '' Ici 0) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have h := π.le_opNorm_of_le (hR _ (mem_image_of_mem _
    (show (|π p| + ‖π‖ * |R| + 1 : ℝ) ∈ Ici 0 from by
      have := norm_nonneg π
      have := abs_nonneg R
      show (0 : ℝ) ≤ _
      positivity)))
  rw [map_add, map_smul, he, smul_eq_mul, mul_one, Real.norm_eq_abs] at h
  have h1 := abs_sub_abs_le_abs_sub (s * (|π p| + ‖π‖ * |R| + 1)) (-π p)
  rw [abs_mul, hs, one_mul, abs_neg, sub_neg_eq_add, add_comm _ (π p),
    abs_of_nonneg (by have := norm_nonneg π; positivity)] at h1
  have h2 : ‖π‖ * R ≤ ‖π‖ * |R| := by gcongr; exact le_abs_self R
  linarith

namespace IsPlanarDomain

/-- The projection of a point to the plane. -/
theorem apply_proj (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (p : E3) :
    u (p + (c - π p) • e) = u p ∧ π (p + (c - π p) • e) = c :=
  ⟨hu.apply_add_smul p _, by simp [he]⟩

/-- The thickened domain is no thicker than `δ` on each side of the plane. -/
theorem abs_sub_le (hu : IsPlanarDomain e π c κ u) (hδ : 0 < δ) {p : E3}
    (hp : -κ ≤ thick π c δ u p) : |π p - c| ≤ δ := by
  have h1 : ((π p - c) / δ) ^ 2 ≤ 1 := by
    unfold thick at hp
    linarith [hu.add_le_one p]
  rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hδ, div_le_one hδ] at h1
  exact h1

/-- A point of the thickened domain lies over the domain in the plane. -/
theorem proj_mem (hu : IsPlanarDomain e π c κ u) (he : π e = 1) {p : E3}
    (hp : -κ ≤ thick π c δ u p) : p + (c - π p) • e ∈ {p | -κ ≤ u p ∧ π p = c} := by
  have h := hu.apply_proj he p
  refine ⟨?_, h.2⟩
  rw [h.1]
  have hp' : -κ ≤ u p - ((π p - c) / δ) ^ 2 := hp
  linarith [sq_nonneg ((π p - c) / δ)]

/-- The thickened domain is compact. -/
theorem isCompact_thick (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (hδ : 0 < δ) :
    IsCompact {p | -κ ≤ thick π c δ u p} := by
  refine ((hu.isCompact.prod (isCompact_Icc (a := -δ) (b := δ))).image
    (f := fun q : E3 × ℝ => q.1 + q.2 • e) (by fun_prop)).of_isClosed_subset
    (isClosed_le continuous_const (by
      have := hu.contDiff.continuous
      unfold thick
      fun_prop)) fun p hp => ?_
  refine ⟨(p + (c - π p) • e, π p - c), ⟨hu.proj_mem he hp, abs_le.1 (hu.abs_sub_le hδ hp)⟩, ?_⟩
  show p + (c - π p) • e + (π p - c) • e = p
  rw [add_assoc, ← add_smul]
  simp

/-- The thickened domain is a compact side. -/
theorem isCompactSide_thick (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (hκ : 0 ≤ κ)
    (hδ : 0 < δ) : IsCompactSide (thick π c δ u) := by
  have hs : ContDiff ℝ ∞ (thick π c δ u) := by
    have := hu.contDiff
    unfold thick
    fun_prop
  refine ⟨hs.contMDiff, fun p hp h0 => ?_, (hu.isCompact_thick he hδ).of_isClosed_subset
    (isClosed_le continuous_const hs.continuous) fun p (hp : 0 ≤ thick π c δ u p) =>
      show -κ ≤ thick π c δ u p by linarith⟩
  rw [mfderiv_eq_fderiv] at h0
  replace h0 : fderiv ℝ (thick π c δ u) p = 0 := h0
  have hd : HasFDerivAt (thick π c δ u)
      (fderiv ℝ u p - (2 * ((π p - c) / δ) / δ) • π) p := by
    have h1 := (hu.contDiff.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun q => (π q - c) / δ) (δ⁻¹ • π) p := by
      simpa [div_eq_inv_mul] using ((π.hasFDerivAt (x := p)).sub_const c).const_mul δ⁻¹
    refine HasFDerivAt.congr_fderiv (h1.sub (h2.pow 2)) (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  rw [hd.fderiv] at h0
  have h1 : fderiv ℝ u p e = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • e)) (fderiv ℝ u p e) 0 := by
      have h3 := (hu.contDiff.differentiable (by simp) (p + (0 : ℝ) • e)).hasFDerivAt
      have h4 : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
      simpa [Function.comp_def] using h3.comp_hasDerivAt 0 h4
    simp only [hu.apply_add_smul] at h2
    exact h2.unique (hasDerivAt_const _ _)
  have h2 : 2 * ((π p - c) / δ) / δ = 0 := by
    have := DFunLike.congr_fun h0 e
    simpa [h1, he] using this
  have h3 : (π p - c) / δ = 0 := by
    have := (div_eq_zero_iff.1 h2).resolve_right hδ.ne'
    linarith
  refine hu.fderiv_ne_zero p ?_ (by simpa [h2] using h0)
  have h4 : u p - ((π p - c) / δ) ^ 2 = 0 := hp
  rw [h3] at h4
  simpa using h4

/-- On the way from the plane the thickness function does not grow. -/
theorem thick_ray_le (hu : IsPlanarDomain e π c κ u) (he : π e = 1) {p : E3} {s t : ℝ}
    (hs : |s| = 1) (hs0 : 0 ≤ s * (π p - c)) (ht : 0 ≤ t) :
    thick π c δ u (p + (s * t) • e) ≤ thick π c δ u p := by
  unfold thick
  rw [hu.apply_add_smul, map_add, map_smul, he, smul_eq_mul, mul_one, div_pow, div_pow]
  gcongr u p - ?_ / δ ^ 2
  have h1 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  nlinarith [mul_nonneg hs0 ht, sq_nonneg t]

/-- Smooth spheres bound balls above each height of the thickened domain. -/
theorem spheresBoundBalls_thick (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (ε : ℝ) :
    SpheresBoundBalls {p | -ε < thick π c δ u p} := by
  refine spheresBoundBalls_of_escape fun p hp => ?_
  obtain ⟨s, hs, hs0⟩ := exists_sign (π p - c)
  refine ⟨(fun t : ℝ => p + (s * t) • e) '' Ici 0,
    isPreconnected_Ici.image _ (by fun_prop), ⟨0, mem_Ici.2 le_rfl, by simp⟩, ?_,
    not_isBounded_ray he p hs⟩
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ h
  exact hp (lt_of_lt_of_le (show -ε < thick π c δ u (p + (s * t) • e) from h)
    (hu.thick_ray_le he hs hs0 ht))

end IsPlanarDomain

/-- Around a compact part of a plane there is a planar domain in a given neighbourhood of the part,
with room to spare over the part. -/
theorem exists_isPlanarDomain (he : π e = 1) {K V : Set E3} (hK : IsCompact K)
    (hKc : ∀ p ∈ K, π p = c) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ κ > 0, ∃ u, IsPlanarDomain e π c κ u ∧ (∀ p ∈ K, 1 / 2 ≤ u p) ∧
      {p | -κ ≤ u p ∧ π p = c} ⊆ V := by
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    (isOpen_interior (s := L)).isClosed_compl hK.isClosed
    (disjoint_left.2 fun p hp hpK => hp (hKL hpK))
  have hfs : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  let u₀ : E3 → ℝ := fun p => f (p + (c - π p) • e)
  have hu₀ : ContDiff ℝ ∞ u₀ := hfs.comp (by fun_prop)
  have hu₀c : ∀ p, π p = c → u₀ p = f p := fun p hp => by simp [u₀, hp]
  obtain ⟨a, ha, hreg⟩ : ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∀ p, u₀ p = a → fderiv ℝ u₀ p ≠ 0 := by
    by_contra! hall
    have hnull := Sard.volume_image_setOf_fderiv_eq_zero isOpen_univ hu₀.contDiffOn
    have : MeasureTheory.volume (Ioo (0 : ℝ) (1 / 2)) = 0 :=
      MeasureTheory.measure_mono_null (fun a ha => by
        obtain ⟨p, hp, h0⟩ := hall a ha
        exact ⟨p, ⟨mem_univ p, h0⟩, hp⟩) hnull
    simp at this
  have hsub : {p | -(a / 2) ≤ u₀ p - a ∧ π p = c} ⊆ L := fun p hp => interior_subset
    (by_contra fun h => by
      have h1 : f p = 0 := hf0 h
      have h2 : -(a / 2) ≤ u₀ p - a := hp.1
      rw [hu₀c p hp.2, h1] at h2
      linarith [ha.1])
  refine ⟨a / 2, half_pos ha.1, fun p => u₀ p - a,
    { contDiff := hu₀.sub contDiff_const
      apply_add_smul := fun p t => by
        simp only [u₀]
        congr 2
        rw [map_add, map_smul, he, smul_eq_mul, mul_one, add_assoc, ← add_smul]
        congr 2
        ring
      fderiv_ne_zero := fun p hp => by
        rw [fderiv_sub_const]
        exact hreg p (by linarith)
      add_le_one := fun p => by
        have : u₀ p ≤ 1 := (hf _).2
        linarith [ha.1]
      isCompact := hL.of_isClosed_subset ((isClosed_le continuous_const
        (hu₀.continuous.sub continuous_const)).inter (isClosed_eq π.continuous continuous_const))
        hsub }, fun p hp => ?_, hsub.trans hLV⟩
  show 1 / 2 ≤ u₀ p - a
  rw [hu₀c p (hKc p hp), hf1 hp, Pi.one_apply]
  linarith [ha.2]

/-- Thin thickenings of a planar domain lie in a given neighbourhood of the domain. -/
theorem IsPlanarDomain.exists_thick_subset (hu : IsPlanarDomain e π c κ u) (he : π e = 1)
    {V : Set E3} (hV : IsOpen V) (hsub : {p | -κ ≤ u p ∧ π p = c} ⊆ V) :
    ∃ δ > 0, {p | -κ ≤ thick π c δ u p} ⊆ V := by
  obtain ⟨r, hr, hrV⟩ := hu.isCompact.exists_cthickening_subset_open hV hsub
  refine ⟨r / (‖e‖ + 1), by positivity, fun p hp =>
    hrV (mem_cthickening_of_dist_le p (p + (c - π p) • e) r _ (hu.proj_mem he hp) ?_)⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  calc |π p - c| * ‖e‖ ≤ r / (‖e‖ + 1) * (‖e‖ + 1) := by
        gcongr
        exacts [hu.abs_sub_le (by positivity) hp, by linarith]
    _ = r := by field_simp

end FurtherProofs.SmoothIsotopy

end
