/-
Straight meridians form a free basis of the fundamental group of a punctured disc.
-/
import Canon.Lemmas.LinkHomotopy.Plane.Meridian
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Straight stars in a punctured disc

Let the punctures lie on a circle about the base point.  The disc cut along the rays that go out
from the punctures is star-shaped about the base point, and thin cones around the rays cross each
ray once.  So the meridians along the straight segments form a free basis of the fundamental
group.

## Main results

* `LinkHomotopy.Plane.IsStar.isArcSystem`: the segments form an arc system.
* `LinkHomotopy.Plane.IsStar.bijective`: their meridian homomorphism is bijective.
-/

open Set unitInterval Metric Complex
open DiscStringLink (puncturedDisc meridianCurve IsArcSystem IsMeridianHom)
open scoped ComplexConjugate

noncomputable section

namespace LinkHomotopy.Plane

variable {k : ℕ} {q : Fin k → ℂ} {b : ℂ} {δ : ℝ}

/-- The straight arc from `b` to `q`. -/
def straightArc (b q : ℂ) : C(I, ℂ) :=
  ⟨fun t => b + (t : ℝ) • (q - b), by fun_prop⟩

/-- The values of a straight arc. -/
theorem straightArc_apply (b q : ℂ) (t : I) : straightArc b q t = b + (t : ℝ) • (q - b) :=
  rfl

/-- The punctures `q` form a star of radius `δ` about `b` in the disc. -/
structure IsStar (q : Fin k → ℂ) (b : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  base : ‖b‖ ≤ 1
  norm_lt : ∀ j, ‖q j‖ < 1
  dist_eq : ∀ j, ‖q j - b‖ = δ
  injective : Function.Injective q

/-- The coordinate with `q` on the positive real axis. -/
def rayCoord (q b : ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  (z - b) * conj ((δ⁻¹ : ℝ) • (q - b))

/-- The ray from `q` away from `b`. -/
def outRay (q b : ℂ) (δ : ℝ) : Set ℂ :=
  {z | (rayCoord q b δ z).im = 0 ∧ δ ≤ (rayCoord q b δ z).re}

/-- The open cone around the ray from `q`. -/
def rayCone (q b : ℂ) (δ c : ℝ) : Set ℂ :=
  {z | δ < (rayCoord q b δ z).re ∧ (rayCoord q b δ z).im < c * (rayCoord q b δ z).re ∧
    -(c * (rayCoord q b δ z).re) < (rayCoord q b δ z).im}

/-- The coordinate is affine. -/
theorem rayCoord_smul_add (q b : ℂ) (δ : ℝ) (z z' : ℂ) (s t : ℝ) (h : s + t = 1) :
    rayCoord q b δ (s • z + t • z') = s • rayCoord q b δ z + t • rayCoord q b δ z' := by
  have e : s • z + t • z' - b = s • (z - b) + t • (z' - b) := by
    simp only [Complex.real_smul]
    have : (s : ℂ) + t = 1 := by exact_mod_cast h
    linear_combination b * this
  rw [rayCoord, e, add_mul, smul_mul_assoc, smul_mul_assoc]
  rfl

/-- The coordinate is continuous. -/
theorem continuous_rayCoord (q b : ℂ) (δ : ℝ) : Continuous (rayCoord q b δ) := by
  unfold rayCoord
  fun_prop

namespace IsStar

variable (hS : IsStar q b δ) {j : Fin k}
include hS

/-- The direction of a puncture has norm one. -/
theorem norm_dir (j : Fin k) : ‖(δ⁻¹ : ℝ) • (q j - b)‖ = 1 := by
  rw [norm_smul, hS.dist_eq, Real.norm_of_nonneg (inv_nonneg.2 hS.pos.le),
    inv_mul_cancel₀ hS.pos.ne']

/-- The coordinate is an isometry. -/
theorem norm_rayCoord (j : Fin k) (z : ℂ) : ‖rayCoord (q j) b δ z‖ = ‖z - b‖ := by
  rw [rayCoord, norm_mul, Complex.norm_conj, hS.norm_dir, mul_one]

/-- A point from its coordinate. -/
theorem eq_add_rayCoord_mul (j : Fin k) (z : ℂ) :
    z = b + rayCoord (q j) b δ z * (δ⁻¹ : ℝ) • (q j - b) := by
  rw [rayCoord, mul_assoc, mul_comm (conj _), Complex.mul_conj', hS.norm_dir]
  simp

/-- The coordinate of the puncture. -/
theorem rayCoord_self (j : Fin k) : rayCoord (q j) b δ (q j) = δ := by
  have e : q j - b = (δ : ℂ) * ((δ⁻¹ : ℝ) • (q j - b)) := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hS.pos.ne']
    simp
  rw [rayCoord]
  nth_rw 1 [e]
  rw [mul_assoc, Complex.mul_conj', hS.norm_dir]
  simp

/-- A point near the axis of the coordinate of `q j` is near the ray. -/
theorem norm_sub_smul_dir (j : Fin k) (z : ℂ) :
    ‖(z - b) - (rayCoord (q j) b δ z).re • ((δ⁻¹ : ℝ) • (q j - b))‖ =
      |(rayCoord (q j) b δ z).im| := by
  conv_lhs => rw [hS.eq_add_rayCoord_mul j z, add_sub_cancel_left,
    ← hS.eq_add_rayCoord_mul j z]
  rw [Complex.real_smul (x := (rayCoord (q j) b δ z).re), ← sub_mul, norm_mul, hS.norm_dir,
    mul_one]
  have : rayCoord (q j) b δ z - ((rayCoord (q j) b δ z).re : ℂ) =
      ((rayCoord (q j) b δ z).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A width for which the cones of different rays are disjoint. -/
theorem exists_width : ∃ c > 0, c < 1 ∧ ∀ i j, i ≠ j → ∀ z : ℂ,
    ∀ r s : ℝ, 0 < r → 0 < s →
      ‖(z - b) - r • ((δ⁻¹ : ℝ) • (q i - b))‖ ≤ c * r →
      ‖(z - b) - s • ((δ⁻¹ : ℝ) • (q j - b))‖ ≤ c * s → False := by
  let u : Fin k → ℂ := fun i => (δ⁻¹ : ℝ) • (q i - b)
  have hu : ∀ i j, i ≠ j → 0 < ‖u i - u j‖ := fun i j hij => norm_pos_iff.2 (sub_ne_zero.2
    fun e => hij (hS.injective (sub_left_injective
      (smul_right_injective ℂ (inv_ne_zero hS.pos.ne') e))))
  obtain ⟨c, ⟨hc1, hc⟩, hc0⟩ : ∃ c, (c < 1 ∧ ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      4 * c < ‖u p.1 - u p.2‖) ∧ c ∈ Ioi (0 : ℝ) := by
    refine (((Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds one_pos)).and ?_).and eventually_mem_nhdsWithin).exists
    refine Filter.eventually_all.2 fun p => ?_
    rcases eq_or_ne p.1 p.2 with h | h
    · exact Filter.Eventually.of_forall fun c hne => absurd h hne
    · exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (show (0 : ℝ) < ‖u p.1 - u p.2‖ / 4 by linarith [hu _ _ h]))).mono
          fun c hc _ => by linarith
  refine ⟨c, hc0, hc1, fun i j hij z r s hr hs hi hj => ?_⟩
  have h4 := hc (i, j) hij
  have hn : ∀ l, ‖u l‖ = 1 := hS.norm_dir
  have hd : ‖r • u i - s • u j‖ ≤ c * (r + s) := by
    have := norm_sub_le_norm_sub_add_norm_sub (r • u i) (z - b) (s • u j)
    rw [norm_sub_rev (r • u i) (z - b)] at this
    linarith
  have hrs : |r - s| ≤ c * (r + s) := by
    have := abs_norm_sub_norm_le (r • u i) (s • u j)
    rw [norm_smul r (u i), norm_smul s (u j), hn, hn, mul_one, mul_one, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hs.le] at this
    linarith
  have h1 : r * ‖u i - u j‖ ≤ 2 * (c * (r + s)) := by
    have e : r • (u i - u j) = (r • u i - s • u j) + (s - r) • u j := by
      rw [smul_sub, sub_smul]; abel
    have := norm_add_le (r • u i - s • u j) ((s - r) • u j)
    rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one, Real.norm_eq_abs,
      abs_sub_comm s r] at this
    linarith
  have h2 : s * ‖u i - u j‖ ≤ 2 * (c * (r + s)) := by
    have e : s • (u i - u j) = (r • u i - s • u j) + (s - r) • u i := by
      rw [smul_sub, sub_smul]; abel
    have := norm_add_le (r • u i - s • u j) ((s - r) • u i)
    rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg hs.le, hn, mul_one, Real.norm_eq_abs,
      abs_sub_comm s r] at this
    linarith
  nlinarith

/-- The segments from the base point form an arc system. -/
theorem isArcSystem : IsArcSystem q b fun j => straightArc b (q j) := by
  have hne : ∀ j, q j - b ≠ 0 := fun j e => by
    have := hS.dist_eq j
    rw [e, norm_zero] at this
    exact hS.pos.ne this
  have hn : ∀ j (t : I), ‖straightArc b (q j) t - b‖ = (t : ℝ) * δ := fun j t => by
    rw [straightArc_apply, add_sub_cancel_left, norm_smul, hS.dist_eq,
      Real.norm_of_nonneg t.2.1]
  refine ⟨mem_closedBall_zero_iff.2 hS.base, fun j => ⟨by simp [straightArc_apply],
    by simp [straightArc_apply]⟩, fun j s t e => ?_, fun j t ht => ?_, fun j l hjl s t e => ?_,
    fun j l t e => ?_⟩
  · simpa [straightArc_apply, hne j, Subtype.coe_inj] using e
  · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    rw [show straightArc b (q j) t = (1 - (t : ℝ)) • b + (t : ℝ) • q j by
      rw [straightArc_apply, sub_smul, one_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
      Real.norm_of_nonneg t.2.1]
    nlinarith [hS.base, hS.norm_lt j, t.2.2, norm_nonneg b]
  · have hst : (s : ℝ) = t := by
      have := congrArg (fun x => ‖x - b‖) e
      simp only [hn] at this
      exact mul_right_cancel₀ hS.pos.ne' this
    rcases eq_or_ne (s : ℝ) 0 with h0 | h0
    · exact ⟨Subtype.ext h0, Subtype.ext (hst ▸ h0)⟩
    · rw [straightArc_apply, straightArc_apply, ← hst, add_right_inj] at e
      exact absurd (hS.injective (sub_left_injective (smul_right_injective ℂ h0 e))) hjl
  · have ht : (t : ℝ) = 1 := by
      have := congrArg (fun x => ‖x - b‖) e
      simp only [hn, hS.dist_eq] at this
      exact mul_right_cancel₀ hS.pos.ne' (this.trans (one_mul δ).symm)
    rw [straightArc_apply, ht, one_smul, add_sub_cancel] at e
    exact (hS.injective e).symm

/-- **The straight meridians form a free basis.** -/
theorem bijective {bs : puncturedDisc q} (hb : (bs : ℂ) = b)
    {e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc q) bs)ᵐᵒᵖ}
    (he : IsMeridianHom (fun j => straightArc b (q j)) e) : Function.Bijective e := by
  subst hb
  obtain ⟨c, hc0, hc1, hcone⟩ := hS.exists_width
  let w : Fin k → ℂ → ℂ := fun j => rayCoord (q j) bs δ
  have hwc : ∀ j, Continuous (w j) := fun j => continuous_rayCoord _ _ _
  -- the pieces
  let Y : Set ℂ := closedBall 0 1 ∩ ⋂ j, (outRay (q j) bs δ)ᶜ
  let O : Fin k → Set ℂ := fun j => closedBall 0 1 ∩ rayCone (q j) bs δ c
  have hOne : ∀ i j z, i ≠ j → z ∈ rayCone (q i) bs δ c → 0 < (w j z).re →
      |(w j z).im| ≤ c * (w j z).re → False := fun i j z hij hi hj hj' => by
    refine hcone i j hij z _ _ (hS.pos.trans hi.1) hj ?_ ?_
    · rw [hS.norm_sub_smul_dir]; exact abs_le.2 ⟨hi.2.2.le, hi.2.1.le⟩
    · rw [hS.norm_sub_smul_dir]; exact hj'
  have hOY : ∀ j z, z ∈ O j → (z ∈ Y ↔ (w j z).im ≠ 0) := by
    intro j z hz
    refine ⟨fun hY h0 => mem_iInter.1 hY.2 j ⟨h0, hz.2.1.le⟩, fun h0 => ⟨hz.1, ?_⟩⟩
    refine mem_iInter.2 fun i hi => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact h0 hi.1
    · exact hOne j i z (Ne.symm hij) hz.2 (hS.pos.trans_le hi.2) (by
        rw [show (w i z).im = 0 from hi.1, abs_zero]
        exact mul_nonneg hc0.le (hS.pos.le.trans hi.2))
  have hqray : ∀ j, q j ∈ outRay (q j) bs δ := fun j => by
    simp [outRay, hS.rayCoord_self j]
  have hqcone : ∀ i j, q i ∉ rayCone (q j) bs δ c := fun i j h => by
    have := (Complex.re_le_norm (w j (q i))).trans_eq
      ((hS.norm_rayCoord j (q i)).trans (hS.dist_eq i))
    exact h.1.not_ge this
  have hcover : Y ∪ ⋃ j, O j = puncturedDisc q := by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, by rintro ⟨i, rfl⟩; exact mem_iInter.1 hz.2 i (hqray i)⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        exact ⟨hj.1, by rintro ⟨i, rfl⟩; exact hqcone i j hj.2⟩
    · by_cases h : ∃ j, z ∈ outRay (q j) bs δ
      · obtain ⟨j, h0, hre⟩ := h
        refine Or.inr (mem_iUnion.2 ⟨j, hz.1, lt_of_le_of_ne hre fun e => hz.2 ⟨j, ?_⟩, ?_, ?_⟩)
        · refine ((hS.eq_add_rayCoord_mul j (q j)).trans ?_).trans (hS.eq_add_rayCoord_mul j z).symm
          rw [hS.rayCoord_self j, show rayCoord (q j) bs δ z = (δ : ℂ) from
            Complex.ext (by simpa using e.symm) (by simpa using h0)]
        · rw [h0]; exact mul_pos hc0 (hS.pos.trans_le hre)
        · rw [h0, neg_lt_zero]; exact mul_pos hc0 (hS.pos.trans_le hre)
      · exact Or.inl ⟨hz.1, mem_iInter.2 fun j hj => h ⟨j, hj⟩⟩
  -- convexity
  have hlin : ∀ j (A B : ℝ), ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 →
      A * (w j (s • x + t • y)).re + B * (w j (s • x + t • y)).im =
        s * (A * (w j x).re + B * (w j x).im) + t * (A * (w j y).re + B * (w j y).im) := by
    intro j A B x y s t hst
    simp only [w, rayCoord_smul_add _ _ _ _ _ _ _ hst, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hhalf : ∀ j (A B C : ℝ), Convex ℝ {z | C < A * (w j z).re + B * (w j z).im} := by
    intro j A B C x hx y hy s t hs ht hst
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [hlin j A B x y s t hst]
    have h := convex_Ioi C hx hy hs ht hst
    simpa [smul_eq_mul] using h
  have hOconv : ∀ j, Convex ℝ (O j) := fun j => by
    have e : rayCone (q j) bs δ c = {z | δ < 1 * (w j z).re + 0 * (w j z).im} ∩
        ({z | 0 < c * (w j z).re + (-1) * (w j z).im} ∩
          {z | 0 < c * (w j z).re + 1 * (w j z).im}) := by
      ext z
      simp only [rayCone, mem_ofPred_eq, mem_inter_iff, w]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    exact (convex_closedBall _ _).inter (e ▸ (hhalf j _ _ _).inter
      ((hhalf j _ _ _).inter (hhalf j _ _ _)))
  have hYstar : StarConvex ℝ (bs : ℂ) Y := by
    intro z hz s t hs ht hst
    refine ⟨(convex_closedBall _ _) bs.2.1 hz.1 hs ht hst, mem_iInter.2 fun j hj => ?_⟩
    have hw : w j (s • (bs : ℂ) + t • z) = t • w j z := by
      simp only [w, rayCoord_smul_add _ _ _ _ _ _ _ hst]
      simp [rayCoord]
    simp only [outRay, mem_ofPred_eq] at hj
    rw [show rayCoord (q j) bs δ (s • (bs : ℂ) + t • z) = t • w j z from hw, Complex.smul_im,
      Complex.smul_re, smul_eq_mul, smul_eq_mul] at hj
    have ht0 : t ≠ 0 := fun e => by
      rw [e, zero_mul, zero_mul] at hj
      exact hS.pos.not_ge hj.2
    refine mem_iInter.1 hz.2 j ⟨(mul_eq_zero.1 hj.1).resolve_left ht0, ?_⟩
    have h0 : 0 ≤ (w j z).re :=
      nonneg_of_mul_nonneg_right (hS.pos.le.trans hj.2) (lt_of_le_of_ne ht (Ne.symm ht0))
    exact hj.2.trans (mul_le_of_le_one_left h0 (by linarith))
  have hbY : (bs : ℂ) ∈ Y := ⟨bs.2.1, mem_iInter.2 fun j h => by
    have := h.2
    rw [rayCoord, sub_self, zero_mul, Complex.zero_re] at this
    exact hS.pos.not_ge this⟩
  -- points on the two sides of a ray
  have hside : ∀ j (ν : ℝ), ν = c / 2 ∨ ν = -(c / 2) → ∃ z ∈ O j, 0 < (w j z).im * ν := by
    intro j ν hν
    let u : ℂ := (δ⁻¹ : ℝ) • (q j - bs)
    let d : ℂ := u * ⟨1, ν⟩
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ‖q j + r • d‖ < 1 := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      exact (continuous_norm.comp (by fun_prop : Continuous fun r : ℝ => q j + r • d)).tendsto' 0
        ‖q j‖ (by simp) |>.eventually (eventually_lt_nhds (hS.norm_lt j))
    obtain ⟨r, hr, hr0⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hw : w j (q j + r • d) = (δ : ℂ) + r • (⟨1, ν⟩ : ℂ) := by
      have e1 : u * conj u = 1 := by
        rw [Complex.mul_conj', hS.norm_dir]; simp
      have e2 : (q j - bs) * conj u = δ := hS.rayCoord_self j
      simp only [w, rayCoord, d, Complex.real_smul] at *
      linear_combination e2 + ((r : ℂ) * ⟨1, ν⟩) * e1
    have hre : (w j (q j + r • d)).re = δ + r := by rw [hw]; simp
    have him : (w j (q j + r • d)).im = r * ν := by rw [hw]; simp
    have hνc : |ν| = c / 2 := by
      rcases hν with rfl | rfl <;> simp [abs_of_pos (half_pos hc0)]
    have habs : |r * ν| < c * (δ + r) := by
      rw [abs_mul, hνc, abs_of_pos hr0]
      nlinarith [mul_pos hc0 hS.pos, mul_pos hc0 (show 0 < r from hr0)]
    refine ⟨q j + r • d, ⟨mem_closedBall_zero_iff.2 hr.le, ?_, ?_, ?_⟩, ?_⟩
    · show δ < (w j _).re
      rw [hre]; linarith [show (0 : ℝ) < r from hr0]
    · show (w j _).im < c * (w j _).re
      rw [hre, him]; exact (abs_lt.1 habs).2
    · show -(c * (w j _).re) < (w j _).im
      rw [hre, him]; exact (abs_lt.1 habs).1
    · rw [him, mul_assoc]
      exact mul_pos hr0 (by nlinarith [sq_abs ν, hνc, mul_pos hc0 hc0])
  have hhalfP : ∀ j, IsPathConnected (O j ∩ {z | 0 < (w j z).im}) := fun j => by
    refine ((hOconv j).inter (by simpa using hhalf j 0 1 0)).isPathConnected ?_
    obtain ⟨z, hz, h⟩ := hside j (c / 2) (Or.inl rfl)
    exact ⟨z, hz, (pos_of_mul_pos_left h (by linarith) : 0 < (w j z).im)⟩
  have hhalfM : ∀ j, IsPathConnected (O j ∩ {z | (w j z).im < 0}) := fun j => by
    refine ((hOconv j).inter (by simpa using hhalf j 0 (-1) 0)).isPathConnected ?_
    obtain ⟨z, hz, h⟩ := hside j (-(c / 2)) (Or.inr rfl)
    exact ⟨z, hz, show (w j z).im < 0 by nlinarith⟩
  -- transfer to the punctured disc
  have hemb : Topology.IsEmbedding (Subtype.val : puncturedDisc q → ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have himg : ∀ s : Set ℂ, s ⊆ puncturedDisc q →
      (Subtype.val : puncturedDisc q → ℂ) '' (Subtype.val ⁻¹' s) = s := fun s hs => by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hs
  have hOsub : ∀ j, O j ⊆ puncturedDisc q := fun j =>
    hcover ▸ (subset_iUnion O j).trans subset_union_right
  have hYsub : Y ⊆ puncturedDisc q := hcover ▸ subset_union_left
  have hYopen : IsOpen (Subtype.val ⁻¹' Y : Set (puncturedDisc q)) := by
    have e : (Subtype.val ⁻¹' Y : Set (puncturedDisc q)) =
        ⋂ j, (Subtype.val ⁻¹' outRay (q j) bs δ : Set (puncturedDisc q))ᶜ := by
      ext z; simp [Y, z.2.1]
    rw [e]
    refine isOpen_iInter_of_finite fun j => IsClosed.isOpen_compl (self := ?_)
    exact ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)).preimage
        ((hwc j).comp continuous_subtype_val)
  have hOopen : ∀ j, IsOpen (Subtype.val ⁻¹' O j : Set (puncturedDisc q)) := fun j => by
    have e : (Subtype.val ⁻¹' O j : Set (puncturedDisc q)) =
        (fun z : puncturedDisc q => w j z) ⁻¹'
          {x | δ < x.re ∧ x.im < c * x.re ∧ -(c * x.re) < x.im} := by
      ext z; simp [O, rayCone, w, z.2.1]
    rw [e]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_im (by fun_prop)).inter
        (isOpen_lt (by fun_prop) Complex.continuous_im))).preimage
          ((hwc j).comp continuous_subtype_val)
  have hsc : ∀ s : Set ℂ, s ⊆ puncturedDisc q → ContractibleSpace s →
      IsSimplyConnected (Subtype.val ⁻¹' s : Set (puncturedDisc q)) := fun s hs h => by
    rw [← hemb.isSimplyConnected_image, himg s hs]
    have := h
    exact (inferInstance : SimplyConnectedSpace s)
  have hpc : ∀ s : Set ℂ, s ⊆ puncturedDisc q → IsPathConnected s →
      IsPathConnected (Subtype.val ⁻¹' s : Set (puncturedDisc q)) := fun s hs h => by
    rw [hemb.isInducing.isPathConnected_iff, himg s hs]
    exact h
  obtain ⟨ψ, hψ⟩ := FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets_univ
    (Y₀ := (Subtype.val ⁻¹' Y : Set (puncturedDisc q)))
    (O := fun j => Subtype.val ⁻¹' O j)
    (Sm := fun j => Subtype.val ⁻¹' (O j ∩ {z | (w j z).im < 0}))
    (Sp := fun j => Subtype.val ⁻¹' (O j ∩ {z | 0 < (w j z).im}))
    hYopen hOopen
    (eq_univ_of_forall fun z => by
      have hz : (z : ℂ) ∈ Y ∪ ⋃ j, O j := hcover.symm ▸ z.2
      simpa only [mem_union, mem_preimage, mem_iUnion] using hz)
    (hsc Y hYsub (hYstar.contractibleSpace ⟨_, hbY⟩))
    (fun j => hsc _ (hOsub j) ((hOconv j).contractibleSpace
      ((hhalfP j).nonempty.mono inter_subset_left)))
    (fun i j hij => disjoint_left.2 fun z hi hj => hOne i j z hij hi.2 (hS.pos.trans hj.2.1)
      (abs_le.2 ⟨hj.2.2.2.le, hj.2.2.1.le⟩))
    (fun j => (hOopen j).inter (isOpen_lt ((Complex.continuous_im.comp (hwc j)).comp
      continuous_subtype_val) continuous_const))
    (fun j => (hOopen j).inter (isOpen_lt continuous_const
      ((Complex.continuous_im.comp (hwc j)).comp continuous_subtype_val)))
    (fun j => by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hY⟩
        exact ((hOY j z hz).1 hY).lt_or_gt.imp (⟨hz, ·⟩) (⟨hz, ·⟩)
      · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
        · exact ⟨hz, (hOY j z hz).2 h.ne⟩
        · exact ⟨hz, (hOY j z hz).2 h.ne'⟩)
    (fun j => disjoint_left.2 fun z hm hp => lt_asymm (a := (w j z).im) hm.2 hp.2)
    (fun j => hpc _ (inter_subset_left.trans (hOsub j)) (hhalfM j))
    (fun j => hpc _ (inter_subset_left.trans (hOsub j)) (hhalfP j))
    (y₀ := bs) hbY
  -- the meridians
  have ha := hS.isArcSystem
  have hmer : ∀ j, ∃ (τ : I) (hτ : IsMeridianAt q (straightArc bs (q j)) j τ),
      ψ (MulOpposite.unop (loopClass (meridianPath (straightArc bs (q j)) (q j) τ (ha.2.1 j).1)
        (hτ.mem ha))) = FreeGroup.of j := by
    intro j
    obtain ⟨ρ, ⟨h1, h2, h3⟩, hρ0⟩ : ∃ ρ, (ρ < δ * c ∧ ρ < 1 - ‖q j‖ ∧
        ∀ i, i ≠ j → ρ < ‖q i - q j‖) ∧ ρ ∈ Ioi (0 : ℝ) := by
      refine (((Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (mul_pos hS.pos hc0))).and
        ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (sub_pos.2 (hS.norm_lt j)))).and
          (Filter.eventually_all.2 fun i => ?_))).and eventually_mem_nhdsWithin).exists
      rcases eq_or_ne i j with h | h
      · exact Filter.Eventually.of_forall fun _ hne => absurd h hne
      · exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds
          (norm_pos_iff.2 (sub_ne_zero.2 (hS.injective.ne h))))).mono fun _ hc _ => hc
    have hρ0' : (0 : ℝ) < ρ := hρ0
    have hρδ : ρ < δ := h1.trans_le (mul_le_of_le_one_right hS.pos.le hc1.le)
    let τ : I := ⟨1 - ρ / δ, sub_nonneg.2 ((div_le_one hS.pos).2 hρδ.le),
      sub_le_self _ (div_nonneg hρ0'.le hS.pos.le)⟩
    let u : ℂ := (δ⁻¹ : ℝ) • (q j - bs)
    have hu : u * conj u = 1 := by rw [Complex.mul_conj', hS.norm_dir]; simp
    have hτa : straightArc bs (q j) τ - q j = (-ρ : ℝ) • u := by
      simp only [straightArc_apply, τ, u, Complex.real_smul]
      have : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.pos.ne'
      push_cast
      field_simp
      ring
    have hτn : ‖straightArc bs (q j) τ - q j‖ = ρ := by
      rw [hτa, norm_smul, hS.norm_dir, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hρ0']
    have hτ : IsMeridianAt q (straightArc bs (q j)) j τ := by
      refine ⟨hτn ▸ hρ0', hτn ▸ closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith),
        fun i hi h => ?_, fun t ht => ?_⟩
      · rw [hτn, mem_closedBall_iff_norm] at h
        exact (h3 i hi).not_ge h
      · rw [hτn, mem_closedBall_iff_norm, straightArc_apply,
          show (bs : ℂ) + (t : ℝ) • (q j - bs) - q j = (-(1 - (t : ℝ))) • (q j - bs) by
            rw [neg_smul, sub_smul, one_smul]; abel,
          norm_smul, hS.dist_eq, norm_neg, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
        have : 1 - ρ / δ ≤ (t : ℝ) := ht
        exact (mul_le_mul_of_nonneg_right (show 1 - (t : ℝ) ≤ ρ / δ by linarith) hS.pos.le).trans_eq
          (div_mul_cancel₀ ρ hS.pos.ne')
    refine ⟨τ, hτ, ?_⟩
    let γ := (meridianPath (straightArc bs (q j)) (q j) τ (ha.2.1 j).1).subtypeMk (hτ.mem ha)
    -- the coordinate along the circle
    have hcirc : ∀ t : I, 1 / 3 < (t : ℝ) → (t : ℝ) ≤ 2 / 3 →
        (w j (γ t)).re = δ - ρ * Real.cos (2 * Real.pi * (3 * t - 1)) ∧
        (w j (γ t)).im = -(ρ * Real.sin (2 * Real.pi * (3 * t - 1))) := by
      intro t ht1 ht2
      have e : (γ t : ℂ) = q j + (straightArc bs (q j) τ - q j) *
          Circle.exp (2 * Real.pi * (3 * (t : ℝ) - 1)) := by
        show meridianCurve _ _ _ _ = _
        rw [meridianCurve, if_neg (not_le.2 ht1), if_pos ht2]
      have hw : w j (γ t) = (δ : ℂ) +
          ((-ρ : ℝ) : ℂ) * Circle.exp (2 * Real.pi * (3 * (t : ℝ) - 1)) := by
        have e2 : (q j - bs) * conj u = δ := hS.rayCoord_self j
        simp only [w, rayCoord]
        rw [e, hτa, Complex.real_smul]
        linear_combination e2 +
          ((-ρ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * (3 * (t : ℝ) - 1)) : ℂ) * hu
      rw [hw, Circle.coe_exp, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      constructor <;> ring
    have hball : ∀ t : I, 1 / 3 < (t : ℝ) → (t : ℝ) ≤ 2 / 3 → ∀ i, i ≠ j →
        (γ t : ℂ) ∉ outRay (q i) bs δ := by
      intro t ht1 ht2 i hij hi
      obtain ⟨hre, him⟩ := hcirc t ht1 ht2
      refine hcone j i (Ne.symm hij) (γ t) δ _ hS.pos (hS.pos.trans_le hi.2) ?_ (by
        rw [hS.norm_sub_smul_dir, hi.1, abs_zero]
        exact mul_nonneg hc0.le (hS.pos.le.trans hi.2))
      rw [show δ • ((δ⁻¹ : ℝ) • (q j - bs)) = q j - bs by
        rw [smul_smul, mul_inv_cancel₀ hS.pos.ne', one_smul], sub_sub_sub_cancel_right]
      show ‖meridianCurve _ _ _ _ - q j‖ ≤ _
      rw [meridianCurve, if_neg (not_le.2 ht1), if_pos ht2, add_sub_cancel_left, norm_mul,
        Circle.norm_coe, mul_one, hτn]
      linarith
    let t₁ : I := ⟨11 / 24, by norm_num, by norm_num⟩
    let t₂ : I := ⟨13 / 24, by norm_num, by norm_num⟩
    have hπ := Real.pi_pos
    have hYmem : ∀ t : I, (t : ℝ) ≤ 11 / 24 ∨ 13 / 24 ≤ (t : ℝ) → (γ t : ℂ) ∈ Y := by
      intro t ht
      refine ⟨(γ t).2.1, mem_iInter.2 fun i hi => ?_⟩
      by_cases hmid : 1 / 3 < (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3
      · rcases eq_or_ne i j with rfl | hij
        · obtain ⟨hre, him⟩ := hcirc t hmid.1 hmid.2
          have h0 : Real.sin (2 * Real.pi * (3 * (t : ℝ) - 1)) = 0 := by
            have := hi.1
            rw [show (rayCoord (q i) bs δ (γ t)).im = (w i (γ t)).im from rfl, him, neg_eq_zero,
              mul_eq_zero] at this
            exact this.resolve_left hρ0'.ne'
          rcases ht with ht | ht
          · have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (3 * (t : ℝ) - 1))
              (by nlinarith) (by nlinarith)
            linarith
          · rcases eq_or_lt_of_le hmid.2 with h | h
            · have := hi.2
              rw [show (rayCoord (q i) bs δ (γ t)).re = (w i (γ t)).re from rfl, hre, h,
                show 2 * Real.pi * (3 * (2 / 3 : ℝ) - 1) = 2 * Real.pi by ring,
                Real.cos_two_pi] at this
              linarith
            · have := Real.sin_neg_of_neg_of_neg_pi_lt
                (x := 2 * Real.pi * (3 * (t : ℝ) - 1) - 2 * Real.pi) (by nlinarith) (by nlinarith)
              rw [Real.sin_sub_two_pi] at this
              linarith
        · exact hball t hmid.1 hmid.2 i hij hi
      · have harc : ∃ s : I, s ≤ τ ∧ (γ t : ℂ) = straightArc bs (q j) s := by
          have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → projIcc (0 : ℝ) 1 zero_le_one (x * τ) ≤ τ := by
            intro x hx0 hx1
            rw [projIcc_of_mem _ ⟨mul_nonneg hx0 τ.2.1, mul_le_one₀ hx1 τ.2.1 τ.2.2⟩]
            exact Subtype.coe_le_coe.1 (mul_le_of_le_one_left τ.2.1 hx1)
          show ∃ s, s ≤ τ ∧ meridianCurve _ _ _ _ = _
          rw [not_and_or, not_lt, not_le] at hmid
          rcases hmid with h | h
          · exact ⟨_, key (3 * t) (by linarith [t.2.1]) (by linarith),
              by rw [meridianCurve, if_pos h]⟩
          · exact ⟨_, key (3 * (1 - t)) (by linarith [t.2.2]) (by linarith),
              by rw [meridianCurve, if_neg (by linarith), if_neg h.not_ge]⟩
        obtain ⟨s, hs, hγ⟩ := harc
        have hn : ‖(γ t : ℂ) - bs‖ = (s : ℝ) * δ := by
          rw [hγ, straightArc_apply, add_sub_cancel_left, norm_smul, hS.dist_eq,
            Real.norm_of_nonneg s.2.1]
        have h4 := (Complex.re_le_norm (w i (γ t))).trans_eq ((hS.norm_rayCoord i (γ t)).trans hn)
        have hs' : (s : ℝ) ≤ 1 - ρ / δ := hs
        have h5 : (s : ℝ) * δ ≤ δ - ρ := by
          calc (s : ℝ) * δ ≤ (1 - ρ / δ) * δ := mul_le_mul_of_nonneg_right hs' hS.pos.le
            _ = δ - ρ := by rw [sub_mul, one_mul, div_mul_cancel₀ ρ hS.pos.ne']
        linarith [hi.2]
    have hOmem : ∀ t : I, 11 / 24 ≤ (t : ℝ) → (t : ℝ) ≤ 13 / 24 → (γ t : ℂ) ∈ O j := by
      intro t h1' h2'
      obtain ⟨hre, him⟩ := hcirc t (by linarith) (by linarith)
      have hcos : Real.cos (2 * Real.pi * (3 * (t : ℝ) - 1)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
      have hsin := Real.abs_sin_le_one (2 * Real.pi * (3 * (t : ℝ) - 1))
      have him' : |(w j (γ t)).im| ≤ ρ := by
        rw [him, abs_neg, abs_mul, abs_of_pos hρ0']
        exact mul_le_of_le_one_right hρ0'.le hsin
      have hre' : δ < (w j (γ t)).re := by rw [hre]; nlinarith
      have : ρ < c * (w j (γ t)).re := by nlinarith
      exact ⟨(γ t).2.1, hre', (abs_le.1 him').2.trans_lt this,
        (neg_lt_neg this).trans_le (abs_le.1 him').1⟩
    have hle : ∀ (x y : I), x ≤ y → ∀ t, γ.subpath x y t ∈ γ '' Icc x y := fun x y hxy t => by
      rw [← Path.range_subpath_of_le γ x y hxy]; exact mem_range_self t
    let ζm : Path bs (γ t₁) := (γ.subpath 0 t₁).cast γ.source.symm rfl
    let ζp : Path bs (γ t₂) := ((γ.subpath t₂ 1).cast rfl γ.target.symm).symm
    have hend : ∀ (ν : I), (ν = t₁ ∨ ν = t₂) → (w j (γ ν)).im =
        if ν = t₁ then -(ρ * Real.sin (3 * Real.pi / 4)) else ρ * Real.sin (3 * Real.pi / 4) := by
      intro ν hν
      have hne : t₂ ≠ t₁ := fun e => by
        have := congrArg Subtype.val e
        norm_num [t₁, t₂] at this
      rcases hν with rfl | rfl
      · rw [if_pos rfl, (hcirc t₁ (by norm_num [t₁]) (by norm_num [t₁])).2]
        rw [show 2 * Real.pi * (3 * ((t₁ : I) : ℝ) - 1) = 3 * Real.pi / 4 by
          simp only [t₁]; ring]
      · rw [if_neg hne, (hcirc t₂ (by norm_num [t₂]) (by norm_num [t₂])).2]
        rw [show 2 * Real.pi * (3 * ((t₂ : I) : ℝ) - 1) = 2 * Real.pi - 3 * Real.pi / 4 by
          simp only [t₂]; ring, Real.sin_two_pi_sub]
        ring
    have hsin34 : 0 < Real.sin (3 * Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hmain := hψ j ζm (γ.subpath t₁ t₂) ζp
      (fun t => by
        obtain ⟨x, hx, e⟩ := hle 0 t₁ bot_le t
        show (ζm t : ℂ) ∈ Y
        rw [show ζm t = γ.subpath 0 t₁ t from rfl, ← e]
        exact hYmem x (Or.inl hx.2))
      (fun t => by
        obtain ⟨x, hx, e⟩ := hle t₁ t₂ (Subtype.coe_le_coe.1 (by norm_num [t₁, t₂])) t
        show (γ.subpath t₁ t₂ t : ℂ) ∈ O j
        rw [← e]
        exact hOmem x hx.1 hx.2)
      (fun t => by
        obtain ⟨x, hx, e⟩ := hle t₂ 1 le_top (unitInterval.symm t)
        show (ζp t : ℂ) ∈ Y
        rw [show ζp t = γ.subpath t₂ 1 (unitInterval.symm t) from rfl, ← e]
        exact hYmem x (Or.inr hx.1))
      ⟨hOmem t₁ le_rfl (by norm_num [t₁]), by
        show (w j (γ t₁)).im < 0
        rw [hend t₁ (Or.inl rfl), if_pos rfl]
        exact neg_lt_zero.2 (mul_pos hρ0' hsin34)⟩
      ⟨hOmem t₂ (by norm_num [t₂]) le_rfl, by
        show 0 < (w j (γ t₂)).im
        rw [hend t₂ (Or.inr rfl), if_neg fun e => by
          have := congrArg Subtype.val e
          norm_num [t₁, t₂] at this]
        exact mul_pos hρ0' hsin34⟩
    refine Eq.trans (congrArg ψ (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 ?_))) hmain
    have H : ((γ.subpath 0 t₁).trans (γ.subpath t₁ t₂)).trans (γ.subpath t₂ 1) |>.Homotopic
        (γ.subpath 0 1) :=
      (Path.Homotopic.hcomp ⟨Path.Homotopy.subpathTransSubpath γ 0 t₁ t₂⟩
        (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.subpathTransSubpath γ 0 t₂ 1⟩
    refine (Path.Homotopic.of_forall_eq ?_ ?_ H).symm
    · intro t
      simp only [ζm, ζp, Path.trans_apply, Path.cast_coe, Path.symm_symm]
    · intro t
      rw [Path.subpath_zero_one]
      rfl
  choose τ hτ hval using hmer
  let L : (FundamentalGroup (puncturedDisc q) bs)ᵐᵒᵖ ≃* FreeGroup (Fin k) :=
    (MulEquiv.op ψ).trans (MulEquiv.inv' _).symm
  let ι : FreeGroup (Fin k) →* FreeGroup (Fin k) :=
    FreeGroup.lift fun i => (FreeGroup.of i)⁻¹
  have hι : ∀ g, ι (ι g) = g := fun g => by
    have : ι.comp ι = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by simp [ι]
    exact DFunLike.congr_fun this g
  have hcomp : L.toMonoidHom.comp e = ι := FreeGroup.ext_hom _ _ fun i => by
    simp [L, ι, (isMeridianHom_iff ha hτ).1 he i, hval i]
  have hbij : Function.Bijective (L ∘ e) := by
    rw [show (L : _ → _) ∘ e = ι from congrArg DFunLike.coe hcomp]
    exact Function.Involutive.bijective hι
  exact (L.bijective.of_comp_iff' e).1 hbij

end IsStar

end LinkHomotopy.Plane

end
