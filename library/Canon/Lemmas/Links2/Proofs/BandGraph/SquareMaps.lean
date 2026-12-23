/-
Maps of the plane near the square and near the ends of its bands.
-/
import Canon.Lemmas.Links2.Proofs.BandGraph.Squares
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyUnion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps of the square

A band that is attached to a side of the square `[-1, 1] × [-1, 1]` need not leave it through the
middle and at a right angle.  Diffeomorphisms of the plane that map the square to itself make it do
so, on all four sides at once.

## Main results

* `Published2.Links.BandGraph.exists_sideMap`: a diffeomorphism at one side of the square with given
  values near a segment of this side.
* `Published2.Links.BandGraph.exists_squareMap`: the diffeomorphisms at the four sides together.
* `Published2.Links.BandGraph.exists_squeeze`: a map that brings a large square close to the square.
* `Published2.Links.BandGraph.exists_glued`: changing a map near the two ends of a rectangle.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BandGraph

open Canon.Skein.BandModel _root_.Manifold

/-- The points of a rectangle of the plane `[a, b] × [-1, 1]`. -/
def rect (a b : ℝ) : Set Plane := {p | p 0 ∈ Icc a b ∧ |p 1| ≤ 1}

/-- A neighbourhood of the rectangle that is a rectangle itself. -/
def openRect (a b δ : ℝ) : Set Plane := {p | p 0 ∈ Ioo (a - δ) (b + δ) ∧ |p 1| < 1 + δ}

/-- The larger rectangle is open. -/
theorem isOpen_openRect (a b δ : ℝ) : IsOpen (openRect a b δ) :=
  show IsOpen ((fun p : Plane => p 0) ⁻¹' Ioo (a - δ) (b + δ) ∩ {p : Plane | |p 1| < 1 + δ}) from
  (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

/-- The rectangle is compact. -/
theorem isCompact_rect (a b : ℝ) : IsCompact (rect a b) := by
  have h : rect a b = (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) '' (Icc a b ×ˢ Icc (-1) 1) := by
    ext p
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨(p 0, p 1), ⟨h0, abs_le.1 h1⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨q, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, abs_le.2 h1⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- A neighbourhood of a rectangle contains a larger rectangle. -/
theorem eventually_openRect_subset {a b : ℝ} (hab : a ≤ b) {N : Set Plane}
    (hN : N ∈ 𝓝ˢ (rect a b)) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), openRect a b δ ⊆ N := by
  obtain ⟨O, hO, hKO, hON⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨δ, hδ, h⟩ := (isCompact_rect a b).exists_thickening_subset_open hO hKO
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with η hη p hp
  refine hON (h (mem_thickening_iff.2
    ⟨!₂[max a (min b (p 0)), max (-1) (min 1 (p 1))], ⟨?_, ?_⟩, ?_⟩))
  · exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨h3, h4⟩ := abs_lt.1 h3
    have k0 : |p 0 - max a (min b (p 0))| ≤ η := by
      rcases le_total b (p 0) with h | h
      · rw [min_eq_left h, max_eq_right hab, abs_le]
        constructor <;> linarith [hη.1]
      · rw [min_eq_right h]
        rcases le_total a (p 0) with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]
          exact hη.1.le
        · rw [max_eq_left h', abs_le]
          constructor <;> linarith [hη.1]
    have k1 : |p 1 - max (-1) (min 1 (p 1))| ≤ η := by
      rcases le_total 1 (p 1) with h | h
      · rw [min_eq_left h, max_eq_right (by norm_num), abs_le]
        constructor <;> linarith [hη.1]
      · rw [min_eq_right h]
        rcases le_total (-1) (p 1) with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]
          exact hη.1.le
        · rw [max_eq_left h', abs_le]
          constructor <;> linarith [hη.1]
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    have h5 := pow_le_pow_left₀ (abs_nonneg _) k0 2
    have h6 := pow_le_pow_left₀ (abs_nonneg _) k1 2
    have h7 : η ^ 2 < (δ / 2) ^ 2 := pow_lt_pow_left₀ hη.2 hη.1.le two_ne_zero
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h5 h6 ⊢
    nlinarith

/-- A map on the rectangle determines its derivative, at the boundary too. -/
theorem uniqueDiffOn_rect {a b : ℝ} (hab : a < b) : UniqueDiffOn ℝ (rect a b) := by
  refine uniqueDiffOn_convex ?_ ⟨!₂[(a + b) / 2, 0], ?_⟩
  · have h : rect a b = EuclideanSpace.proj (𝕜 := ℝ) 0 ⁻¹' Icc a b ∩
        EuclideanSpace.proj (𝕜 := ℝ) 1 ⁻¹' Icc (-1) 1 := by
      ext p
      simp only [rect, mem_ofPred_eq, mem_inter_iff, mem_preimage, abs_le, mem_Icc]
      rfl
    rw [h]
    exact ((convex_Icc a b).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Icc (-1) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  · refine mem_interior.2 ⟨openRect a b 0, fun p hp => ⟨⟨?_, ?_⟩, ?_⟩, isOpen_openRect _ _ _, ?_⟩
    · linarith [hp.1.1]
    · linarith [hp.1.2]
    · linarith [hp.2]
    · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith

/-- The first unit vector. -/
abbrev e₀ : Plane := !₂[1, 0]

/-- The second unit vector. -/
abbrev e₁ : Plane := !₂[0, 1]

/-- The map of the plane that multiplies the coordinates with two numbers. -/
def scale (a b : ℝ) : Plane →L[ℝ] Plane :=
  a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀ +
    b • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e₁

/-- The values of the map. -/
theorem scale_apply (a b : ℝ) (p : Plane) : scale a b p = !₂[a * p 0, b * p 1] := by
  ext i; fin_cases i <;> simp [scale]

/-- The determinant of a linear map of the plane. -/
theorem det_eq (A : Plane →L[ℝ] Plane) : A.det = A e₀ 0 * A e₁ 1 - A e₁ 0 * A e₀ 1 := by
  have h0 : (EuclideanSpace.single 0 1 : Plane) = e₀ := by ext i; fin_cases i <;> simp
  have h1 : (EuclideanSpace.single 1 1 : Plane) = e₁ := by ext i; fin_cases i <;> simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h0, h1]

/-- The velocity of a horizontal line. -/
theorem hasDerivAt_fst (s t : ℝ) : HasDerivAt (fun s : ℝ => (!₂[s, t] : Plane)) e₀ s := by
  have h := ((hasDerivAt_id s).smul_const e₀).add_const (!₂[0, t] : Plane)
  rw [one_smul] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  ext i; fin_cases i <;> simp

/-- The velocity of a vertical line. -/
theorem hasDerivAt_snd (s t : ℝ) : HasDerivAt (fun t : ℝ => (!₂[s, t] : Plane)) e₁ t := by
  have h := ((hasDerivAt_id t).smul_const e₁).add_const (!₂[s, 0] : Plane)
  rw [one_smul] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  ext i; fin_cases i <;> simp

/-- The derivative along the first coordinate. -/
theorem hasDerivAt_comp_fst {G : Plane → Plane} {s t : ℝ} (h : DifferentiableAt ℝ G !₂[s, t])
    (i : Fin 2) : HasDerivAt (fun s : ℝ => G !₂[s, t] i) (fderiv ℝ G !₂[s, t] e₀ i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
    (h.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_fst s t))

/-- The derivative along the second coordinate. -/
theorem hasDerivAt_comp_snd {G : Plane → Plane} {s t : ℝ} (h : DifferentiableAt ℝ G !₂[s, t])
    (i : Fin 2) : HasDerivAt (fun t : ℝ => G !₂[s, t] i) (fderiv ℝ G !₂[s, t] e₁ i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (h.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_snd s t))

/-- The part of the plane at the right side of the square, up to the line at distance `ε`. -/
def sector (ε : ℝ) : Set Plane := {p | |p 1| < p 0 ∧ p 0 < 1 + ε}

/-- The part at the right side is open. -/
theorem isOpen_sector (ε : ℝ) : IsOpen (sector ε) :=
  show IsOpen ({p : Plane | |p 1| < p 0} ∩ {p : Plane | p 0 < 1 + ε}) from
  (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

/-- **A diffeomorphism at the right side of the square** with given values near a segment.  Let `T`
be a map near the segment `0 × [-1, 1]` that takes it into the inside of the side `1 × [-1, 1]` and
increases in both coordinates.  Then a diffeomorphism of the plane, the identity outside a part of
the plane at this side, takes the points near the middle segment `1 × [-m, m]` of the side to the
values of `T`, and it keeps the two half planes at the side. -/
theorem exists_sideMap {T : Plane → Plane} {δ : ℝ} (hδ : 0 < δ)
    (hT : ContDiffOn ℝ ∞ T (openRect 0 0 δ))
    (h0 : ∀ t, |t| < 1 + δ → T !₂[0, t] 0 = 1) (h1 : ∀ t, |t| ≤ 1 → |T !₂[0, t] 1| < 1)
    (hs : ∀ p ∈ openRect 0 0 δ, 0 < fderiv ℝ T p e₀ 0)
    (ht : ∀ t, |t| ≤ 1 → 0 < fderiv ℝ T !₂[0, t] e₁ 1) {m ε : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hε : 0 < ε) :
    ∃ Θ : ℝ → Plane → Plane, IsSupportedFamily (sector ε) Θ ∧ (∀ p, Θ 1 p 0 ≤ 1 ↔ p 0 ≤ 1) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ openRect 0 0 η, Θ 1 !₂[1 + p 0, m * p 1] = T p := by
  have hmem {t : ℝ} (h : |t| < 1 + δ) : (!₂[0, t] : Plane) ∈ openRect 0 0 δ :=
    ⟨⟨by simpa, by simpa⟩, by simpa⟩
  have hd {p : Plane} (hp : p ∈ openRect 0 0 δ) : HasFDerivAt T (fderiv ℝ T p) p :=
    ((hT.contDiffAt ((isOpen_openRect _ _ _).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  -- the map near the segment `1 × [-m, m]`
  set A : Plane → Plane := fun q => scale 1 m⁻¹ q + -e₀ with hA
  have hA' (q : Plane) : A q = !₂[q 0 - 1, q 1 / m] := by
    ext i; fin_cases i <;> simp [hA, scale_apply, div_eq_inv_mul, sub_eq_add_neg]
  have hAd (q : Plane) : HasFDerivAt A (scale 1 m⁻¹) q := (scale 1 m⁻¹).hasFDerivAt.add_const _
  have hAc : ContDiff ℝ ∞ A := (scale 1 m⁻¹).contDiff.add contDiff_const
  set W : Set Plane := A ⁻¹' openRect 0 0 δ with hW
  have hWo : IsOpen W := (isOpen_openRect _ _ _).preimage hAc.continuous
  set K : Set Plane := (fun y : ℝ => (!₂[1, y] : Plane)) '' Icc (-m) m with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hAK (y : ℝ) : A !₂[1, y] = !₂[0, y / m] := by rw [hA']; simp
  have hym {y : ℝ} (hy : y ∈ Icc (-m) m) : |y / m| ≤ 1 := by
    rw [abs_div, abs_of_pos hm]
    exact (div_le_one hm).2 (abs_le.2 hy)
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hW, mem_preimage, hAK]
    exact hmem ((hym hy).trans_lt (by linarith))
  set f : ℝ → Plane → Plane := fun r q => (1 - r) • q + r • T (A q) with hf
  have hfc : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    have h2 : ContDiffOn ℝ ∞ (fun x : ℝ × Plane => T (A x.2)) (univ ×ˢ W) :=
      hT.comp (hAc.comp contDiff_snd).contDiffOn fun x hx => hx.2
    exact ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul h2)
  -- the derivatives along the segment `0 × [-1, 1]`
  have hcomp {t : ℝ} (h : |t| < 1 + δ) (i : Fin 2) :
      HasDerivAt (fun t : ℝ => T !₂[0, t] i) (fderiv ℝ T !₂[0, t] e₁ i) t :=
    hasDerivAt_comp_snd (hd (hmem h)).differentiableAt i
  have hflat {t : ℝ} (h : |t| ≤ 1) : fderiv ℝ T !₂[0, t] e₁ 0 = 0 := by
    refine (hcomp (h.trans_lt (by linarith)) 0).unique
      ((hasDerivAt_const t 1).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |t| < 1 + δ by linarith)] with s hs using h0 s hs
  have hmono : StrictMonoOn (fun t : ℝ => T !₂[0, t] 1) (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t h =>
      (hcomp ((abs_le.2 h).trans_lt (by linarith)) 1).continuousAt.continuousWithinAt)
        fun t h => ?_
    have h' : |t| ≤ 1 := abs_le.2 (interior_subset h : t ∈ Icc (-1 : ℝ) 1)
    rw [(hcomp (h'.trans_lt (by linarith)) 1).deriv]
    exact ht t h'
  have hval (r y : ℝ) : f r !₂[1, y] = (1 - r) • !₂[1, y] + r • T !₂[0, y / m] := by
    simp only [hf, hAK]
  have hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (f r) K := by
    intro r hr
    have hsm : StrictMonoOn (fun y : ℝ => (1 - r) * y + r * T !₂[0, y / m] 1) (Icc (-m) m) := by
      intro y hy y' hy' hlt
      have h2 : T !₂[0, y / m] 1 < T !₂[0, y' / m] 1 :=
        hmono (abs_le.1 (hym hy)) (abs_le.1 (hym hy')) (div_lt_div_of_pos_right hlt hm)
      rcases hr.1.eq_or_lt with rfl | h
      · simpa using hlt
      · have h3 := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hr.2)
        have h4 := mul_lt_mul_of_pos_left h2 h
        exact add_lt_add_of_le_of_lt h3 h4
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    have h' := congrArg (fun p : Plane => p 1) h
    simp only [hval] at h'
    rw [hsm.injOn hy hy' (by simpa using h')]
  have hder : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, Bijective (fderiv ℝ (f r) q) := by
    rintro r hr _ ⟨y, hy, rfl⟩
    have hy' := hym hy
    have hy1 : |y / m| < 1 + δ := hy'.trans_lt (by linarith)
    have h2 : HasFDerivAt (f r) ((1 - r) • ContinuousLinearMap.id ℝ Plane +
        r • (fderiv ℝ T !₂[0, y / m]).comp (scale 1 m⁻¹)) !₂[1, y] := by
      refine ((hasFDerivAt_id _).const_smul (1 - r)).add (HasFDerivAt.const_smul ?_ r)
      have h3 := hd (hmem hy1)
      rw [← hAK] at h3 ⊢
      exact h3.comp _ (hAd _)
    rw [h2.fderiv]
    have hb : Injective ((1 - r) • ContinuousLinearMap.id ℝ Plane +
        r • (fderiv ℝ T !₂[0, y / m]).comp (scale 1 m⁻¹)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h4 : fderiv ℝ T !₂[0, y / m] (scale 1 m⁻¹ v) =
          v 0 • fderiv ℝ T !₂[0, y / m] e₀ + (m⁻¹ * v 1) • fderiv ℝ T !₂[0, y / m] e₁ := by
        rw [← map_smul, ← map_smul, ← map_add, scale_apply]
        congr 1
        ext i; fin_cases i <;> simp
      have h5 := congrArg (fun p : Plane => p 0) hv
      have h6 := congrArg (fun p : Plane => p 1) hv
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, h4, hflat hy', mul_zero, add_zero] at h5 h6
      have hpos {a : ℝ} (ha : 0 < a) : 0 < 1 - r + r * a := by
        rcases hr.2.eq_or_lt with rfl | h
        · simpa using ha
        · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hr.1 ha.le)
      have hv0 : v 0 = 0 := by
        have h := hs _ (hmem hy1)
        refine (mul_eq_zero.1 (?_ : (1 - r + r * fderiv ℝ T !₂[0, y / m] e₀ 0) * v 0 =
          0)).resolve_left (hpos h).ne'
        linear_combination h5
      have hv1 : v 1 = 0 := by
        have h := mul_pos (inv_pos.2 hm) (ht _ hy')
        refine (mul_eq_zero.1 (?_ : (1 - r + r * (m⁻¹ * fderiv ℝ T !₂[0, y / m] e₁ 1)) * v 1 =
          0)).resolve_left (hpos h).ne'
        rw [hv0] at h6
        linear_combination h6
      ext i; fin_cases i
      exacts [hv0, hv1]
    exact ⟨hb, (LinearMap.injective_iff_surjective (f := ((1 - r) • ContinuousLinearMap.id ℝ Plane +
        r • (fderiv ℝ T !₂[0, y / m]).comp (scale 1 m⁻¹)).toLinearMap)).1 hb⟩
  have hmaps : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, f r q ∈ sector ε ∨ q ∈ (∅ : Set Plane) := by
    rintro r hr _ ⟨y, hy, rfl⟩
    have h2 := h1 _ (hym hy)
    have h3 := h0 _ ((hym hy).trans_lt (by linarith))
    have h4 : |y| < 1 := (abs_le.2 hy).trans_lt hm1
    refine .inl ⟨?_, ?_⟩
    · simp only [hval, PiLp.add_apply, PiLp.smul_apply, h3]
      simp only [smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, sub_add_cancel]
      exact abs_lt.2 (convex_Ioo (-1 : ℝ) 1 (abs_lt.1 h4) (abs_lt.1 h2) (sub_nonneg.2 hr.2) hr.1
        (sub_add_cancel 1 r))
    · simp only [hval, PiLp.add_apply, PiLp.smul_apply, h3]
      simp
      exact hε
  obtain ⟨Θ, τ, hΘ, hside, -, -, hτ, -, hev⟩ := exists_supportedFamily_extending hKc hWo hKW hfc
    (fun y _ => by simp [hf]) (isOpen_sector ε) isOpen_empty (fun _ y hy => hy.1.elim)
    hinj hder hmaps
  -- points on the two sides of the line `x = 1` stay there
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ W, f r q 0 = 1 ↔ q 0 = 1 := by
    intro r hr q hq
    set t := q 1 / m
    have hb : |t| < 1 + δ := by
      have h := hq.2
      rwa [hA'] at h
    have hq0 : |q 0 - 1| < δ := by
      have h := hq.1
      rw [hA'] at h
      exact abs_lt.2 ⟨by simpa using h.1, by simpa using h.2⟩
    have hst : StrictMonoOn (fun s : ℝ => T !₂[s, t] 0) (Ioo (-δ) δ) := by
      have hm' {s : ℝ} (h : s ∈ Ioo (-δ) δ) : (!₂[s, t] : Plane) ∈ openRect 0 0 δ :=
        ⟨by simpa using h, by simpa using hb⟩
      have h' {s : ℝ} (h : s ∈ Ioo (-δ) δ) :
          HasDerivAt (fun s : ℝ => T !₂[s, t] 0) (fderiv ℝ T !₂[s, t] e₀ 0) s :=
        hasDerivAt_comp_fst (hd (hm' h)).differentiableAt 0
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun s h => (h' h).continuousAt.continuousWithinAt) fun s h => ?_
      rw [interior_Ioo] at h
      rw [(h' h).deriv]
      exact hs _ (hm' h)
    have h2 : f r q 0 = (1 - r) * q 0 + r * T !₂[q 0 - 1, t] 0 := by
      simp only [hf, hA', t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h3 := h0 t hb
    have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    rw [h2]
    constructor
    · intro h
      rcases lt_trichotomy (q 0) 1 with hlt | heq | hgt
      · have h4 := hst (abs_lt.1 hq0) h00 (by linarith)
        simp only [h3] at h4
        rcases hr.1.eq_or_lt with rfl | hr0
        · linarith
        · nlinarith [hr.2]
      · exact heq
      · have h4 := hst h00 (abs_lt.1 hq0) (by linarith)
        simp only [h3] at h4
        rcases hr.1.eq_or_lt with rfl | hr0
        · linarith
        · nlinarith [hr.2]
    · intro h
      rw [h, sub_self, h3]
      ring
  refine ⟨Θ, hΘ, fun p => ?_, ?_⟩
  · have h := hside (EuclideanSpace.proj 0) 1 e₀ (by simp) ?_ hline 1 p
    · simp only [EuclideanSpace.coe_proj] at h
      rw [← sub_nonpos, ← sub_nonpos (a := p 0), ← sign_nonpos_iff, h, sign_nonpos_iff]
    · have h2 : ‖(EuclideanSpace.proj 0 : StrongDual ℝ Plane)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa using PiLp.norm_apply_le v 0
      have h3 : ‖e₀‖ = 1 := by simp [EuclideanSpace.norm_eq]
      rwa [h3, mul_one]
  · have h2 : Tendsto (fun p : Plane => (!₂[1 + p 0, m * p 1] : Plane)) (𝓝ˢ (rect 0 0)) (𝓝ˢ K) := by
      refine Continuous.tendsto_nhdsSet (by fun_prop) fun p hp => ⟨m * p 1, ?_, ?_⟩
      · refine abs_le.1 ?_
        rw [abs_mul, abs_of_pos hm]
        exact mul_le_of_le_one_right hm.le hp.2
      · have h : p 0 = 0 := le_antisymm hp.1.2 hp.1.1
        simp [h]
    filter_upwards [eventually_openRect_subset le_rfl (h2.eventually hev)] with η hη p hp
    have h3 : Θ 1 !₂[1 + p 0, m * p 1] = f (τ 1) !₂[1 + p 0, m * p 1] := hη hp 1
    rw [h3, hτ]
    have h4 : A !₂[1 + p 0, m * p 1] = p := by
      rw [hA']
      ext i; fin_cases i <;> simp [hm.ne']
    simp only [hf, h4, sub_self, zero_smul, one_smul, zero_add]

/-- A quarter turn as a linear isomorphism. -/
def turn (k : Fin 4) : Plane ≃ₗ[ℝ] Plane where
  toFun := quarterTurn k
  invFun := quarterTurn (-k)
  map_add' p q := by ext i; fin_cases k <;> fin_cases i <;> simp [quarterTurn] <;> ring
  map_smul' c p := by ext i; fin_cases k <;> fin_cases i <;> simp [quarterTurn]
  left_inv p := by ext i; fin_cases k <;> fin_cases i <;> simp [quarterTurn]
  right_inv p := by ext i; fin_cases k <;> fin_cases i <;> simp [quarterTurn]

/-- A quarter turn preserves the orientation. -/
theorem det_turn (k : Fin 4) : LinearMap.det (turn k).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  fin_cases k <;> simp [LinearMap.toMatrix_apply, turn, quarterTurn]

/-- A quarter turn preserves the squares around the origin. -/
theorem forall_abs_quarterTurn {P : ℝ → Prop} (k : Fin 4) (p : Plane) :
    (∀ i, P |quarterTurn k p i|) ↔ ∀ i, P |p i| := by
  fin_cases k <;> simp [quarterTurn, Fin.forall_fin_two, and_comm]

/-- The parts of the plane at the four sides are disjoint. -/
theorem disjoint_sector {ε : ℝ} : Pairwise (Disjoint on fun k => quarterTurn k '' sector ε) := by
  intro j k hjk
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ ⟨b, ⟨hb, -⟩, h⟩
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  rw [abs_lt] at ha hb
  fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hjk
    | (simp [quarterTurn] at h0 h1; linarith [ha.1, ha.2, hb.1, hb.2])

/-- The square is a rectangle. -/
theorem vertexSquare_eq : vertexSquare = rect (-1) 1 := by
  ext p
  simp only [vertexSquare, rect, mem_ofPred_eq, Fin.forall_fin_two, abs_le, mem_Icc]

/-- The points near the square. -/
theorem mem_openRect_iff {ε : ℝ} {p : Plane} : p ∈ openRect (-1) 1 ε ↔ ∀ i, |p i| < 1 + ε := by
  simp only [openRect, mem_ofPred_eq, Fin.forall_fin_two, abs_lt, mem_Ioo, neg_add']

/-- **Maps of the square.** Diffeomorphisms at the four sides of the square form one diffeomorphism
of the plane that maps the square to itself. -/
theorem exists_squareMap {ε : ℝ} {Θ : Fin 4 → ℝ → Plane → Plane}
    (h : ∀ k, IsSupportedFamily (sector ε) (Θ k)) (hside : ∀ k p, Θ k 1 p 0 ≤ 1 ↔ p 0 ≤ 1) :
    ∃ Φ : ℝ → Plane → Plane, IsSupportedFamily (openRect (-1) 1 ε) Φ ∧
      (∀ p, Φ 1 p ∈ vertexSquare ↔ p ∈ vertexSquare) ∧
        ∀ k, ∀ p ∈ sector ε, Φ 1 (quarterTurn k p) = quarterTurn k (Θ k 1 p) := by
  have hd (k : Fin 4) (p : Plane) :
      HasFDerivAt (quarterTurn k) (turn k).toContinuousLinearEquiv.toContinuousLinearMap p :=
    (turn k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  choose R hR hRΘ using fun k => (h k).exists_conj (φ := quarterTurn k) (isOpen_sector ε)
    (turn k).toContinuousLinearEquiv.contDiff.contDiffOn (turn k).injective.injOn fun p _ => by
      rw [(hd k p).fderiv]
      exact (turn k).bijective
  obtain ⟨Φ, hΦ, hΦR⟩ := exists_supportedFamily_iUnion disjoint_sector hR
  have hsec {p : Plane} (hp : p ∈ sector ε) (i : Fin 2) : |p i| < 1 + ε := by
    fin_cases i
    · exact (abs_of_nonneg ((abs_nonneg _).trans hp.1.le)).trans_lt hp.2
    · exact hp.1.trans hp.2
  have hval (k : Fin 4) {p : Plane} (hp : p ∈ sector ε) :
      Φ 1 (quarterTurn k p) = quarterTurn k (Θ k 1 p) :=
    (hΦR k 1 _ (mem_image_of_mem _ hp)).trans (hRΘ k 1 p hp)
  refine ⟨Φ, hΦ.mono (iUnion_subset fun k => ?_), fun p => ?_, fun k p hp => hval k hp⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_openRect_iff.2 ((forall_abs_quarterTurn (P := (· < 1 + ε)) k p).2 (hsec hp))
  · by_cases hp : p ∈ ⋃ k, quarterTurn k '' sector ε
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
      rw [hval k hq]
      have key {q : Plane} (hq : q ∈ sector ε) : quarterTurn k q ∈ vertexSquare ↔ q 0 ≤ 1 := by
        refine (forall_abs_quarterTurn (P := (· ≤ 1)) k q).trans
          ⟨fun h => (le_abs_self _).trans (h 0), fun h i => ?_⟩
        fin_cases i
        · exact (abs_of_nonneg ((abs_nonneg _).trans hq.1.le)).trans_le h
        · exact hq.1.le.trans h
      rw [key hq, key ((h k).mapsTo 1 hq), hside]
    · rw [hΦ.eq_of_notMem 1 hp]

/-- **An odd increasing map of the line** that is the identity near `0`, fixes `1` and has the slope
`1 / L` from `1 / 2` on. -/
theorem exists_lineMap {L : ℝ} (hL : 1 ≤ L) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
    (∀ x, g (-x) = -g x) ∧ (∀ x, |x| ≤ 1 / 4 → g x = x) ∧
      ∀ x, 1 / 2 ≤ x → g x = 1 + (x - 1) / L := by
  have hL0 : 0 < L := by linarith
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 {x : ℝ} (h : x ≤ 0) : σ x = 0 := Real.smoothTransition.zero_of_nonpos h
  have hσ1 {x : ℝ} (h : 1 ≤ x) : σ x = 1 := Real.smoothTransition.one_of_one_le h
  have hd (x : ℝ) : HasDerivAt σ (deriv σ x) x := (hσ.differentiable (by simp) x).hasDerivAt
  have hd0 (x : ℝ) : 0 ≤ deriv σ x := Real.smoothTransition.monotone.deriv_nonneg
  have hd1 {x : ℝ} (h : 1 < x) : deriv σ x = 0 := by
    have : σ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with y hy using hσ1 hy.le
    rw [this.deriv_eq, deriv_const]
  set b : ℝ := 1 - L⁻¹
  have hb : 0 ≤ b := sub_nonneg.2 (inv_le_one_of_one_le₀ hL)
  have hb1 : b < 1 := by simp [b, hL0]
  set u : ℝ → ℝ := fun x => σ (4 * x - 1) * (1 - x) with hu
  have hus : ContDiff ℝ ∞ u := (hσ.comp (by fun_prop)).mul (by fun_prop)
  have hud (x : ℝ) : HasDerivAt u (deriv σ (4 * x - 1) * 4 * (1 - x) - σ (4 * x - 1)) x := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * x - 1) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).sub_const 1
    have h2 := ((hd (4 * x - 1)).comp x h1).mul ((hasDerivAt_id x).const_sub 1)
    refine h2.congr_deriv ?_
    simp
    ring
  have hlow (x : ℝ) : -σ (4 * x - 1) ≤ deriv σ (4 * x - 1) * 4 * (1 - x) - σ (4 * x - 1) := by
    have : 0 ≤ deriv σ (4 * x - 1) * 4 * (1 - x) := by
      rcases le_or_gt x 1 with h | h
      · have := hd0 (4 * x - 1)
        have := sub_nonneg.2 h
        positivity
      · rw [hd1 (by linarith)]
        simp
    linarith
  refine ⟨fun x => x + b * (u x - u (-x)), ?_, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact contDiff_id.add (contDiff_const.mul (hus.sub (hus.comp contDiff_neg)))
  · have h1 := ((hud x).sub ((hud (-x)).comp x (hasDerivAt_neg x))).const_mul b
    have h2 := (hasDerivAt_id x).add h1
    have h3 : deriv (fun x => x + b * (u x - u (-x))) x = _ := h2.deriv
    rw [h3]
    have h4 := hlow x
    have h5 := hlow (-x)
    have h6 : σ (4 * x - 1) + σ (4 * -x - 1) ≤ 1 := by
      rcases le_total x 0 with h | h
      · rw [hσ0 (by linarith), zero_add]
        exact Real.smoothTransition.le_one _
      · rw [hσ0 (x := 4 * -x - 1) (by linarith), add_zero]
        exact Real.smoothTransition.le_one _
    nlinarith
  · simp
    ring
  · rw [abs_le] at hx
    simp only [hu]
    rw [hσ0 (by linarith), hσ0 (by linarith)]
    simp
  · simp only [hu]
    rw [hσ1 (by linarith), hσ0 (by linarith)]
    simp only [b]
    field_simp
    ring

/-- **Squeezing the collar of the square.** A diffeomorphism that maps the square to itself brings
a larger square close to it and moves the points near the middles of the sides along straight
lines. -/
theorem exists_squeeze {L : ℝ} (hL : 1 ≤ L) : ∃ Λ : Plane → Plane, ContDiff ℝ ∞ Λ ∧ Injective Λ ∧
    (∀ p, 0 < (fderiv ℝ Λ p).det) ∧ Λ '' vertexSquare = vertexSquare ∧
      MapsTo Λ vertexBox (openRect (-1) 1 (2 / L)) ∧ ∀ k (s y : ℝ), |s| ≤ 1 / 2 → |y| ≤ 1 / 4 →
        Λ (quarterTurn k !₂[1 + s, y]) = quarterTurn k !₂[1 + s / L, y] := by
  obtain ⟨g, hg, hg', hodd, hg0, hg1⟩ := exists_lineMap hL
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have h00 : g 0 = 0 := hg0 0 (by norm_num)
  have h11 : g 1 = 1 := by rw [hg1 1 (by norm_num)]; simp
  have habs (x : ℝ) : |g x| = g |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h00 ▸ hmono.monotone h)]
    · rw [abs_of_nonpos h, hodd, abs_of_nonpos (h00 ▸ hmono.monotone h)]
  have hd (x : ℝ) : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  have hle (x : ℝ) : |g x| ≤ 1 ↔ |x| ≤ 1 := by
    rw [habs]
    conv_lhs => rw [← h11]
    exact hmono.le_iff_le
  refine ⟨fun p => !₂[g (p 0), g (p 1)], ?_, fun p q h => ?_, fun p => ?_, ?_,
    fun p hp => mem_openRect_iff.2 fun i => ?_, fun k s y hs hy => ?_⟩
  · exact contDiff_euclidean.2 (Fin.forall_fin_two.2
      ⟨hg.comp (g := g) (f := fun p : Plane => p 0) (by fun_prop),
        hg.comp (g := g) (f := fun p : Plane => p 1) (by fun_prop)⟩)
  · have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    ext i; fin_cases i
    exacts [hmono.injective (by simpa using h0), hmono.injective (by simpa using h1)]
  · have h : HasFDerivAt (fun p : Plane => (!₂[g (p 0), g (p 1)] : Plane))
        (scale (deriv g (p 0)) (deriv g (p 1))) p := by
      refine (hasFDerivWithinAt_euclidean.2 fun i => HasFDerivAt.hasFDerivWithinAt ?_).hasFDerivAt
        univ_mem
      have h := (hd (p i)).comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      fin_cases i <;> exact h.congr_fderiv (by ext v; simp [scale_apply])
    rw [h.fderiv, det_eq]
    simpa [scale_apply] using mul_pos (hg' (p 0)) (hg' (p 1))
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩ i
      fin_cases i
      exacts [(hle _).2 (hq 0), (hle _).2 (hq 1)]
    · intro hp
      have key (i : Fin 2) : ∃ x, |x| ≤ 1 ∧ g x = p i := by
        obtain ⟨x, hx, h⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
          hg.continuous.continuousOn (by rw [hodd, h11]; exact abs_le.1 (hp i))
        exact ⟨x, abs_le.2 hx, h⟩
      obtain ⟨x, hx, hx'⟩ := key 0
      obtain ⟨y, hy, hy'⟩ := key 1
      refine ⟨!₂[x, y], fun i => ?_, ?_⟩
      · fin_cases i
        exacts [hx, hy]
      · ext i; fin_cases i
        exacts [hx', hy']
  · have h3 : g 3 = 1 + 2 / L := by rw [hg1 3 (by norm_num)]; norm_num
    fin_cases i
    · exact (habs _).trans_lt (h3 ▸ hmono (hp 0))
    · exact (habs _).trans_lt (h3 ▸ hmono (hp 1))
  · have hs' := abs_le.1 hs
    have h1 : g (1 + s) = 1 + s / L := by
      rw [hg1 _ (by linarith)]
      ring
    have h2 : g y = y := hg0 y hy
    have h3 : g (-s + -1) = -(s / L) + -1 := by
      rw [← neg_add, hodd, add_comm, h1, neg_add_rev]
    fin_cases k <;> ext i <;> fin_cases i <;> simp [quarterTurn, hodd, h1, h2, h3]

/-- The half turn that exchanges the two ends of a band, or the identity. -/
def flip (b : Bool) (p : Plane) : Plane := if b then e₀ - p else p

/-- The half turn is its own inverse. -/
theorem flip_flip (b : Bool) (p : Plane) : flip b (flip b p) = p := by
  cases b <;> simp [flip]

/-- The half turn is smooth. -/
theorem contDiff_flip (b : Bool) : ContDiff ℝ ∞ (flip b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- **Changing a map near the ends of a band.** Maps near the two ends that are the identity on the
band extend to a map near the band that is the identity on the band. -/
theorem exists_glued {δ : ℝ} (hδ : 0 < δ) {σ : Bool → Plane → Plane}
    (hσ : ∀ b, ContDiffOn ℝ ∞ (σ b) (openRect 0 0 δ))
    (hid : ∀ b, ∀ p ∈ openRect 0 0 δ, |p 1| ≤ 1 → σ b p = p) :
    ∃ τ : Plane → Plane, ∃ η > 0, ContDiffOn ℝ ∞ τ (openRect 0 1 η) ∧
      (∀ p ∈ openRect 0 1 η, |p 1| ≤ 1 → τ p = p) ∧
        ∀ b, ∀ p ∈ openRect 0 0 η, τ (flip b p) = flip b (σ b p) := by
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η > 0, 2 * η < δ ∧ 3 * η < 1 := by
    refine ⟨min (δ / 3) (1 / 4), by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ / 3) (1 / 4 : ℝ)]
    · linarith [min_le_right (δ / 3) (1 / 4 : ℝ)]
  set χ : ℝ → ℝ := fun x => Real.smoothTransition (2 - x / η) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ1 {x : ℝ} (h : x ≤ η) : χ x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [(div_le_one hη).2 h])
  have hχ0 {x : ℝ} (h : 2 * η ≤ x) : χ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀ hη).2 h])
  -- the change near one end
  set u : Bool → Plane → Plane := fun b p => χ (p 0) • (σ b p - p) with hu
  have hu0 (b : Bool) {p : Plane} (h : 2 * η ≤ p 0) : u b p = 0 := by simp [hu, hχ0 h]
  have hus (b : Bool) : ContDiffOn ℝ ∞ (u b) {p | -δ < p 0 ∧ |p 1| < 1 + δ} := by
    rintro p ⟨h0, h1⟩
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge (p 0) δ with h | h
    · have hp : p ∈ openRect 0 0 δ := ⟨⟨by linarith, by linarith⟩, h1⟩
      exact (hχs.comp (g := χ) (f := fun p : Plane => p 0) (by fun_prop)).contDiffAt.smul
        (((hσ b).contDiffAt ((isOpen_openRect _ _ _).mem_nhds hp)).sub contDiffAt_id)
    · refine (contDiffAt_const (c := (0 : Plane))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun p : Plane =>
        p 0)).mem_nhds (show 2 * η < p 0 by linarith)] with q hq using hu0 b (le_of_lt hq)
  have hsub (p : Plane) : (e₀ - p) 0 = 1 - p 0 ∧ (e₀ - p) 1 = -p 1 := by simp
  refine ⟨fun p => p + u false p - u true (e₀ - p), η, hη, ?_, fun p hp h1 => ?_, fun b p hp => ?_⟩
  · refine (contDiffOn_id.add ((hus false).mono fun p hp =>
      ⟨by linarith [hp.1.1], by linarith [hp.2]⟩)).sub
      ((hus true).comp (contDiff_const.sub contDiff_id).contDiffOn fun p hp => ⟨?_, ?_⟩)
    · rw [(hsub p).1]
      linarith [hp.1.2]
    · rw [(hsub p).2, abs_neg]
      linarith [hp.2]
  · have key (b : Bool) {q : Plane} (hq0 : -η < q 0) (hq1 : |q 1| ≤ 1) : u b q = 0 := by
      rcases le_or_gt (2 * η) (q 0) with h | h
      · exact hu0 b h
      · have : σ b q = q := hid b q ⟨⟨by linarith, by linarith⟩, by linarith⟩ hq1
        simp [hu, this]
    have h2 := hsub p
    simp only
    rw [key false (by linarith [hp.1.1]) h1, key true (by rw [h2.1]; linarith [hp.1.2])
      (by rwa [h2.2, abs_neg])]
    simp
  · have h0 : χ (p 0) = 1 := hχ1 (by linarith [hp.1.2])
    have h1 (b : Bool) : u b (e₀ - p) = 0 := hu0 b (by rw [(hsub p).1]; linarith [hp.1.2])
    have h2 (b : Bool) : u b p = σ b p - p := by simp [hu, h0]
    cases b
    · show p + u false p - u true (e₀ - p) = σ false p
      rw [h1, h2]
      abel
    · show e₀ - p + u false (e₀ - p) - u true (e₀ - (e₀ - p)) = e₀ - σ true p
      rw [h1, sub_sub_cancel, h2]
      abel

/-- **A map that is the identity on a rectangle** is a positive diffeomorphism near it. -/
theorem eventually_positive {τ : Plane → Plane} {N W : Set Plane} (hN : IsOpen N)
    (hRN : rect 0 1 ⊆ N) (hτ : ContDiffOn ℝ ∞ τ N) (hid : ∀ p ∈ rect 0 1, τ p = p)
    (hW : IsOpen W) (hRW : rect 0 1 ⊆ W) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), openRect 0 1 η ⊆ N ∧ MapsTo τ (openRect 0 1 η) W ∧
      InjOn τ (openRect 0 1 η) ∧ ∀ p ∈ openRect 0 1 η, 0 < (fderiv ℝ τ p).det := by
  have hder : ∀ p ∈ rect 0 1, fderiv ℝ τ p = ContinuousLinearMap.id ℝ Plane := fun p hp =>
    (uniqueDiffOn_rect zero_lt_one p hp).eq
      (((hτ.contDiffAt (hN.mem_nhds (hRN hp))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      ((hasFDerivWithinAt_id p _).congr hid (hid p hp))
  have hS : IsOpen (N ∩ τ ⁻¹' W ∩ (N ∩ (fun p => (fderiv ℝ τ p).det) ⁻¹' Ioi 0)) := by
    refine (hτ.continuousOn.isOpen_inter_preimage hN hW).inter
      (ContinuousOn.isOpen_inter_preimage ?_ hN isOpen_Ioi)
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (hτ.continuousOn_fderiv_of_isOpen hN (by simp))
  have hinj : InjOn τ (rect 0 1) := fun p hp q hq h => by rwa [hid p hp, hid q hq] at h
  obtain ⟨O, hO, hinjO⟩ := hinj.exists_mem_nhdsSet (isCompact_rect 0 1)
    (fun p hp => (hτ.contDiffAt (hN.mem_nhds (hRN hp))).continuousAt) fun p hp => by
      have h := (hτ.contDiffAt (hN.mem_nhds (hRN hp))).hasStrictFDerivAt (by simp)
      rw [hder p hp] at h
      have h' : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) p := h
      exact ⟨_, h'.eventually_left_inverse, fun a ha b hb hab => by rw [← ha, ← hb, hab]⟩
  have hRS : rect 0 1 ⊆ N ∩ τ ⁻¹' W ∩ (N ∩ (fun p => (fderiv ℝ τ p).det) ⁻¹' Ioi 0) := by
    intro p hp
    refine ⟨⟨hRN hp, ?_⟩, hRN hp, ?_⟩
    · rw [mem_preimage, hid p hp]
      exact hRW hp
    · rw [mem_preimage, hder p hp]
      simp [ContinuousLinearMap.det]
  filter_upwards [eventually_openRect_subset zero_le_one hO,
    eventually_openRect_subset zero_le_one (hS.mem_nhdsSet.2 hRS)] with η h1 h2
  exact ⟨fun p hp => (h2 hp).1.1, fun p hp => (h2 hp).1.2, hinjO.mono h1, fun p hp => (h2 hp).2.2⟩

end Published2.Links.BandGraph
