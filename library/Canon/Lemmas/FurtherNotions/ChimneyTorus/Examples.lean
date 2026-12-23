/-
Two tori with similarity structures, each glued from one polygon.
-/
import Canon.Lemmas.FurtherNotions.ChimneyTorus
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Two tori that are glued from a polygon

The square torus is glued from the unit square by translations. The second torus is glued from the
quadrilateral with the vertices `1`, `2`, `2i`, `i` by `z ↦ 2 z` and `z ↦ i z`; its developing map
is the exponential function, which misses the point `0`.

## Main definitions

* `FurtherNotions.ChimneyTorus.square`: the square torus.
* `FurtherNotions.ChimneyTorus.cone`: the torus glued from the quadrilateral.
-/

open scoped Complex

noncomputable section

namespace FurtherNotions.ChimneyTorus

open planeSimilarities

/-- The rectangular lattice with sides `α` and `β`. -/
abbrev lattice (α β : ℝ) : AddSubgroup ℂ := AddSubgroup.closure {(α : ℂ), β * Complex.I}

/-- The points of a rectangular lattice. -/
theorem mem_lattice_iff {α β : ℝ} {w : ℂ} :
    w ∈ lattice α β ↔ ∃ m n : ℤ, w = ⟨m * α, n * β⟩ := by
  rw [AddSubgroup.mem_closure_pair]
  refine exists_congr fun m => exists_congr fun n => eq_comm.trans (Eq.congr_right ?_)
  exact Complex.ext (by simp) (by simp)

/-- A rectangular lattice is discrete. -/
theorem isDiscrete_lattice {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsDiscrete (lattice α β : Set ℂ) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_⟩
  have h : ({0} : Set (lattice α β)) = Subtype.val ⁻¹' Metric.ball (0 : ℂ) (min α β) := by
    ext ⟨w, hw⟩
    obtain ⟨m, n, rfl⟩ := mem_lattice_iff.1 hw
    have key (m : ℤ) (α : ℝ) (hα : 0 < α) (h : |m * α| < α) : m = 0 := by
      rw [abs_mul, abs_of_pos hα, mul_lt_iff_lt_one_left hα] at h
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)
    constructor
    · intro h
      have h0 := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
      change (⟨m * α, n * β⟩ : ℂ) ∈ Metric.ball (0 : ℂ) (min α β)
      rw [show (⟨m * α, n * β⟩ : ℂ) = 0 from h0]
      exact Metric.mem_ball_self (lt_min hα hβ)
    · intro h
      rw [Set.mem_preimage, mem_ball_zero_iff] at h
      have h1 := (Complex.abs_re_le_norm _).trans_lt h
      have h2 := (Complex.abs_im_le_norm _).trans_lt h
      refine Subtype.ext ?_
      change (⟨m * α, n * β⟩ : ℂ) = 0
      rw [key m α hα (h1.trans_le (min_le_left _ _)), key n β hβ (h2.trans_le (min_le_right _ _))]
      simp [Complex.ext_iff]
  rw [h]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

/-- A point is at least as close to `a` as to `b` when it satisfies a linear inequality. -/
theorem norm_sub_le_norm_sub_iff (z a b : ℂ) : ‖z - a‖ ≤ ‖z - b‖ ↔
    2 * (z.re * (b.re - a.re) + z.im * (b.im - a.im)) ≤
      b.re ^ 2 + b.im ^ 2 - (a.re ^ 2 + a.im ^ 2) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith

/-- The torus of the square lattice, glued from the unit square by translations. -/
def square : ChimneyTorus where
  Λ := lattice 1 1
  isDiscrete := isDiscrete_lattice one_pos one_pos
  dev := id
  isLocalHomeomorph_dev := (Homeomorph.refl ℂ).isLocalHomeomorph
  hol := MonoidHom.mk' (fun γ => affine 1 γ.toAdd one_ne_zero) fun γ δ => by
    refine Subtype.ext (Equiv.ext fun z => ?_)
    change 1 * z + ((γ.toAdd : ℂ) + δ.toAdd) = 1 * (1 * z + δ.toAdd) + γ.toAdd
    ring
  dev_smul γ w := by
    change (γ.toAdd : ℂ) + w = 1 * w + γ.toAdd
    ring
  size _ := 1
  continuous_size := continuous_const
  size_pos _ := one_pos
  size_smul γ w := by
    change 1 = stretch (affine 1 γ.toAdd one_ne_zero) * 1
    rw [stretch_affine, norm_one, mul_one]
  V := {0, 1} ×ℂ {0, 1}
  finite_V := by
    have h : ({0, 1} ×ℂ {0, 1} : Set ℂ) ⊆ (fun p : ℝ × ℝ => ⟨p.1, p.2⟩) '' ({0, 1} ×ˢ {0, 1}) :=
      fun z hz => ⟨(z.re, z.im), hz, rfl⟩
    exact (((Set.toFinite _).prod (Set.toFinite _)).image _).subset h
  centre := ⟨1 / 2, 1 / 2⟩
  A := {⟨-1 / 2, 1 / 2⟩, ⟨3 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩, ⟨1 / 2, 3 / 2⟩}
  finite_A := Set.toFinite _
  hull_eq := by
    rw [Complex.convexHull_reProdIm, convexHull_pair, segment_eq_Icc zero_le_one]
    ext z
    simp only [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, norm_sub_le_norm_sub_iff]
    norm_num
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  sec := id
  continuousOn_sec := continuousOn_id
  dev_sec _ _ := rfl
  exists_smul_sec w := by
    refine ⟨.ofAdd ⟨⟨⌊w.re⌋ * 1, ⌊w.im⌋ * 1⟩, mem_lattice_iff.2 ⟨_, _, rfl⟩⟩,
      ⟨Int.fract w.re, Int.fract w.im⟩, ?_, ?_⟩
    · rw [Complex.convexHull_reProdIm, convexHull_pair, segment_eq_Icc zero_le_one]
      exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    · change (⟨⌊w.re⌋ * 1, ⌊w.im⌋ * 1⟩ : ℂ) + ⟨Int.fract w.re, Int.fract w.im⟩ = w
      exact Complex.ext (by simp) (by simp)
  eq_of_smul_sec := by
    rw [Complex.convexHull_reProdIm, convexHull_pair, segment_eq_Icc zero_le_one]
    rintro z hz z' hz' ⟨w, hw⟩ h
    obtain ⟨m, n, rfl⟩ := mem_lattice_iff.1 hw
    rw [Complex.interior_reProdIm, interior_Icc] at hz
    have hre : (m : ℝ) * 1 + z.re = z'.re := congrArg Complex.re h
    have him : (n : ℝ) * 1 + z.im = z'.im := congrArg Complex.im h
    have key (m : ℤ) (x y : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
        (h : (m : ℝ) * 1 + x = y) : x = y := by
      have h1 : (m : ℝ) < 1 := by linarith [hx.1, hy.2]
      have h2 : (-1 : ℝ) < m := by linarith [hx.2, hy.1]
      have h3 : m < 1 := by exact_mod_cast h1
      have h4 : -1 < m := by exact_mod_cast h2
      obtain rfl : m = 0 := by omega
      simpa using h
    exact Complex.ext (key m _ _ hz.1 hz'.1 hre) (key n _ _ hz.2 hz'.2 him)
  smul_hull γ := affine_image_convexHull 1 γ.toAdd one_ne_zero _

/-- The quadrilateral with the vertices `1`, `2`, `2i` and `i`. -/
theorem convexHull_quadrilateral :
    convexHull ℝ ({1, 2, 2 * Complex.I, Complex.I} : Set ℂ) =
      {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ 1 ≤ z.re + z.im ∧ z.re + z.im ≤ 2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro z (rfl | rfl | rfl | rfl) <;> norm_num
    · intro z hz w hw a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hz hw ⊢
      obtain rfl : b = 1 - a := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1)
      · exact add_nonneg (mul_nonneg ha hz.2.1) (mul_nonneg hb hw.2.1)
      · nlinarith [mul_le_mul_of_nonneg_left hz.2.2.1 ha, mul_le_mul_of_nonneg_left hw.2.2.1 hb]
      · nlinarith [mul_le_mul_of_nonneg_left hz.2.2.2 ha, mul_le_mul_of_nonneg_left hw.2.2.2 hb]
  · rintro z ⟨h1, h2, h3, h4⟩
    have hs : 0 < z.re + z.im := by linarith
    have hc := convex_convexHull ℝ ({1, 2, 2 * Complex.I, Complex.I} : Set ℂ)
    have hV := subset_convexHull ℝ ({1, 2, 2 * Complex.I, Complex.I} : Set ℂ)
    obtain ⟨x, y, hx, hy, hxy, hx', hy'⟩ : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = 1 ∧
        x * (z.re + z.im) = z.re ∧ y * (z.re + z.im) = z.im :=
      ⟨_, _, div_nonneg h1 hs.le, div_nonneg h2 hs.le, by rw [← add_div, div_self hs.ne'],
        div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'⟩
    have hp := hc (hV (Or.inl rfl)) (hV (Or.inr (Or.inr (Or.inr rfl)))) hx hy hxy
    have hq := hc (hV (Or.inr (Or.inl rfl))) (hV (Or.inr (Or.inr (Or.inl rfl)))) hx hy hxy
    have h := hc hp hq (a := 2 - (z.re + z.im)) (b := z.re + z.im - 1) (by linarith) (by linarith)
      (by ring)
    convert h using 1
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re, Complex.I_re,
        Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, Complex.I_im]
      linear_combination -hx'
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.one_im, Complex.I_re,
        Complex.re_ofNat, Complex.mul_im, Complex.im_ofNat, Complex.I_im]
      linear_combination -hy'

/-- The torus glued from the quadrilateral with the vertices `1`, `2`, `2i`, `i` by the similarities
`z ↦ 2 z` and `z ↦ i z`. -/
def cone : ChimneyTorus where
  Λ := lattice (Real.log 2) (Real.pi / 2)
  isDiscrete := isDiscrete_lattice (Real.log_pos one_lt_two) Real.pi_div_two_pos
  dev := Complex.exp
  isLocalHomeomorph_dev :=
    (IsOpen.isOpenEmbedding_subtypeVal isClosed_singleton.1).isLocalHomeomorph.comp
      Complex.isCoveringMap_exp.isLocalHomeomorph
  hol := MonoidHom.mk' (fun γ => affine (Complex.exp γ.toAdd) 0 (Complex.exp_ne_zero _))
    fun γ δ => by
      refine Subtype.ext (Equiv.ext fun z => ?_)
      change Complex.exp ((γ.toAdd : ℂ) + δ.toAdd) * z + 0 =
        Complex.exp γ.toAdd * (Complex.exp δ.toAdd * z + 0) + 0
      rw [Complex.exp_add]
      ring
  dev_smul γ w := by
    change Complex.exp ((γ.toAdd : ℂ) + w) = Complex.exp γ.toAdd * Complex.exp w + 0
    rw [Complex.exp_add, add_zero]
  size z := ‖z‖
  continuous_size := continuous_norm
  size_pos w := norm_pos_iff.2 (Complex.exp_ne_zero w)
  size_smul γ w := by
    change ‖Complex.exp γ.toAdd * Complex.exp w + 0‖ =
      stretch (affine (Complex.exp γ.toAdd) 0 (Complex.exp_ne_zero _)) * ‖Complex.exp w‖
    rw [stretch_affine, add_zero, norm_mul]
  V := {1, 2, 2 * Complex.I, Complex.I}
  finite_V := Set.toFinite _
  centre := ⟨3 / 4, 3 / 4⟩
  A := {⟨-3 / 4, 3 / 4⟩, ⟨3 / 4, -3 / 4⟩, ⟨1 / 4, 1 / 4⟩, ⟨5 / 4, 5 / 4⟩}
  finite_A := Set.toFinite _
  hull_eq := by
    rw [convexHull_quadrilateral]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, norm_sub_le_norm_sub_iff]
    norm_num
    intro _ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  sec := Complex.log
  continuousOn_sec := by
    rw [convexHull_quadrilateral]
    refine fun z hz => (continuousAt_clog ?_).continuousWithinAt
    by_cases h : 0 < z.re
    · exact Or.inl h
    · exact Or.inr (by linarith [hz.1, hz.2.1, hz.2.2.1] : (0 : ℝ) < z.im).ne'
  dev_sec z hz := by
    rw [convexHull_quadrilateral] at hz
    refine Complex.exp_log fun h => ?_
    rw [h] at hz
    norm_num at hz
  exists_smul_sec w := by
    have hπ := Real.pi_div_two_pos
    have hlog := Real.log_pos one_lt_two
    obtain ⟨n, hn, hn'⟩ : ∃ n : ℤ, 0 ≤ w.im - n * (Real.pi / 2) ∧
        w.im - n * (Real.pi / 2) < Real.pi / 2 := by
      refine ⟨⌊w.im / (Real.pi / 2)⌋, ?_, ?_⟩
      · have := (le_div_iff₀ hπ).1 (Int.floor_le (w.im / (Real.pi / 2)))
        linarith
      · have := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (w.im / (Real.pi / 2)))
        linarith
    set θ := w.im - n * (Real.pi / 2) with hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hn'⟩
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith)
    have hu : 0 < Real.exp w.re * (Real.cos θ + Real.sin θ) := by positivity
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ, 0 ≤ Real.log (Real.exp w.re * (Real.cos θ + Real.sin θ)) -
        m * Real.log 2 ∧ Real.log (Real.exp w.re * (Real.cos θ + Real.sin θ)) -
        m * Real.log 2 < Real.log 2 := by
      refine ⟨⌊Real.log (Real.exp w.re * (Real.cos θ + Real.sin θ)) / Real.log 2⌋, ?_, ?_⟩
      · have := (le_div_iff₀ hlog).1
          (Int.floor_le (Real.log (Real.exp w.re * (Real.cos θ + Real.sin θ)) / Real.log 2))
        linarith
      · have := (div_lt_iff₀ hlog).1 (Int.lt_floor_add_one
          (Real.log (Real.exp w.re * (Real.cos θ + Real.sin θ)) / Real.log 2))
        linarith
    have hre : (w - ⟨m * Real.log 2, n * (Real.pi / 2)⟩).re = w.re - m * Real.log 2 := rfl
    have him : (w - ⟨m * Real.log 2, n * (Real.pi / 2)⟩).im = θ := rfl
    have hsum : (Complex.exp (w - ⟨m * Real.log 2, n * (Real.pi / 2)⟩)).re +
        (Complex.exp (w - ⟨m * Real.log 2, n * (Real.pi / 2)⟩)).im =
        Real.exp (Real.log (Real.exp w.re * (Real.cos θ + Real.sin θ)) - m * Real.log 2) := by
      rw [Complex.exp_re, Complex.exp_im, hre, him, Real.exp_sub, Real.exp_sub, Real.exp_log hu]
      ring
    refine ⟨.ofAdd ⟨_, mem_lattice_iff.2 ⟨m, n, rfl⟩⟩,
      Complex.exp (w - ⟨m * Real.log 2, n * (Real.pi / 2)⟩), ?_, ?_⟩
    · rw [convexHull_quadrilateral]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Complex.exp_re, him]
        positivity
      · rw [Complex.exp_im, him]
        positivity
      · rw [hsum]
        exact Real.one_le_exp hm
      · rw [hsum]
        exact (Real.exp_le_exp.2 hm'.le).trans_eq (Real.exp_log two_pos)
    · change (⟨m * Real.log 2, n * (Real.pi / 2)⟩ : ℂ) + Complex.log (Complex.exp _) = w
      rw [Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith), add_sub_cancel]
  eq_of_smul_sec := by
    have hlog := Real.log_pos one_lt_two
    have hπ := Real.pi_div_two_pos
    rw [convexHull_quadrilateral]
    rintro z hz z' ⟨h1, h2, h3, h4⟩ ⟨w, hw⟩ h
    obtain ⟨m, n, rfl⟩ := mem_lattice_iff.1 hw
    have h0 := interior_subset hz
    -- an interior point satisfies strict inequalities
    have hsum : IsOpenMap fun z : ℂ => z.re + z.im :=
      (Complex.reCLM + Complex.imCLM).isOpenMap fun r => ⟨r, by simp⟩
    have hz1 : 0 < z.re := by
      have := interior_mono (fun z hz => hz.1 : _ ⊆ {z : ℂ | 0 ≤ z.re}) hz
      rwa [Complex.interior_setOfPred_le_re] at this
    have hz2 : 0 < z.im := by
      have := interior_mono (fun z hz => hz.2.1 : _ ⊆ {z : ℂ | 0 ≤ z.im}) hz
      rwa [Complex.interior_setOfPred_le_im] at this
    have hz3 : z.re + z.im ∈ Set.Ioo (1 : ℝ) 2 := by
      have := hsum.interior_preimage_subset_preimage_interior
        (interior_mono (fun z hz => hz.2.2 : _ ⊆ (fun z : ℂ => z.re + z.im) ⁻¹' Set.Icc 1 2) hz)
      rwa [interior_Icc] at this
    have key (m : ℤ) (c : ℝ) (hc : 0 < c) (h1 : -c < m * c) (h2 : m * c < c) : m = 0 := by
      have h3 : (-1 : ℝ) < m := by
        by_contra h
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) hc.le]
      have h4 : (m : ℝ) < 1 := by
        by_contra h
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) hc.le]
      have h5 : -1 < m := by exact_mod_cast h3
      have h6 : m < 1 := by exact_mod_cast h4
      omega
    have hz' : z' ≠ 0 := by
      rintro rfl
      norm_num at h3
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz1.ne rfl
    obtain rfl : n = 0 := by
      have him : (n : ℝ) * (Real.pi / 2) + z.arg = z'.arg := by
        rw [← Complex.log_im, ← Complex.log_im, ← h]
        rfl
      have a1 : 0 ≤ z'.arg := Complex.arg_nonneg_iff.2 h2
      have a2 := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h1)).2
      have a3 := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz1))).2
      have a4 : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz2.le) fun h =>
        hz2.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      exact key n _ hπ (by linarith) (by linarith)
    have hexp : z' = (Real.exp (m * Real.log 2) : ℝ) * z := by
      have h0 : ((m * Real.log 2 : ℝ) : ℂ) + Complex.log z = Complex.log z' := by
        have h1 : (⟨m * Real.log 2, (0 : ℤ) * (Real.pi / 2)⟩ : ℂ) = ((m * Real.log 2 : ℝ) : ℂ) :=
          Complex.ext rfl (by rw [Int.cast_zero, zero_mul, Complex.ofReal_im])
        rw [← h1]
        exact h
      rw [← Complex.exp_log hz', ← h0, Complex.exp_add, Complex.exp_log hz0, Complex.ofReal_exp]
    have hs : z'.re + z'.im = Real.exp (m * Real.log 2) * (z.re + z.im) := by
      rw [hexp, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_add]
    have hlogs : Real.log (z'.re + z'.im) = m * Real.log 2 + Real.log (z.re + z.im) := by
      rw [hs, Real.log_mul (Real.exp_pos _).ne' (by linarith [hz3.1]), Real.log_exp]
    obtain rfl : m = 0 := by
      have b1 : 0 ≤ Real.log (z'.re + z'.im) := Real.log_nonneg h3
      have b2 : Real.log (z'.re + z'.im) ≤ Real.log 2 := Real.log_le_log (by linarith) h4
      have b3 : 0 < Real.log (z.re + z.im) := Real.log_pos hz3.1
      have b4 : Real.log (z.re + z.im) < Real.log 2 := Real.log_lt_log (by linarith) hz3.2
      exact key m _ hlog (by linarith) (by linarith)
    rw [hexp]
    simp
  smul_hull γ := affine_image_convexHull _ 0 (Complex.exp_ne_zero _) _

end FurtherNotions.ChimneyTorus
