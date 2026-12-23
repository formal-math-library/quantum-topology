/-
The neck relation between the generators of the dotted Temperley-Lieb category.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CapCup
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Surgery
import Canon.Lemmas.FurtherNotions.AnnularCobordism.TubeSheets

/-!
# The neck relation

Two strands with a tube can be cut in two ways.  Hence the sum of the two strands with a dot on one
of them is the sum of a cap below a cup with a dot below or above.

## Main results

* `FurtherNotions.AnnularCobordism.cls_neck_eq_strands`,
  `FurtherNotions.AnnularCobordism.cls_neck_eq_arcs`: the two ways.
* `FurtherNotions.AnnularCobordism.genMor_neck`: the relation.
-/

open Set TopologicalSpace Function Manifold Filter FoamCat
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {k : Type*} [CommRing k]

/-- The class of a dotted cylinder depends on the circle with the dot only. -/
theorem cls_dottedCylinder_neg {n i : ℕ} (h : i < n)
    (h' : -(((i + 1 : ℝ)) : ℂ) ∈ (roundCurve n).carrier) :
    cls k (dottedCylinder (roundCurve n) (-((i + 1 : ℝ) : ℂ)) h') =
      cls k (dottedCylinder (roundCurve n) ((i + 1 : ℝ) : ℂ) (mem_circles h)) := by
  refine cls_addDot_eq _ _ _ (notMem_empty _) (notMem_empty _) ?_
  have h1 := (isPathConnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) 0
    (show (0 : ℝ) ≤ i + 1 by positivity)).joinedIn (-((i + 1 : ℝ) : ℂ))
      (by rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_real, Real.norm_of_nonneg
        (by positivity)]) ((i + 1 : ℝ) : ℂ) (by rw [mem_sphere_zero_iff_norm, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)])
  refine (h1.map (f := fun z : ℂ => (z, (1 / 2 : ℝ))) (by fun_prop)).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨i, h, mem_sphere_zero_iff_norm.1 hz⟩, mem_univ _⟩

/-- The two sheets outside the window are isotopic to two strands. -/
theorem cls_strands_eq (a b : ℕ) : cls k (tube a b isTube_strands) =
    cls k (cylinder (roundCurve (a + 2 + b))) := by
  let σ : ℝ → ℝ := fun s => 1 - Real.smoothTransition s
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.sub Real.smoothTransition.contDiff
  have h : ∀ s, IsTube (σ s) (σ s) 0 (1 / 8) := fun s => by
    have h1 : σ s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 (Real.smoothTransition.le_one s),
      sub_le_self _ (Real.smoothTransition.nonneg s)⟩
    refine ⟨h1, h1, by norm_num, by norm_num, fun h2 => ?_, fun h2 => ?_⟩ <;> linarith [h1.1, h1.2]
  have h0 : σ 0 = 1 := by simp [σ]
  have h1 : σ 1 = 0 := by simp [σ]
  have key := cls_tube_eq (k := k) a b hσ hσ (e := fun _ => 0) (w := fun _ => 1 / 8) contDiff_const
    contDiff_const h
  have e0 : tube a b (h 0) = tube a b isTube_strands := by
    refine DottedSurface.ext ?_ rfl
    simp only [tube, h0]
  have e1 : tube a b (h 1) = cylinder (roundCurve (a + 2 + b)) := by
    refine DottedSurface.ext (ext fun q => ?_) rfl
    have h2 : q ∈ (cylinder (roundCurve (a + 2 + b))).carrier ↔ q.1 ∈ circles (a + 2 + b) :=
      and_iff_left (mem_univ _)
    rw [h2]
    rcases lt_or_ge |offset a q| 1 with h3 | h3
    · rw [mem_tube h3, mem_circles_iff_offset h3, tubeFn, h1]
      constructor <;> intro h <;> linarith
    · exact mem_tube_of_ge h3
  rw [← e0, key, e1]

/-- A point between the levels `0` and `1`. -/
theorem mem_slab_of_window {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab annulus) e) (q : ℂ × ℝ) :
    e q ∈ (univ : Set ℂ) ×ˢ Ioo (0 : ℝ) 1 :=
  ⟨mem_univ _, (he.range_subset (mem_range_self q)).2⟩

/-- Two strands with a tube are the sum of the two strands with a dot on one of them. -/
theorem cls_neck_eq_strands (a b : ℕ) : cls k (tube a b isTube_neck) =
    cls k (dottedCylinder (roundCurve (a + 2 + b)) ((a + 1 : ℝ) : ℂ) (mem_circles (by omega))) +
      cls k (dottedCylinder (roundCurve (a + 2 + b)) (((a + 1 : ℕ) + 1 : ℝ) : ℂ)
        (mem_circles (by omega))) := by
  obtain ⟨c, hc, hneg, hpos, hd, hd'⟩ := exists_sheetSq_zero
  obtain ⟨y, hy, hys, hyt⟩ := exists_sheet_point
  have he := isWindow_radiusWindow a
  have hmem : ∀ s, |s| = 2 → radiusWindow a (y, s) ∈ (tube a b isTube_strands).carrier :=
    fun s hs => by
      rw [mem_radiusWindow, hy]
      rcases (abs_eq zero_le_two).1 hs with rfl | rfl
      exacts [rfl, (sheetSq_neg 1 2).symm]
  have hmem' : ∀ s, |s| = 2 → radiusWindow a (y, s) ∈
      (tube a b isTube_strands).carrier ∩ univ ×ˢ Ioo 0 1 := fun s hs =>
    ⟨hmem s hs, mem_slab_of_window he _⟩
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have h2' : |(-2 : ℝ)| = 2 := by norm_num
  have key := cls_eq_add_of_surgery (k := k) (W := tube a b isTube_neck)
    (W' := tube a b isTube_strands) rfl rfl he (contDiff_sheetSq le_rfl)
    (contDiff_sheetSq zero_le_one) sheetSq_zero_pos hc (c := 2) (fun s => sheetSq_eq_of_ge) hneg
    hpos hd hd' (mem_radiusWindow _) (mem_radiusWindow _)
    ((sdiff_radiusWindow _ _).antisymm (sdiff_radiusWindow _ _))
    (hmem' 2 h2) (hmem' (-2) h2') (x := (y, 2)) (by norm_num) (.refl (hmem 2 h2))
    (y := (y, -2)) (by norm_num) (.refl (hmem (-2) h2'))
  -- the dots slide down along the half-plane of the negative reals
  have hpath : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → JoinedIn (tube a b isTube_strands).carrier
      (((-(a + 3 / 2 + σ / 2) : ℝ) : ℂ), 0) (radiusWindow a (y, σ * 2)) := by
    intro σ hσ
    have h3 : √(77 / 90) ^ 2 = (77 / 90 : ℝ) := Real.sq_sqrt (by norm_num)
    have h4 : 0 ≤ √(77 / 90 : ℝ) := Real.sqrt_nonneg _
    have h5 : √(77 / 90 : ℝ) < 2 := by nlinarith
    have h6 : thin (σ * 2) = σ * √(4 / 45) := by
      have h7 : thin 2 = √(4 / 45) := by
        have h8 : thin 2 ^ 2 = 4 / 45 := by
          rw [thin_sq]
          norm_num
        have h9 : 0 ≤ thin 2 := by unfold thin; positivity
        rw [← h8, Real.sqrt_sq h9]
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul, h7]
      · rw [neg_one_mul, neg_one_mul, ← h7]
        simp [thin, neg_div]
    have h7 := joinedIn_graph (W := (tube a b isTube_strands).carrier) (s := 0)
      (t := 1 / 2 - √(77 / 90) / 4) (f := fun u => -(a + 3 / 2 + σ *
        √(1 - plateau (u - 1 / 2) * (9 / 8 - 4 * (u - 1 / 2) ^ 2)) / 2)) (by
          have := contDiff_plateau.continuous
          fun_prop) fun u hu => mem_strands (by rcases hσ with rfl | rfl <;> norm_num) (by
            rw [uIcc_of_le (by linarith)] at hu
            nlinarith [hu.2])
    convert h7 using 2
    · rw [plateau_of_ge (by norm_num), zero_mul, sub_zero, Real.sqrt_one, mul_one]
    · have h8 : (1 / 2 - √(77 / 90) / 4 - 1 / 2) ^ 2 = (77 / 1440 : ℝ) := by
        rw [show (1 / 2 - √(77 / 90) / 4 - 1 / 2) ^ 2 = √(77 / 90 : ℝ) ^ 2 / 16 by ring, h3]
        norm_num
      show -((a + 3 / 2 + thin (σ * 2) / 2) • twist y) = _
      rw [h8, plateau_of_le (h8.trans_le (by norm_num)), hyt, h6, Complex.real_smul, mul_one,
        ← Complex.ofReal_neg]
      norm_num
    · show 1 / 2 + side y / 4 = _
      rw [hys]
      ring
  have hone : ∀ (i : ℕ) (hi : i < a + 2 + b) (s : ℝ) (hs : |s| = 2),
      JoinedIn (tube a b isTube_strands).carrier (-((i + 1 : ℝ) : ℂ), 0) (radiusWindow a (y, s)) →
      cls k ((tube a b isTube_strands).addDot (radiusWindow a (y, s)) (hmem' s hs)) =
        cls k (dottedCylinder (roundCurve (a + 2 + b)) ((i + 1 : ℝ) : ℂ) (mem_circles hi)) := by
    intro i hi s hs hj
    have hz : -((i + 1 : ℝ) : ℂ) ∈ (roundCurve (a + 2 + b)).carrier :=
      ⟨i, hi, by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
    rw [← comp_dottedCylinder_left _ hz _ (notMem_empty _) hj, cls_strands_eq, comp_cls,
      cls_stack_cylinder, cls_dottedCylinder_neg hi]
  have h3 := hone a (by omega) (-2) h2' (by
    convert hpath (-1) (.inr rfl) using 2
    · push_cast
      ring
    · norm_num)
  have h4 := hone (a + 1) (by omega) 2 h2 (by
    convert hpath 1 (.inl rfl) using 2
    · push_cast
      ring
    · norm_num)
  exact key.trans ((congrArg₂ (· + ·) h4 h3).trans (add_comm _ _))

/-- Two strands with a tube are the sum of the two arcs with a dot below and above. -/
theorem cls_neck_eq_arcs (a b : ℕ) : cls k (tube a b isTube_neck) =
    comp _ _ _ (cls k (dottedCylinder (roundCurve (a + 2 + b)) ((a + 1 : ℝ) : ℂ)
      (mem_circles (by omega)))) (cls k (tube a b isTube_arcs)) +
    comp _ _ _ (cls k (tube a b isTube_arcs)) (cls k (dottedCylinder (roundCurve (a + 2 + b))
      ((a + 1 : ℝ) : ℂ) (mem_circles (by omega)))) := by
  obtain ⟨c, hc, hneg, hpos, hd, hd'⟩ := exists_sheetSq_zero
  obtain ⟨y, hy, hys, hyt⟩ := exists_sheet_point
  have he := isWindow_levelWindow a
  have hmem : ∀ s, |s| = 2 → levelWindow a (y, s) ∈
      (tube a b isTube_arcs).carrier ∩ univ ×ˢ Ioo 0 1 := fun s hs => by
    refine ⟨?_, mem_slab_of_window he _⟩
    rw [mem_levelWindow, hy]
    rcases (abs_eq zero_le_two).1 hs with rfl | rfl
    exacts [rfl, (sheetSq_neg 1 2).symm]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have h2' : |(-2 : ℝ)| = 2 := by norm_num
  -- the dots slide to the ends along the half-plane of the positive reals
  have hpath : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → JoinedIn (tube a b isTube_arcs).carrier
      (((a + 1 : ℝ) : ℂ), (1 + σ) / 2) (levelWindow a (y, σ * 2)) := by
    intro σ hσ
    have h3 : thin 2 ^ 2 = (4 / 45 : ℝ) := by
      rw [thin_sq]
      norm_num
    have h4 : 0 ≤ thin 2 := by unfold thin; positivity
    have h5 : thin 2 < 1 / 3 := (le_abs_self _).trans_lt (abs_thin_lt 2)
    have h6 : thin (σ * 2) = σ * thin 2 := by
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul]
      · simp [thin, neg_div]
    have h7 := joinedIn_graph (W := (tube a b isTube_arcs).carrier) (s := (1 + σ) / 2)
      (t := 1 / 2 + σ * thin 2 / 2) (f := fun u => a + 3 / 2 -
        √(1 - plateau (u - 1 / 2) * (7 / 8 - 4 * (u - 1 / 2) ^ 2)) / 2) (by
          have := contDiff_plateau.continuous
          fun_prop) fun u hu => mem_arcs (by
            rcases hσ with rfl | rfl
            · rw [uIcc_of_ge (by linarith)] at hu
              nlinarith [hu.1]
            · rw [uIcc_of_le (by linarith)] at hu
              nlinarith [hu.2])
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    convert h7 using 2
    · have h8 : ((1 + σ) / 2 - 1 / 2) ^ 2 = 1 / 4 := by
        rw [show ((1 + σ) / 2 - 1 / 2) ^ 2 = σ ^ 2 / 4 by ring, hσ2]
      rw [h8, plateau_of_ge (h8.ge.trans' (by norm_num)), zero_mul, sub_zero, Real.sqrt_one]
      push_cast
      ring
    · have h8 : (1 / 2 + σ * thin 2 / 2 - 1 / 2) ^ 2 = (1 / 45 : ℝ) := by
        rw [show (1 / 2 + σ * thin 2 / 2 - 1 / 2) ^ 2 = σ ^ 2 * thin 2 ^ 2 / 4 by ring, h3, hσ2]
        norm_num
      show (a + 3 / 2 + side y / 4) • twist y = _
      rw [h8, plateau_of_le (h8.trans_le (by norm_num)), hyt, hys, Complex.real_smul, mul_one]
      have h9 : √(1 - 1 * (7 / 8 - 4 * (1 / 45)) : ℝ) = √(77 / 90) / 2 := by
        rw [show (1 - 1 * (7 / 8 - 4 * (1 / 45)) : ℝ) = 77 / 90 / 2 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq zero_le_two]
      rw [h9]
      congr 1
      ring
    · show 1 / 2 + thin (σ * 2) / 2 = _
      rw [h6]
  have hcirc : a < a + 2 + b := by omega
  have h3 : cls k ((tube a b isTube_arcs).addDot (levelWindow a (y, -2)) (hmem (-2) h2')) =
      comp _ _ _ (cls k (dottedCylinder (roundCurve (a + 2 + b)) ((a + 1 : ℝ) : ℂ)
        (mem_circles hcirc))) (cls k (tube a b isTube_arcs)) :=
    (comp_dottedCylinder_left _ (mem_circles hcirc) _ (notMem_empty _) (by
      convert hpath (-1) (.inr rfl) using 2 <;> norm_num)).symm
  have h4 : cls k ((tube a b isTube_arcs).addDot (levelWindow a (y, 2)) (hmem 2 h2)) =
      comp _ _ _ (cls k (tube a b isTube_arcs)) (cls k (dottedCylinder (roundCurve (a + 2 + b))
        ((a + 1 : ℝ) : ℂ) (mem_circles hcirc))) :=
    (comp_dottedCylinder_right _ (mem_circles hcirc) _ (notMem_empty _) (by
      convert hpath 1 (.inl rfl) using 2 <;> norm_num)).symm
  have key := cls_eq_add_of_surgery (k := k) (W := tube a b isTube_neck)
    (W' := tube a b isTube_arcs) rfl rfl he (contDiff_sheetSq le_rfl)
    (contDiff_sheetSq zero_le_one) sheetSq_zero_pos hc (c := 2) (fun s => sheetSq_eq_of_ge) hneg
    hpos hd hd' (mem_levelWindow _) (mem_levelWindow _)
    ((sdiff_levelWindow _ _).antisymm (sdiff_levelWindow _ _))
    (hmem 2 h2) (hmem (-2) h2') (x := (y, 2)) (by norm_num) (.refl (hmem 2 h2).1)
    (y := (y, -2)) (by norm_num) (.refl (hmem (-2) h2').1)
  exact key.trans ((congrArg₂ (· + ·) h4 h3).trans (add_comm _ _))

/-! ### The two arcs -/

/-- The squared distance of the two arcs from the middle of the strands. -/
def arcSq (t : ℝ) : ℝ :=
  (1 - plateau (t - 1 / 2) * (1 + hill (t - 1 / 2) - 4 * (t - 1 / 2) ^ 2)) / 4

/-- The squared distance of the two arcs from the middle is a smooth function of the level. -/
theorem contDiff_arcSq : ContDiff ℝ ∞ arcSq := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t - 1 / 2 := contDiff_id.sub contDiff_const
  exact (contDiff_const.sub ((contDiff_plateau.comp h1).mul
    ((contDiff_const.add (contDiff_hill.comp h1)).sub (contDiff_const.mul (h1.pow 2))))).div_const _

/-- A number has a square below `9 / 64` exactly if its absolute value is below `3 / 8`. -/
theorem sq_lt_iff_abs_lt {x : ℝ} : x ^ 2 < 9 / 64 ↔ |x| < 3 / 8 := by
  rw [show (9 / 64 : ℝ) = (3 / 8) ^ 2 by norm_num, sq_lt_sq,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]

/-- At levels at least `3 / 8` away from `1 / 2` the two arcs are at the distance `1 / 2` from the
middle. -/
theorem arcSq_of_ge {t : ℝ} (ht : 3 / 8 ≤ |t - 1 / 2|) : arcSq t = 1 / 4 := by
  rw [arcSq, plateau_of_ge (not_lt.1 fun h => ht.not_gt (sq_lt_iff_abs_lt.1 h)), zero_mul, sub_zero]

/-- The two arcs are nowhere farther than `1 / 2` from the middle. -/
theorem arcSq_le (t : ℝ) : arcSq t ≤ 1 / 4 := by
  rcases lt_or_ge |t - 1 / 2| (3 / 8) with h1 | h1
  · have h2 := sq_lt_iff_abs_lt.2 h1
    have h3 := mul_nonneg (plateau_nonneg (t - 1 / 2))
      (show 0 ≤ 1 + hill (t - 1 / 2) - 4 * (t - 1 / 2) ^ 2 by linarith [hill_nonneg (t - 1 / 2)])
    rw [arcSq]
    linarith
  · exact (arcSq_of_ge h1).le

/-- At levels less than `3 / 8` away from `1 / 2` the two arcs move away from the middle as the
level moves away from `1 / 2`. -/
theorem mul_deriv_arcSq_pos {t : ℝ} (h0 : t ≠ 1 / 2) (ht : |t - 1 / 2| < 3 / 8) :
    0 < (t - 1 / 2) * deriv arcSq t := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
  have hf : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f (t - 1 / 2)) (deriv f (t - 1 / 2)) t := fun {f} hf => by
    have h2 := HasDerivAt.comp t (h₂ := f)
      (hf.differentiable (by simp) (t - 1 / 2)).hasDerivAt h1
    simpa [Function.comp_def] using h2
  have h2 := (((hf contDiff_plateau).fun_mul (((hf contDiff_hill).const_add 1).fun_sub
    ((h1.fun_pow 2).const_mul 4))).const_sub 1).div_const 4
  have h3 : deriv arcSq t = _ := h2.deriv
  rw [h3]
  have h4 := sq_lt_iff_abs_lt.2 ht
  have h5 := plateau_pos h4
  have h6 := hill_nonneg (t - 1 / 2)
  have h7 := mul_deriv_hill_nonpos (t - 1 / 2)
  have h8 := mul_deriv_plateau_nonpos (t - 1 / 2)
  have h9 : 0 < (t - 1 / 2) ^ 2 := by
    have := sub_ne_zero.2 h0
    positivity
  have h10 : 0 ≤ 1 + hill (t - 1 / 2) - 4 * (t - 1 / 2) ^ 2 := by linarith
  have h11 := mul_le_mul_of_nonneg_right h8 h10
  have h12 := mul_le_mul_of_nonneg_left h7 h5.le
  have h13 := mul_pos h5 h9
  push_cast
  linarith

/-- The two arcs with equal distances are a cap below a cup. -/
theorem cls_arcs_eq (a b : ℕ) (h₁ : a + DottedTLGen.cap.dom + b = a + 2 + b)
    (h₂ : a + DottedTLGen.cap.cod + b = a + b) (h₃ : a + DottedTLGen.cup.dom + b = a + b)
    (h₄ : a + DottedTLGen.cup.cod + b = a + 2 + b) : cls k (tube a b isTube_arcs) =
      comp _ _ _ (genMor k .cap a b h₁ h₂) (genMor k .cup a b h₃ h₄) := by
  let w : ℝ → ℝ := fun s => (1 - Real.smoothTransition s) / 8
  have hw : ContDiff ℝ ∞ w := (contDiff_const.sub Real.smoothTransition.contDiff).div_const _
  have h : ∀ s, IsTube 0 1 1 (w s) := fun s => by
    have h1 := Real.smoothTransition.le_one s
    have h2 := Real.smoothTransition.nonneg s
    have h3 : w s ∈ Icc (0 : ℝ) (1 / 8) := by constructor <;> simp only [w] <;> linarith
    refine ⟨by simp, by simp, by simp, h3, fun h => ?_, fun h => ?_⟩ <;> linarith [h3.1, h3.2]
  have h0 : w 0 = 1 / 8 := by simp [w]
  have h1 : w 1 = 0 := by simp [w]
  have key := cls_tube_eq (k := k) a b (c := fun _ => 0) (d := fun _ => 1) (e := fun _ => 1)
    contDiff_const contDiff_const contDiff_const hw h
  have e0 : tube a b (h 0) = tube a b isTube_arcs := by
    refine DottedSurface.ext ?_ rfl
    simp only [tube, h0]
  rw [← e0, key]
  refine (comp_cap_cup a b contDiff_arcSq ?_ (fun t => arcSq_of_ge) (fun t => mul_deriv_arcSq_pos)
    rfl (fun q => ?_) h₁ h₂ h₃ h₄).symm
  · rw [arcSq, sub_self, hill_zero, plateau_of_le (by norm_num)]
    norm_num
  rcases lt_or_ge |offset a q| 1 with h3 | h3
  · have h4 : ¬ ∃ i < a + 2 + b, i ≠ a ∧ i ≠ a + 1 ∧ ‖q.1‖ = i + 1 := by
      rintro ⟨i, hi, h5, h6, h7⟩
      have h8 := abs_lt.1 h3
      rw [offset, h7] at h8
      have h9 : a < i + 1 := by
        have : (a : ℝ) < i + 1 := by linarith
        exact_mod_cast this
      have h10 : i < a + 2 := by
        have : (i : ℝ) < a + 2 := by linarith
        exact_mod_cast this
      omega
    rw [mem_tube h3, tubeFn, h1, or_iff_right h4, arcSq]
    change _ ↔ offset a q ^ 2 = _
    constructor <;> intro h <;> linarith
  · rw [mem_tube_of_ge h3]
    constructor
    · rintro ⟨i, hi, h4⟩
      refine .inl ⟨i, hi, ?_, ?_, h4⟩ <;> rintro rfl <;> rw [offset, h4] at h3 <;>
        refine h3.not_gt (abs_lt.2 ⟨?_, ?_⟩) <;> push_cast <;> linarith
    · rintro (⟨i, hi, -, -, h4⟩ | h4)
      · exact ⟨i, hi, h4⟩
      · have h5 : offset a q ^ 2 ≤ 1 / 4 := h4.trans_le (arcSq_le q.2)
        rw [← sq_abs] at h5
        nlinarith

/-- **The neck relation.** -/
theorem genMor_neck (a b : ℕ) {n m : ℕ} (h₁ : a + DottedTLGen.dot.dom + (1 + b) = n)
    (h₁' : a + DottedTLGen.dot.cod + (1 + b) = n) (h₂ : a + 1 + DottedTLGen.dot.dom + b = n)
    (h₂' : a + 1 + DottedTLGen.dot.cod + b = n) (h₃ : a + DottedTLGen.cap.dom + b = n)
    (h₄ : a + DottedTLGen.cap.cod + b = m) (h₅ : a + DottedTLGen.cup.dom + b = m)
    (h₆ : a + DottedTLGen.cup.cod + b = n) :
    genMor k .dot a (1 + b) h₁ h₁' + genMor k .dot (a + 1) b h₂ h₂' =
      comp _ _ _ (genMor k .dot a (1 + b) h₁ h₁')
          (comp _ _ _ (genMor k .cap a b h₃ h₄) (genMor k .cup a b h₅ h₆)) +
        comp _ _ _ (genMor k .cap a b h₃ h₄)
          (comp _ _ _ (genMor k .cup a b h₅ h₆) (genMor k .dot a (1 + b) h₁ h₁')) := by
  have hn : a + 2 + b = n := h₃
  have hm : a + b = m := h₄
  subst hn hm
  rw [← comp_assoc (genMor k .cap a b h₃ h₄), ← cls_arcs_eq a b h₃ h₄ h₅ h₆, genMor, genMor,
    genSurface_dot _ _ _ _ (show a < a + 2 + b by omega),
    genSurface_dot _ _ _ _ (show a + 1 < a + 2 + b by omega)]
  exact (cls_neck_eq_strands a b).symm.trans (cls_neck_eq_arcs a b)

end FurtherNotions.AnnularCobordism
