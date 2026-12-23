/-
Lemmas only: a map of space to the plane that cuts out a rounded surface of squares.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SquareFrame

/-!
# The map of a square complex to the plane

The level and the height of every square are the real and the imaginary part of a map of space to
the plane, made constant away from them.  It vanishes where both do, is positive on the rounded
surface and is regular at both.

## Main results

* `FloerLinks.GrigsbyNi.SquareComplex.contDiff_planeMap`
* `FloerLinks.GrigsbyNi.SquareComplex.planeMap_eq_zero_iff`, `planeMap_real_iff`
* `FloerLinks.GrigsbyNi.SquareComplex.surjective_fderiv_planeMap`,
  `fderiv_im_planeMap_ne_zero`
-/

noncomputable section

open Set Filter Topology Function Grid.Cubical
open scoped ContDiff RealInnerProductSpace

namespace FloerLinks.GrigsbyNi

/-- The point of the plane of a level and a height, cut off where either is not small. -/
def planePoint (u g : ℝ) : ℂ :=
  ((1 - Real.smoothTransition ((u ^ 2 - 1 / 64) * 64 / 3)) *
      Real.smoothTransition (16 * (g + 1 / 8))) • (⟨g + 1, u⟩ : ℂ) - 1

/-- Where the height is not small or the level is low, the point is minus one. -/
theorem planePoint_eq_neg_one {u g : ℝ} (h : 1 / 4 ≤ |u| ∨ g ≤ -(1 / 8)) :
    planePoint u g = -1 := by
  rcases h with h | h
  · rw [planePoint, Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs u]), sub_self,
      zero_mul, zero_smul, zero_sub]
  · rw [planePoint, Real.smoothTransition.zero_of_nonpos (x := 16 * (g + 1 / 8)) (by linarith),
      mul_zero, zero_smul, zero_sub]

/-- Where both are small, it is the point with the level and the height as parts. -/
theorem planePoint_eq {u g : ℝ} (hu : |u| ≤ 1 / 8) (hg : -(1 / 16) ≤ g) :
    planePoint u g = ⟨g, u⟩ := by
  rw [planePoint, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, abs_nonneg u]),
    Real.smoothTransition.one_of_one_le (x := 16 * (g + 1 / 8)) (by linarith), sub_zero, one_mul,
    one_smul]
  apply Complex.ext <;> simp

/-- The point is smooth in the level and the height. -/
theorem contDiff_planePoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => planePoint p.1 p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (⟨p.2 + 1, p.1⟩ : ℂ) := by
    have : (fun p : ℝ × ℝ => (⟨p.2 + 1, p.1⟩ : ℂ)) =
        fun p => Complex.equivRealProdCLM.symm (p.2 + 1, p.1) := funext fun p => by
      apply Complex.ext <;> simp
    rw [this]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_snd.add contDiff_const).prodMk contDiff_fst)
  exact (((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_fst.pow 2).sub contDiff_const).mul contDiff_const).div_const _))).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_snd.add contDiff_const)))).smul hc).sub contDiff_const

/-- The point is on the positive half of the real axis exactly when the height vanishes and the
level is positive, and it is zero exactly when both vanish. -/
theorem planePoint_im_zero {u g : ℝ} :
    ((planePoint u g).im = 0 ∧ 0 ≤ (planePoint u g).re) ↔ u = 0 ∧ 0 ≤ g := by
  constructor
  · rintro ⟨hi, hr⟩
    set w := (1 - Real.smoothTransition ((u ^ 2 - 1 / 64) * 64 / 3)) *
      Real.smoothTransition (16 * (g + 1 / 8)) with hw
    have hre : (planePoint u g).re = w * (g + 1) - 1 := by
      simp [planePoint, hw, Complex.real_smul]
    have him : (planePoint u g).im = w * u := by simp [planePoint, hw, Complex.real_smul]
    have hw0 : w ≠ 0 := fun e => by rw [hre, e] at hr; norm_num at hr
    rw [him] at hi
    have hu : u = 0 := (mul_eq_zero.1 hi).resolve_left hw0
    refine ⟨hu, ?_⟩
    by_contra hg
    have h1 : w ≤ 1 := by
      rw [hw]
      exact mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _))
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    have h0 : 0 ≤ w := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _)
    rw [hre] at hr
    nlinarith [mul_neg_of_pos_of_neg (h0.lt_of_ne hw0.symm) (not_le.1 hg)]
  · rintro ⟨rfl, hg⟩
    rw [planePoint_eq (by norm_num) (by linarith)]
    exact ⟨rfl, hg⟩

/-- The point vanishes exactly when the level and the height do. -/
theorem planePoint_eq_zero {u g : ℝ} : planePoint u g = 0 ↔ u = 0 ∧ g = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hu, hg⟩ := planePoint_im_zero.1 ⟨by rw [h]; rfl, by rw [h]; simp⟩
    refine ⟨hu, ?_⟩
    rw [planePoint_eq (by rw [hu]; norm_num) (by linarith)] at h
    exact congrArg Complex.re h
  · rintro ⟨rfl, rfl⟩
    exact planePoint_eq (by norm_num) (by norm_num)

namespace SquareComplex

variable {κ : Type*} (C : SquareComplex κ) {δ : ℝ}

/-- The height of a square is smooth. -/
theorem contDiff_height (δ : ℝ) (t : κ) : ContDiff ℝ ∞ (C.height δ t) := by
  have hy : ∀ k, ContDiff ℝ ∞ (C.sideDist t k) := fun k =>
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hz : ContDiff ℝ ∞ (C.squareHeight t) :=
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  unfold height sheetHeight
  refine hz.sub (ContDiff.sum fun k _ => ?_)
  by_cases hi : C.IsInner t k <;> simp only [hi, decide_true, decide_false, cond_true, cond_false]
  · exact contDiff_const.mul ((contDiff_bendProfile δ).comp ((hy k).sub (contDiff_const.mul hz)))
  · exact contDiff_const

/-- The level of a square is smooth. -/
theorem contDiff_level (δ : ℝ) (t : κ) : ContDiff ℝ ∞ (C.level δ t) := by
  have hy : ∀ k, ContDiff ℝ ∞ (C.sideDist t k) := fun k =>
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hcv : ∀ A B : Bool, ContDiff ℝ ∞ fun p : ℝ × ℝ => cornerValue δ A B p.1 p.2 := fun A B => by
    cases A <;> cases B
    exacts [contDiff_roundMin δ, contDiff_snd, contDiff_fst, contDiff_roundMax δ]
  unfold level sheetLevel
  refine ContDiff.sum fun k _ => ?_
  exact (((contDiff_halfWeight δ).comp (hy (k + 3))).mul
    ((contDiff_halfWeight δ).comp (hy k))).mul (contDiff_levelCap.comp
      ((hcv (decide (C.IsInner t k)) (decide (C.IsInner t (k + 3)))).comp
        (((hy (k + 3)).sub contDiff_const).prodMk ((hy k).sub contDiff_const))))

/-- The neighbourhood of a square is open. -/
theorem isOpen_box (t : κ) : IsOpen (C.box t) := by
  have hc : ∀ (w : PolyLink.R3) (a : PolyLink.R3), Continuous fun x : PolyLink.R3 => ⟪x - a, w⟫ :=
    fun w a => (continuous_id.sub continuous_const).inner continuous_const
  simp only [box, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hc _ _)).inter
    (isOpen_lt (hc _ _).abs continuous_const)

/-- The point of the plane at a square. -/
def localMap (δ : ℝ) (t : κ) (x : PolyLink.R3) : ℂ := planePoint (C.height δ t x) (C.level δ t x)

/-- The map at a square is smooth. -/
theorem contDiff_localMap (δ : ℝ) (t : κ) : ContDiff ℝ ∞ (C.localMap δ t) := by
  have h := (C.contDiff_height δ t).prodMk (C.contDiff_level δ t)
  have h' := contDiff_planePoint.comp h
  rw [Function.comp_def] at h'
  exact h' 

/-- Near an inner side the level depends only on the place along it, or it is low. -/
theorem level_side_or_low (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {k : Fin 4} (hi : C.IsInner t k)
    {x : PolyLink.R3} (hk : C.sideDist t k x ≤ 1 / 2) :
    (9 / 16 ≤ C.sideDist t (k + 3) x ∧ C.sideDist t (k + 3) x ≤ 39 / 16 ∧ C.level δ t x =
      levelCap (min (C.sideDist t (k + 3) x - 1) (2 - C.sideDist t (k + 3) x))) ∨
    ((C.sideDist t (k + 3) x < 9 / 16 ∨ 39 / 16 < C.sideDist t (k + 3) x) ∧
      C.level δ t x < -(1 / 8)) := by
  have hy := C.isSideDistances t x
  have hA : (fun i => decide (C.IsInner t i)) k = true := decide_eq_true hi
  obtain ⟨e₁, -, -, -, -, -, -, -⟩ := fin_four_add k
  obtain ⟨hq, -⟩ := hy.around k
  by_cases h₁ : 9 / 16 ≤ C.sideDist t (k + 3) x
  · by_cases h₂ : C.sideDist t (k + 3) x ≤ 39 / 16
    · exact .inl ⟨h₁, h₂, sheetLevel_eq_side hδ hδ' hy hA hk (by linarith) (by linarith)⟩
    · refine .inr ⟨.inr (not_le.1 h₂), ?_⟩
      rw [level, sheetLevel_eq hδ hδ' hy (k := k + 1) (by rw [e₁]; linarith) (by linarith), e₁]
      refine (levelCap_le _).trans_lt ?_
      have := (cornerValue_bounds hδ (decide (C.IsInner t (k + 1))) (decide (C.IsInner t k))
        (C.sideDist t k x - 1) (C.sideDist t (k + 1) x - 1)).1
      rcases max_choice (C.sideDist t k x - 1) (C.sideDist t (k + 1) x - 1) with e | e <;>
        rw [e] at this <;> linarith
  · refine .inr ⟨.inl (not_le.1 h₁), ?_⟩
    rw [level, sheetLevel_eq hδ hδ' hy (k := k) (by linarith) (by linarith)]
    refine (levelCap_le _).trans_lt ?_
    have := (cornerValue_bounds hδ (decide (C.IsInner t k)) (decide (C.IsInner t (k + 3)))
      (C.sideDist t (k + 3) x - 1) (C.sideDist t k x - 1)).1
    rcases max_choice (C.sideDist t (k + 3) x - 1) (C.sideDist t k x - 1) with e | e <;>
      rw [e] at this <;> linarith

/-- The bends have size at most one. -/
theorem abs_bend_le (t : κ) (k : Fin 4) : |C.bend t k| ≤ 1 := by
  have h := abs_real_inner_le_norm (C.inward (C.partner t k).1 (C.partner t k).2) (C.normal t)
  obtain ⟨-, h₂, -⟩ := C.frame (C.partner t k).1 (C.partner t k).2
  obtain ⟨-, -, h₃, -⟩ := C.frame t 0
  rw [real_inner_self_eq_norm_sq] at h₂ h₃
  rw [show ‖C.inward (C.partner t k).1 (C.partner t k).2‖ = 1 by
      nlinarith [norm_nonneg (C.inward (C.partner t k).1 (C.partner t k).2)],
    show ‖C.normal t‖ = 1 by nlinarith [norm_nonneg (C.normal t)], one_mul] at h
  exact h

/-- **Two squares give the same point where both are near.** -/
theorem localMap_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t r : κ} {x : PolyLink.R3}
    (ht : x ∈ C.box t) (hr : x ∈ C.box r) : C.localMap δ t x = C.localMap δ r x := by
  rcases eq_or_ne t r with rfl | hne
  · rfl
  rcases C.adjacent_or_low hδ hδ' hne (C.box_subset_closedBox t ht) (C.box_subset_closedBox r hr)
    with ⟨k, hi, rfl⟩ | ⟨h₁, h₂⟩
  · obtain ⟨hy', hz', ha'⟩ := C.coordinates_partner hi x
    obtain ⟨hε, -, -⟩ := C.bend_spec hi
    have hi' := C.isInner_partner hi
    set r := (C.partner t k).1
    set l := (C.partner t k).2
    set e := C.bend t k with he
    have hbox' := abs_lt.1 hr.2
    have hboxy' := hr.1 l
    rw [hz'] at hbox'
    rw [hy'] at hboxy'
    have hz := abs_lt.1 ht.2
    have hyk : C.sideDist t k x < 1 / 3 ∧ C.sideDist r l x < 1 / 3 := by
      rw [hy']
      rcases hε with h | h | h <;> rw [h] at hboxy' hbox' ⊢ <;> norm_num at hboxy' hbox' ⊢ <;>
        constructor <;> linarith [ht.1 k]
    rcases C.level_side_or_low hδ hδ' hi (by linarith [hyk.1] : C.sideDist t k x ≤ 1 / 2) with
      ⟨a₁, a₂, hlev⟩ | ⟨ha, hlow⟩
    · rcases C.level_side_or_low hδ hδ' hi' (by linarith [hyk.2] : C.sideDist r l x ≤ 1 / 2) with
        ⟨-, -, hlev'⟩ | ⟨ha'', -⟩
      · have hsame : C.level δ r x = C.level δ t x := by
          rw [hlev', hlev, ha', min_comm]
          congr 2 <;> ring
        rw [localMap, localMap, hsame]
        by_cases hg : -(1 / 8) ≤ C.level δ t x
        · congr 1
          rw [height, height, sheetHeight_eq_side hδ hδ' (C.isSideDistances t x) (C.abs_bend_le t)
              ht.2.le (decide_eq_true hi) (by linarith [hyk.1]) hg,
            sheetHeight_eq_side hδ hδ' (C.isSideDistances r x) (C.abs_bend_le r) hr.2.le (k := l)
              (decide_eq_true hi') (by linarith [hyk.2]) (hsame.symm ▸ hg : _ ≤ C.level δ r x),
            C.bend_partner hi, hy', hz', ← he, sheetHeight_across hε]
        · rw [planePoint_eq_neg_one (.inr (not_le.1 hg).le),
            planePoint_eq_neg_one (.inr (not_le.1 hg).le)]
      · exfalso
        rw [ha'] at ha''
        rcases ha'' with h | h <;> linarith
    · have hlow' : C.level δ r x < -(1 / 8) := by
        rcases C.level_side_or_low hδ hδ' hi' (by linarith [hyk.2] : C.sideDist r l x ≤ 1 / 2) with
          ⟨b₁, b₂, -⟩ | ⟨-, h⟩
        · exfalso
          rw [ha'] at b₁ b₂
          rcases ha with h | h <;> linarith
        · exact h
      rw [localMap, localMap, planePoint_eq_neg_one (.inr hlow.le),
        planePoint_eq_neg_one (.inr hlow'.le)]
  · rw [localMap, localMap, planePoint_eq_neg_one (.inr h₁.le), planePoint_eq_neg_one (.inr h₂.le)]

open Classical in
/-- The map of space to the plane. -/
def planeMap (δ : ℝ) (x : PolyLink.R3) : ℂ :=
  if h : ∃ t, x ∈ C.box t then C.localMap δ h.choose x else -1

/-- Near a square the map is that of the square. -/
theorem planeMap_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {x : PolyLink.R3} (h : x ∈ C.box t) :
    C.planeMap δ x = C.localMap δ t x := by
  rw [planeMap, dif_pos ⟨t, h⟩]
  exact C.localMap_eq hδ hδ' (Exists.choose_spec (⟨t, h⟩ : ∃ t, x ∈ C.box t)) h

/-- Near a square the map is that of the square, as germs. -/
theorem planeMap_eventuallyEq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {x : PolyLink.R3}
    (h : x ∈ C.box t) : C.planeMap δ =ᶠ[𝓝 x] C.localMap δ t :=
  Filter.eventuallyEq_of_mem ((C.isOpen_box t).mem_nhds h) fun _ hy => C.planeMap_eq hδ hδ' hy

/-- The closed neighbourhood of a square is compact. -/
theorem isCompact_closedBox (t : κ) : IsCompact (C.closedBox t) := by
  have hc : ∀ (w : PolyLink.R3) (a : PolyLink.R3), Continuous fun x : PolyLink.R3 => ⟪x - a, w⟫ :=
    fun w a => (continuous_id.sub continuous_const).inner continuous_const
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_iff_subset_closedBall
    ((3 : ℝ) • latticePoint (C.sq t).base)).2 ⟨9, fun x hx => ?_⟩)
  · simp only [closedBox, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (hc _ _)).inter
      (isClosed_le (hc _ _).abs continuous_const)
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := C.axes_of_mem_closedBox hx
    have hle : ∀ q : Square, q.top.x ≤ q.base.x + 1 ∧ q.top.y ≤ q.base.y + 1 ∧
        q.top.z ≤ q.base.z + 1 := by
      rintro ⟨⟨u, v, w⟩, p⟩
      cases p <;> simp [Square.top]
    obtain ⟨t₁, t₂, t₃⟩ := hle (C.sq t)
    have t₁' : ((C.sq t).top.x : ℝ) ≤ (C.sq t).base.x + 1 := by exact_mod_cast t₁
    have t₂' : ((C.sq t).top.y : ℝ) ≤ (C.sq t).base.y + 1 := by exact_mod_cast t₂
    have t₃' : ((C.sq t).top.z : ℝ) ≤ (C.sq t).base.z + 1 := by exact_mod_cast t₃
    rw [Metric.mem_closedBall, dist_eq_norm, ← abs_norm, show (9 : ℝ) = |9| by norm_num,
      ← sq_le_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, (latticePoint_apply _).1,
      (latticePoint_apply _).2.1, (latticePoint_apply _).2.2]
    nlinarith

variable [Fintype κ]

/-- A point near no square has a neighbourhood where the map is minus one. -/
theorem planeMap_eventuallyEq_neg_one (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {x : PolyLink.R3}
    (h : ∀ t, x ∉ C.box t) : C.planeMap δ =ᶠ[𝓝 x] fun _ => -1 := by
  have key : ∀ t, ∀ᶠ y in 𝓝 x, y ∈ C.box t → C.localMap δ t y = -1 := fun t => by
    by_cases hc : x ∈ C.closedBox t
    · by_cases hu : 1 / 4 < |C.height δ t x|
      · exact ((isOpen_lt continuous_const (C.contDiff_height δ t).continuous.abs).mem_nhds hu
          |> Filter.eventually_of_mem) fun y hy _ => planePoint_eq_neg_one (.inl (le_of_lt hy))
      by_cases hg : C.level δ t x < -(1 / 8)
      · exact ((isOpen_lt (C.contDiff_level δ t).continuous continuous_const).mem_nhds hg
          |> Filter.eventually_of_mem) fun y hy _ => planePoint_eq_neg_one (.inr (le_of_lt hy))
      exfalso
      obtain ⟨ε', hε', hval⟩ : ∃ ε' : Fin 4 → ℝ, (∀ i, ε' i = -1 ∨ ε' i = 0 ∨ ε' i = 1) ∧
          ∀ i, C.IsInner t i → ε' i = C.bend t i := by
        refine ⟨fun i => if C.IsInner t i then C.bend t i else 0, fun i => ?_,
          fun i hi => if_pos hi⟩
        dsimp only
        split_ifs with hi
        exacts [(C.bend_spec hi).1, .inr (.inl rfl)]
      have hH : sheetHeight δ (fun i => decide (C.IsInner t i)) ε' (fun i => C.sideDist t i x)
          (C.squareHeight t x) = C.height δ t x := by
        rw [height, sheetHeight, sheetHeight]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : C.IsInner t i
        · simp [hi, hval i hi]
        · simp [hi]
      rcases mem_or_across hδ hδ' (C.isSideDistances t x) hε' hc.1 hc.2
          (hH.symm ▸ not_lt.1 hu) (not_lt.1 hg) with hbox | ⟨k, hk, hk', h₁, h₂, h₃⟩
      · exact h t hbox
      · have hi : C.IsInner t k := of_decide_eq_true hk
        rw [hval k hi] at h₁ h₂ h₃
        obtain ⟨hy', hz', ha'⟩ := C.coordinates_partner hi x
        set r := (C.partner t k).1
        set l := (C.partner t k).2
        obtain ⟨-, hl, hr⟩ :=
          side_of_level hδ hδ' (C.isSideDistances t x) (k := k) (not_lt.1 hg) hk'
        obtain ⟨q₁, q₂⟩ := (C.isSideDistances r x).around l
        refine h r ⟨fun i => ?_, hz'.symm ▸ h₃⟩
        obtain rfl | rfl | rfl | rfl := fin_four_cases l i
        · rw [hy']; exact h₁
        all_goals linarith [hy']
    · exact ((C.isCompact_closedBox t).isClosed.isOpen_compl.mem_nhds hc
        |> Filter.eventually_of_mem) fun y hy hy' => absurd (C.box_subset_closedBox t hy') hy
  filter_upwards [eventually_all.2 key] with y hy
  by_cases hbox : ∃ t, y ∈ C.box t
  · obtain ⟨t, ht⟩ := hbox
    rw [C.planeMap_eq hδ hδ' ht, hy t ht]
  · rw [planeMap, dif_neg hbox]

/-- **The map is smooth.** -/
theorem contDiff_planeMap (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) : ContDiff ℝ ∞ (C.planeMap δ) :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases h : ∃ t, x ∈ C.box t
    · obtain ⟨t, ht⟩ := h
      exact (C.contDiff_localMap δ t).contDiffAt.congr_of_eventuallyEq
        (C.planeMap_eventuallyEq hδ hδ' ht)
    · push Not at h
      exact contDiffAt_const.congr_of_eventuallyEq (C.planeMap_eventuallyEq_neg_one hδ hδ' h)

/-- Outside a compact set the map is minus one. -/
theorem exists_isCompact_planeMap (δ : ℝ) :
    ∃ K : Set PolyLink.R3, IsCompact K ∧ ∀ x ∉ K, C.planeMap δ x = -1 :=
  ⟨_, isCompact_iUnion fun t => C.isCompact_closedBox t, fun x hx => dif_neg fun ⟨t, ht⟩ =>
    hx (mem_iUnion.2 ⟨t, C.box_subset_closedBox t ht⟩)⟩

omit [Fintype κ] in
/-- **The zeros** are where at some square both functions vanish. -/
theorem planeMap_eq_zero_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {x : PolyLink.R3} :
    C.planeMap δ x = 0 ↔ ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ C.level δ t x = 0 := by
  constructor
  · intro h
    by_cases hb : ∃ t, x ∈ C.box t
    · obtain ⟨t, ht⟩ := hb
      rw [C.planeMap_eq hδ hδ' ht] at h
      exact ⟨t, ht, planePoint_eq_zero.1 h⟩
    · rw [planeMap, dif_neg hb] at h
      norm_num at h
  · rintro ⟨t, ht, h⟩
    rw [C.planeMap_eq hδ hδ' ht]
    exact planePoint_eq_zero.2 h

omit [Fintype κ] in
/-- **The positive values**: a real one at least `ρ` is taken on the part of the surface of level
at least `ρ`. -/
theorem planeMap_real_iff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {x : PolyLink.R3} {ρ : ℝ} (hρ : 0 < ρ) :
    ((C.planeMap δ x).im = 0 ∧ ρ ≤ (C.planeMap δ x).re) ↔
      ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ ρ ≤ C.level δ t x := by
  constructor
  · rintro ⟨hi, hr⟩
    by_cases hb : ∃ t, x ∈ C.box t
    · obtain ⟨t, ht⟩ := hb
      rw [C.planeMap_eq hδ hδ' ht] at hi hr
      obtain ⟨hu, hg⟩ := planePoint_im_zero.1 ⟨hi, hρ.le.trans hr⟩
      rw [localMap, planePoint_eq (by rw [hu]; norm_num) (by linarith)] at hr
      exact ⟨t, ht, hu, hr⟩
    · rw [planeMap, dif_neg hb] at hr
      norm_num at hr
      linarith
  · rintro ⟨t, ht, hu, hg⟩
    rw [C.planeMap_eq hδ hδ' ht, localMap, planePoint_eq (by rw [hu]; norm_num) (by linarith)]
    exact ⟨hu, hg⟩

omit [Fintype κ] in
/-- Where the level is not low a transverse direction moves the height alone. -/
theorem exists_height_direction (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {x : PolyLink.R3}
    (hx : x ∈ C.box t) (hg : -(1 / 8) < C.level δ t x) :
    ∃ N : PolyLink.R3, fderiv ℝ (C.height δ t) x N = 1 ∧ fderiv ℝ (C.level δ t) x N = 0 := by
  have hline : ∀ (w : PolyLink.R3) (f : PolyLink.R3 → ℝ) (c : ℝ), ContDiff ℝ ∞ f →
      (fun s : ℝ => f (x + s • w)) =ᶠ[𝓝 0] (fun s => f x + s * c) → fderiv ℝ f x w = c :=
    fun w f c hf he => by
      have h₁ : HasDerivAt (fun s : ℝ => f (x + s • w)) (fderiv ℝ f x w) 0 := by
        have := ((hf.differentiable
          (by simp)).differentiableAt (x := x)).hasFDerivAt.comp_hasDerivAt_of_eq
          (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x) (by simp)
        simpa [Function.comp_def] using this
      have h₂ : HasDerivAt (fun s : ℝ => f (x + s • w)) c 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (f x)).congr_of_eventuallyEq he
          |>.congr_deriv (one_mul c)
      exact h₁.unique h₂
  have hmove : ∀ (w : PolyLink.R3) (s : ℝ) (k : Fin 4), C.sideDist t k (x + s • w) =
      C.sideDist t k x + s * ⟪w, C.inward t k⟫ ∧
        C.squareHeight t (x + s • w) = C.squareHeight t x + s * ⟪w, C.normal t⟫ := fun w s k => by
    constructor <;>
      simp only [sideDist, squareHeight, add_sub_right_comm, inner_add_left, real_inner_smul_left]
  have hcont : ∀ (w : PolyLink.R3) (f : PolyLink.R3 → ℝ), Continuous f →
      Continuous fun s : ℝ => f (x + s • w) := fun w f hf => hf.comp (by fun_prop)
  by_cases hact : ∃ k, C.IsInner t k ∧ C.sideDist t k x - C.bend t k * C.squareHeight t x ≤ δ
  · obtain ⟨k, hi, hk⟩ := hact
    obtain ⟨hε, -, -⟩ := C.bend_spec hi
    obtain ⟨hii, hjj, hnn, hij, hin, hjn⟩ := C.frame t k
    have hz := abs_lt.1 hx.2
    have hk' : C.sideDist t k x < 1 / 2 := by
      rcases hε with h | h | h <;> rw [h] at hk <;> linarith
    have h3 : ⟪C.bend t k • C.inward t k + C.normal t, C.inward t (k + 3)⟫ = 0 := by
      rw [(C.frame_turn t k).2.2.1, inner_add_left, real_inner_smul_left,
        (real_inner_comm _ _).trans hij, (real_inner_comm _ _).trans hin]
      ring
    refine ⟨C.bend t k • C.inward t k + C.normal t, hline _ _ _ (C.contDiff_height δ t) ?_,
      hline _ _ _ (C.contDiff_level δ t) ?_⟩
    all_goals
      filter_upwards [(hcont _ _ (C.contDiff_level δ t).continuous).continuousAt.eventually_const_lt
          (show -(1 / 8) < C.level δ t (x + (0 : ℝ) • (C.bend t k • C.inward t k + C.normal t)) by
            simpa using hg),
        (hcont (C.bend t k • C.inward t k + C.normal t) _
          (C.contDiff_height δ t).continuous).continuousAt.preimage_mem_nhds univ_mem,
        ((isOpen_Iio (a := (1 / 2 : ℝ))).preimage (f := fun s : ℝ =>
          C.sideDist t k (x + s • (C.bend t k • C.inward t k + C.normal t))) (by
            simp only [hmove]; fun_prop)).mem_nhds (by simpa using hk'),
        ((isOpen_Iio (a := (1 / 3 : ℝ))).preimage (f := fun s : ℝ =>
          |C.squareHeight t (x + s • (C.bend t k • C.inward t k + C.normal t))|) (by
            simp only [fun s => (hmove (C.bend t k • C.inward t k + C.normal t) s k).2]
            fun_prop)).mem_nhds (by simpa using hx.2)] with s hs _ hsk hsz
      simp only [mem_preimage, mem_Iio] at hsk hsz
    · rw [height, sheetHeight_eq_side hδ hδ' (C.isSideDistances t _) (C.abs_bend_le t) hsz.le
          (decide_eq_true hi) hsk.le hs.le, height, sheetHeight_eq_side hδ hδ'
          (C.isSideDistances t x) (C.abs_bend_le t) hx.2.le (decide_eq_true hi) hk'.le hg.le,
        (hmove _ s k).1, (hmove _ s k).2]
      simp only [inner_add_left, real_inner_smul_left, hjj, hjn, hnn,
        (real_inner_comm _ _).trans hjn]
      ring_nf
    · rcases C.level_side_or_low hδ hδ' hi hsk.le with ⟨-, -, e₁⟩ | ⟨-, h⟩
      · rcases C.level_side_or_low hδ hδ' hi hk'.le with ⟨-, -, e₂⟩ | ⟨-, h⟩
        · rw [e₁, e₂, (hmove _ s (k + 3)).1, h3]
          simp
        · exact absurd h hg.not_gt
      · exact absurd h hs.not_gt
  · push Not at hact
    obtain ⟨-, -, hnn, -, -, -⟩ := C.frame t 0
    have hjn : ∀ k, ⟪C.normal t, C.inward t k⟫ = 0 := fun k =>
      (real_inner_comm _ _).trans (C.frame t k).2.2.2.2.2
    refine ⟨C.normal t, hline _ _ _ (C.contDiff_height δ t) ?_,
      hline _ _ _ (C.contDiff_level δ t) (Filter.Eventually.of_forall fun s => ?_)⟩
    · have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k, C.IsInner t k →
          δ ≤ C.sideDist t k x - C.bend t k * (C.squareHeight t x + s) := by
        refine eventually_all.2 fun k => ?_
        by_cases hi : C.IsInner t k
        · filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ =>
            C.sideDist t k x - C.bend t k * (C.squareHeight t x + s))).mem_nhds
            (by simpa using hact k hi)] with s hs _
          exact le_of_lt hs
        · exact Filter.Eventually.of_forall fun s h => absurd h hi
      filter_upwards [hev] with s hs
      rw [height, height, sheetHeight_eq_self hδ fun k hk => ?_,
        sheetHeight_eq_self hδ fun k hk => (hact k (of_decide_eq_true hk)).le,
        (hmove _ s 0).2, hnn, mul_one]
      rw [(hmove _ s k).1, (hmove _ s k).2, hjn k, hnn]
      simpa using hs k (of_decide_eq_true hk)
    · simp only [level, fun k => (hmove (C.normal t) s k).1, hjn, mul_zero, add_zero]

omit [Fintype κ] in
/-- At the rim another direction moves the level. -/
theorem exists_level_direction (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {x : PolyLink.R3}
    (hg : C.level δ t x = 0) : ∃ D : PolyLink.R3, fderiv ℝ (C.level δ t) x D = 1 := by
  obtain ⟨k, ha, hb⟩ := (C.isSideDistances t x).exists_corner
  obtain ⟨hii, hjj, -, hij, -, -⟩ := C.frame t k
  refine ⟨C.along t k + C.inward t k, ?_⟩
  set D := C.along t k + C.inward t k
  have hd : HasDerivAt (fun s : ℝ => C.level δ t (x + s • D)) (fderiv ℝ (C.level δ t) x D) 0 := by
    have := (((C.contDiff_level δ t).differentiable (by simp)).differentiableAt
      (x := x)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add x) (by simp)
    simpa [Function.comp_def] using this
  have hmove : ∀ s : ℝ, C.sideDist t (k + 3) (x + s • D) = C.sideDist t (k + 3) x + s ∧
      C.sideDist t k (x + s • D) = C.sideDist t k x + s := fun s => by
    constructor
    · rw [C.sideDist_before, C.sideDist_before, add_sub_right_comm, inner_add_left,
        real_inner_smul_left, show ⟪D, C.along t k⟫ = 1 by
          simp only [D, inner_add_left, hii, (real_inner_comm _ _).trans hij]; ring]
      ring
    · rw [sideDist, sideDist, add_sub_right_comm, inner_add_left, real_inner_smul_left,
        show ⟪D, C.inward t k⟫ = 1 by simp only [D, inner_add_left, hjj, hij]; ring]
      ring
  set cv := cornerValue δ (decide (C.IsInner t k)) (decide (C.IsInner t (k + 3)))
    (C.sideDist t (k + 3) x - 1) (C.sideDist t k x - 1)
  have hlev : ∀ s : ℝ, s ≤ 0 → C.level δ t (x + s • D) = levelCap (cv + s) := fun s hs => by
    obtain ⟨e₁, e₂⟩ := hmove s
    rw [level, sheetLevel_eq hδ hδ' (C.isSideDistances t _) (k := k) (by rw [e₁]; linarith)
      (by rw [e₂]; linarith), e₁, e₂, add_sub_right_comm, add_sub_right_comm (C.sideDist t k x),
      cornerValue_add]
  have hcv : cv = 0 := by
    have h := hlev 0 le_rfl
    rw [zero_smul, add_zero, hg, add_zero] at h
    exact eq_zero_of_levelCap_eq_zero h.symm
  have hw : HasDerivWithinAt (fun s : ℝ => C.level δ t (x + s • D)) 1 (Iic 0) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 3 / 16 by norm_num))] with s hs hs'
      rw [hlev s hs, hcv, zero_add, levelCap_of_le (le_of_lt hs')]
      rfl
    · simpa using hg
  exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd.hasDerivWithinAt hw

omit [Fintype κ] in
/-- **The map is regular at its zeros.** -/
theorem surjective_fderiv_planeMap (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {x : PolyLink.R3}
    (h : C.planeMap δ x = 0) : Surjective (fderiv ℝ (C.planeMap δ) x) := by
  obtain ⟨t, ht, hu, hg⟩ := (C.planeMap_eq_zero_iff hδ hδ').1 h
  obtain ⟨N, hNu, hNg⟩ := C.exists_height_direction hδ hδ' ht (by rw [hg]; norm_num)
  obtain ⟨D, hD⟩ := C.exists_level_direction hδ hδ' hg
  have hev : C.planeMap δ =ᶠ[𝓝 x] fun y =>
      Complex.equivRealProdCLM.symm (C.level δ t y, C.height δ t y) := by
    filter_upwards [C.planeMap_eventuallyEq hδ hδ' ht,
      (C.contDiff_height δ t).continuous.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show -(1 / 8 : ℝ) < C.height δ t x by rw [hu]; norm_num)
          (show C.height δ t x < 1 / 8 by rw [hu]; norm_num)),
      (C.contDiff_level δ t).continuous.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds (show -(1 / 16 : ℝ) < C.level δ t x by rw [hg]; norm_num))] with y hy h₁ h₂
    rw [hy, localMap, planePoint_eq (abs_le.2 h₁) h₂]
    apply Complex.ext <;> simp
  have hd := (((C.contDiff_level δ t).differentiable (by simp)).differentiableAt
    (x := x)).hasFDerivAt.prodMk
    (((C.contDiff_height δ t).differentiable (by simp)).differentiableAt
      (x := x)).hasFDerivAt
  have hc : HasFDerivAt
      (fun y => Complex.equivRealProdCLM.symm (C.level δ t y, C.height δ t y)) _ x :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp x hd
  rw [hev.fderiv_eq, hc.fderiv]
  intro w
  refine ⟨(w.im - w.re * fderiv ℝ (C.height δ t) x D) • N + w.re • D, ?_⟩
  apply Complex.ext <;> simp [hNu, hNg, hD]

omit [Fintype κ] in
/-- **The height is regular on the positive part.** -/
theorem fderiv_im_planeMap_ne_zero (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {x : PolyLink.R3} {ρ : ℝ}
    (hρ : 0 < ρ) (hi : (C.planeMap δ x).im = 0) (hr : ρ ≤ (C.planeMap δ x).re) :
    fderiv ℝ (fun y => (C.planeMap δ y).im) x ≠ 0 := by
  obtain ⟨t, ht, hu, hg⟩ := (C.planeMap_real_iff hδ hδ' hρ).1 ⟨hi, hr⟩
  obtain ⟨N, hNu, -⟩ := C.exists_height_direction hδ hδ' ht (by linarith)
  have hev : (fun y => (C.planeMap δ y).im) =ᶠ[𝓝 x] C.height δ t := by
    filter_upwards [C.planeMap_eventuallyEq hδ hδ' ht,
      (C.contDiff_height δ t).continuous.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show -(1 / 8 : ℝ) < C.height δ t x by rw [hu]; norm_num)
          (show C.height δ t x < 1 / 8 by rw [hu]; norm_num)),
      (C.contDiff_level δ t).continuous.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds (show -(1 / 16 : ℝ) < C.level δ t x by linarith))] with y hy h₁ h₂
    rw [hy, localMap, planePoint_eq (abs_le.2 h₁) h₂]
  rw [hev.fderiv_eq]
  intro h0
  rw [h0] at hNu
  exact zero_ne_one hNu

end SquareComplex

end FloerLinks.GrigsbyNi

end
