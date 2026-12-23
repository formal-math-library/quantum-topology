import Canon.Lemmas.Links2.Proofs.RibbonSlices.CouponPictures
import Canon.Lemmas.Links2.Proofs.RibbonSlices.MirroredArcs

/-!
# Layers in general position

The vertical layers and the elementary pictures of the proofs consist of strands that are merely
continuous.  A horizontal move makes each of them from a picture of smooth arcs in general position,
which is a layer of the same kind officially: vertical lines, two lines that cross, a parabola with
its lowest or highest point, or a flat coupon with vertical lines.

## Main statements

* `Published2.Links.RibbonLayers.isVertical_iff_exists`,
  `Published2.Links.RibbonLayers.isElementary_iff_exists`: the vertical layers and the elementary
  pictures of the proofs are those that horizontal moves make from official ones.
-/

noncomputable section

open CategoryTheory Set
open Canon (SlicedTangle TangleEnd)
open Canon.Skein (IsFramedLeft SpacePicture)
open Published2.Links.RibbonLevel (Coupon piece)
open Published2.RibbonSlices (IsPiece IsTransverseLevel IsVertical)
open RibbonSkein.OtherBridge (IsArcFamily arcPicture)
open scoped ContDiff

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {P : SpacePicture V (Coupon V)} {a b : ℝ}

/-! ### Vertical layers -/

/-- Vertical lines in a row. -/
def lineArc (n : ℕ) (i : Fin n) (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(i : ℝ), y, 0]

/-- Vertical lines are smooth. -/
theorem contDiff_lineArc {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (lineArc n i) := by
  rw [contDiff_piLp]
  intro j
  fin_cases j <;> simp [lineArc] <;> fun_prop

/-- The velocity of vertical lines. -/
theorem deriv_lineArc {n : ℕ} (i : Fin n) (t : ℝ) : deriv (lineArc n i) t 1 = 1 := by
  rw [deriv_apply (contDiff_lineArc i)]
  exact deriv_id t

/-- **Vertical layers** of the proofs are those that a horizontal move makes from official ones. -/
theorem isVertical_iff_exists (hab : a < b) {l : List (TangleEnd V)} :
    Canon.Skein.IsVertical P l a b ↔ (∀ d ∈ P.ribbons, IsFramedLeft d) ∧ ∃ Q f,
      IsFlatPicture Q a b ∧ IsVertical (pictureFigure Q) a b l ∧ IsHorizontalMove f Q P := by
  constructor
  · rintro ⟨hc, γ, hγ, h⟩
    refine ⟨fun d hd => (hγ.2.2.2 d hd).1, ?_⟩
    have harc : IsArcFamily (lineArc l.length) (fun _ => Icc a b)
        fun i => RibbonGraphB.outward (l.get i).2 :=
      ⟨contDiff_lineArc, fun _ => ⟨a, b, hab, rfl⟩,
        fun i => left_ne_zero_of_mul_eq_one (outward_mul_self _),
        fun i t _ => .inr (by simp [deriv_lineArc]), fun i j s _ t _ he =>
          ⟨Fin.ext (by simpa [lineArc] using congrArg (fun z => z 0) he),
            congrArg (fun z => z 1) he⟩⟩
    have hQ : IsFlatPicture (arcPicture _ _ _ (fun i => (l.get i).1) ∅) a b :=
      isFlatPicture_arcPicture harc fun _ t ht => ht
    have hδ := isStrands_arcPicture harc (K := ∅) (k := fun i => (l.get i).1) (e := l.get)
      (lo := fun _ => a) (hi := fun _ => b) (p := id) (τ := fun _ t => t)
      (fun _ => continuousOn_id) (fun i y hy => ⟨hy, rfl⟩) (fun j t ht => ⟨j, t, ht, rfl, rfl⟩)
      (fun _ => rfl) fun i y _ => by
        rw [deriv_lineArc, mul_one]
        exact (outward_mul_self _).symm ▸ one_pos
    have hlt : ∀ y, StrictMono fun i => lineArc l.length i y 0 := fun y i j hij => by
      simpa [lineArc] using hij
    have hreg : ∀ y, IsTransverseLevel (pictureFigure (arcPicture (lineArc l.length)
        (fun _ => Icc a b) (fun i => RibbonGraphB.outward (l.get i).2) (fun i => (l.get i).1) ∅))
          y := fun y =>
      (isTransverseLevel_arcPicture_iff harc).2 ⟨fun i t _ _ => by simp [deriv_lineArc],
        fun _ hκ => hκ.elim⟩
    obtain ⟨f, hf⟩ := exists_isHorizontalMove hδ hγ (fun _ _ => hab.ne')
      (fun i j y hy _ => ((show StrictMono fun i => γ i y 0 from
        fun i j hij => h i j hij y hy).lt_iff_lt).trans (hlt y).lt_iff_lt.symm)
      (fun i j y _ _ he => by obtain rfl := (hlt y).injective he; simp) hc fun _ hκ => hκ.elim
    exact ⟨_, f, hQ, (isVertical_pictureFigure_iff hQ.isRegularCurve hQ.isFramedLeft hQ.height_mem
      hab).2 ⟨⟨rfl, _, hδ, fun i j hij y _ => hlt y hij⟩, hreg a, hreg b⟩, hf⟩
  · rintro ⟨hl, Q, f, hQ, H, hf⟩
    exact hf.isVertical hl ((isVertical_pictureFigure_iff hQ.isRegularCurve hQ.isFramedLeft
      hQ.height_mem hab).1 H).1

/-! ### Crossings -/

/-- The orders of two pairs of numbers agree. -/
theorem lt_iff_lt_of_two {u v : Fin 2 → ℝ} (h : u 0 < u 1 ∧ v 0 < v 1 ∨ u 0 = u 1 ∧ v 0 = v 1 ∨
    u 1 < u 0 ∧ v 1 < v 0) (i j : Fin 2) : u i < u j ↔ v i < v j := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- A horizontal move makes every crossing from two lines. -/
theorem exists_isPiece_crossing {x y : TangleEnd V} {o : Bool}
    (H : Canon.Skein.IsElementary P a b (.crossing x y o)) :
    ∃ Q f, IsFlatPicture Q a b ∧ IsPiece (pictureFigure Q) a b (piece (.crossing x y o)) ∧
      IsHorizontalMove f Q P := by
  obtain ⟨hc, γ, m, hm, hγ, h1, h2, h3, h4⟩ := H
  have hr := isRise_line hm
  have hQ := hr.isFlatPicture ![x, y] o
  have hab : a < b := hm.1.trans hm.2
  have key : ∀ t ∈ Icc a b, ∀ i j, γ i t 0 < γ j t 0 ↔
      mirrorArcs (fun t => t - m) id o i t 0 < mirrorArcs (fun t => t - m) id o j t 0 := by
    intro t ht
    refine lt_iff_lt_of_two ?_
    rcases lt_trichotomy t m with h | rfl | h
    · exact .inl ⟨h1 t ⟨ht.1, h⟩, by simp [mirrorArcs]; linarith⟩
    · exact .inr (.inl ⟨h3, by simp [mirrorArcs]⟩)
    · exact .inr (.inr ⟨h2 t ⟨h, ht.2⟩, by simp [mirrorArcs]; linarith⟩)
  obtain ⟨f, hf⟩ := exists_isHorizontalMove (hr.isStrands ![x, y] o) hγ (fun _ _ => hab.ne')
    (fun i j t ht _ => key t ht i j) (fun i j t ht _ he => by
      rcases eq_or_ne i j with rfl | hij
      · simp
      obtain rfl : t = m := by
        fin_cases i <;> fin_cases j <;> simp [mirrorArcs] at hij he <;> linarith
      refine lt_iff_lt_of_two (u := fun i => γ i t 2) (v := fun i => mirrorArcs _ _ o i t 2) ?_ i j
      cases o
      · exact .inl ⟨h4, by simp [mirrorArcs]⟩
      · exact .inr (.inr ⟨h4, by simp [mirrorArcs]⟩)) hc fun _ hk => hk.elim
  refine ⟨_, f, hQ, hQ.isPiece_iff.2 ⟨hr.isElementary o, ?_, ?_, ?_⟩, hf⟩
  · rw [hr.isTransverseLevel_iff _ _ ⟨le_rfl, hab.le⟩]
    simp
  · rw [hr.isTransverseLevel_iff _ _ ⟨hab.le, le_rfl⟩]
    simp
  · rw [hr.isTransverse_iff]
    simp

/-! ### Minima and maxima -/

section Bend

/-- A parabola with its lowest or highest point at the height `m`, according to the sign `τ`. -/
def bendArc (τ m : ℝ) (_ : Unit) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, m + τ * t ^ 2, 0]

/-- The picture of a minimum or maximum at the height `m` whose ends have the distance `d` from this
height. -/
def bendPicture (x : TangleEnd V) (τ m d : ℝ) : SpacePicture V (Coupon V) :=
  arcPicture (bendArc τ m) (fun _ => Icc (-√d) √d) (fun _ => -τ * RibbonGraphB.outward x.2)
    (fun _ => x.1) ∅

variable {x : TangleEnd V} {τ m d lo hi : ℝ}

/-- Parabolas are smooth. -/
theorem contDiff_bendArc (i : Unit) : ContDiff ℝ ∞ (bendArc τ m i) := by
  rw [contDiff_piLp]
  intro j
  fin_cases j <;> simp [bendArc] <;> fun_prop

/-- The velocity of parabolas from left to right. -/
theorem deriv_bendArc_zero (i : Unit) (t : ℝ) : deriv (bendArc τ m i) t 0 = 1 := by
  rw [deriv_apply (contDiff_bendArc i)]
  exact deriv_id t

/-- The velocity of parabolas upwards. -/
theorem deriv_bendArc_one (i : Unit) (t : ℝ) : deriv (bendArc τ m i) t 1 = 2 * τ * t := by
  rw [deriv_apply (contDiff_bendArc i)]
  have : HasDerivAt (fun t => m + τ * t ^ 2) (τ * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul τ).const_add m
  exact this.deriv.trans (by ring)

/-- The left half of a parabola lies on the left of the right half. -/
theorem bendArc_lt {u : ℝ} (hu : 0 < u) :
    bendArc τ m () (![-1, 1] 0 * √u) 0 < bendArc τ m () (![-1, 1] 1 * √u) 0 := by
  have := Real.sqrt_pos.2 hu
  change -1 * √u < 1 * √u
  linarith

variable (hτ : τ * τ = 1) (hd : 0 < d)
include hτ hd

/-- A parabola is an embedded arc. -/
theorem isArcFamily_bendArc (ε : Bool) : IsArcFamily (bendArc τ m) (fun _ => Icc (-√d) √d)
    fun _ => -τ * RibbonGraphB.outward ε where
  contDiff := contDiff_bendArc
  interval _ := ⟨_, _, neg_lt_self (Real.sqrt_pos.2 hd), rfl⟩
  sign_ne_zero _ := mul_ne_zero (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one hτ))
    (left_ne_zero_of_mul_eq_one (outward_mul_self _))
  regular i t _ := .inl (by simp [deriv_bendArc_zero])
  injective _ _ s _ t _ he := ⟨rfl, congrArg (fun z => z 0) he⟩

/-- All planes but the one through the lowest or highest point are transverse for a parabola. -/
theorem isTransverseLevel_bendPicture {y : ℝ} (hy : y ≠ m) :
    IsTransverseLevel (pictureFigure (bendPicture x τ m d)) y := by
  rw [bendPicture, isTransverseLevel_arcPicture_iff (isArcFamily_bendArc hτ hd x.2),
    and_iff_left fun _ hκ => hκ.elim]
  rintro _ t - rfl
  rw [deriv_bendArc_one]
  refine mul_ne_zero (mul_ne_zero two_ne_zero (left_ne_zero_of_mul_eq_one hτ)) fun h => hy ?_
  simp [bendArc, h]

variable (hJ : ∀ y, y ∈ Icc lo hi ↔ 0 ≤ τ * (y - m) ∧ τ * (y - m) ≤ d)
include hJ

/-- The picture of a parabola is flat. -/
theorem isFlatPicture_bendPicture (hab : Icc lo hi ⊆ Icc a b) :
    IsFlatPicture (bendPicture x τ m d) a b :=
  isFlatPicture_arcPicture (isArcFamily_bendArc hτ hd x.2) fun _ t ht => hab ((hJ _).2 (by
    have h1 : τ * (m + τ * t ^ 2 - m) = t ^ 2 := by
      rw [add_sub_cancel_left, ← mul_assoc, hτ, one_mul]
    change 0 ≤ τ * (m + τ * t ^ 2 - m) ∧ τ * (m + τ * t ^ 2 - m) ≤ d
    rw [h1, ← Real.sq_sqrt hd.le]
    exact ⟨sq_nonneg t, sq_le_sq' ht.1 ht.2⟩))

variable (hm : m ∉ Ioo lo hi)
include hm

/-- The two halves of a parabola are the strands of its picture. -/
theorem isStrands_bendPicture : Canon.Skein.IsStrands (bendPicture x τ m d) ![x, x.flip]
    (fun _ => lo) (fun _ => hi) fun i y => bendArc τ m () (![-1, 1] i * √(τ * (y - m))) := by
  have hc : ∀ i : Fin 2, (![-1, 1] i : ℝ) ^ 2 = 1 := by
    intro i
    fin_cases i <;> simp
  refine isStrands_arcPicture (isArcFamily_bendArc hτ hd x.2) (p := fun _ => ())
    (τ := fun i y => ![-1, 1] i * √(τ * (y - m))) (fun i => by fun_prop) (fun i y hy => ⟨?_, ?_⟩)
    (fun _ t ht => ?_) (fun i => ?_) fun i y hy => ?_
  · have h1 := Real.sqrt_le_sqrt ((hJ y).1 hy).2
    have h2 := Real.sqrt_nonneg (τ * (y - m))
    fin_cases i <;> constructor <;> simp <;> linarith
  · have : m + τ * (![-1, 1] i * √(τ * (y - m))) ^ 2 = y := by
      rw [mul_pow, hc, one_mul, Real.sq_sqrt ((hJ y).1 hy).1, ← mul_assoc, hτ]
      ring
    exact this
  · have h1 : τ * (m + τ * t ^ 2 - m) = t ^ 2 := by
      rw [add_sub_cancel_left, ← mul_assoc, hτ, one_mul]
    have h2 : t ^ 2 ≤ d := by
      rw [← Real.sq_sqrt hd.le]
      exact sq_le_sq' ht.1 ht.2
    refine ⟨if t ≤ 0 then 0 else 1, m + τ * t ^ 2, (hJ _).2 (by rw [h1]; exact ⟨sq_nonneg t, h2⟩),
      rfl, ?_⟩
    rw [h1, Real.sqrt_sq_eq_abs]
    split_ifs with h
    · simp [abs_of_nonpos h]
    · simp [abs_of_pos (not_le.1 h)]
  · fin_cases i <;> rfl
  · have h1 : 0 < √(τ * (y - m)) := by
      refine Real.sqrt_pos.2 (((hJ y).1 (Ioo_subset_Icc_self hy)).1.lt_of_ne' ?_)
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one hτ) (sub_ne_zero.2 fun h => hm (h ▸ hy))
    have h2 : RibbonGraphB.outward (![x, x.flip] i).2 = -![-1, 1] i * RibbonGraphB.outward x.2 := by
      obtain ⟨X, ε⟩ := x
      fin_cases i <;> cases ε <;> simp [RibbonGraphB.outward, TangleEnd.flip]
    have h3 : RibbonGraphB.outward (![x, x.flip] i).2 * (-τ * RibbonGraphB.outward x.2 *
        (2 * τ * (![-1, 1] i * √(τ * (y - m))))) = 2 * √(τ * (y - m)) := by
      rw [h2]
      linear_combination (2 * √(τ * (y - m))) * (τ * τ * (![-1, 1] i) ^ 2 *
        outward_mul_self x.2 + (![-1, 1] i) ^ 2 * hτ + hc i)
    rw [deriv_bendArc_one, h3]
    positivity

/-- A horizontal move makes every minimum or maximum from a parabola. -/
theorem exists_isHorizontalMove_bendPicture {γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Canon.Skein.IsStrands P ![x, x.flip] (fun _ => lo) (fun _ => hi) γ)
    (hc : P.coupons = ∅) (hlt : lo < hi) (h1 : γ 0 m = γ 1 m)
    (h2 : ∀ t ∈ Icc lo hi, t ≠ m → γ 0 t 0 < γ 1 t 0) :
    ∃ f, IsHorizontalMove f (bendPicture x τ m d) P := by
  have h3 : ∀ t ∈ Icc lo hi, t ≠ m → 0 < τ * (t - m) := fun t ht hne =>
    ((hJ t).1 ht).1.lt_of_ne' (mul_ne_zero (left_ne_zero_of_mul_eq_one hτ) (sub_ne_zero.2 hne))
  refine exists_isHorizontalMove (isStrands_bendPicture hτ hd hJ hm) hγ (fun _ _ => hlt.ne')
    (fun i j t ht _ => lt_iff_lt_of_two (u := fun i => γ i t 0)
      (v := fun i => bendArc τ m () (![-1, 1] i * √(τ * (t - m))) 0) ?_ i j)
    (fun i j t ht _ he => ?_) hc fun _ hk => hk.elim
  · rcases eq_or_ne t m with rfl | hne
    · exact .inr (.inl ⟨by rw [h1], by simp [bendArc]⟩)
    · exact .inl ⟨h2 t ht hne, bendArc_lt (h3 t ht hne)⟩
  · rcases eq_or_ne i j with rfl | hij
    · simp
    obtain rfl : t = m := by
      by_contra hne
      have := bendArc_lt (τ := τ) (m := m) (h3 t ht hne)
      fin_cases i <;> fin_cases j
      exacts [hij rfl, this.ne he, this.ne' he, hij rfl]
    fin_cases i <;> fin_cases j <;> simp [bendArc, h1]

end Bend

/-- A horizontal move makes every minimum from a parabola. -/
theorem exists_isPiece_cup {x : TangleEnd V} (H : Canon.Skein.IsElementary P a b (.cup x)) :
    ∃ Q f, IsFlatPicture Q a b ∧ IsPiece (pictureFigure Q) a b (piece (.cup x)) ∧
      IsHorizontalMove f Q P := by
  obtain ⟨hc, γ, m, hm, hγ, h1, h2⟩ := H
  have hJ : ∀ y, y ∈ Icc m b ↔ 0 ≤ 1 * (y - m) ∧ 1 * (y - m) ≤ b - m := fun y => by
    rw [one_mul, sub_nonneg, sub_le_sub_iff_right, mem_Icc]
  have hd := sub_pos.2 hm.2
  have hm' : m ∉ Ioo m b := fun h => h.1.false
  have hQ := isFlatPicture_bendPicture (x := x) (mul_one 1) hd hJ (Icc_subset_Icc_left hm.1.le)
  obtain ⟨f, hf⟩ := exists_isHorizontalMove_bendPicture (mul_one 1) hd hJ hm' hγ hc hm.2 h1
    fun t ht hne => h2 t ⟨ht.1.lt_of_ne' hne, ht.2⟩
  exact ⟨_, f, hQ, (isPiece_cup_pictureFigure_iff hQ.isRegularCurve hQ.isFramedLeft
    hQ.height_mem).2 ⟨⟨rfl, _, m, hm, isStrands_bendPicture (mul_one 1) hd hJ hm', by simp,
      fun t ht => bendArc_lt (by linarith [ht.1])⟩,
      isTransverseLevel_bendPicture (mul_one 1) hd hm.2.ne'⟩, hf⟩

/-- A horizontal move makes every maximum from a parabola. -/
theorem exists_isPiece_cap {x : TangleEnd V} (H : Canon.Skein.IsElementary P a b (.cap x)) :
    ∃ Q f, IsFlatPicture Q a b ∧ IsPiece (pictureFigure Q) a b (piece (.cap x)) ∧
      IsHorizontalMove f Q P := by
  obtain ⟨hc, γ, m, hm, hγ, h1, h2⟩ := H
  have hJ : ∀ y, y ∈ Icc a m ↔ 0 ≤ -1 * (y - m) ∧ -1 * (y - m) ≤ m - a := fun y => by
    rw [mem_Icc, neg_one_mul, neg_sub, sub_nonneg, sub_le_sub_iff_left, and_comm]
  have hd := sub_pos.2 hm.1
  have hm' : m ∉ Ioo a m := fun h => h.2.false
  have hτ : (-1 : ℝ) * -1 = 1 := by norm_num
  have hQ := isFlatPicture_bendPicture (x := x) hτ hd hJ (Icc_subset_Icc_right hm.2.le)
  obtain ⟨f, hf⟩ := exists_isHorizontalMove_bendPicture hτ hd hJ hm' hγ hc hm.1 h1
    fun t ht hne => h2 t ⟨ht.1, ht.2.lt_of_ne hne⟩
  exact ⟨_, f, hQ, (isPiece_cap_pictureFigure_iff hQ.isRegularCurve hQ.isFramedLeft
    hQ.height_mem).2 ⟨⟨rfl, _, m, hm, isStrands_bendPicture hτ hd hJ hm', by simp,
      fun t ht => bendArc_lt (by linarith [ht.2])⟩,
      isTransverseLevel_bendPicture hτ hd hm.1.ne⟩, hf⟩

/-! ### Elementary pictures -/

/-- **The elementary pictures** of the proofs are those that a horizontal move makes from official
ones. -/
theorem isElementary_iff_exists {g : SlicedTangle.Generator V (Coupon V)} :
    Canon.Skein.IsElementary P a b g ↔ (∀ d ∈ P.ribbons, IsFramedLeft d) ∧ ∃ Q f,
      IsFlatPicture Q a b ∧ IsPiece (pictureFigure Q) a b (piece g) ∧ IsHorizontalMove f Q P := by
  constructor
  · intro H
    cases g with
    | crossing x y o => exact ⟨fun d hd => (H.2.choose_spec.choose_spec.2.1.2.2.2 d hd).1,
        exists_isPiece_crossing H⟩
    | cup x => exact ⟨fun d hd => (H.2.choose_spec.choose_spec.2.1.2.2.2 d hd).1,
        exists_isPiece_cup H⟩
    | cap x => exact ⟨fun d hd => (H.2.choose_spec.choose_spec.2.1.2.2.2 d hd).1,
        exists_isPiece_cap H⟩
    | @coupon s t f =>
      obtain ⟨c, r, h, γ, hr, hh, ha, hb, hc, hγ, h1, h2, h3, h4⟩ := H
      refine ⟨fun d hd => (hγ.2.2.2 d hd).1, ?_⟩
      obtain ⟨f', hf⟩ := exists_isHorizontalMove_couponPicture (l := ⟨s, t, f⟩) hr hh ha hb hc hγ
        h1 h2 (fun y hy i j hij => h3 i j hij y hy) fun y hy i j hij => h4 i j hij y hy
      exact ⟨_, f', isFlatPicture_couponPicture hr hh ha hb, isPiece_couponPicture hr hh ha hb, hf⟩
  · rintro ⟨hl, Q, f, hQ, H, hf⟩
    exact hf.isElementary hl (hQ.isPiece_iff.1 H).1

end Published2.Links.RibbonLayers
