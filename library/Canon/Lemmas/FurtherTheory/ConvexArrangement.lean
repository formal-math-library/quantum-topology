import Canon.Anyon.MeasurementOnly.Layout
import Canon.Lemmas.FurtherTheory.ConvexOrder
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving four points in convex position

Four labelled points are convexly independent exactly when they can be listed counterclockwise,
and that list gives their places. The configurations of four labelled points that carry a given
order of places form an open and path-connected set: up to an orientation-preserving affine map
three corners are fixed and the fourth ranges over a convex set.

## Main results

* `FurtherTheory.exists_counterclockwise_order`: the counterclockwise list and the places.
* `FurtherTheory.isPathConnected_places`, `FurtherTheory.isOpen_places`.
* `FurtherTheory.exists_above_segment`: on an arc read left to right a segment passes above the
  points between its ends.
-/

namespace FurtherTheory

open Anyon

/-- A point inside a triangle whose three sub-triangles have the sign of the whole lies in the
hull of the corners. -/
theorem mem_convexHull_of_turn {a b c x : ℂ} {S : Set ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : turn a b c ≠ 0) (h₁ : 0 ≤ turn x b c / turn a b c) (h₂ : 0 ≤ turn a x c / turn a b c)
    (h₃ : 0 ≤ turn a b x / turn a b c) : x ∈ convexHull ℝ S := by
  have key : ∑ i, ![turn x b c / turn a b c, turn a x c / turn a b c,
      turn a b x / turn a b c] i • ![a, b, c] i = x := by
    rw [Fin.sum_univ_three]
    apply Complex.ext <;> simp <;> field_simp <;> simp only [turn] <;> ring
  rw [← key]
  refine (convex_convexHull ℝ S).sum_mem (fun i _ => ?_) ?_ fun i _ => ?_
  · fin_cases i <;> simpa
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hd]
    simp only [turn]; ring
  · fin_cases i <;> exact subset_convexHull ℝ S (by simpa)

/-- Of three points on a line one lies between the other two. -/
theorem mem_segment_of_turn_eq_zero {a b c : ℂ} (hab : a ≠ b) (h : turn a b c = 0) :
    a ∈ segment ℝ c b ∨ b ∈ segment ℝ a c ∨ c ∈ segment ℝ a b := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, c = a + t • (b - a) := by
    by_cases hre : b.re - a.re = 0
    · have him : b.im - a.im ≠ 0 := fun him => hab (Complex.ext (by linarith) (by linarith))
      refine ⟨(c.im - a.im) / (b.im - a.im), Complex.ext ?_ ?_⟩ <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          Complex.sub_re, Complex.sub_im, smul_eq_mul]
      · have : c.re - a.re = 0 := by
          have h' : (b.im - a.im) * (c.re - a.re) = 0 := by
            simp only [turn, hre] at h; linarith
          exact (mul_eq_zero.1 h').resolve_left him
        rw [hre]; linarith
      · rw [div_mul_cancel₀ _ him]; ring
    · refine ⟨(c.re - a.re) / (b.re - a.re), Complex.ext ?_ ?_⟩ <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          Complex.sub_re, Complex.sub_im, smul_eq_mul]
      · rw [div_mul_cancel₀ _ hre]; ring
      · field_simp
        simp only [turn] at h
        linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · left
    have h1 : (0 : ℝ) < 1 - t := by linarith
    refine ⟨1 / (1 - t), -t / (1 - t), by positivity, div_nonneg (by linarith) h1.le,
      by rw [← add_div, div_eq_one_iff_eq h1.ne']; ring, ?_⟩
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] <;> field_simp <;> ring
  · exact Or.inr (Or.inr (by simp [left_mem_segment]))
  · rcases le_or_gt t 1 with ht' | ht'
    · refine Or.inr (Or.inr ⟨1 - t, t, by linarith, ht.le, by ring, ?_⟩)
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] <;> ring
    · refine Or.inr (Or.inl ⟨1 - 1 / t, 1 / t, by rw [sub_nonneg, div_le_one ht]; linarith,
        by positivity, by ring, ?_⟩)
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul] <;> field_simp <;> ring

/-- Four convexly independent points can be listed counterclockwise with the third at place `1`. -/
theorem exists_counterclockwise_order {q : Fin 4 → ℂ} (hq' : ConvexIndependent ℝ q) :
    ∃ σ : Equiv.Perm (Fin 4), σ 2 = 1 ∧
      ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k) := by
  have hq : Function.Injective q := hq'.injective
  have hc : ∀ i, q i ∉ convexHull ℝ (q '' {i}ᶜ) := fun i => by
    simpa [Set.compl_eq_univ_sdiff] using
      convexIndependent_iff_notMem_convexHull_sdiff.1 hq' i Set.univ
  have hne : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → turn (q i) (q j) (q k) ≠ 0 := by
    intro i j k hij hik hjk h
    have hS : ∀ {m u w : Fin 4}, u ≠ m → w ≠ m → q m ∈ segment ℝ (q u) (q w) → False :=
      fun {m u w} hu hw hm => hc m (segment_subset_convexHull
        (Set.mem_image_of_mem q (show u ∈ ({m}ᶜ : Set (Fin 4)) from hu))
        (Set.mem_image_of_mem q (show w ∈ ({m}ᶜ : Set (Fin 4)) from hw)) hm)
    rcases mem_segment_of_turn_eq_zero (hq.ne hij) h with h' | h' | h'
    · exact hS hik.symm hij.symm h'
    · exact hS hij hjk.symm h'
    · exact hS hik hjk h'
  have hin : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ (0 < turn (q i) (q k) (q l) ∧ 0 < turn (q j) (q i) (q l) ∧ 0 < turn (q j) (q k) (q i)) := by
    intro i j k l hij hik hil hjk hjl hkl ⟨h₁, h₂, h₃⟩
    have hd : 0 < turn (q j) (q k) (q l) := by simp only [turn] at h₁ h₂ h₃ ⊢; linarith
    exact hc i (mem_convexHull_of_turn ⟨j, hij.symm, rfl⟩ ⟨k, hik.symm, rfl⟩ ⟨l, hil.symm, rfl⟩
      hd.ne' (div_nonneg h₁.le hd.le) (div_nonneg h₂.le hd.le) (div_nonneg h₃.le hd.le))
  let sgn : Fin 4 → Fin 4 → Fin 4 → Bool := fun i j k => decide (0 < turn (q i) (q j) (q k))
  have hsgn : ∀ i j k, sgn i j k = true ↔ 0 < turn (q i) (q j) (q k) := fun i j k =>
    decide_eq_true_iff
  let T : Bool → Bool → Bool → Bool → Fin 4 → Fin 4 → Fin 4 → Bool := fun A B C D i j k =>
    let s := if i.val + j.val + k.val = 3 then A else if i.val + j.val + k.val = 4 then B else
      if i.val + j.val + k.val = 5 then C else D
    if i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j then s else !s
  have hflip : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      sgn b c a = sgn a b c ∧ sgn c a b = sgn a b c ∧ sgn b a c = !sgn a b c ∧
        sgn c b a = !sgn a b c ∧ sgn a c b = !sgn a b c := by
    intro a b c h₁ h₂ h₃
    have hz := hne a b c h₁ h₂ h₃
    have e₁ : turn (q b) (q c) (q a) = turn (q a) (q b) (q c) := by simp only [turn]; ring
    have e₂ : turn (q c) (q a) (q b) = turn (q a) (q b) (q c) := by simp only [turn]; ring
    have e₃ : turn (q b) (q a) (q c) = -turn (q a) (q b) (q c) := by simp only [turn]; ring
    have e₄ : turn (q c) (q b) (q a) = -turn (q a) (q b) (q c) := by simp only [turn]; ring
    have e₅ : turn (q a) (q c) (q b) = -turn (q a) (q b) (q c) := by simp only [turn]; ring
    simp only [sgn, e₁, e₂, e₃, e₄, e₅, neg_pos]
    rcases hz.lt_or_gt with h | h <;> simp [h, h.not_gt]
  have hlin : ¬ (sgn 0 1 2 = true ∧ sgn 0 2 3 = true ∧ sgn 0 1 3 = false ∧ sgn 1 2 3 = false) ∧
      ¬ (sgn 0 1 2 = false ∧ sgn 0 2 3 = false ∧ sgn 0 1 3 = true ∧ sgn 1 2 3 = true) := by
    constructor <;> intro h <;>
      simp only [← Bool.not_eq_true, hsgn, not_lt, turn] at h <;>
      linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
  clear_value sgn
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hflip 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hflip 0 1 3 (by decide) (by decide) (by decide)
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := hflip 0 2 3 (by decide) (by decide) (by decide)
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hflip 1 2 3 (by decide) (by decide) (by decide)
  have hT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      sgn i j k = T (sgn 0 1 2) (sgn 0 1 3) (sgn 0 2 3) (sgn 1 2 3) i j k := by
    intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hik
        | exact absurd rfl hjk
        | rfl
        | exact a₁ | exact a₂ | exact a₃ | exact a₄ | exact a₅
        | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact b₅
        | exact c₁ | exact c₂ | exact c₃ | exact c₄ | exact c₅
        | exact d₁ | exact d₂ | exact d₃ | exact d₄ | exact d₅
  have key : ∀ A B C D : Bool,
      (∀ i : Fin 4,
        ¬ (T A B C D i (i + 2) (i + 3) = true ∧ T A B C D (i + 1) i (i + 3) = true ∧
          T A B C D (i + 1) (i + 2) i = true) ∧
        ¬ (T A B C D i (i + 3) (i + 2) = true ∧ T A B C D (i + 1) i (i + 2) = true ∧
          T A B C D (i + 1) (i + 3) i = true)) →
      ¬ (A = true ∧ C = true ∧ B = false ∧ D = false) →
      ¬ (A = false ∧ C = false ∧ B = true ∧ D = true) →
      ∃ σ : Equiv.Perm (Fin 4), σ 2 = 1 ∧ ∀ i j k, σ i < σ j → σ j < σ k →
        T A B C D i j k = true := by decide
  have hd : ∀ i : Fin 4, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3 ∧ i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧
      i + 2 ≠ i + 3 := by decide
  obtain ⟨σ, hσ, hpos⟩ := key _ _ _ _ (fun i => by
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hd i
    refine ⟨fun h => hin i _ _ _ n₁ n₂ n₃ n₄ n₅ n₆
        ⟨(hsgn ..).1 ((hT _ _ _ n₂ n₃ n₆).trans h.1),
          (hsgn ..).1 ((hT _ _ _ n₁.symm n₅ n₃).trans h.2.1),
          (hsgn ..).1 ((hT _ _ _ n₄ n₁.symm n₂.symm).trans h.2.2)⟩,
      fun h => hin i _ _ _ n₁ n₃ n₂ n₅ n₄ n₆.symm
        ⟨(hsgn ..).1 ((hT _ _ _ n₃ n₂ n₆.symm).trans h.1),
          (hsgn ..).1 ((hT _ _ _ n₁.symm n₄ n₂).trans h.2.1),
          (hsgn ..).1 ((hT _ _ _ n₅ n₁.symm n₃.symm).trans h.2.2)⟩⟩) hlin.1 hlin.2
  refine ⟨σ, hσ, fun i j k h₁ h₂ => (hsgn ..).1
    ((hT i j k ?_ ?_ ?_).trans (hpos i j k h₁ h₂))⟩
  · exact fun h => h₁.ne (congrArg σ h)
  · exact fun h => (h₁.trans h₂).ne (congrArg σ h)
  · exact fun h => h₂.ne (congrArg σ h)

/-- Four points listed counterclockwise, the third at place `1`, form an arrangement. -/
def arrangementOfOrder (σ : Equiv.Perm (Fin 4)) (h₂ : σ 2 = 1) (q : Fin 4 → ℂ)
    (h : ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k)) : ConvexArrangement where
  place := σ
  place_two := h₂
  point := q
  convexIndependent := convexIndependent_of_counterclockwise σ h
  counterclockwise := h

/-- The labelled points of an arrangement are distinct. -/
theorem arrangement_point_injective (e : ConvexArrangement) : Function.Injective e.point :=
  e.convexIndependent.injective

/-- The configurations with given places are cut out by finitely many strict inequalities. -/
theorem isOpen_places (σ : Equiv.Perm (Fin 4)) :
    IsOpen {q : Fin 4 → ℂ | ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k)} := by
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (by simp only [turn]; fun_prop)

/-- The corners, by place, of the quadrilateral with first corner `b`, first side `v`, last
corner `b + v z` and third corner `b + v (u + w z)`. -/
noncomputable def corners (b v z : ℂ) (u w : ℝ) : Fin 4 → ℂ :=
  ![b, b + v, b + v * (u + w * z), b + v * z]

/-- These corners run counterclockwise when `z` lies above the axis and the third corner beyond
the diagonal. -/
theorem turn_corners_pos {b v z : ℂ} {u w : ℝ} (hv : v ≠ 0) (hz : 0 < z.im) (hu : 0 < u)
    (hw : 0 < w) (huw : 1 < u + w) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    0 < turn (corners b v z u w i) (corners b v z u w j) (corners b v z u w k) := by
  have hN : 0 < Complex.normSq v := Complex.normSq_pos.2 hv
  have hz' := mul_pos hN hz
  rcases (show ∀ i j k : Fin 4, i < j → j < k → (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) by decide) i j k hij hjk with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [corners, turn, Complex.normSq_apply] at hz' ⊢ <;>
    nlinarith [mul_pos hw hz', mul_pos hu hz', mul_pos (sub_pos.2 huw) hz', hz']

/-- The configurations with given places form one path-connected piece. -/
theorem isPathConnected_places (σ : Equiv.Perm (Fin 4)) :
    IsPathConnected
      {q : Fin 4 → ℂ | ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k)} := by
  let S : Set (ℂ × ℂ × ℂ × ℝ × ℝ) :=
    Set.univ ×ˢ ({0}ᶜ ×ˢ ({z : ℂ | 0 < z.im} ×ˢ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 1 < p.1 + p.2}))
  let f : ℂ × ℂ × ℂ × ℝ × ℝ → Fin 4 → ℂ := fun x i =>
    corners x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (σ i)
  have hS : IsPathConnected S := by
    refine isPathConnected_univ.prod ((isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) 0).prod (IsPathConnected.prod ?_ ?_))
    · exact (convex_halfSpace_im_gt 0).isPathConnected ⟨Complex.I, by simp⟩
    · refine Convex.isPathConnected ?_ ⟨(1, 1), by norm_num⟩
      intro p hp q hq s t hs ht hst
      obtain rfl : t = 1 - s := by linarith
      obtain ⟨hp₁, hp₂, hp₃⟩ := hp
      obtain ⟨hq₁, hq₂, hq₃⟩ := hq
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · simp [hq₁, hq₂, hq₃]
      · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    simp only [f, corners]
    generalize σ i = m
    fin_cases m <;> simp <;> fun_prop
  have himage : f '' S =
      {q : Fin 4 → ℂ | ∀ i j k, σ i < σ j → σ j < σ k → 0 < turn (q i) (q j) (q k)} := by
    refine Set.eq_of_subset_of_subset ?_ fun q hq => ?_
    · rintro _ ⟨⟨b, v, z, u, w⟩, ⟨-, hv, hz, hu, hw, huw⟩, rfl⟩ i j k hij hjk
      exact turn_corners_pos hv hz hu hw huw hij hjk
    · let c : Fin 4 → ℂ := fun r => q (σ.symm r)
      have hc : ∀ i j k, i < j → j < k → 0 < turn (c i) (c j) (c k) := fun i j k hij hjk =>
        hq _ _ _ (by simpa using hij) (by simpa using hjk)
      have h012 := hc 0 1 2 (by decide) (by decide)
      have h013 := hc 0 1 3 (by decide) (by decide)
      have h023 := hc 0 2 3 (by decide) (by decide)
      have h123 := hc 1 2 3 (by decide) (by decide)
      have hv : c 1 - c 0 ≠ 0 := fun h => by
        rw [sub_eq_zero] at h
        simp only [turn, h] at h013
        linarith
      have hd : (c 1).re * (c 3).im - (c 1).re * (c 0).im - (c 0).re * (c 3).im -
          ((c 1).im * (c 3).re - (c 1).im * (c 0).re - (c 0).im * (c 3).re) =
            turn (c 0) (c 1) (c 3) := by simp only [turn]; ring
      refine ⟨(c 0, c 1 - c 0, (c 3 - c 0) / (c 1 - c 0),
        turn (c 0) (c 2) (c 3) / turn (c 0) (c 1) (c 3),
        turn (c 0) (c 1) (c 2) / turn (c 0) (c 1) (c 3)), ⟨trivial, hv, ?_, ?_⟩, ?_⟩
      · simp only [Set.mem_ofPred_eq, Complex.div_im]
        rw [← sub_div]
        refine div_pos ?_ (Complex.normSq_pos.2 hv)
        simp only [turn] at h013
        simp only [Complex.sub_re, Complex.sub_im]
        linarith
      · refine ⟨div_pos h023 h013, div_pos h012 h013, ?_⟩
        rw [← add_div, one_lt_div h013]
        simp only [turn] at h123 ⊢
        linarith
      · funext i
        have hq' : q i = c (σ i) := by simp [c]
        rw [hq']
        simp only [f, corners]
        generalize σ i = m
        fin_cases m
        · simp
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [mul_add, mul_left_comm (c 1 - c 0) _ ((c 3 - c 0) / (c 1 - c 0)),
            mul_div_cancel₀ _ hv]
          have h0 : turn (c 0) (c 1) (c 3) ≠ 0 := h013.ne'
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im] <;>
            field_simp <;> simp only [turn] <;> ring
        · simp [mul_div_cancel₀ _ hv]
  exact himage ▸ hS.image hf

/-- When the places run left to right, the segment between two points passes above every point at
a place between theirs. -/
theorem exists_above_segment (e : ConvexArrangement)
    (hx : ∀ p q, e.place p < e.place q → (e.point p).re < (e.point q).re) {i k j : Fin 4}
    (hik : e.place i < e.place k) (hkj : e.place k < e.place j) :
    ∃ z ∈ segment ℝ (e.point i) (e.point j),
      z.re = (e.point k).re ∧ (e.point k).im < z.im := by
  have h₁ := hx _ _ hik
  have h₂ := hx _ _ hkj
  have h := e.counterclockwise _ _ _ hik hkj
  have hd : 0 < (e.point j).re - (e.point i).re := by linarith
  set t := ((e.point k).re - (e.point i).re) / ((e.point j).re - (e.point i).re) with ht
  have htd : t * ((e.point j).re - (e.point i).re) = (e.point k).re - (e.point i).re :=
    div_mul_cancel₀ _ hd.ne'
  refine ⟨(1 - t) • e.point i + t • e.point j, ⟨1 - t, t, ?_, ?_, by ring, rfl⟩, ?_, ?_⟩
  · rw [ht, sub_nonneg, div_le_one hd]; linarith
  · exact div_nonneg (by linarith) hd.le
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    linarith
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    simp only [turn] at h
    rw [← mul_lt_mul_iff_of_pos_right hd, show
      ((1 - t) * (e.point i).im + t * (e.point j).im) * ((e.point j).re - (e.point i).re) =
        (e.point i).im * ((e.point j).re - (e.point i).re) +
          t * ((e.point j).re - (e.point i).re) * ((e.point j).im - (e.point i).im) by ring, htd]
    linarith

end FurtherTheory
