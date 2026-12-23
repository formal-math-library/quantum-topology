/-
Pictures made of pieces that stand side by side.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureIsotopy

/-!
# Pieces side by side

A piece of a picture has a width at each level and lies strictly inside it; pieces that stand side
by side make a picture.  Smooth families of pieces make isotopic pictures.

## Main definitions

* `FurtherNotions.AnnularCobordism.Block`: the smooth families of pieces.
* `FurtherNotions.AnnularCobordism.Block.picture`: the picture of a list of pieces.

## Main results

* `FurtherNotions.AnnularCobordism.Block.cls_picture_eq`: the pictures of a family give one class.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- A smooth family of pieces of pictures over the line of the parameters `s`: at the level `t` the
piece has the width `width s t`, and its points are the zeros of `fn s t`. -/
structure Block where
  /-- The number of points at the bottom. -/
  dom : ℕ
  /-- The number of points at the top. -/
  cod : ℕ
  /-- The width at each level. -/
  width : ℝ → ℝ → ℝ
  /-- The function that vanishes on the piece. -/
  fn : ℝ → ℝ → ℝ → ℝ
  contDiff_width : ContDiff ℝ ∞ fun p : ℝ × ℝ => width p.1 p.2
  contDiff_fn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => fn p.1 p.2.1 p.2.2
  width_nonneg : ∀ s t, 0 ≤ width s t
  mem_Ioo : ∀ s t x, fn s t x = 0 → x ∈ Ioo 0 (width s t)
  regular : ∀ s t x, fn s t x = 0 → fderiv ℝ (fun q : ℝ × ℝ => fn s q.1 q.2) (t, x) ≠ 0
  exists_collar : ∃ ε : ℝ, 0 < ε ∧ ∀ s t,
    (t < ε → width s t = dom ∧ ∀ x, fn s t x = 0 ↔ ∃ i < dom, x = i + 1 / 2) ∧
      (1 - ε < t → width s t = cod ∧ ∀ x, fn s t x = 0 ↔ ∃ i < cod, x = i + 1 / 2)

namespace Block

/-- The points, at the level `t`, of pieces that stand side by side. -/
def slice : List Block → ℝ → ℝ → Set ℝ
  | [], _, _ => ∅
  | B :: L, s, t => {x | B.fn s t x = 0 ∨ x - B.width s t ∈ slice L s t}

/-- The total width of pieces that stand side by side. -/
def totalWidth (L : List Block) (s t : ℝ) : ℝ := (L.map fun B => B.width s t).sum

/-- The function that vanishes on pieces that stand side by side, from the radius `W s t` on. -/
def listFn : List Block → (ℝ → ℝ → ℝ) → ℝ → ℂ → ℝ
  | [], _, _, _ => 1
  | B :: L, W, s, p => B.fn s p.im (p.re - W s p.im) *
      listFn L (fun s t => W s t + B.width s t) s p

/-- The function of a list of pieces vanishes exactly at the points of these pieces, counted from
the radius `W`. -/
theorem listFn_eq_zero (L : List Block) (W : ℝ → ℝ → ℝ) (s : ℝ) (p : ℂ) :
    listFn L W s p = 0 ↔ p.re - W s p.im ∈ slice L s p.im := by
  induction L generalizing W with
  | nil => simp [listFn, slice]
  | cons B L ih =>
    rw [listFn, mul_eq_zero, ih, slice, mem_ofPred_eq, sub_sub]

/-- The total width of pieces that stand side by side is not negative. -/
theorem totalWidth_nonneg (L : List Block) (s t : ℝ) : 0 ≤ totalWidth L s t :=
  List.sum_nonneg fun _ h => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 h
    exact B.width_nonneg s t

/-- The points of pieces that stand side by side lie strictly between `0` and the total width. -/
theorem mem_Ioo_of_mem_slice {L : List Block} {s t x : ℝ} (h : x ∈ slice L s t) :
    x ∈ Ioo 0 (totalWidth L s t) := by
  induction L generalizing x with
  | nil => exact absurd h (notMem_empty x)
  | cons B L ih =>
    have e : totalWidth (B :: L) s t = B.width s t + totalWidth L s t := by simp [totalWidth]
    rw [e]
    rcases h with h | h
    · have := B.mem_Ioo s t x h
      exact ⟨this.1, this.2.trans_le (le_add_of_nonneg_right (totalWidth_nonneg L s t))⟩
    · have := ih h
      have h0 := B.width_nonneg s t
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The function of a list of pieces is smooth in the parameter and the point, if the radius `W`
from which they stand is smooth. -/
theorem contDiff_listFn (L : List Block) {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => listFn L W p.1 p.2 := by
  induction L generalizing W with
  | nil => exact contDiff_const
  | cons B L ih =>
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, p.2.im) :=
      contDiff_fst.prodMk (Complex.imCLM.contDiff.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, p.2.im, p.2.re - W p.1 p.2.im) :=
      contDiff_fst.prodMk ((Complex.imCLM.contDiff.comp contDiff_snd).prodMk
        ((Complex.reCLM.contDiff.comp contDiff_snd).sub (hW.comp h1)))
    exact (B.contDiff_fn.comp h2).mul (ih (hW.add B.contDiff_width))

/-- A regular function stays regular when the levels are sheared. -/
theorem fderiv_shear_ne_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {W : ℝ → ℝ}
    (hW : ContDiff ℝ ∞ W) {p : ℂ} (h : fderiv ℝ f (p.im, p.re - W p.im) ≠ 0) :
    fderiv ℝ (fun p : ℂ => f (p.im, p.re - W p.im)) p ≠ 0 := by
  intro h0
  let φ : ℂ → ℝ × ℝ := fun p => (p.im, p.re - W p.im)
  let ψ : ℝ × ℝ → ℂ := fun q => (q.2 + W q.1) • (1 : ℂ) + q.1 • Complex.I
  have hφ : ContDiff ℝ ∞ φ := Complex.imCLM.contDiff.prodMk
    (Complex.reCLM.contDiff.sub (hW.comp Complex.imCLM.contDiff))
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_snd.add (hW.comp contDiff_fst)).smul contDiff_const).add
    (contDiff_fst.smul contDiff_const)
  have e1 : ∀ q, φ (ψ q) = q := fun q => by simp [φ, ψ]
  have e2 : ψ (φ p) = p := by
    apply Complex.ext <;> simp [φ, ψ]
  have e3 : f = (fun p : ℂ => f (φ p)) ∘ ψ := funext fun q => by simp [e1]
  refine h ?_
  show fderiv ℝ f (φ p) = 0
  rw [e3, fderiv_comp _ (by
    rw [e2]
    exact (hf.comp hφ).differentiable (by simp) p) (hψ.differentiable (by simp) _), e2]
  exact (congrArg (fun A : ℂ →L[ℝ] ℝ => A.comp (fderiv ℝ ψ (φ p))) h0).trans
    (ContinuousLinearMap.zero_comp _)

/-- At its zeros the function of a list of pieces has a derivative that is not zero. -/
theorem fderiv_listFn_ne_zero (L : List Block) {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2) (s : ℝ) (p : ℂ) (h : listFn L W s p = 0) :
    fderiv ℝ (listFn L W s) p ≠ 0 := by
  induction L generalizing W with
  | nil => exact absurd h one_ne_zero
  | cons B L ih =>
    have hW' : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2 + B.width p.1 p.2 :=
      hW.add B.contDiff_width
    have hs : ContDiff ℝ ∞ (W s) := hW.comp (contDiff_const.prodMk contDiff_id)
    have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.fn s q.1 q.2 :=
      B.contDiff_fn.comp (contDiff_const.prodMk contDiff_id)
    have h2 : ContDiff ℝ ∞ fun p : ℂ => (p.im, p.re - W s p.im) :=
      Complex.imCLM.contDiff.prodMk
        (Complex.reCLM.contDiff.sub (hs.comp Complex.imCLM.contDiff))
    refine fderiv_mul_ne_zero ((hB.comp h2).differentiable (by simp) p)
      (((contDiff_listFn L hW').comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) p) (fun h0 => fderiv_shear_ne_zero hB hs (B.regular s _ _ h0)) (ih hW')
      (fun h0 h1 => ?_) h
    have h3 := (B.mem_Ioo s _ _ h0).2
    have h4 := (mem_Ioo_of_mem_slice ((listFn_eq_zero L _ s p).1 h1)).1
    linarith

/-- Near the levels `0` and `1` pieces side by side are vertical strands at standard places. -/
theorem exists_collar_list (L : List Block) : ∃ ε : ℝ, 0 < ε ∧ ∀ s t,
    (t < ε → totalWidth L s t = (L.map dom).sum ∧
      ∀ x, x ∈ slice L s t ↔ ∃ i < (L.map dom).sum, x = i + 1 / 2) ∧
      (1 - ε < t → totalWidth L s t = (L.map cod).sum ∧
        ∀ x, x ∈ slice L s t ↔ ∃ i < (L.map cod).sum, x = i + 1 / 2) := by
  induction L with
  | nil => exact ⟨1, one_pos, fun s t => by simp [totalWidth, slice]⟩
  | cons B L ih =>
    obtain ⟨ε, hε, h⟩ := ih
    obtain ⟨ε', hε', h'⟩ := B.exists_collar
    have key : ∀ {a b : ℕ} {s t : ℝ},
        (B.width s t = a ∧ ∀ x, B.fn s t x = 0 ↔ ∃ i < a, x = i + 1 / 2) →
        (totalWidth L s t = b ∧ ∀ x, x ∈ slice L s t ↔ ∃ i < b, x = i + 1 / 2) →
        totalWidth (B :: L) s t = (a + b : ℕ) ∧
          ∀ x, x ∈ slice (B :: L) s t ↔ ∃ i < a + b, x = i + 1 / 2 := by
      rintro a b s t ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨by simpa [totalWidth, h1] using h3, fun x => ?_⟩
      rw [slice, mem_ofPred_eq, h2, h4, h1]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hx⟩)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨a + i, by omega, by push_cast; linarith⟩
      · rintro ⟨i, hi, rfl⟩
        rcases lt_or_ge i a with h5 | h5
        · exact Or.inl ⟨i, h5, rfl⟩
        · exact Or.inr ⟨i - a, by omega, by rw [Nat.cast_sub h5]; ring⟩
    refine ⟨min ε ε', lt_min hε hε', fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · exact key ((h' s t).1 (ht.trans_le (min_le_right _ _)))
        ((h s t).1 (ht.trans_le (min_le_left _ _)))
    · exact key ((h' s t).2 (by linarith [min_le_right ε ε']))
        ((h s t).2 (by linarith [min_le_left ε ε']))

/-- The total width is bounded for parameters and levels in a bounded interval. -/
theorem exists_totalWidth_le (L : List Block) (s₀ : ℝ) : ∃ b : ℝ, ∀ s ∈ Icc (-s₀) s₀, ∀ t,
    totalWidth L s t ≤ b := by
  have hc : Continuous fun p : ℝ × ℝ => totalWidth L p.1 p.2 := by
    induction L with
    | nil => simpa [totalWidth] using continuous_const
    | cons B L ih =>
      simp only [totalWidth, List.map_cons, List.sum_cons]
      exact B.contDiff_width.continuous.add ih
  obtain ⟨ε, hε, h⟩ := exists_collar_list L
  obtain ⟨b, hb⟩ := ((isCompact_Icc (a := -s₀) (b := s₀)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max b (max ((L.map dom).sum : ℕ) ((L.map cod).sum : ℕ)), fun s hs t => ?_⟩
  rcases lt_or_ge t 0 with h1 | h1
  · rw [((h s t).1 (h1.trans hε)).1]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rcases lt_or_ge 1 t with h2 | h2
    · rw [((h s t).2 (by linarith)).1]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · exact ((le_abs_self _).trans (hb (s, t) ⟨hs, h1, h2⟩)).trans (le_max_left _ _)

/-- The picture of pieces that stand side by side, at the parameter `s`. -/
def picture (L : List Block) (s : ℝ) {n m : ℕ} (hn : (L.map dom).sum = n)
    (hm : (L.map cod).sum = m) : Picture n m where
  carrier := {p | p.re - 1 / 2 ∈ slice L s p.im}
  isClosed := by
    have h := contDiff_listFn L (W := fun _ _ => 1 / 2) contDiff_const
    have e : {p : ℂ | p.re - 1 / 2 ∈ slice L s p.im} = {p | listFn L (fun _ _ => 1 / 2) s p = 0} :=
      ext fun p => (listFn_eq_zero L (fun _ _ => 1 / 2) s p).symm
    rw [e]
    exact isClosed_eq (h.continuous.comp (Continuous.prodMk_right s)) continuous_const
  isCurveAt p hp := by
    have h := contDiff_listFn L (W := fun _ _ => 1 / 2) contDiff_const
    refine ⟨univ, listFn L (fun _ _ => 1 / 2) s, isOpen_univ, mem_univ p,
      (h.comp (contDiff_const.prodMk contDiff_id)).contDiffOn,
      fderiv_listFn_ne_zero L contDiff_const s p ((listFn_eq_zero L _ s p).2 hp), ?_⟩
    rw [inter_univ, inter_univ]
    exact ext fun p => (listFn_eq_zero L (fun _ _ => 1 / 2) s p).symm
  exists_bound := by
    obtain ⟨b, hb⟩ := exists_totalWidth_le L |s|
    refine ⟨1 / 2, 1 / 2 + b, by norm_num, fun p hp => ?_⟩
    have h1 := mem_Ioo_of_mem_slice hp
    have h2 := hb s ⟨neg_abs_le s, le_abs_self s⟩ p.im
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := exists_collar_list L
    subst hn hm
    refine ⟨ε, hε, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · rw [mem_ofPred_eq, ((h s p.im).1 hp).2]
      exact exists_congr fun i => and_congr_right fun _ => by
        constructor <;> intro h <;> linarith
    · rw [mem_ofPred_eq, ((h s p.im).2 hp).2]
      exact exists_congr fun i => and_congr_right fun _ => by
        constructor <;> intro h <;> linarith

/-- **The pictures of a family are isotopic.** -/
theorem cls_picture_eq {k : Type*} [CommRing k] (L : List Block) {n m : ℕ}
    (hn : (L.map dom).sum = n) (hm : (L.map cod).sum = m) :
    cls k (picture L 0 hn hm).surface = cls k (picture L 1 hn hm).surface := by
  obtain ⟨ε, hε, h⟩ := exists_collar_list L
  obtain ⟨b, hb⟩ := exists_totalWidth_le L 1
  have hz : ∀ s, (picture L s hn hm).carrier = {p | listFn L (fun _ _ => 1 / 2) s p = 0} := fun s =>
    ext fun p => (listFn_eq_zero L (fun _ _ => 1 / 2) s p).symm
  have h1 : Isotopic {p | listFn L (fun _ _ => 1 / 2) 0 p = 0}
      {p | listFn L (fun _ _ => 1 / 2) 1 p = 0} :=
    Isotopic.of_family (contDiff_listFn L contDiff_const) (a := 1 / 2) (b := 1 / 2 + b) hε
      (by norm_num) (fun p hp s t hs => ?_) (fun s hs p _ _ hp => ?_)
      fun s _ p _ _ hp => fderiv_listFn_ne_zero L contDiff_const s p hp
  · rw [← hz, ← hz] at h1
    exact Picture.cls_eq_of_isotopic h1
  · rw [listFn_eq_zero] at hs ⊢
    rcases hp with hp | hp
    · rwa [((h t p.im).1 hp).2, ← ((h s p.im).1 hp).2]
    · rwa [((h t p.im).2 hp).2, ← ((h s p.im).2 hp).2]
  · have h1 := mem_Ioo_of_mem_slice ((listFn_eq_zero L _ s p).1 hp)
    have h2 := hb s ⟨by linarith [hs.1], hs.2⟩ p.im
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

end Block

end FurtherNotions.AnnularCobordism
