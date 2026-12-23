/-
Webs over a line.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Frame
import Canon.Lemmas.FoamCategories.SpaceFoam.Reading
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Webs over a line

The gaps of a web over a line, a *row*, vanish at the places of the letters of its word.

## Main results

* `FoamCat.SpaceFoam.exists_isRow`: every word has a row.
* `FoamCat.SpaceFoam.IsRow.isSlice`: a slice over a row is read as the word of the row.
* `FoamCat.SpaceFoam.IsRow.exists_isTube`: two rows of one word are joined by a foam without nodes.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

/-! ### The places of the letters -/

section rowProd

variable {xs : List ℝ} {x : List ℕ} {k : ℕ} {a : ℝ}

@[simp]
theorem rowProd_nil_left : rowProd [] x k a = 1 := by simp [rowProd]

@[simp]
theorem rowProd_nil_right : rowProd xs [] k a = 1 := by simp [rowProd]

theorem rowProd_cons (b : ℝ) (l : ℕ) :
    rowProd (b :: xs) (l :: x) k a = (if l = k then a - b else 1) * rowProd xs x k a := by
  simp [rowProd]

/-- The product vanishes at the places of the letter. -/
theorem rowProd_eq_zero_iff : rowProd xs x k a = 0 ↔ (a, k) ∈ xs.zip x := by
  induction xs generalizing x with
  | nil => simp
  | cons b xs ih =>
    cases x with
    | nil => simp
    | cons l x =>
      rw [rowProd_cons, mul_eq_zero, ih, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      refine or_congr_left ?_
      split_ifs with h
      · simp [h, sub_eq_zero]
      · simp [Ne.symm h]

/-- Different letters have different places. -/
theorem eq_of_mem_zip (hxs : xs.Pairwise (· < ·)) {l : ℕ} (hk : (a, k) ∈ xs.zip x)
    (hl : (a, l) ∈ xs.zip x) : k = l := by
  induction xs generalizing x with
  | nil => simp at hk
  | cons b xs ih =>
    cases x with
    | nil => simp at hk
    | cons m x =>
      rw [List.pairwise_cons] at hxs
      rw [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hk hl
      rcases hk with ⟨rfl, rfl⟩ | hk
      · rcases hl with ⟨-, rfl⟩ | hl
        · rfl
        · exact absurd (hxs.1 _ (List.of_mem_zip hl).1) (lt_irrefl _)
      · rcases hl with ⟨rfl, -⟩ | hl
        · exact absurd (hxs.1 _ (List.of_mem_zip hk).1) (lt_irrefl _)
        · exact ih hxs.2 hk hl

/-- The product depends smoothly on the places. -/
theorem contDiff_rowProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {gs : List (E → ℝ)}
    (hg : ∀ g ∈ gs, ContDiff ℝ ∞ g) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (x : List ℕ) (k : ℕ) :
    ContDiff ℝ ∞ fun z => rowProd (gs.map fun g => g z) x k (b z) := by
  induction gs generalizing x with
  | nil => simpa using contDiff_const
  | cons g gs ih =>
    rw [List.forall_mem_cons] at hg
    cases x with
    | nil => simpa using contDiff_const
    | cons l x =>
      simp only [List.map_cons, rowProd_cons]
      refine ContDiff.mul ?_ (ih hg.2 x)
      split_ifs
      · exact hb.sub hg.1
      · exact contDiff_const

theorem contDiff_rowProd_right : ContDiff ℝ ∞ (rowProd xs x k) := by
  have := contDiff_rowProd (gs := xs.map fun b (_ : ℝ) => b) (by simp [contDiff_const])
    contDiff_id x k
  simpa [Function.comp_def] using this

/-- The zeros of the product are simple. -/
theorem exists_hasDerivAt_rowProd (hxs : xs.Pairwise (· < ·)) (h : (a, k) ∈ xs.zip x) :
    ∃ d ≠ 0, HasDerivAt (rowProd xs x k) d a := by
  induction xs generalizing x with
  | nil => simp at h
  | cons b xs ih =>
    cases x with
    | nil => simp at h
    | cons l x =>
      rw [List.pairwise_cons] at hxs
      have hc : HasDerivAt (fun a => if l = k then a - b else 1) (if l = k then 1 else 0) a := by
        split_ifs
        · exact (hasDerivAt_id a).sub_const b
        · exact hasDerivAt_const _ _
      have hs : DifferentiableAt ℝ (rowProd xs x k) a :=
        contDiff_rowProd_right.differentiable (by simp) a
      rw [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rw [show rowProd (b :: xs) (l :: x) k = fun a => (if l = k then a - b else 1) *
        rowProd xs x k a from funext fun _ => rowProd_cons b l]
      rcases h with ⟨rfl, rfl⟩ | h
      · have h₀ : rowProd xs x k a ≠ 0 := fun h₀ =>
          (hxs.1 _ (List.of_mem_zip (rowProd_eq_zero_iff.1 h₀)).1).false
        exact ⟨_, by simpa using h₀, hc.mul hs.hasDerivAt⟩
      · obtain ⟨d, hd, h'⟩ := ih hxs.2 h
        have hb := hxs.1 _ (List.of_mem_zip h).1
        refine ⟨_, ?_, hc.mul h'⟩
        rw [rowProd_eq_zero_iff.2 h, mul_zero, zero_add]
        refine mul_ne_zero ?_ hd
        split_ifs
        exacts [sub_ne_zero.2 hb.ne', one_ne_zero]

/-- The places of a row in another coordinate. -/
theorem exists_rowProd_affine {m : ℝ} (hm : 0 < m) (b : ℝ) (xs : List ℝ) (x : List ℕ) (k : ℕ) :
    ∃ c, 0 < c ∧ ∀ a, rowProd xs x k (m * a + b) =
      c * rowProd (xs.map fun p => (p - b) / m) x k a := by
  induction xs generalizing x with
  | nil => exact ⟨1, one_pos, fun a => by simp⟩
  | cons p xs ih =>
    cases x with
    | nil => exact ⟨1, one_pos, fun a => by simp⟩
    | cons l x =>
      obtain ⟨c, hc, h⟩ := ih x
      refine ⟨if l = k then m * c else c, by split_ifs <;> positivity, fun a => ?_⟩
      rw [List.map_cons, rowProd_cons, rowProd_cons, h]
      split_ifs
      · field_simp
        ring
      · ring

end rowProd

/-! ### Rows -/

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {O : Finset ℕ} {x : List ℕ}
  {h : ℕ → ℝ → ℝ} {t : ℝ}

/-- Every word has a row. -/
theorem exists_isRow (O : Finset ℕ) (hx : ∀ k ∈ x, 0 < k ∧ k < N) : ∃ h, IsRow N O x h := by
  let p : ℕ → ℝ := fun i => 2 * ((i + 1) / (x.length + 1)) - 1
  have hp : StrictMono p := fun i j hij => by
    have : (i : ℝ) < j := Nat.cast_lt.2 hij
    simp only [p]
    gcongr
  refine ⟨fun k a => if 0 < k ∧ k < N then
    (if k ∈ O then 1 else -1) * rowProd ((List.range x.length).map p) x k a else 1,
    hx, fun k hk a => if_neg (by omega), _, by simp, List.pairwise_map.2
      (List.pairwise_lt_range.imp fun h => hp h), fun a ha => ?_, fun k hk hk' =>
      ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun a => if_pos ⟨hk, hk'⟩⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  have h₁ : (i : ℝ) + 1 < x.length + 1 := by
    have := List.mem_range.1 hi
    exact_mod_cast Nat.succ_lt_succ this
  have h₂ : (0 : ℝ) < i + 1 := by positivity
  have h₃ := div_pos h₂ (h₂.trans h₁)
  have h₄ := (div_lt_one (h₂.trans h₁)).2 h₁
  exact abs_lt.2 ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩

theorem IsRow.contDiff (hh : IsRow N O x h) (k : ℕ) : ContDiff ℝ ∞ (h k) := by
  by_cases hk : 0 < k ∧ k < N
  · obtain ⟨xs, -, -, -, he⟩ := hh.exists_rowProd
    obtain ⟨e, hes, -, he⟩ := he k hk.1 hk.2
    rw [funext he]
    split_ifs
    exacts [hes.mul contDiff_rowProd_right, hes.neg.mul contDiff_rowProd_right]
  · rw [funext (hh.outer k (by omega))]
    exact contDiff_const

/-- The vertices of a web lie over the interval from `-1` to `1`. -/
theorem IsRow.ne_zero (hh : IsRow N O x h) (k : ℕ) {a : ℝ} (ha : 1 ≤ |a|) : h k a ≠ 0 := by
  by_cases hk : 0 < k ∧ k < N
  · obtain ⟨xs, -, -, hxs, he⟩ := hh.exists_rowProd
    obtain ⟨e, -, he₀, he⟩ := he k hk.1 hk.2
    rw [he]
    refine mul_ne_zero ?_ fun h₀ => ?_
    · split_ifs
      exacts [(he₀ a).ne', neg_ne_zero.2 (he₀ a).ne']
    · exact ha.not_gt (hxs a (List.of_mem_zip (rowProd_eq_zero_iff.1 h₀)).1)
  · rw [hh.outer k (by omega)]
    exact one_ne_zero

/-- A slice whose gaps are those of a row is read as the word of the row. -/
theorem IsRow.isSlice (hh : IsRow N O x h) (hF : ∀ k, Differentiable ℝ (F.gap k))
    (hFh : ∀ k a, F.gap k ⟨a, t⟩ = h k a) (hd : ∀ i, (F.dot i).im ≠ t) : F.IsSlice univ t x := by
  have hx := hh.colour
  obtain ⟨xs, hl, hxs, -, he⟩ := hh.exists_rowProd
  have h₀ : ∀ a k, F.gap k ⟨a, t⟩ = 0 ↔ (a, k) ∈ xs.zip x := fun a k => by
    rw [hFh]
    by_cases hk : 0 < k ∧ k < N
    · obtain ⟨e, -, he₀, he⟩ := he k hk.1 hk.2
      rw [he, mul_eq_zero, rowProd_eq_zero_iff]
      refine or_iff_right ?_
      split_ifs
      exacts [(he₀ a).ne', neg_ne_zero.2 (he₀ a).ne']
    · rw [hh.outer k (by omega)]
      exact iff_of_false one_ne_zero fun h => hk (hx k (List.of_mem_zip h).2)
  refine ⟨⟨xs, hl, hxs, fun a k => by simpa using h₀ a k⟩, fun a _ k hk => ?_,
    fun i hi => absurd hi (hd i)⟩
  rw [h₀] at hk
  obtain ⟨e, hes, he₀, he⟩ := he k (hx k (List.of_mem_zip hk).2).1 (hx k (List.of_mem_zip hk).2).2
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_rowProd hxs hk
  have hc : Differentiable ℝ fun a => if k ∈ O then e a else -e a := by
    split_ifs
    exacts [hes.differentiable (by simp), hes.neg.differentiable (by simp)]
  have h₁ := hasDerivAt_dx (hF k ⟨a, t⟩)
  simp only [hFh, he] at h₁
  rw [h₁.unique ((hc a).hasDerivAt.mul hd'), rowProd_eq_zero_iff.2 hk, mul_zero, zero_add]
  refine mul_ne_zero ?_ hd
  split_ifs
  exacts [(he₀ a).ne', neg_ne_zero.2 (he₀ a).ne']

/-- Two rows of the same word are joined by a family of rows. -/
theorem IsRow.exists_family {h' : ℕ → ℝ → ℝ} (hh : IsRow N O x h) (hh' : IsRow N O x h') :
    ∃ g : ℕ → ℂ → ℝ, (∀ k, ContDiff ℝ ∞ (g k)) ∧ (∀ t : ℝ, IsRow N O x fun k a => g k ⟨a, t⟩) ∧
      (∀ k z, z.im ≤ -1 → g k z = h k z.re) ∧ ∀ k z, 1 ≤ z.im → g k z = h' k z.re := by
  have hc : ∀ {h : ℕ → ℝ → ℝ}, IsRow N O x h → ∃ xs : List ℝ, xs.length = x.length ∧
      xs.Pairwise (· < ·) ∧ (∀ a ∈ xs, |a| < 1) ∧ ∃ e : ℕ → ℝ → ℝ, ∀ k, ContDiff ℝ ∞ (e k) ∧
        (∀ a, 0 < e k a) ∧ (0 < k ∧ k < N → ∀ a, h k a =
          (if k ∈ O then e k a else -e k a) * rowProd xs x k a) := fun {h} hh => by
    obtain ⟨xs, h₁, h₂, h₃, h₄⟩ := hh.exists_rowProd
    have : ∀ k, ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ a, 0 < e a) ∧ (0 < k ∧ k < N → ∀ a, h k a =
        (if k ∈ O then e a else -e a) * rowProd xs x k a) := fun k => by
      by_cases hk : 0 < k ∧ k < N
      · obtain ⟨e, he⟩ := h₄ k hk.1 hk.2
        exact ⟨e, he.1, he.2.1, fun _ => he.2.2⟩
      · exact ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun h => absurd h hk⟩
    choose e he using this
    exact ⟨xs, h₁, h₂, h₃, e, he⟩
  obtain ⟨ps, hp₁, hp₂, hp₃, e, he⟩ := hc hh
  obtain ⟨qs, hq₁, hq₂, hq₃, f, hf⟩ := hc hh'
  rw [List.pairwise_iff_getElem] at hp₂ hq₂
  let c : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2)
  have hcs : ContDiff ℝ ∞ fun z : ℂ => c z.im :=
    Real.smoothTransition.contDiff.comp
      ((Complex.imCLM.contDiff.add contDiff_const).div_const 2)
  have hc₀ : ∀ t, 0 ≤ c t := fun t => Real.smoothTransition.nonneg _
  have hc₁ : ∀ t, 0 ≤ 1 - c t := fun t => sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hmix : ∀ t {a b a' b' : ℝ}, a < a' → b < b' →
      (1 - c t) * a + c t * b < (1 - c t) * a' + c t * b' := fun t a b a' b' h h' => by
    rcases (hc₀ t).eq_or_lt with h₀ | h₀
    · simpa [← h₀] using h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (hc₁ t))
        (mul_lt_mul_of_pos_left h' h₀)
  let xs : ℝ → List ℝ := fun t => List.zipWith (fun p q => (1 - c t) * p + c t * q) ps qs
  let E : ℕ → ℂ → ℝ := fun k z => (1 - c z.im) * e k z.re + c z.im * f k z.re
  have hE : ∀ k z, 0 < E k z := fun k z => by
    simpa using hmix z.im ((he k).2.1 z.re) ((hf k).2.1 z.re)
  have hEs : ∀ k, ContDiff ℝ ∞ (E k) := fun k =>
    ((contDiff_const.sub hcs).mul ((he k).1.comp Complex.reCLM.contDiff)).add
      (hcs.mul ((hf k).1.comp Complex.reCLM.contDiff))
  refine ⟨fun k z => if 0 < k ∧ k < N then (if k ∈ O then E k z else -E k z) *
      rowProd (xs z.im) x k z.re else 1,
    fun k => ?_, fun t => ⟨hh.colour, fun k hk a => if_neg (by omega), xs t, by simp [xs, hp₁, hq₁],
      ?_, fun a ha => ?_, fun k hk hk' => ⟨fun a => E k ⟨a, t⟩, ?_, fun a => hE k _,
        fun a => if_pos ⟨hk, hk'⟩⟩⟩,
    fun k z hz => ?_, fun k z hz => ?_⟩
  · have hr := contDiff_rowProd (gs := List.zipWith
      (fun p q (z : ℂ) => (1 - c z.im) * p + c z.im * q) ps qs) (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
        rw [List.getElem_zipWith]
        exact ((contDiff_const.sub hcs).mul contDiff_const).add (hcs.mul contDiff_const))
      Complex.reCLM.contDiff x k
    simp only [List.map_zipWith] at hr
    dsimp only
    split_ifs
    exacts [(hEs k).mul hr, (hEs k).neg.mul hr, contDiff_const]
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    simp only [xs, List.getElem_zipWith]
    exact hmix t (hp₂ _ _ _ _ hij) (hq₂ _ _ _ _ hij)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp only [xs, List.getElem_zipWith]
    have h₁ := abs_lt.1 (hp₃ _ (List.getElem_mem (lt_of_lt_of_le hi (by simp [xs]))))
    have h₂ := abs_lt.1 (hq₃ _ (List.getElem_mem (lt_of_lt_of_le hi (by simp [xs]))))
    exact abs_lt.2 ⟨by linarith [hmix t h₁.1 h₂.1], by linarith [hmix t h₁.2 h₂.2]⟩
  · exact (contDiff_const (c := 1 - c t).mul (he k).1).add (contDiff_const (c := c t).mul (hf k).1)
  · have h₀ : c z.im = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have h₁ : xs z.im = ps := List.ext_getElem (by simp [xs, hp₁, hq₁]) fun i _ _ => by
      simp [xs, h₀]
    by_cases hk : 0 < k ∧ k < N
    · simp only [if_pos hk, h₁, E, h₀, (he k).2.2 hk, sub_zero, one_mul, zero_mul, add_zero]
    · exact (if_neg hk).trans (hh.outer k (by omega) _).symm
  · have h₀ : c z.im = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h₁ : xs z.im = qs := List.ext_getElem (by simp [xs, hp₁, hq₁]) fun i _ _ => by
      simp [xs, h₀]
    by_cases hk : 0 < k ∧ k < N
    · simp only [if_pos hk, h₁, E, h₀, (hf k).2.2 hk, sub_self, one_mul, zero_mul, zero_add]
    · exact (if_neg hk).trans (hh'.outer k (by omega) _).symm

/-- In a web whose vertices lie over different points only one gap vanishes at a point. -/
theorem IsSlice.eq_of_gap_eq_zero {I : Set ℝ} {w : List ℕ} (h : F.IsSlice I t w) {a : ℝ}
    (ha : a ∈ I) {k l : ℕ} (hk : F.gap k ⟨a, t⟩ = 0) (hl : F.gap l ⟨a, t⟩ = 0) : k = l := by
  obtain ⟨xs, -, hxs, h⟩ := h.exists_zip
  exact eq_of_mem_zip hxs ((h a k).1 ⟨ha, hk⟩) ((h a l).1 ⟨ha, hl⟩)

/-- Two rows of the same word are the ends of a foam without nodes. -/
theorem IsRow.exists_isTube {h' : ℕ → ℝ → ℝ} (hh : IsRow N O x h) (hh' : IsRow N O x h')
    (κ : Empty → ℕ × ℕ × ℕ) :
    ∃ F : SpaceFoam Empty, IsTube κ N (fun _ => F) h h' ∧ ∀ t, F.IsSlice univ t x := by
  obtain ⟨g, hg, hgr, hg₀, hg₁⟩ := hh.exists_family hh'
  let F : SpaceFoam Empty := ⟨g, Empty.elim⟩
  have hF : ∀ t, F.IsSlice univ t x := fun t =>
    (hgr t).isSlice (fun k => (hg k).differentiable (by simp)) (fun _ _ => rfl) fun i => i.elim
  have h₀ : ∀ k l z, k < l → g k z = 0 → g l z ≠ 0 := fun k l z hkl hk hl =>
    hkl.ne ((hF z.im).eq_of_gap_eq_zero (mem_univ z.re) hk hl)
  exact ⟨F, {
    isLeftDirected := fun _ => {
      smooth := hg
      outer := fun k hk z => (hgr z.im).outer k hk z.re
      side := fun k z hz => (hgr z.im).ne_zero k hz
      ends := fun t _ => ⟨x, hF t⟩
      seam := fun k z hz h' =>
        (hF z.im).dx_ne_zero z.re (mem_univ _) k hz (fderiv_eq_zero_iff.1 h').1
      vertex := fun k l z hkl hk hl => absurd hl (h₀ k l z hkl hk)
      corner := fun k l m z hkl _ hk hl => absurd hl (h₀ k l z hkl hk)
      dot := fun i => i.elim }
    gap := fun k => (hg k).comp contDiff_snd
    dot := fun i => i.elim
    fixed := fun _ _ _ _ => rfl
    below := fun _ => hg₀
    above := fun _ => hg₁ }, hF⟩

end FoamCat.SpaceFoam
