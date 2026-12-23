/-
Drawings of parts of a list of slices.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Pieces
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Similar

/-!
# Drawings of parts of a list of slices

Every list of slices has a drawing. When two lists have drawings that are carried onto each other,
so do the lists with further slices below, above and beside them. Two slices side by side exchange
their heights.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsMove`: two lists of slices with drawings carried onto each other.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_fit`: room for a drawing in a box.
* `FurtherNotions.PlanarIsotopy.exists_isDrawing`: existence of drawings.
* `FurtherNotions.PlanarIsotopy.IsMove.shift`: strands on both sides.
* `FurtherNotions.PlanarIsotopy.IsMove.exists_isCarried`: slices below and above, in a given box.
* `FurtherNotions.PlanarIsotopy.isMove_exchange`: the exchange of two slices.
-/

open Set Filter Topology ShadedPlanar PlaneDiffeo
open scoped ContDiff NNReal

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Existence of drawings

A drawing of any size is made smaller and put into a given box, with vertical lines on both sides.
Stacking such pictures of single slices draws every list of slices, with any given ends. -/

section Exists

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {s t r s' t' r' : ℝ} {A B : Set ℝ}
  {w : List (Slice ι)} {S : Set ℂ}

/-- A drawing may be read in a larger box. -/
theorem IsDrawing.mono (h : IsDrawing X v s t r A w B S) (hs : s' ≤ s) (ht : t ≤ t')
    (hr : r ≤ r') : IsDrawing X v s' t' r' A w B S :=
  ⟨h.isClosed, fun z hz => (h.abs_re_lt z hz).trans_le hr, fun z hz => h.below z (hz.trans hs),
    fun z hz => h.above z (ht.trans hz), h.events⟩

/-- A drawing sees only the vertices of its own discs. -/
theorem IsDrawing.congr_vertex (h : IsDrawing X v s t r A w B S) (hv : ∀ i ∈ discs w, v' i = v i) :
    IsDrawing X v' s t r A w B S := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h.events
  refine ⟨h.isClosed, h.abs_re_lt, h.below, h.above, e, h₁, ?_, h₃⟩
  refine List.forall₂_iff_get.2 ⟨h₂.length_eq, fun k hk hk' => ?_⟩
  exact ((List.forall₂_iff_get.1 h₂).2 k hk hk').congr_im (.of_forall fun _ _ _ => Iff.rfl)
    fun i hi => hv i (List.mem_filterMap.2 ⟨_, List.get_mem w ⟨k, hk⟩, hi⟩)

/-- The lines over the points of `V` leave the strip `|re| < r` free, `p` of them are on its left
and `q` of them on its right, and they lie in the strip `|re| < r'`. -/
structure IsMargin (r r' : ℝ) (p q : ℕ) (V : Set ℝ) : Prop where
  finite : V.Finite
  ncard : V.ncard = p + q
  le_abs : ∀ x ∈ V, r ≤ |x|
  abs_lt : ∀ x ∈ V, |x| < r'
  isBeside : ∀ S : Set ℂ, (∀ z ∈ S, |z.re| < r) → IsBeside p V S

/-- A strip leaves room for `p` lines on the left and `q` lines on the right of a narrower one. -/
theorem exists_isMargin (hr : 0 < r) (hr' : r < r') (p q : ℕ) : ∃ V, IsMargin r r' p q V := by
  obtain ⟨V, hV, hVf, hVp⟩ := (Ioo_infinite (neg_lt_neg hr')).exists_subset_ncard_eq p
  obtain ⟨W, hW, hWf, hWq⟩ := (Ioo_infinite hr').exists_subset_ncard_eq q
  have hd : Disjoint V W := Set.disjoint_left.2 fun x hx hx' => by
    linarith [(hV hx).2, (hW hx').1]
  refine ⟨V ∪ W, hVf.union hWf, by rw [ncard_union_eq hd hVf hWf, hVp, hWq], ?_, ?_,
    fun S hS z hz => ⟨?_, ?_⟩⟩
  · rintro x (hx | hx)
    · linarith [(hV hx).2, neg_le_abs x]
    · linarith [(hW hx).1, le_abs_self x]
  · rintro x (hx | hx)
    · exact _root_.abs_lt.2 ⟨(hV hx).1, by linarith [(hV hx).2]⟩
    · exact _root_.abs_lt.2 ⟨by linarith [(hW hx).1], (hW hx).2⟩
  · have h₁ := _root_.abs_lt.1 (hS z hz)
    rintro (hx | hx)
    · linarith [(hV hx).2]
    · linarith [(hW hx).1]
  · have h₁ := _root_.abs_lt.1 (hS z hz)
    rw [← hVp]
    congr 1
    ext x
    refine ⟨fun hx => hx.1.resolve_right fun hx' => ?_, fun hx => ⟨Or.inl hx, ?_⟩⟩
    · linarith [(hW hx').1, hx.2]
    · linarith [(hV hx).2]

/-! #### Placing a drawing between lines -/

/-- The set `S`, made smaller by `l` and lifted by `y`, with the lines over `V`. -/
def place (y l : ℝ) (V : Set ℝ) (S : Set ℂ) : Set ℂ :=
  (fun z : ℂ => ⟨0, y⟩ + l * z) '' S ∪ lines V

/-- The ends of a placed drawing. -/
def placeEnds (l : ℝ) (V A : Set ℝ) : Set ℝ :=
  (fun x => l * x) '' A ∪ V

variable {y l : ℝ} {V : Set ℝ} {p q : ℕ}

/-- A drawing that is made smaller and moved upwards, with vertical lines on both sides, is a
drawing of the slices shifted by the number of lines on the left. -/
theorem IsDrawing.place (h : IsDrawing X v s t r A w B S) (hl : 0 < l) (y : ℝ)
    (hV : IsMargin r' t' p q V) (hr : l * r ≤ r') (hrt : r' ≤ t') :
    IsDrawing X (fun i => ⟨0, y⟩ + l * v i) (y + l * s) (y + l * t) t' (placeEnds l V A)
      (w.map (Slice.shift p)) (placeEnds l V B) (place y l V S) := by
  have h₁ := h.affine hl ⟨0, y⟩
  simp only [abs_zero, zero_add] at h₁
  exact h₁.union_lines hV.finite (hr.trans hrt) hV.abs_lt
    (hV.isBeside _ fun z hz => (h₁.abs_re_lt z hz).trans_le hr)

/-- Outside the box nothing is changed. -/
theorem IsCarried.mem_iff {I : Set ι} {S' : Set ℂ} (h : IsCarried s t r I v S v' S') {z : ℂ}
    (hz : ¬(|z.re| < r ∧ s < z.im ∧ z.im < t)) : z ∈ S ↔ z ∈ S' := by
  obtain ⟨φ, -, hbox, rfl, -⟩ := h
  rw [← φ.injective.mem_set_image, not_imp_comm.1 (hbox z) hz]

/-- A diffeomorphism between two sets gives one between the sets that are made smaller, moved
upwards and given the same vertical lines. -/
theorem IsCarried.place {I : Set ι} {S' : Set ℂ} (h : IsCarried s t r I v S v' S') (hl : 0 < l)
    (y : ℝ) (hV : ∀ x ∈ V, l * r ≤ |x|) :
    IsCarried (y + l * s) (y + l * t) (l * r) I (fun i => ⟨0, y⟩ + l * v i) (place y l V S)
      (fun i => ⟨0, y⟩ + l * v' i) (place y l V S') := by
  have h₁ := h.affine ⟨0, y⟩ hl
  simp only [abs_zero, zero_add] at h₁
  exact h₁.congr_set (fun z hz _ _ => or_iff_left fun hzV => hz.not_ge (hV _ hzV))
    (fun z hz _ _ => or_iff_left fun hzV => hz.not_ge (hV _ hzV))
    fun z hz => or_congr_left' fun _ => h₁.mem_iff hz

/-- A placed drawing has `p` more ends on the left and `q` more ends on the right. -/
theorem ncard_placeEnds (hl : 0 < l) (hV : IsMargin r' t' p q V) (hr : l * r ≤ r')
    (hA : A.Finite) (hAr : ∀ x ∈ A, |x| < r) : (placeEnds l V A).ncard = p + A.ncard + q := by
  rw [placeEnds, ncard_union_eq ?_ (hA.image _) hV.finite, hV.ncard,
    ncard_image_of_injective _ (mul_right_injective₀ hl.ne')]
  · ring
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxV
    have h₁ := hV.le_abs _ hxV
    have h₂ := mul_lt_mul_of_pos_left (hAr x hx) hl
    rw [abs_mul, abs_of_pos hl] at h₁
    linarith

/-- There is room for a picture of any size in any box. -/
theorem exists_fit (s t r : ℝ) (hst : s' < t') (hr : 0 < r') :
    ∃ y l : ℝ, 0 < l ∧ s' < y + l * s ∧ y + l * t < t' ∧ l * r ≤ r' := by
  set d := min ((t' - s') / 2) r' with hd
  have hd₀ : 0 < d := lt_min (by linarith) hr
  set M := |s| + |t| + |r| + 1 with hM
  have hM₀ : 0 < M := by positivity
  have key {x : ℝ} (hx : |x| < M) : |d / M * x| < d := by
    rw [abs_mul, abs_of_pos (div_pos hd₀ hM₀), div_mul_eq_mul_div, div_lt_iff₀ hM₀]
    exact mul_lt_mul_of_pos_left hx hd₀
  have h₁ := abs_lt.1 (key (x := s) (by linarith [abs_nonneg t, abs_nonneg r]))
  have h₂ := abs_lt.1 (key (x := t) (by linarith [abs_nonneg s, abs_nonneg r]))
  have h₃ := abs_lt.1 (key (x := r) (by linarith [abs_nonneg s, abs_nonneg t]))
  have h₄ := min_le_left ((t' - s') / 2) r'
  have h₅ := min_le_right ((t' - s') / 2) r'
  exact ⟨(s' + t') / 2, d / M, div_pos hd₀ hM₀, by linarith, by linarith, by linarith⟩

namespace IsDrawing

/-- A drawing has finitely many ends at the bottom. -/
theorem finite_bottom (h : IsDrawing X v s t r A w B S) : A.Finite :=
  (h.finite_level s).subset fun x hx => (h.below ⟨x, s⟩ le_rfl).2 hx

/-- A drawing has finitely many ends at the top. -/
theorem finite_top (h : IsDrawing X v s t r A w B S) : B.Finite :=
  (h.finite_level t).subset fun x hx => (h.above ⟨x, t⟩ le_rfl).2 hx

/-- The ends at the bottom lie in the strip of the drawing. -/
theorem abs_lt_of_mem_bottom (h : IsDrawing X v s t r A w B S) {x : ℝ} (hx : x ∈ A) : |x| < r :=
  h.abs_re_lt ⟨x, s⟩ ((h.below ⟨x, s⟩ le_rfl).2 hx)

/-- The ends at the top lie in the strip of the drawing. -/
theorem abs_lt_of_mem_top (h : IsDrawing X v s t r A w B S) {x : ℝ} (hx : x ∈ B) : |x| < r :=
  h.abs_re_lt ⟨x, t⟩ ((h.above ⟨x, t⟩ le_rfl).2 hx)

end IsDrawing

/-! #### Existence -/

/-- A single slice has a drawing with any given ends. -/
theorem exists_isDrawing_single (X : ι → Colour) (g : Slice ι) {q : ℕ} (hst : s < t) (hr : 0 < r)
    (hA : A.Finite) (hAr : ∀ x ∈ A, |x| < r) (hAn : A.ncard = g.pos + g.inp + q) (hB : B.Finite)
    (hBr : ∀ x ∈ B, |x| < r) (hBn : B.ncard = g.pos + g.out X + q) :
    ∃ v S, IsDrawing X v s t r A [g] B S := by
  obtain ⟨r₀, hr₀, A₀, B₀, S₀, hA₀, hAn₀, hB₀, hBn₀, h₀⟩ := exists_isDrawing_slice X g
  obtain ⟨y, l, hl, h₁, h₂, h₃⟩ := exists_fit (-1) 1 r₀ hst (half_pos hr)
  obtain ⟨V, hV⟩ := exists_isMargin (half_pos hr) (half_lt_self hr) g.pos q
  have hg : (g.setPos 0).shift g.pos = g := by cases g <;> rfl
  have h := h₀.place hl y hV h₃ (half_le_self hr.le)
  rw [List.map_singleton, hg] at h
  obtain ⟨U, hU⟩ := exists_isDrawing_nil X (fun i => ⟨0, y⟩ + l * (0 : ι → ℂ) i) h₁ hA
    h.finite_bottom (by
      rw [hAn, ncard_placeEnds hl hV h₃ hA₀ fun x => h₀.abs_lt_of_mem_bottom, hAn₀])
    hAr fun x => h.abs_lt_of_mem_bottom
  obtain ⟨W, hW⟩ := exists_isDrawing_nil X (fun i => ⟨0, y⟩ + l * (0 : ι → ℂ) i) h₂
    h.finite_top hB (by
      rw [hBn, ncard_placeEnds hl hV h₃ hB₀ fun x => h₀.abs_lt_of_mem_top, hBn₀])
    (fun x => h.abs_lt_of_mem_top) hBr
  have h₄ : y + l * -1 ≤ y + l * 1 := by linarith
  exact ⟨_, _, hU.stack (h.stack hW h₄ h₂.le) h₁.le (h₄.trans h₂.le)⟩

/-- **Every list of slices has a drawing with any given ends.** -/
theorem exists_isDrawing {σ : Bool} {a b : ℕ} (hw : Valid X σ a w b) (hd : (discs w).Nodup)
    (hst : s < t) (hr : 0 < r) (hA : A.Finite) (hAr : ∀ x ∈ A, |x| < r) (hAn : A.ncard = a)
    (hB : B.Finite) (hBr : ∀ x ∈ B, |x| < r) (hBn : B.ncard = b) :
    ∃ v S, IsDrawing X v s t r A w B S := by
  induction w generalizing a s A with
  | nil =>
    obtain ⟨S, hS⟩ := exists_isDrawing_nil X 0 hst hA hB (hAn.trans (hw.trans hBn.symm)) hAr hBr
    exact ⟨0, S, hS⟩
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    have hle : g.pos + g.inp ≤ a := by
      cases g with
      | min p => exact hg
      | max p => exact hg
      | disc p i => exact hg.1
    obtain ⟨C, hCr, hC, hCn⟩ := (Ioo_infinite (neg_lt_self hr)).exists_subset_ncard_eq
      (a - g.inp + g.out X)
    have hst₁ : s < (s + t) / 2 := by linarith
    have hst₂ : (s + t) / 2 < t := by linarith
    have hCr' : ∀ x ∈ C, |x| < r := fun x hx => abs_lt.2 (hCr hx)
    obtain ⟨v₁, S₁, h₁⟩ := exists_isDrawing_single X g (q := a - (g.pos + g.inp)) hst₁ hr hA hAr
      (by omega) hC hCr' (by omega)
    rw [discs_cons, List.nodup_append] at hd
    obtain ⟨v₂, S₂, h₂⟩ := ih hw hd.2.1 hst₂ hC hCr' hCn
    classical
    refine ⟨fun i => if i ∈ discs w then v₂ i else v₁ i, _,
      (h₁.congr_vertex fun i hi => ?_).stack (h₂.congr_vertex fun i hi => if_pos hi) hst₁.le
        hst₂.le⟩
    have hi' : i ∈ g.name?.toList := by simpa [discs_cons, discs] using hi
    exact if_neg fun h => hd.2.2 i hi' i h rfl

end Exists

/-! ### Moves inside larger drawings

When a drawing of one list of slices is carried onto a drawing of another one with the same ends,
the same holds with further strands on both sides and with further slices below and above. -/

section Context

variable {ι : Type} {X : ι → Colour} {s t r : ℝ} {A B : Set ℝ} {l l' : List (Slice ι)} {a b : ℕ}

/-- The vertices of a drawing lie between its two heights. -/
theorem IsDrawing.vertex_im {v : ι → ℂ} {S : Set ℂ} {w : List (Slice ι)}
    (h : IsDrawing X v s t r A w B S) {i : ι} (hi : i ∈ discs w) :
    s < (v i).im ∧ (v i).im < t := by
  obtain ⟨e, -, h₁, -⟩ := h.events
  obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have h₂ := (List.forall₂_iff_get.1 h₁).2 k hk ((List.forall₂_iff_get.1 h₁).1 ▸ hk)
  have h₃ : v i = e.get ⟨k, (List.forall₂_iff_get.1 h₁).1 ▸ hk⟩ := by
    simp only [List.get_eq_getElem] at h₂ ⊢
    generalize w[k] = g at h₂ hgi
    cases g with
    | min p => simp [Slice.name?] at hgi
    | max p => simp [Slice.name?] at hgi
    | disc p j =>
      obtain rfl : j = i := Option.some.inj hgi
      exact h₂.2.2.1
  rw [h₃]
  exact ⟨h₂.lt_im h.below, h₂.im_lt h.above⟩

/-- Some drawing of `l`, from `a` points to `b` points, is carried onto a drawing of `l'` with the
same ends. -/
def IsMove (X : ι → Colour) (a : ℕ) (l l' : List (Slice ι)) (b : ℕ) : Prop :=
  ∃ (s t r : ℝ) (A B : Set ℝ) (v v' : ι → ℂ) (S S' : Set ℂ), s ≤ t ∧ A.ncard = a ∧ B.ncard = b ∧
    IsDrawing X v s t r A l B S ∧ IsDrawing X v' s t r A l' B S' ∧
      IsCarried s t r {i | i ∈ discs l} v S v' S'

/-- The discs of a list of slices are not changed when it is moved to the right. -/
theorem discs_shift (p : ℕ) (w : List (Slice ι)) : discs (w.map (Slice.shift p)) = discs w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, discs_cons, discs_cons, ih]
    cases g <;> rfl

/-- A move with `p` strands on its left and `q` strands on its right. -/
theorem IsMove.shift (h : IsMove X a l l' b) (p q : ℕ) :
    IsMove X (p + a + q) (l.map (Slice.shift p)) (l'.map (Slice.shift p)) (p + b + q) := by
  obtain ⟨s, t, r, A, B, v, v', S, S', hst, rfl, rfl, h₁, h₂, h₃⟩ := h
  obtain ⟨y, c, hc, -, -, hcr⟩ := exists_fit s t r zero_lt_one zero_lt_one
  obtain ⟨V, hV⟩ := exists_isMargin zero_lt_one one_lt_two p q
  refine ⟨_, _, 2, _, _, _, _, _, _, ?_, ?_, ?_, h₁.place hc y hV hcr one_le_two,
    h₂.place hc y hV hcr one_le_two, ?_⟩
  · gcongr
  · exact ncard_placeEnds hc hV hcr h₁.finite_bottom fun x => h₁.abs_lt_of_mem_bottom
  · exact ncard_placeEnds hc hV hcr h₁.finite_top fun x => h₁.abs_lt_of_mem_top
  · rw [discs_shift]
    exact (h₃.place hc y fun x hx => hcr.trans (hV.le_abs x hx)).mono le_rfl le_rfl
      (hcr.trans one_le_two) subset_rfl

/-- **A move with further slices below and above, in a given box and with given ends.** -/
theorem IsMove.exists_isCarried {a' b' : ℕ} {σ σ' : Bool} {u w : List (Slice ι)}
    (h : IsMove X a l l' b) (hl : ∀ i ∈ discs l', i ∈ discs l) (hu : Valid X σ a' u a)
    (hw : Valid X σ' b w b') (hd : (discs (u ++ l ++ w)).Nodup) (hst : s < t) (hr : 0 < r)
    (hA : A.Finite) (hAr : ∀ x ∈ A, |x| < r) (hAn : A.ncard = a') (hB : B.Finite)
    (hBr : ∀ x ∈ B, |x| < r) (hBn : B.ncard = b') :
    ∃ v v' S S', IsDrawing X v s t r A (u ++ l ++ w) B S ∧
      IsDrawing X v' s t r A (u ++ l' ++ w) B S' ∧
        IsCarried s t r {i | i ∈ discs (u ++ l ++ w)} v S v' S' := by
  obtain ⟨s₀, t₀, r₀, A₀, B₀, v₀, v₀', S₀, S₀', hst₀, rfl, rfl, h₁, h₁', h₂⟩ := h
  obtain ⟨y, c, hc, hs, ht, hcr⟩ := exists_fit s₀ t₀ r₀ hst hr
  have hinj : Function.Injective fun x : ℝ => (⟨0, y⟩ : ℂ).re + c * x := fun x x' hx =>
    mul_left_cancel₀ hc.ne' (add_left_cancel hx)
  have hcr' : |(⟨0, y⟩ : ℂ).re| + c * r₀ ≤ r := by rwa [abs_zero, zero_add]
  have h₃ := (h₁.affine hc ⟨0, y⟩).mono le_rfl le_rfl hcr'
  have h₃' := (h₁'.affine hc ⟨0, y⟩).mono le_rfl le_rfl hcr'
  have h₄ := (h₂.affine ⟨0, y⟩ hc).mono le_rfl le_rfl hcr' subset_rfl
  have hm : (⟨0, y⟩ : ℂ).im + c * s₀ ≤ (⟨0, y⟩ : ℂ).im + c * t₀ := by gcongr
  set m₁ := (⟨0, y⟩ : ℂ).im + c * s₀
  set m₂ := (⟨0, y⟩ : ℂ).im + c * t₀
  rw [discs_append, discs_append, List.nodup_append, List.nodup_append] at hd
  obtain ⟨⟨hdu, hdl, hul⟩, hdw, huw⟩ := hd
  obtain ⟨v₁, U, hU⟩ := exists_isDrawing hu hdu hs hr hA hAr hAn h₃.finite_bottom
    (fun x => h₃.abs_lt_of_mem_bottom) (ncard_image_of_injective _ hinj)
  obtain ⟨v₂, W, hW⟩ := exists_isDrawing hw hdw ht hr h₃.finite_top
    (fun x => h₃.abs_lt_of_mem_top) (ncard_image_of_injective _ hinj) hB hBr hBn
  classical
  -- the vertices of the three parts
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℂ) → ι → ℂ, f = fun v i =>
    if i ∈ discs u then v₁ i else if i ∈ discs w then v₂ i else v i := ⟨_, rfl⟩
  have hfl (v : ι → ℂ) : ∀ i ∈ discs l, f v i = v i := fun i hi => by
    simp only [hf]
    rw [if_neg fun h => hul i h i hi rfl,
      if_neg fun h => huw i (List.mem_append_right _ hi) i h rfl]
  have hfu (v : ι → ℂ) : ∀ i ∈ discs u, f v i = v₁ i := fun i hi => by
    simp only [hf]
    rw [if_pos hi]
  have hfw (v : ι → ℂ) : ∀ i ∈ discs w, f v i = v₂ i := fun i hi => by
    simp only [hf]
    rw [if_neg fun h => huw i (List.mem_append_left _ h) i hi rfl, if_pos hi]
  refine ⟨f _, f _, _, _, ((hU.congr_vertex (hfu _)).stack (h₃.congr_vertex (hfl _)) hs.le hm).stack
    (hW.congr_vertex (hfw _)) (hs.le.trans hm) ht.le, ((hU.congr_vertex (hfu _)).stack
      (h₃'.congr_vertex fun i hi => hfl _ i (hl i hi)) hs.le hm).stack
    (hW.congr_vertex (hfw _)) (hs.le.trans hm) ht.le, ?_⟩
  have h₅ := (h₄.congr_vertex (hfl _) (hfl _)).union_vertex (J := {i | i ∈ discs u ∨ i ∈ discs w})
    fun i hi => ?_
  · refine (h₅.congr_set (fun z _ h₆ h₇ => ?_) (fun z _ h₆ h₇ => ?_) fun z hz => ?_).mono hs.le
      ht.le le_rfl fun i hi => ?_
    · rw [mem_stack_of_lt h₇, mem_stack_of_gt h₆]
    · rw [mem_stack_of_lt h₇, mem_stack_of_gt h₆]
    · simp only [stack, mem_ofPred_eq, h₅.mem_iff hz]
    · simpa [discs_append, or_assoc, or_left_comm] using hi
  · rcases hi with hi | hi
    · exact ⟨(hfu _ i hi).trans (hfu _ i hi).symm,
        Or.inl ((hU.congr_vertex (hfu _)).vertex_im hi).2⟩
    · exact ⟨(hfw _ i hi).trans (hfw _ i hi).symm,
        Or.inr ((hW.congr_vertex (hfw _)).vertex_im hi).1⟩

end Context

/-! ### Exchange of heights

Two slices side by side, the left one lower than the right one: a diffeomorphism which moves the
left one up and the right one down exchanges their heights. -/

section Exchange

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {S : Set ℂ}
  {w : List (Slice ι)} {z : ℂ} {a : ℝ}

/-- A vertical motion within the vertical lines above or below a drawing is not seen. -/
theorem IsDrawing.mem_add_iff (h : IsDrawing X v s t r A w B S)
    (ha : a = 0 ∨ t ≤ z.im ∧ t ≤ z.im + a ∨ z.im ≤ s ∧ z.im + a ≤ s) :
    (⟨z.re, z.im + a⟩ : ℂ) ∈ S ↔ z ∈ S := by
  rcases ha with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [add_zero]
  · exact (h.above ⟨z.re, z.im + a⟩ h₂).trans (h.above z h₁).symm
  · exact (h.below ⟨z.re, z.im + a⟩ h₂).trans (h.below z h₁).symm

/-- A slice has arbitrarily small drawings near every point of the real line. -/
theorem exists_isDrawing_small (X : ι → Colour) (g : Slice ι) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A B S, A.Finite ∧ A.ncard = g.inp ∧ B.Finite ∧ B.ncard = g.out X ∧
      IsDrawing X (fun _ => c) (-δ) δ (|c| + δ) A [g.setPos 0] B S ∧ ∀ z ∈ S, |z.re - c| < δ := by
  obtain ⟨r, hr, A, B, S, hA, hAn, hB, hBn, h⟩ := exists_isDrawing_slice X g
  obtain ⟨l, hl, hl₁, hl₂⟩ : ∃ l > 0, l ≤ δ ∧ l * r ≤ δ :=
    ⟨min δ (δ / r), lt_min hδ (div_pos hδ hr), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (div_mul_cancel₀ _ hr.ne')⟩
  have hinj : Function.Injective fun x : ℝ => (c : ℂ).re + l * x := fun x y h =>
    mul_left_cancel₀ hl.ne' (add_left_cancel h)
  refine ⟨_, _, (fun z : ℂ => (c : ℂ) + l * z) '' S, hA.image _,
    (ncard_image_of_injective _ hinj).trans hAn, hB.image _,
    (ncard_image_of_injective _ hinj).trans hBn, ?_, ?_⟩
  · have h₁ := (h.affine hl (c : ℂ)).mono (s' := -δ) (t' := δ) (r' := |c| + δ) (by simpa) (by simpa)
      (by simpa)
    simpa using h₁
  · rintro _ ⟨z, hz, rfl⟩
    have h₁ := mul_lt_mul_of_pos_left (h.abs_re_lt z hz) hl
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, add_sub_cancel_left,
      abs_mul, abs_of_pos hl]
    linarith

/-- The set `S` lifted by `u`. -/
def lift (u : ℝ) (S : Set ℂ) : Set ℂ :=
  {z | (⟨z.re, z.im - u⟩ : ℂ) ∈ S}

/-- A drawing that is moved upwards is a drawing of the same slices. -/
theorem IsDrawing.lift (h : IsDrawing X v s t r A w B S) (u : ℝ) :
    IsDrawing X (fun i => ⟨0, u⟩ + v i) (u + s) (u + t) r A w B (lift u S) := by
  have h₁ := h.affine one_pos ⟨0, u⟩
  have h₂ : PlanarIsotopy.lift u S = (fun z => ⟨0, u⟩ + z) '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨_, hz, Complex.ext (zero_add _) (add_sub_cancel u z.im)⟩
    · rintro ⟨z, hz, rfl⟩
      change (⟨0 + z.re, u + z.im - u⟩ : ℂ) ∈ S
      rwa [zero_add, add_sub_cancel_left]
  rw [h₂]
  simpa using h₁

/-- Two drawings side by side, the second one higher than the first one. -/
theorem IsDrawing.beside {m : ℝ} {A₁ A₂ B₁ B₂ : Set ℝ} {w₁ w₂ : List (Slice ι)} {S₁ S₂ : Set ℂ}
    {p₁ p₂ : ℕ} (h₁ : IsDrawing X v s m r A₁ w₁ B₁ S₁) (h₂ : IsDrawing X v m t r A₂ w₂ B₂ S₂)
    (hs : s ≤ m) (ht : m ≤ t) (hp₁ : IsBeside p₁ A₂ S₁) (hp₂ : IsBeside p₂ B₁ S₂) :
    IsDrawing X v s t r (A₁ ∪ A₂) (w₁.map (Slice.shift p₁) ++ w₂.map (Slice.shift p₂)) (B₁ ∪ B₂)
      (S₁ ∪ S₂) := by
  have h₃ := h₁.union_lines h₂.finite_bottom le_rfl (fun x => h₂.abs_lt_of_mem_bottom) hp₁
  have h₄ := h₂.union_lines h₁.finite_top le_rfl (fun x => h₁.abs_lt_of_mem_top) hp₂
  rw [union_comm A₂ B₁] at h₄
  rw [union_comm B₁ B₂]
  have h₅ : PlanarIsotopy.stack m (S₁ ∪ lines A₂) (S₂ ∪ lines B₁) = S₁ ∪ S₂ := by
    ext z
    have h₆ := h₂.below z
    have h₇ := h₁.above z
    simp only [PlanarIsotopy.stack, lines, mem_union, mem_ofPred_eq]
    rcases lt_trichotomy z.im m with h | h | h
    · simp only [h.le, h.not_ge, true_and, false_and, or_false, h₆ h.le]
    · simp only [h.le, h.ge, true_and, h₆ h.le, h₇ h.ge]
      tauto
    · simp only [h.le, h.not_ge, true_and, false_and, false_or, h₇ h.le]
      exact or_comm
  rw [← h₅]
  exact h₃.stack h₄ hs ht

/-- A diffeomorphism of the plane which lifts the points near `-1` by `u` and lowers the points near
`1` by `u`, for small `u > 0`. -/
theorem exists_seesaw : ∃ δ > 0, δ ≤ 1 / 32 ∧ ∃ (φ : ℂ ≃ₜ ℂ) (a : ℂ → ℝ),
    PlanarAlgebra.IsOrientedDiffeo φ ∧ (∀ z, φ z = ⟨z.re, z.im + 3 * δ * a z⟩) ∧
      (∀ z, |a z| ≤ 1) ∧ (∀ z, a z ≠ 0 → |z.re| < 2 ∧ |z.im| < 1) ∧
        (∀ z, z.re ≤ 0 → 0 ≤ a z) ∧ (∀ z, 0 ≤ z.re → a z ≤ 0) ∧
          (∀ z, |z.re + 1| ≤ 1 / 8 → |z.im| ≤ 1 / 8 → a z = 1) ∧
            ∀ z, |z.re - 1| ≤ 1 / 8 → |z.im| ≤ 1 / 8 → a z = -1 := by
  obtain ⟨χ, K, hχ, hK, hχ₁, hχ₀, hχ'⟩ := exists_lipschitz_cutoff (E := ℂ) (r := 1 / 4)
    (R := 1 / 2) (by norm_num) (by norm_num)
  set δ : ℝ := 1 / (32 + 7 * K) with hδ
  have hK₀ : 0 ≤ (K : ℝ) := K.2
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ₂ : 6 * δ * K < 1 := by
    rw [hδ, mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  have hL := (lipschitzWith_cutoff_smul hK (-1) (3 * δ * Complex.I)).add
    (lipschitzWith_cutoff_smul hK 1 (-(3 * δ * Complex.I)))
  have hn : ‖3 * (δ : ℂ) * Complex.I‖ = 3 * δ := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg hδ₀.le, mul_one,
      Complex.norm_ofNat]
  have hc : K * ‖3 * (δ : ℂ) * Complex.I‖₊ + K * ‖-(3 * (δ : ℂ) * Complex.I)‖₊ < 1 := by
    rw [nnnorm_neg, ← NNReal.coe_lt_coe]
    push_cast
    rw [hn]
    linarith
  have hg : ContDiff ℝ ∞ ((fun z : ℂ => χ (z - -1) • (3 * (δ : ℂ) * Complex.I)) +
      fun z : ℂ => χ (z - 1) • (-(3 * (δ : ℂ) * Complex.I))) :=
    ((hχ.comp (contDiff_id.sub contDiff_const)).smul contDiff_const).add
      ((hχ.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hl {z : ℂ} (hz : z.re ≤ 0) : χ (z - 1) = 0 := by
    refine hχ₀ _ (le_trans ?_ (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, Complex.one_re]
    exact le_trans (by linarith) (neg_le_abs _)
  have hr {z : ℂ} (hz : 0 ≤ z.re) : χ (z - -1) = 0 := by
    refine hχ₀ _ (le_trans ?_ (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact le_trans (by linarith) (le_abs_self _)
  obtain ⟨a, ha⟩ : ∃ a : ℂ → ℝ, ∀ z, a z = χ (z - -1) - χ (z - 1) := ⟨_, fun _ => rfl⟩
  refine ⟨δ, hδ₀, hδ₁, LipschitzPerturbation.homeomorph _ hL hc, a,
    isOrientedDiffeo_iff.2 (isOrientedDiffeo_perturbation hL hc hg), fun z => ?_, fun z => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · rw [LipschitzPerturbation.homeomorph_apply, ha]
    apply Complex.ext <;> simp
    ring
  · have h₁ := hχ' (z - -1)
    have h₂ := hχ' (z - 1)
    rw [ha]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h₁ : ‖z - -1‖ < 1 / 2 ∨ ‖z - 1‖ < 1 / 2 := by
      by_contra! h
      exact hz (by rw [ha, hχ₀ _ h.1, hχ₀ _ h.2, sub_zero])
    have h₂ (c : ℝ) (hc : |c| ≤ 1) (h : ‖z - c‖ < 1 / 2) : |z.re| < 2 ∧ |z.im| < 1 := by
      have h₃ := (Complex.abs_re_le_norm _).trans_lt h
      have h₄ := (Complex.abs_im_le_norm _).trans_lt h
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h₃
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h₄
      rw [abs_le] at hc
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
    rcases h₁ with h₁ | h₁
    · exact h₂ (-1) (by simp) (by simpa using h₁)
    · exact h₂ 1 (by simp) (by simpa using h₁)
  · rw [ha, hl hz, sub_zero]
    exact (hχ' _).1
  · rw [ha, hr hz, zero_sub]
    exact neg_nonpos.2 (hχ' _).1
  · have h₁ := abs_le.1 hz
    rw [ha, hl (by linarith), sub_zero]
    refine hχ₁ _ ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      add_zero]
    linarith
  · have h₁ := abs_le.1 hz
    rw [ha, hr (by linarith), zero_sub, neg_inj]
    refine hχ₁ _ ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith

/-- A set on the left of all the lines has none of them on its left. -/
theorem isBeside_zero {V : Set ℝ} {c : ℝ} (hS : ∀ z ∈ S, z.re < c) (hV : ∀ x ∈ V, c < x) :
    IsBeside 0 V S := by
  refine fun z hz => ⟨fun h => (hS z hz).not_gt (hV _ h), ?_⟩
  have h : {x ∈ V | x < z.re} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (hx.2.trans (hS z hz)).not_gt (hV x hx.1)
  rw [h, ncard_empty]

/-- A set on the right of all the lines has all of them on its left. -/
theorem isBeside_ncard {V : Set ℝ} {c : ℝ} (hS : ∀ z ∈ S, c < z.re) (hV : ∀ x ∈ V, x < c) :
    IsBeside V.ncard V S := by
  refine fun z hz => ⟨fun h => (hS z hz).not_gt (hV _ h), ?_⟩
  rw [sep_eq_self_iff_mem_true.2 fun x hx => (hV x hx).trans (hS z hz)]

/-- A single slice, at any position, contains the disc `i` exactly when it is the slice of this
disc. -/
theorem mem_discs_setPos {g : Slice ι} {p : ℕ} {i : ι} : i ∈ discs [g.setPos p] ↔ i ∈ g.name? := by
  cases g <;> simp [discs, Slice.setPos, Slice.name?, eq_comm]

/-- **Exchange.** Two slices with `d` strands between them, the left one below the right one and
the other way round, have drawings which are carried onto each other. -/
theorem isMove_exchange (X : ι → Colour) (g h : Slice ι) (d : ℕ)
    (hgh : ∀ i ∈ g.name?, i ∉ h.name?) :
    IsMove X (g.inp + (h.inp + d)) [g.setPos 0, h.setPos (g.out X + d)]
      [h.setPos (g.inp + d), g.setPos 0] (g.out X + (h.out X + d)) := by
  obtain ⟨δ, hδ, hδ', φ, a, hφ, hφa, ha₁, ha₀, hal, har, hal', har'⟩ := exists_seesaw
  obtain ⟨A₁, B₁, S₁, hA₁, hAn₁, hB₁, hBn₁, h₁, hS₁⟩ := exists_isDrawing_small X g (-1) hδ
  obtain ⟨A₂, B₂, S₂, hA₂, hAn₂, hB₂, hBn₂, h₂, hS₂⟩ := exists_isDrawing_small X h 1 hδ
  obtain ⟨V, hV, hVf, hVn⟩ :=
    (Ioo_infinite (show (-1 / 2 : ℝ) < 1 / 2 by norm_num)).exists_subset_ncard_eq d
  have hVS₂ : IsBeside V.ncard V S₂ := isBeside_ncard (c := 1 / 2)
    (fun z hz => by linarith [(abs_lt.1 (hS₂ z hz)).1]) fun x hx => (hV hx).2
  have h₃ := h₂.union_lines (r' := 2) hVf (by rw [abs_one]; linarith)
    (fun x hx => abs_lt.2 ⟨by linarith [(hV hx).1], by linarith [(hV hx).2]⟩) hVS₂
  replace h₁ := h₁.mono (r' := 2) le_rfl le_rfl (by rw [abs_neg, abs_one]; linarith)
  -- the left slice lies on the left of `-1 / 2`, the other one and the lines on the right
  have hl₁ : ∀ z ∈ S₁, z.re < -1 / 2 := fun z hz => by linarith [(abs_lt.1 (hS₁ z hz)).2]
  have hr₂ : ∀ z ∈ S₂ ∪ lines V, -1 / 2 < z.re := by
    rintro z (hz | hz)
    · linarith [(abs_lt.1 (hS₂ z hz)).1]
    · exact (hV hz).1
  have hlA : ∀ x ∈ A₁, x < -1 / 2 := fun x hx => hl₁ ⟨x, -δ⟩ ((h₁.below ⟨x, -δ⟩ le_rfl).2 hx)
  have hlB : ∀ x ∈ B₁, x < -1 / 2 := fun x hx => hl₁ ⟨x, δ⟩ ((h₁.above ⟨x, δ⟩ le_rfl).2 hx)
  have hrA : ∀ x ∈ A₂ ∪ V, -1 / 2 < x := fun x hx =>
    hr₂ ⟨x, -δ⟩ ((h₃.below ⟨x, -δ⟩ le_rfl).2 hx)
  have hrB : ∀ x ∈ B₂ ∪ V, -1 / 2 < x := fun x hx => hr₂ ⟨x, δ⟩ ((h₃.above ⟨x, δ⟩ le_rfl).2 hx)
  -- the vertices of the two drawings
  have hv (b c : ℂ) : ∃ v : ι → ℂ, (∀ i ∈ discs [g.setPos 0], v i = b) ∧
      ∀ i ∈ discs ([h.setPos 0].map (Slice.shift V.ncard)), v i = c := by
    classical
    refine ⟨fun i => if i ∈ g.name? then b else c, fun i hi => if_pos (mem_discs_setPos.1 hi),
      fun i hi => if_neg fun hi' => hgh i hi' (mem_discs_setPos (p := 0).1 ?_)⟩
    rwa [discs_shift] at hi
  obtain ⟨v, hvg, hvh⟩ := hv (-1 : ℝ) (⟨0, 3 * δ⟩ + (1 : ℝ))
  obtain ⟨v', hvg', hvh'⟩ := hv (⟨0, 3 * δ⟩ + (-1 : ℝ)) (1 : ℝ)
  have hD := ((h₁.congr_vertex hvg).mono (t' := 3 * δ + -δ) le_rfl (by linarith) le_rfl).beside
    ((h₃.lift (3 * δ)).congr_vertex hvh) (by linarith) (by linarith) (isBeside_zero hl₁ hrA)
    (isBeside_ncard (fun z hz => hr₂ ⟨z.re, z.im - 3 * δ⟩ hz) hlB)
  have hD' := ((h₃.congr_vertex hvh').mono (t' := 3 * δ + -δ) le_rfl (by linarith) le_rfl).beside
    ((h₁.lift (3 * δ)).congr_vertex hvg') (by linarith) (by linarith) (isBeside_ncard hr₂ hlA)
    (isBeside_zero (fun z hz => hl₁ ⟨z.re, z.im - 3 * δ⟩ hz) hrB)
  rw [hAn₁, union_comm _ A₁, union_comm _ B₁] at hD'
  rw [hBn₁] at hD
  have hw : [g.setPos 0].map (Slice.shift 0) ++ ([h.setPos 0].map (Slice.shift V.ncard)).map
      (Slice.shift (g.out X)) = [g.setPos 0, h.setPos (g.out X + d)] := by
    rw [hVn]
    cases g <;> cases h <;> rfl
  have hw' : ([h.setPos 0].map (Slice.shift V.ncard)).map (Slice.shift g.inp) ++
      [g.setPos 0].map (Slice.shift 0) = [h.setPos (g.inp + d), g.setPos 0] := by
    rw [hVn]
    cases g <;> cases h <;> rfl
  rw [hw] at hD
  rw [hw'] at hD'
  have hd {C D : Set ℝ} (hC : C.Finite) (hD : D.Finite) (hCl : ∀ x ∈ C, x < -1 / 2)
      (hDr : ∀ x ∈ D ∪ V, -1 / 2 < x) (hDV : Disjoint D V) :
      (C ∪ (D ∪ V)).ncard = C.ncard + (D.ncard + d) := by
    rw [ncard_union_eq (Set.disjoint_left.2 fun x hx hx' => (hCl x hx).not_gt (hDr x hx')) hC
      (hD.union hVf), ncard_union_eq hDV hD hVf, hVn]
  refine ⟨-1, 1, 2, _, _, _, _, _, _, by norm_num, ?_, ?_, hD.mono (by linarith) (by linarith)
    le_rfl, hD'.mono (by linarith) (by linarith) le_rfl, φ, hφ, fun z hz => ?_, ?_, fun i hi => ?_⟩
  · rw [hd hA₁ hA₂ hlA hrA, hAn₁, hAn₂]
    exact Set.disjoint_left.2 fun x hx => (hVS₂ ⟨x, -δ⟩ ((h₂.below ⟨x, -δ⟩ le_rfl).2 hx)).1
  · rw [hd hB₁ hB₂ hlB hrB, hBn₁, hBn₂]
    exact Set.disjoint_left.2 fun x hx => (hVS₂ ⟨x, δ⟩ ((h₂.above ⟨x, δ⟩ le_rfl).2 hx)).1
  · have h₄ := ha₀ z fun h => hz (by rw [hφa, h, mul_zero, add_zero])
    exact ⟨h₄.1, abs_lt.1 h₄.2⟩
  · refine Set.ext (φ.surjective.forall.2 fun z => ?_)
    have h₄ := abs_le.1 (ha₁ z)
    have h₅ : (⟨z.re, z.im + 3 * δ * a z - 3 * δ⟩ : ℂ) ∈ S₁ ↔ z ∈ S₁ := by
      by_cases hz : |z.re + 1| ≤ 1 / 8
      · have h₆ := hal z (by linarith [(abs_le.1 hz).2])
        have h₇ : 0 ≤ δ * a z := by positivity
        have h₈ : δ * a z ≤ δ := mul_le_of_le_one_right hδ.le h₄.2
        rw [show z.im + 3 * δ * a z - 3 * δ = z.im + (3 * δ * a z - 3 * δ) by ring]
        refine h₁.mem_add_iff ?_
        rcases le_or_gt |z.im| (1 / 8) with h | h
        · exact Or.inl (by rw [hal' z hz h]; ring)
        · rcases lt_abs.1 h with h | h
          · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
          · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · refine iff_of_false (fun h => hz ?_) fun h => hz ?_
        · have h₆ := hS₁ _ h
          simp only [sub_neg_eq_add] at h₆
          linarith
        · have h₆ := hS₁ _ h
          rw [sub_neg_eq_add] at h₆
          linarith
    have h₆ : (⟨z.re, z.im + 3 * δ * a z⟩ : ℂ) ∈ S₂ ↔ (⟨z.re, z.im - 3 * δ⟩ : ℂ) ∈ S₂ := by
      by_cases hz : |z.re - 1| ≤ 1 / 8
      · have h₆ := har z (by linarith [(abs_le.1 hz).1])
        have h₇ : δ * a z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le h₆
        have h₈ : -δ ≤ δ * a z := by nlinarith
        rw [show z.im + 3 * δ * a z = (z.im - 3 * δ) + (3 * δ * a z + 3 * δ) by ring]
        refine h₂.mem_add_iff (z := ⟨z.re, z.im - 3 * δ⟩) ?_
        rcases le_or_gt |z.im| (1 / 8) with h | h
        · exact Or.inl (by rw [har' z hz h]; ring)
        · rcases lt_abs.1 h with h | h
          · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
          · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · exact iff_of_false (fun h => hz (by linarith [hS₂ _ h])) fun h => hz (by linarith [hS₂ _ h])
    rw [φ.injective.mem_set_image, hφa]
    change (z ∈ S₁ ∨ (⟨z.re, z.im - 3 * δ⟩ : ℂ) ∈ S₂ ∨ z.re ∈ V) ↔
      ((⟨z.re, z.im + 3 * δ * a z⟩ : ℂ) ∈ S₂ ∨ z.re ∈ V) ∨
        (⟨z.re, z.im + 3 * δ * a z - 3 * δ⟩ : ℂ) ∈ S₁
    rw [h₅, h₆, or_comm]
  · have hev (c : ℂ) (b : ℝ) (hb : c.re = b) (hc : |c.im| < 1 / 8) :
        ∀ᶠ z in 𝓝 c, |z.re - b| ≤ 1 / 8 ∧ |z.im| ≤ 1 / 8 := by
      have h₄ : Continuous fun z : ℂ => |z.re - b| := by fun_prop
      have h₅ : Continuous fun z : ℂ => |z.im| := by fun_prop
      filter_upwards [h₄.continuousAt.eventually (gt_mem_nhds (show |c.re - b| < 1 / 8 by
        rw [hb, sub_self, abs_zero]; norm_num)), h₅.continuousAt.eventually (gt_mem_nhds hc)]
        with z h₆ h₇ using ⟨h₆.le, h₇.le⟩
    have hi' : i ∈ discs [g.setPos 0] ∨ i ∈ discs [h.setPos (g.out X + d)] := by
      rw [← List.mem_append, ← discs_append]
      exact hi
    rcases hi' with hi' | hi'
    · rw [hvg i hi', hvg' i hi', add_sub_cancel_right]
      filter_upwards [hev (-1 : ℝ) (-1) rfl (by rw [Complex.ofReal_im, abs_zero]; norm_num)]
        with z hz
      rw [hφa, hal' z (by rw [← sub_neg_eq_add]; exact hz.1) hz.2, mul_one]
      exact Complex.ext (add_zero _).symm rfl
    · have hi'' : i ∈ discs ([h.setPos 0].map (Slice.shift V.ncard)) := by
        rw [discs_shift, mem_discs_setPos]
        exact mem_discs_setPos.1 hi'
      rw [hvh i hi'', hvh' i hi'', sub_add_cancel_right]
      filter_upwards [hev (⟨0, 3 * δ⟩ + (1 : ℝ)) 1 (by simp) (by
        rw [Complex.add_im, Complex.ofReal_im, add_zero, abs_of_pos (by positivity)]
        linarith)] with z hz
      rw [hφa, har' z hz.1 hz.2]
      exact Complex.ext (by simp) (by simp)

end Exchange

end FurtherNotions.PlanarIsotopy
