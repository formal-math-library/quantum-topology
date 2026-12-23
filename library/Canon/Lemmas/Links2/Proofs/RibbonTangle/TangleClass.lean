import Canon.Lemmas.Links2.Proofs.RibbonTangle.Moves
import Canon.Lemmas.Links2.RibbonTangle.Box
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Published2.RibbonTangle

/-!
# Two classes of a ribbon diagram without coupons

A ribbon diagram without coupons between centred boundaries is a framed tangle in two ways: its
components run along the ribbons (`Published2.RibbonTangle.IsTangleOf`) or against them, in a box of
half the depth (`RibbonGraphB.Diagram.IsTangle`).  So one class of framed tangles is the reverse of
the other, and the words of a tangle are the directions of the ribbons, with all letters changed in
the first case.

## Main results

* `Published2.Links.RibbonTangle.exists_isTangleOf`: a tangle that runs along the ribbons exists.
* `Published2.Links.RibbonTangle.isTangleClass_iff`: the two classes.
* `Published2.Links.RibbonTangle.topWord_eq`, `Published2.Links.RibbonTangle.botWord_eq`: the words.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

namespace Published2.Links.RibbonTangle

open Published2.RibbonTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {a c : ℕ} {T : FramedTangleB a c}

/-- The framing vectors of a figure may be multiplied by positive numbers. -/
theorem smul_mem_figure (D : Diagram A B) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) {l : ℝ} (hl : 0 < l) :
    (z.1, z.2.1, l • z.2.2.1, z.2.2.2) ∈ D.figure.1 := by
  obtain ⟨r, s, hs, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨r, s, hs, x, hx, l * y, mul_pos hl hy, l * w, by simp only [smul_add, smul_smul]⟩

/-- The ribbons of a diagram stay away from the front and the back of the cube. -/
theorem fst_mem_Ioo (D : Diagram A B) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) : z.1.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨r, s, hs, x, hx, y, hy, w, rfl⟩ := hz
  by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
  · exact (D.strand_mem_openCube r s hs h).1.1
  · push Not at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨top, p, hp, -, -, h1, -⟩ := D.free_end (r, e) he
    show (D.strand r (level e)).1 ∈ Ioo (0 : ℝ) 1
    rw [h1]
    cases top
    · exact (A.mem_openSquare p hp).1
    · exact (B.mem_openSquare p hp).1

variable (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)

/-- **The reverse of a framed tangle that runs along the ribbons** belongs to the class of those
that run against them. -/
theorem isClassOf_reversed (h : IsTangleOf D T) :
    (D.tangleClass h0 hA hB).IsClassOf (reversed T) := by
  have hw := inv_pos.2 T.width_pos
  have hh := inv_pos.2 T.height_pos
  have hd : ∀ r x : ℝ, deriv (fun x : ℝ => r * x) x = r := by simp
  set R := (reversed T).rescale (fun x => T.width⁻¹ * x) (fun x => T.height⁻¹ * x)
    (FramedTangleB.isIncrDiffeo_const_mul hw) (FramedTangleB.isIncrDiffeo_const_mul hh)
    (mul_zero _) (mul_zero _) with hR
  obtain ⟨S, hSw, hSh, hoc, hfr, hS⟩ := exists_fixedEndIsotopic_depth R (l := 1 / 2) (by norm_num)
    fun p hp => by
      have := abs_lt.1 (abs_depth_lt R.toTangleB hp)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hT : D.IsTangle S := by
    refine ⟨hSw.trans (inv_mul_cancel₀ T.width_pos.ne'),
      hSh.trans (inv_mul_cancel₀ T.height_pos.ne'), ?_, fun q hq => ?_⟩
    · have hRo : R.orientedCarrier = _ := TangleB.orientedCarrier_rescale (reversed T).toTangleB
        (FramedTangleB.isIncrDiffeo_const_mul hw) (FramedTangleB.isIncrDiffeo_const_mul hh)
        (mul_zero _) (mul_zero _)
      rw [hoc, hRo, orientedCarrier_reversed, h.2.1, figure_map_box]
      simp only [image_image, hd]
      refine image_congr fun q _ => ?_
      simp only [toBox, toBoxL_apply, inv_mul_cancel_left₀ T.width_pos.ne',
        inv_mul_cancel_left₀ T.height_pos.ne', mul_neg, Prod.neg_mk]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl (Prod.ext ?_ rfl)) <;>
        simp only <;> ring
    · rw [hfr] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      rw [hR, FramedTangleB.framing_rescale, framing_reversed] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      obtain ⟨z, hz, rfl⟩ := h.2.2 hq
      rw [figure_map_box] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      refine ⟨_, smul_mem_figure D hz two_pos, ?_⟩
      simp only [toBox, toBoxL_apply, inv_mul_cancel_left₀ T.width_pos.ne', hd,
        inv_mul_cancel_left₀ T.height_pos.ne', Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only <;> ring
  exact (hT.isClassOf h0 hA hB).of_freeEndIsotopic
    (((FramedTangleB.isotopic_rescale (reversed T) _ _ _ _).freeEndIsotopic.trans
      hS.isotopic.freeEndIsotopic).symm)

include h0 hA hB in
variable (D) in
/-- **A diagram without coupons between centred boundaries is a framed tangle** whose components run
along the ribbons. -/
theorem exists_isTangleOf : ∃ (a c : ℕ) (T : FramedTangleB a c), IsTangleOf D T := by
  obtain ⟨hw, hh, hoc, hfr⟩ := D.isTangle_tangle h0 hA hB
  set U := D.tangle h0 hA hB
  obtain ⟨S, hSw, hSh, hSo, hSf, -⟩ := exists_fixedEndIsotopic_depth (reversed U) (l := 2) two_pos
    fun p hp => by
      rw [← TangleB.image_fst_orientedCarrier, orientedCarrier_reversed, hoc] at hp
      obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ := hp
      have := fst_mem_Ioo D hz
      simp only [toBox]
      exact abs_lt.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  have hw' : S.width = 1 := hSw.trans hw
  have hh' : S.height = 1 := hSh.trans hh
  refine ⟨_, _, S, ?_, ?_, fun q hq => ?_⟩
  · simp [Figure.map, (Diagram.coupons_eq_zero_iff_figure D).1 h0]
  · rw [hSo, orientedCarrier_reversed, hoc, figure_map_box, hw', hh']
    simp only [image_image]
    refine image_congr fun q _ => ?_
    simp only [toBox, toBoxL_apply, neg_neg, one_mul]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl (Prod.ext ?_ rfl)) <;>
      simp only <;> ring
  · rw [hSf, framing_reversed] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨z, hz, rfl⟩ := hfr q hq
    rw [figure_map_box, hw', hh']
    refine ⟨_, ⟨_, smul_mem_figure D hz (inv_pos.2 two_pos), rfl⟩, ?_⟩
    simp only [toBox, toBoxL_apply, one_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl (Prod.ext ?_ rfl)) <;>
      simp only <;> ring

/-- **The two classes of a diagram.**  A class of framed tangles is the class of the ribbon diagram
`D` exactly when it contains a framed tangle whose reverse belongs to the class of the tangles that
run against the ribbons of `D`. -/
theorem isTangleClass_iff {v w : List Bool} {f : TangleB.FramedHom v w} :
    IsTangleClass D f ↔ ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧
      (D.tangleClass h0 hA hB).IsClassOf (reversed T) := by
  refine ⟨fun ⟨a, c, T, hf, hT⟩ => ⟨a, c, T, hf, isClassOf_reversed h0 hA hB hT⟩,
    fun ⟨a, c, T, hf, hT⟩ => ?_⟩
  obtain ⟨a', c', T', hT'⟩ := exists_isTangleOf D h0 hA hB
  have h := isClassOf_reversed h0 hA hB hT'
  obtain ⟨rfl, rfl⟩ := hT.components h
  refine ⟨_, _, T', hf.of_freeEndIsotopic ?_, hT'⟩
  simpa only [reversed_reversed] using freeEndIsotopic_reversed (hT.freeEndIsotopic h)

include h0 hA hB in
/-- The word of a face lists the directions of the ribbons that end there. -/
theorem faceWord_eq (h : IsTangleOf D T) (top : Bool) :
    T.faceWord top = (if top then B else A).signs.map (!·) := by
  obtain ⟨h1, -⟩ := isClassOf_reversed h0 hA hB h
  have h2 : (reversed T).faceWord top = (if top then B else A).signs := by
    cases top
    exacts [h1.1, h1.2]
  rw [← h2, faceWord_reversed, List.map_map,
    show (fun b : Bool => !b) ∘ (fun b => !b) = id from funext Bool.not_not, List.map_id]

include h0 hA hB in
/-- **The top word.**  If a framed tangle is a ribbon diagram between centred boundaries, the word
of signs on its top line lists the directions of the points of the top boundary, from left to right.
The sign `true` is the direction `-`, downwards. -/
theorem topWord_eq (h : IsTangleOf D T) : T.topWord = B.signs.map (!·) :=
  faceWord_eq h0 hA hB h true

include h0 hA hB in
/-- **The bottom word.**  If a framed tangle is a ribbon diagram between centred boundaries, the
word of signs on its bottom line lists the directions of the points of the bottom boundary. -/
theorem botWord_eq (h : IsTangleOf D T) : T.botWord = A.signs.map (!·) :=
  faceWord_eq h0 hA hB h false

end Published2.Links.RibbonTangle
