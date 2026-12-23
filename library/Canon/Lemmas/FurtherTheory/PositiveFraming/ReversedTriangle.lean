/-
Straight triangles on the torus of two angles with the opposite orientation.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.StraightTriangle

/-!
# Reversed straight triangles

A straight triangle between `B`, `A` and `C`, read with `A` before `B`, covers the plane with the
opposite orientation.  As a class of triangles between `A`, `B` and `C` it has index `-1`, and its
multiplicity is zero at the points that it does not cover.

## Main definitions

* `FloerAnalysis.IsStraightTriangle.reversedClass`: the class of the reversed triangle.

## Main results

* `FloerAnalysis.IsStraightTriangle.isTriangleIndex_reversedClass`: its index.
* `FloerAnalysis.IsStraightTriangle.isTriangleMultiplicity_reversedClass`: its multiplicity at the
  points that it does not cover.
-/

noncomputable section

open scoped Real

open Complex Metric Set
open HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

namespace FloerAnalysis.IsStraightTriangle

open StraightTriangle TorusTriangle TriangleModel PlaneTriangle ScaledTriangle

variable {A B C : Set AngleTorus} {x y z : AngleTorus} {p v w : ℂ}

/-- The line through the third side, from its other end. -/
theorem third_swap (h : IsStraightTriangle B A C x z y p w v) (t : ℝ) :
    proj (p + v + t * (w - v)) ∈ C := by
  convert h.third (1 - t) using 2
  push_cast
  ring

/-- The reversed triangle is a Whitney triangle. -/
theorem isWhitneyTriangle_reversed (h : IsStraightTriangle B A C x z y p w v) :
    IsWhitneyTriangle (torus (single A)) (torus (single B)) (torus (single C))
      (SymmetricProductSpace.mk fun _ => x) (SymmetricProductSpace.mk fun _ => y)
      (SymmetricProductSpace.mk fun _ => z)
      ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus,
          SymmetricProductSpace AngleTorus 1)).comp (disk p v w)) := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  have hc := h.third_swap
  obtain ⟨hb, ha, -, rfl, rfl, rfl, -⟩ := h
  refine ⟨fun z hz => congrArg SymmetricProductSpace.mk (funext fun _ => ?_),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun _ => ?_),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun _ => ?_),
    fun z hz hr => (mk_mem_torus_single_iff _).2 ?_,
    fun z hz hr hi => (mk_mem_torus_single_iff _).2 ?_,
    fun z hz hr hi => (mk_mem_torus_single_iff _).2 ?_⟩
  · show proj (framePoint p v w (triangleMap z)) = proj p
    rw [hz, h0]
    simp [framePoint]
  · show proj (framePoint p v w (triangleMap z)) = proj (p + w)
    rw [hz, hI]
    simp [framePoint]
  · show proj (framePoint p v w (triangleMap z)) = proj (p + v)
    rw [hz, h1]
    simp [framePoint]
  · obtain ⟨s, hs⟩ := (disk_mem_lines p v w z hz).1 hr
    exact hs ▸ ha s
  · obtain ⟨s, hs⟩ := (disk_mem_lines p v w z hz).2.2 hr hi
    exact hs ▸ hb s
  · obtain ⟨s, hs⟩ := (disk_mem_lines p v w z hz).2.1 hr hi
    exact hs ▸ hc s

/-- The class of the reversed triangle. -/
def reversedClass (h : IsStraightTriangle B A C x z y p w v) :
    TriangleClass (torus (single A)) (torus (single B)) (torus (single C))
      (SymmetricProductSpace.mk fun _ => x) (SymmetricProductSpace.mk fun _ => y)
      (SymmetricProductSpace.mk fun _ => z) :=
  Quot.mk _ ⟨_, h.isWhitneyTriangle_reversed⟩

/-- **The index of a reversed triangle is `-1`.** -/
theorem isTriangleIndex_reversedClass (h : IsStraightTriangle B A C x z y p w v) :
    IsTriangleIndex (single A) (single B) (single C) h.reversedClass (-1) := by
  have hπ := Real.pi_pos
  obtain ⟨hw, hv, hvw'⟩ := h.ne_zero
  have hvw : w - v ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  have hu := h.isWhitneyTriangle_reversed
  have hc := h.third_swap
  have hpos := h.pos
  obtain ⟨hb, ha, -, rfl, rfl, rfl, -⟩ := id h
  have edge := fun t => disk_mem_lines p v w (circlePt t) (norm_circlePt t)
  refine ⟨_, hu, rfl, _, fun _ => 2 * v.arg, fun _ => 2 * w.arg,
    fun _ => 2 * (w - v).arg, lineAngle v w, lineAngle w (w - v), lineAngle v (w - v),
    MaslovTransport.isTrivialization_comp torusSym ((TorusModel.isTrivialization_iff _
      fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_line hv ha
      fun t ht => (edge t).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
  · exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_line hvw hc
      fun t ht => (edge t).2.1
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
        (by rw [im_circlePt]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))
  · exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_line hw hb
      fun t ht => (edge t).2.2
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩)
        (by rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
            exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
              (by linarith [ht.2]))))
  · exact MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus
      (by simpa using ha 0) (by simpa using isTangentVector_line ha 0) hv
      (by simpa using isTangentVector_line hb 0) hw)
  · exact MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus
      (by simpa using hb 1) (by simpa using isTangentVector_line hb 1) hw
      (by simpa using isTangentVector_line hc 1) hvw)
  · exact MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus
      (by simpa using ha 1) (by simpa using isTangentVector_line ha 1) hv
      (by simpa using isTangentVector_line hc 0) hvw)
  · have e₁ : lineAngle w v + lineAngle v w = π :=
      PlaneModel.lineAngle_add_lineAngle (im_div_pos hpos).ne'
    have e₂ := lineAngle_sub hpos
    have him : (w / v).im ≠ 0 := by
      rw [← inv_div, inv_im]
      exact div_ne_zero (neg_ne_zero.2 (im_div_pos hpos).ne')
        (normSq_pos.2 (div_ne_zero hv hw)).ne'
    have e₃ : lineAngle w (w - v) = lineAngle w (v - w) := by
      have h₁ : ((v - w) / w).im ≠ 0 := by
        rw [sub_div, div_self hw, sub_im, one_im, sub_zero]
        exact (im_div_pos hpos).ne'
      simpa using lineAngle_real_mul h₁ one_ne_zero (neg_ne_zero.2 one_ne_zero)
    have e₄ : lineAngle v (w - v) = lineAngle v (v - w) := by
      have h₁ : ((v - w) / v).im ≠ 0 := by
        rw [sub_div, div_self hv, sub_im, one_im, zero_sub]
        exact neg_ne_zero.2 him
      simpa using lineAngle_real_mul h₁ one_ne_zero (neg_ne_zero.2 one_ne_zero)
    push_cast
    linear_combination 2 * e₁ + 2 * e₂ + 2 * e₃ - 2 * e₄

/-- **A reversed triangle has multiplicity zero at the points that it does not cover.** -/
theorem isTriangleMultiplicity_reversedClass (h : IsStraightTriangle B A C x z y p w v)
    {q : AngleTorus} (hq : ∀ a : ℂ, 0 ≤ a.re → 0 ≤ a.im → a.re + a.im ≤ 1 →
      proj (framePoint p v w a) ≠ q) :
    IsTriangleMultiplicity q h.reversedClass 0 := by
  refine ⟨_, h.isWhitneyTriangle_reversed, rfl,
    (ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective (fun _ => rfl)
      _ _ _).2 ⟨∅, fun _ => 1, fun u hu => ?_, fun u hu => absurd hu (Finset.notMem_empty u), ?_⟩⟩
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨r, hr, k, hk⟩
    have hmap : diskExtension triangleDisk u = triangleMap u := dif_pos hu
    obtain ⟨b1, b2, b3⟩ := triangleMap_bounds hu
    refine hq _ b1 b2 b3 ?_
    have := congrFun hr k
    rw [diskExtension_disk p v w hu, hmap] at this
    exact this.symm.trans hk
  · simp

end FloerAnalysis.IsStraightTriangle
