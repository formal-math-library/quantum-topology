/-
Triangles of the plane that affine functions keep apart.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Triangles
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Disjoint triangles in a triangle

Let each triangle of a family have an affine function that is, at the vertices of the triangle, at
most the function of every other one, and less at some vertex.  Then the triangles are disjoint.  If
the functions are in the same way at least that of one more triangle, whose sides are the lines
where its function equals one of theirs, then all of them lie in that triangle.  So their areas add
up to at most its area.

## Main definitions

* `Canon.CirclePattern.affineValue`: an affine function at a vertex.
* `Canon.CirclePattern.IsBelow`: one affine function is below another on a triangle.

## Main results

* `Canon.CirclePattern.sum_abs_area_le`: the sum of the areas.
-/

noncomputable section

open MeasureTheory Set UniversalPairing Matrix

namespace Canon.CirclePattern

variable {F : Type*} (f g : F → ℝ)

/-- The value of the affine function with the coefficients `l` at the vertex `v`. -/
def affineValue (l : ℝ × ℝ × ℝ) (v : F) : ℝ := l.1 + l.2.1 * f v + l.2.2 * g v

/-- At the vertices of a triangle the first affine function is at most the second one, and less at
one of them. -/
structure IsBelow (l l' : ℝ × ℝ × ℝ) (t : F × F × F) : Prop where
  /-- At the first vertex. -/
  fst : affineValue f g l t.1 ≤ affineValue f g l' t.1
  /-- At the second vertex. -/
  snd : affineValue f g l t.2.1 ≤ affineValue f g l' t.2.1
  /-- At the third vertex. -/
  trd : affineValue f g l t.2.2 ≤ affineValue f g l' t.2.2
  /-- The functions differ at a vertex. -/
  ne : affineValue f g l t.1 ≠ affineValue f g l' t.1 ∨
    affineValue f g l t.2.1 ≠ affineValue f g l' t.2.1 ∨
    affineValue f g l t.2.2 ≠ affineValue f g l' t.2.2

/-- The standard open triangle. -/
def standardTriangle : Set (Fin 2 → ℝ) := {s | 0 < s 0 ∧ 0 < s 1 ∧ s 0 + s 1 < 1}

/-- The sides of a triangle at its first vertex. -/
def sides (t : F × F × F) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f t.2.1 - f t.1, f t.2.2 - f t.1; g t.2.1 - g t.1, g t.2.2 - g t.1]

/-- The inside of a triangle. -/
def inside (t : F × F × F) : Set (Fin 2 → ℝ) :=
  (fun s => ![f t.1, g t.1] + sides f g t *ᵥ s) '' standardTriangle

variable {f g}

/-- The standard triangle is open. -/
theorem isOpen_standardTriangle : IsOpen standardTriangle :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

/-- The standard triangle has positive area. -/
theorem volume_standardTriangle_ne_zero : volume standardTriangle ≠ 0 :=
  (isOpen_standardTriangle.measure_pos volume ⟨![1 / 3, 1 / 3], by
    norm_num [standardTriangle]⟩).ne'

/-- The standard triangle has finite area. -/
theorem volume_standardTriangle_ne_top : volume standardTriangle ≠ ⊤ := by
  refine ne_top_of_le_ne_top (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).measure_ne_top
    (measure_mono fun s hs => ?_)
  obtain ⟨h0, h1, h2⟩ := hs
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

/-- The area of the inside of a triangle. -/
theorem volume_inside (t : F × F × F) :
    volume (inside f g t) = ENNReal.ofReal |area f g t| * volume standardTriangle := by
  have h : inside f g t = (![f t.1, g t.1] + ·) '' (toLin' (sides f g t) '' standardTriangle) := by
    rw [image_image]
    rfl
  rw [h, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin']
  simp [sides, det_fin_two_of, area]

/-- The inside of a triangle is convex. -/
theorem convex_inside (t : F × F × F) : Convex ℝ (inside f g t) := by
  have h : Convex ℝ standardTriangle := by
    refine (convex_halfSpace_gt (f := fun s : Fin 2 → ℝ => s 0) ?_ 0).inter
      ((convex_halfSpace_gt (f := fun s : Fin 2 → ℝ => s 1) ?_ 0).inter
        (convex_halfSpace_lt (f := fun s : Fin 2 → ℝ => s 0 + s 1) ?_ 1)) <;>
    constructor <;> intros <;> simp <;> ring
  rw [inside, ← image_image (![f t.1, g t.1] + ·)]
  exact (h.linear_image (toLin' (sides f g t))).translate _

/-- An affine function at a point of the plane of a triangle. -/
theorem affine_apply (l : ℝ × ℝ × ℝ) (t : F × F × F) (s : Fin 2 → ℝ) :
    l.1 + l.2.1 * (![f t.1, g t.1] + sides f g t *ᵥ s) 0 +
        l.2.2 * (![f t.1, g t.1] + sides f g t *ᵥ s) 1 =
      (1 - s 0 - s 1) * affineValue f g l t.1 + s 0 * affineValue f g l t.2.1 +
        s 1 * affineValue f g l t.2.2 := by
  simp [sides, affineValue, dotProduct, Fin.sum_univ_two]
  ring

/-- Inside the triangle the lower function is less. -/
theorem IsBelow.lt {l l' : ℝ × ℝ × ℝ} {t : F × F × F} (h : IsBelow f g l l' t) {z : Fin 2 → ℝ}
    (hz : z ∈ inside f g t) :
    l.1 + l.2.1 * z 0 + l.2.2 * z 1 < l'.1 + l'.2.1 * z 0 + l'.2.2 * z 1 := by
  obtain ⟨s, ⟨h0, h1, h2⟩, rfl⟩ := hz
  rw [affine_apply, affine_apply]
  have h3 : 0 < 1 - s 0 - s 1 := by linarith
  have e1 := mul_le_mul_of_nonneg_left h.fst h3.le
  have e2 := mul_le_mul_of_nonneg_left h.snd h0.le
  have e3 := mul_le_mul_of_nonneg_left h.trd h1.le
  rcases h.ne with hne | hne | hne
  · linarith [mul_lt_mul_of_pos_left (h.fst.lt_of_ne hne) h3]
  · linarith [mul_lt_mul_of_pos_left (h.snd.lt_of_ne hne) h0]
  · linarith [mul_lt_mul_of_pos_left (h.trd.lt_of_ne hne) h1]

/-- The inside of a triangle is where the functions that agree with a given one at two vertices and
exceed it at the third one exceed it. -/
theorem mem_inside {l m₀ m₁ m₂ : ℝ × ℝ × ℝ} {t : F × F × F}
    (h₀ : affineValue f g l t.1 < affineValue f g m₀ t.1 ∧
      affineValue f g l t.2.1 = affineValue f g m₀ t.2.1 ∧
      affineValue f g l t.2.2 = affineValue f g m₀ t.2.2)
    (h₁ : affineValue f g l t.1 = affineValue f g m₁ t.1 ∧
      affineValue f g l t.2.1 < affineValue f g m₁ t.2.1 ∧
      affineValue f g l t.2.2 = affineValue f g m₁ t.2.2)
    (h₂ : affineValue f g l t.1 = affineValue f g m₂ t.1 ∧
      affineValue f g l t.2.1 = affineValue f g m₂ t.2.1 ∧
      affineValue f g l t.2.2 < affineValue f g m₂ t.2.2) {z : Fin 2 → ℝ}
    (hz : ∀ m ∈ ({m₀, m₁, m₂} : Set (ℝ × ℝ × ℝ)),
      l.1 + l.2.1 * z 0 + l.2.2 * z 1 < m.1 + m.2.1 * z 0 + m.2.2 * z 1) :
    z ∈ inside f g t := by
  have hdet : (sides f g t).det ≠ 0 := fun h => by
    obtain ⟨s, hs, hs'⟩ := exists_mulVec_eq_zero_iff.2 h
    have key : ∀ m : ℝ × ℝ × ℝ, affineValue f g m t.1 = (1 - s 0 - s 1) * affineValue f g m t.1 +
        s 0 * affineValue f g m t.2.1 + s 1 * affineValue f g m t.2.2 := fun m => by
      rw [← affine_apply, hs', add_zero]
      rfl
    have k := key l
    have k₁ := key m₁
    have k₂ := key m₂
    rw [← h₁.1, ← h₁.2.2] at k₁
    rw [← h₂.1, ← h₂.2.1] at k₂
    have e0 : s 0 = 0 := by
      have : s 0 * (affineValue f g m₁ t.2.1 - affineValue f g l t.2.1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith [h₁.2.1])
    have e1 : s 1 = 0 := by
      have : s 1 * (affineValue f g m₂ t.2.2 - affineValue f g l t.2.2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith [h₂.2.2])
    exact hs (funext fun i => by fin_cases i <;> assumption)
  obtain ⟨s, rfl⟩ : ∃ s, ![f t.1, g t.1] + sides f g t *ᵥ s = z :=
    ⟨(sides f g t)⁻¹ *ᵥ (z - ![f t.1, g t.1]), by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec,
        add_sub_cancel]⟩
  simp only [affine_apply, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨z₀, z₁, z₂⟩ := hz
  rw [← h₀.2.1, ← h₀.2.2] at z₀
  rw [← h₁.1, ← h₁.2.2] at z₁
  rw [← h₂.1, ← h₂.2.1] at z₂
  refine ⟨s, ⟨?_, ?_, ?_⟩, rfl⟩
  · exact pos_of_mul_pos_left (b := affineValue f g m₁ t.2.1 - affineValue f g l t.2.1)
      (by linarith) (by linarith [h₁.2.1])
  · exact pos_of_mul_pos_left (b := affineValue f g m₂ t.2.2 - affineValue f g l t.2.2)
      (by linarith) (by linarith [h₂.2.2])
  · have : 0 < 1 - s 0 - s 1 :=
      pos_of_mul_pos_left (b := affineValue f g m₀ t.1 - affineValue f g l t.1)
        (by linarith) (by linarith [h₀.1])
    linarith

/-- **Disjoint triangles in a triangle**: their areas add up to at most its area. -/
theorem sum_abs_area_le {ι : Type*} (s : Finset ι) {t : ι → F × F × F} {l : ι → ℝ × ℝ × ℝ}
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsBelow f g (l i) (l j) (t i)) {t₀ : F × F × F}
    (ht : ∀ i ∈ s, inside f g (t i) ⊆ inside f g t₀) :
    ∑ i ∈ s, |area f g (t i)| ≤ |area f g t₀| := by
  have hd : (s : Set ι).PairwiseDisjoint fun i => inside f g (t i) := fun i hi j hj hij =>
    Set.disjoint_left.2 fun z hz hz' => lt_asymm ((hl i hi j hj hij).lt hz)
      ((hl j hj i hi hij.symm).lt hz')
  have h := measure_mono (μ := volume) (iUnion₂_subset ht)
  rw [measure_biUnion_finset₀ (fun i hi j hj hij => (hd hi hj hij).aedisjoint) fun i _ =>
    (convex_inside _).nullMeasurableSet _] at h
  simp only [volume_inside, ← Finset.sum_mul] at h
  rw [ENNReal.mul_le_mul_iff_left volume_standardTriangle_ne_zero volume_standardTriangle_ne_top,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _] at h
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h

end Canon.CirclePattern

end
