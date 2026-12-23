/-
The fields of two pieces glued along a long neck, and the points of the glued strip seen in each.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.FieldMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.Patching
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PathSign

/-!
# Glued pieces

The fields of two pieces with one puncture glue to fields of a strip with two punctures: the
first up to the middle of the neck, the second moved up after it.  Where a piece is seen, its
puncture is the only one near and has the coordinates of the piece moved.

## Main definitions

* `FloerTheory.RectangleSigns.glueField`: the glued field.

## Main results

* `FloerTheory.RectangleSigns.gluePunctures_pair`: the punctures of the glued strip.
* `FloerTheory.RectangleSigns.one_fourth_le_cornerSize_side`: the puncture not seen is far.
-/

open Complex Set Filter Topology MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Gauge
open scoped Real ContDiff Pointwise

noncomputable section

namespace FloerTheory.RectangleSigns

variable {T : ℝ}

/-- The first field up to the height `T`, then the second one moved up by `2 T`. -/
def glueField {Y : Type*} (T : ℝ) (f₁ f₂ : ℝ × ℝ → Y) (x : ℝ × ℝ) : Y :=
  if x.2 ≤ T then f₁ x else f₂ (moveTime (glueShift T true) x)

/-- No move is the identity. -/
theorem moveTime_glueShift_false (T : ℝ) (x : ℝ × ℝ) : moveTime (glueShift T false) x = x := by
  simp [moveTime, glueShift]

/-- The punctures of the glued strip of two pieces with one puncture. -/
theorem gluePunctures_pair (T : ℝ) :
    gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T = {0, 2 * T} := by
  ext c
  simp [gluePunctures]

/-- The puncture of a piece is one of the glued strip. -/
theorem glueShift_mem (T : ℝ) (k : Bool) : glueShift T k ∈ ({0, 2 * T} : Finset ℝ) := by
  cases k <;> simp [glueShift]

/-- The modulus at the puncture of a piece is that at its place in the glued strip. -/
theorem cornerSize_piece (T : ℝ) (k : Bool) (x : ℝ × ℝ) :
    cornerSize 0 (equivRealProdCLM.symm (moveTime (glueShift T k) x)) =
      cornerSize (glueShift T k) (equivRealProdCLM.symm x) := by
  simpa using cornerSize_moveTime (glueShift T k) (glueShift T k) x

/-- The coordinate at the puncture of a piece is that at its place in the glued strip. -/
theorem cornerDeriv_piece (T : ℝ) (k : Bool) (x : ℝ × ℝ) :
    cornerDeriv 0 (equivRealProdCLM.symm (moveTime (glueShift T k) x)) =
      cornerDeriv (glueShift T k) (equivRealProdCLM.symm x) := by
  simpa using cornerDeriv_moveTime (glueShift T k) (glueShift T k) x

/-- A point of the glued strip moved to a piece is off its puncture. -/
theorem moveTime_mem_piece {x : ℝ × ℝ} (hx : x ∈ puncturedStrip ({0, 2 * T} : Finset ℝ))
    (k : Bool) : moveTime (glueShift T k) x ∈ puncturedStrip ({0} : Finset ℝ) := by
  refine ⟨⟨hx.1.1, trivial⟩, fun c hc => ?_⟩
  rw [Finset.mem_singleton.1 hc, cornerSize_piece]
  exact hx.2 _ (glueShift_mem T k)

/-- Where a piece is seen the puncture of the other one is far. -/
theorem one_fourth_le_cornerSize_side (hT : 4 ≤ T) {k : Bool} {x : ℝ × ℝ}
    (hx : x.2 ∈ neckSide T k) :
    1 / 4 ≤ cornerSize (glueShift T !k) (equivRealProdCLM.symm x) := by
  refine not_lt.1 fun h => ?_
  have h1 := abs_sub_lt_of_cornerSize_lt h
  simp only [equivRealProdCLM_symm_apply] at h1
  simp at h1
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  cases k <;> simp [neckSide, glueShift] at hx h2 h3 <;> linarith

/-- Deep at the puncture of a piece its coordinate is that of the piece moved. -/
theorem holoMap_cornerInv_glueShift (T : ℝ) (k : Bool) (w : ℝ × ℝ) :
    moveTime (glueShift T k) (holoMap (cornerInv (glueShift T k)) w) =
      holoMap (cornerInv 0) w := by
  have h : ∀ z, cornerInv (0 : ℝ) z = cornerInv (glueShift T k) z - glueShift T k * I := fun z => by
    rw [← cornerInv_sub, sub_self]
  rw [← holoMap_sub_eq]
  simp [holoMap, h]

end FloerTheory.RectangleSigns

end
