/-
The curve of a string picture of a tangle lies on the tangle.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs
import Canon.Lemmas.Kontsevich.Milnor.ConnectionChart
import Canon.Lemmas.Tangle.ProductWords

/-!
# The curve of a string picture of a tangle

The curve of a string picture which presents a tangle consists of positions and heights of
points of the tangle.  As the tangle is compact, the same holds for the closure of the curve, so
that the points of the complement of the tangle stay away from the curve.

## Main statements

* `StringPicture.Presents.curve_subset`: the curve of a string picture of a tangle lies in the
  image of the tangle under the position and the height.
* `StringPicture.Presents.closure_curve_subset`: so does its closure.
* `StringPicture.Presents.planeLevel_notMem_closure_curve`: the position and the height of a
  point of the complement of a tangle are not in the closure of the curve of a string picture
  of the tangle.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0}

/-- The position and the height of a point of a string of a tangle. -/
theorem planeLevel_arc (T : TangleB m 0) (i : Fin m) (s : ℝ) :
    planeLevel (T.arc i s) = (stringLinkIntegral.planar T i s, T.arcHeight i s) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [planeLevel, TangleB.planePhase_re, stringLinkIntegral.planar]
  · simp [planeLevel, TangleB.planePhase_im, stringLinkIntegral.planar]

namespace StringPicture.Presents

/-- The curve of a string picture of a tangle lies in the image of the tangle under the position
and the height. -/
theorem curve_subset (hMT : M.Presents T) : M.curve ⊆ planeLevel '' T.carrier := by
  obtain ⟨a, b, hP⟩ := StringPicture.presents_iff.1 hMT
  rintro ⟨z, t⟩ ⟨f, hf, hz⟩
  have hx := hP.edgeParam_mem hf
  have ht := hP.arcHeight_edgeParam hf
  refine ⟨T.arc (M.strand f) (edgeParam M T a b f t), Or.inl (mem_iUnion.2
    ⟨M.strand f, mem_image_of_mem _ (hP.mem_Icc_of_mem_Ioo hx)⟩), ?_⟩
  rw [planeLevel_arc, ht, ← hP.pos f _ hx, ht]
  exact Prod.ext hz.symm rfl

/-- The closure of the curve of a string picture of a tangle lies in the image of the tangle
under the position and the height. -/
theorem closure_curve_subset (hMT : M.Presents T) :
    closure M.curve ⊆ planeLevel '' T.carrier :=
  closure_minimal hMT.curve_subset (T.isCompact_carrier.image continuous_planeLevel).isClosed

/-- The position and the height of a point of the complement of a tangle are not in the closure
of the curve of a string picture of the tangle. -/
theorem planeLevel_notMem_closure_curve (hMT : M.Presents T) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ T.complement) : planeLevel q ∉ closure M.curve := by
  intro h
  obtain ⟨p, hp, hpq⟩ := hMT.closure_curve_subset h
  exact hq.2 (planeLevel_injective hpq ▸ hp)

end StringPicture.Presents

end Milnor

end Kontsevich

end
