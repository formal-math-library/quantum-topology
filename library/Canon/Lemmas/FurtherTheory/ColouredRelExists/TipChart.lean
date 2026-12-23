/-
Coordinates of a surface at the end of a strip which continue those of the strip.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.RectChart
import Canon.Lemmas.Skein.Relative.Narrow

/-!
# Coordinates at the end of a strip, continuing those of the strip

At an inner point of an end of a strip the parameters of the strip extend, by Seeley's theorem, to
coordinates of the surface in which the strip is the left half plane.  A coloured point of a banded
graph is such an end, and in these coordinates the bands of its cable are straight.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.endCoord`: the parameters of a strip seen from one of its ends.
* `FurtherTheory.ColouredRelExists.endStrip`: the strip seen from one of its ends.
* `FurtherTheory.ColouredRelExists.exists_tipChart`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelExists

/-- The parameters of the strip at the depth `p.1` from its end `b` and the height `p.2` across
it. -/
def endCoord (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ := (if b then 1 - p.1 else p.1, p.2)

/-- At depth zero the parameters are those of the end. -/
theorem endCoord_zero (b : Bool) (y : ℝ) : endCoord b (0, y) = (if b then 1 else 0, y) := by
  cases b <;> simp [endCoord]

/-- Seen from the same end twice the parameters are themselves. -/
theorem endCoord_endCoord (b : Bool) (p : ℝ × ℝ) : endCoord b (endCoord b p) = p := by
  cases b <;> simp [endCoord]

/-- The parameters seen from an end depend smoothly on the parameters. -/
theorem contDiff_endCoord (b : Bool) : ContDiff ℝ ∞ (endCoord b) := by
  cases b
  · exact contDiff_id
  · exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The closed rectangle looks the same from both ends. -/
theorem endCoord_mem (b : Bool) {p : ℝ × ℝ} (h : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endCoord b p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases b
  · exact ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨by simp [endCoord]; linarith, by simp [endCoord]; linarith⟩, h3⟩

/-- The open rectangle looks the same from both ends. -/
theorem endCoord_mem_open (b : Bool) {p : ℝ × ℝ} (h : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    endCoord b p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases b
  · exact ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨by simp [endCoord]; linarith, by simp [endCoord]; linarith⟩, h3⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} (G : StripGraph F nV nE)

/-- A strip seen from one of its ends. -/
def endStrip (e : Fin nE) (b : Bool) (p : ℝ × ℝ) : F := G.strip e (endCoord b p)

/-- A strip seen from one of its ends is smooth. -/
theorem contMDiffOn_endStrip (e : Fin nE) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (endStrip G e b) bandRect :=
  (G.contMDiffOn_strip e).comp (contDiff_endCoord b).contMDiff.contMDiffOn
    fun _ hq => endCoord_mem b hq

/-- A strip seen from one of its ends is immersed. -/
theorem injective_mfderivWithin_endStrip (e : Fin nE) (b : Bool) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (endStrip G e b) bandRect q) := by
  refine injective_mfderivWithin_comp (G.contMDiffOn_strip e)
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))
    (fun p hp => endCoord_mem b hp) hq
    ((contDiff_endCoord b).differentiable (by simp) q) ?_
    (G.mfderivWithin_strip_injective e _ (endCoord_mem b hq))
  have h1 := ((contDiff_endCoord b).differentiable (by simp) (endCoord b q)).hasFDerivAt.comp q
    ((contDiff_endCoord b).differentiable (by simp) q).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
    (Eventually.of_forall fun p => endCoord_endCoord b p))
  intro v w hvw
  have h3 := congrArg (fderiv ℝ (endCoord b) (endCoord b q)) hvw
  have h4 := DFunLike.congr_fun h2 v
  have h5 := DFunLike.congr_fun h2 w
  exact h4.symm.trans (h3.trans h5)

/-- A strip seen from one of its ends is embedded. -/
theorem endStrip_injective {e e' : Fin nE} {b b' : Bool} {q q' : ℝ × ℝ}
    (hq : q ∈ bandRect) (hq' : q' ∈ bandRect) (h : endStrip G e b q = endStrip G e' b' q') :
    e = e' ∧ endCoord b q = endCoord b' q' :=
  G.strip_injective e e' _ (endCoord_mem b hq) _ (endCoord_mem b' hq') h

/-- The strip seen from an end has the same image of a set which looks the same from there. -/
theorem image_endStrip (e : Fin nE) (b : Bool) {U : Set (ℝ × ℝ)}
    (hU : MapsTo (endCoord b) U U) : endStrip G e b '' U = G.strip e '' U := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hU hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hU hq, congrArg (G.strip e) (endCoord_endCoord b q)⟩

/-- **Coordinates at an end, continuing those of the strip.**  At an inner point of an end of a
strip there are smooth coordinates in which the open strip is the left half plane, the strip does
not reach the right one, and on the left the inverse is the strip. -/
theorem exists_tipChart [IsManifold (𝓡 2) ∞ F] [T2Space F] (e : Fin nE) (b : Bool) {y₀ : ℝ}
    (hy : y₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℂ) ∈ E.target ∧
      E.symm 0 = G.strip e (if b then 1 else 0, y₀) ∧ ∀ z ∈ E.target,
        (E.symm z ∈ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ z.re < 0) ∧
        (0 < z.re → E.symm z ∉ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
        (z.re ≤ 0 → (-z.re, y₀ + z.im) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
          E.symm z = G.strip e (endCoord b (-z.re, y₀ + z.im))) := by
  have h := exists_rectChart (contMDiffOn_endStrip G e b)
    (fun q hq q' hq' h => by
      rw [← endCoord_endCoord b q, (endStrip_injective G hq hq' h).2, endCoord_endCoord]) hy
    (injective_mfderivWithin_endStrip G e b ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hy⟩)
  rwa [image_endStrip G e b fun _ => endCoord_mem_open b, bandRect,
    image_endStrip G e b fun _ => endCoord_mem b, endStrip, endCoord_zero] at h

end FurtherTheory.ColouredRelExists
