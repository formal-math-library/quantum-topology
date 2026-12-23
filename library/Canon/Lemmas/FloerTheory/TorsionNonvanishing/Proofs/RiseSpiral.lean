/-
The small triangles of a bounded rising crossing vanish at the two high tips.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Domains
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenIndex
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralSlope
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralTriangles

/-!
# Small triangles away from the tips

A bound on the turns of all points of a generator bounds the turns at its crossing on a rising
piece.  So its small triangle to the winding with one index less stays below the tips of any higher
level and has multiplicity zero there, as at the basepoint.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.abs_turns_crossingHeight_le`: the
  turns at the crossing.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.eventually_spiralTips`: the triangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}

omit [RiemannSurface X] in
/-- **The turns at a rising crossing** are among those of the points of its generator. -/
theorem IsSmallTranslate.abs_turns_crossingHeight_le (hh : F.IsSmallTranslate n h) {B : ℕ}
    (c : F.GeneratorIndex A n) {x : ℝ} {i : ℤ}
    (hci : c.1.2 (F.idx j) = Crossing.wound j Piece.rise x i)
    (hlevel : ∀ v : Fin d → X, SymmetricProductSpace.mk v =
        SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
      ∀ t ∈ outerHeights, ∀ q, v q = F.dual j (F.windAngle n h j t, t) → |turns n t| ≤ B) :
    |turns n (F.crossingHeight n h j Piece.rise x i)| ≤ B := by
  have hmem := hci ▸ c.2 (F.idx j)
  obtain ⟨hH, -⟩ := hh.crossingHeight_spec hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
  refine hlevel (fun q => F.crossingPoint A n h q (c.1.2 q)) rfl _
    (mem_outerHeights ⟨by linarith [hH.1, show Piece.rise.lo = -17 / 20 from rfl], hH.2.le⟩)
    (F.idx j) ?_
  simp only [hci, hh.crossingPoint_wound_eq hmem]

/-- **The small triangle of a bounded rising crossing** has multiplicity zero at the basepoint and
at the two tips of a higher level. -/
theorem IsWinding.eventually_spiralTips (hw : F.IsWinding n h) (hd : 0 < d) (hj : j ∈ A) {ψ : ℝ}
    (hψ : ∀ q, ∀ m : ℤ, F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower)
    (c : F.GeneratorIndex A n) {x : ℝ} {i : ℤ}
    (hci : c.1.2 (F.idx j) = Crossing.wound j Piece.rise x i) {B : ℕ}
    (hB : |turns n (F.crossingHeight n h j Piece.rise x i)| ≤ B)
    (hmono : ∀ u ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x i),
      deriv (F.windAngle n h j) u < 0)
    {l : ℤ} (hBl : (B : ℤ) < l) (hln : l ≤ -n) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hs : F.IsThetaShift A j n h η ψ)
      (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
      (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ),
      (hs.triple hd hA hA').IsAdmissible →
      ∀ (g : (hs.triple hd hA hA').Generator 0 1) (θ : (hs.triple hd hA hA').Generator 1 2)
        (g' : (hs.triple hd hA hA').Generator 0 2),
        g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
        θ.1 = F.thetaPoint A j n h ψ →
        g'.1 = SymmetricProductSpace.mk (fun q =>
          F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
            (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
        ∃ t : (hs.triple hd hA hA').TriClass g θ g',
          IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
            (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) t 0 ∧
          ∀ p ∈ ({F.z, F.tipPoint n l j, F.tipPoint n (-l) j} : Set X),
            IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) p t 0 := by
  have hh := hw.isSmallTranslate
  have hl0 : 0 < l := lt_of_le_of_lt (Int.natCast_nonneg B) hBl
  have hlabs : |l| ≤ |n| := by
    rw [abs_of_pos hl0]
    exact hln.trans (neg_le_abs n)
  set Z : Set X := {F.tipPoint n l j, F.tipPoint n (-l) j} with hZ
  have hmem := hci ▸ c.2 (F.idx j)
  obtain ⟨hH, -⟩ := hh.crossingHeight_spec hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
  have htip : ∀ i' : ℤ, |i'| = l → F.tipPoint n i' j ∉
      F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x i)} := by
    rintro i' hi' ⟨p, hp, hpe⟩
    obtain ⟨h₁, h₂⟩ := turns_riseHeight (n := n) (l := i') (hi' ▸ (le_abs_self l).trans hlabs)
    have hle := (abs_turns_le_of_mem_uIcc (n := n) (Ioo_subset_Icc_self hH) hp).trans hB
    have hp1 : |p.2| < 1 := by
      have := uIcc_subset_Icc (a₁ := -3 / 4) (a₂ := Piece.rise.lo) (b₂ := Piece.rise.hi)
        (by norm_num [Piece.lo, Piece.hi]) (Ioo_subset_Icc_self hH) hp
      exact (Piece.abs_lt_of_mem_Icc (P := Piece.rise) this).trans (by norm_num)
    have h3 := ((F.isBand_dual j).injective p (F.tip j, riseHeight n i') hp1
      (_root_.abs_lt.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩) hpe).1
    simp only at h3
    rw [h3, h₂, ← Int.cast_abs, hi'] at hle
    have : l ≤ (B : ℤ) := by exact_mod_cast hle
    omega
  have hZA : Disjoint Z (circleSet (F.family A n h)) := by
    simp only [hZ, disjoint_insert_left, disjoint_singleton_left]
    exact ⟨fun hp => hw.tipPoint_notMem A j l hlabs (Or.inl hj) (Or.inr hp),
      fun hp => hw.tipPoint_notMem A j (-l) (by rwa [abs_neg]) (Or.inl hj) (Or.inr hp)⟩
  have hZj : Disjoint Z
      (F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x i)}) := by
    simp only [hZ, disjoint_insert_left, disjoint_singleton_left]
    exact ⟨htip l (abs_of_pos hl0), htip (-l) (by rw [abs_neg, abs_of_pos hl0])⟩
  filter_upwards [hh.eventually_exists_spiralClass hj hψ c hci hmono (Z := Z) (by simp [hZ])
    hZA hZj] with η hη hs hA hA' hadm g θ g' hg hθ hg'
  obtain ⟨t, ht, hz, -, hZt, -⟩ := hη hs hd hA hA' hadm g θ g' hg hθ hg'
  refine ⟨t, ht, fun p hp => ?_⟩
  rcases hp with rfl | hp
  exacts [hz, hZt p hp]

end FloerTheory.TorsionNonvanishing.WindFrame

end
