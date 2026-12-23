import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.StepBundle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TriangleReduction

/-!
# The triangle map kills the unrisen generators

A class of triangles of index zero with no negative multiplicity at the basepoint and the two
tips, to the third corner of a small triangle of index zero from a risen generator of one torsion
part, differs from the small one by a class of discs of index zero with the same multiplicities
there.  So that class of discs has no negative multiplicity at the tips and a bounded one at the
basepoint, and only a risen generator has such a class to a risen one: the triangle map is zero
on the others (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties
and applications*, Section 9, the proof of the exact sequence).

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.isRisenAt_of_triangles`:
  the first corner is risen. -/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

omit [RiemannSurface X] [Nonempty X] in
/-- The strips about the other circles miss the basepoint and the dual band of the index. -/
theorem notMem_strip (F : WindFrame X d k) (hb : ∀ q s, |h q s| + 2 * |η| < 1)
    {q : Fin d} {s r : ℝ} (hr : |r - h q s| ≤ 2 * |η|) :
    F.windBand A n q (s, r) ≠ F.z ∧
      (q ≠ F.idx j → ∀ p : ℝ × ℝ, |p.2| < 1 → F.windBand A n q (s, r) ≠ F.dual j p) := by
  have hr1 : |r| < 1 := by linarith [hb q s, abs_sub_abs_le_abs_sub r (h q s)]
  exact ⟨F.windBand_ne_z A n q hr1,
    fun hq p hp e => hq (F.eq_idx_of_windBand_eq_dual (q := p) hr1 hp e)⟩

/-- **The first corner is risen.** -/
theorem IsThetaShift.isRisenAt_of_triangles (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
    (hw : F.IsWinding n h) (hw' : F.IsWinding n (F.shiftHeights j h η ψ))
    (hb : ∀ q s, |h q s| + 2 * |η| < 1) {B : ℕ} {C l : ℤ} (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n)
    (hlC : C + 3 * F.tipBound j B < l)
    {x g : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hg : g ∈ part _ x)
    (hlevel : ∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
      ∀ t ∈ outerHeights, ∀ i, v i = F.dual j (F.windAngle n h j t, t) → |turns n t| ≤ B)
    (hdeg : ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
      (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
        (hw.z_notMem A)).HasDegreeDifference y z m → |m| ≤ C)
    (hgr : F.IsRisenAt n h j g.1) {v : SymmetricProductSpace X d}
    (hvl : v ∈ torus (range ∘ F.lower))
    (hvA : v ∈ torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
    {e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) (x.1 : _)
        (F.thetaPoint A j n h ψ) v}
    {e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) (g.1 : _)
        (F.thetaPoint A j n h ψ) v}
    (hμ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e 0)
    (hμ₀ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ 0)
    (hpos : ∀ p ∈ ({F.z, F.tipPoint n l j, F.tipPoint n (-l) j} : Set X), ∀ m,
      IsTriangleMultiplicity p e m → 0 ≤ m)
    (hzero : ∀ p ∈ ({F.z, F.tipPoint n l j, F.tipPoint n (-l) j} : Set X),
      IsTriangleMultiplicity p e₀ 0) :
    F.IsRisenAt n h j x.1 := by
  have hl0 : l ≠ 0 := by omega
  have hlabs : |l| ≤ |n| := by
    rw [abs_of_pos (show (0 : ℤ) < l by omega)]
    exact hln.trans (neg_le_abs n)
  obtain ⟨φ₀⟩ := (mem_part_iff rfl).1 hg
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities e
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities e₀
  obtain ⟨φ, hφ, hmult⟩ := hs.exists_class_of_triangles (fun q s => (hb q s).le) x.2.1 x.2.2
    g.2.1 g.2.2 hvl hvA φ₀
    hμ hμ₀ hf hf₀
  obtain ⟨G, hG⟩ := exists_isDomain φ
  have htip : ∀ l', |l'| ≤ |n| → l' ≠ 0 → |riseHeight n l'| < 1 := fun l' hl' _ => by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := turns_riseHeight hl'
    exact _root_.abs_lt.2 ⟨by linarith, by linarith⟩
  -- the values at the three points
  have hval : ∀ p ∈ ({F.z, F.tipPoint n l j, F.tipPoint n (-l) j} : Set X),
      p ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
      ∃ m, 0 ≤ m ∧ G p = m := by
    intro p hp
    have hoff : p ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
        p ∉ circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)) ∧
        ∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ p := by
      rcases hp with rfl | rfl | rfl
      · exact ⟨hw.z_notMem A, fun hp => hw'.z_notMem _ (Or.inr hp),
          fun q _ s r hr => (F.notMem_strip (j := j) hb hr).1⟩
      · exact ⟨hw.tipPoint_notMem A j l hlabs (Or.inl hs.mem),
          fun hp => hw'.tipPoint_notMem _ j l hlabs (Or.inr hl0) (Or.inr hp),
          fun q hq s r hr => (F.notMem_strip (j := j) hb hr).2 hq _ (htip l hlabs hl0)⟩
      · exact ⟨hw.tipPoint_notMem A j (-l) (by rwa [abs_neg]) (Or.inl hs.mem),
          fun hp => hw'.tipPoint_notMem _ j (-l) (by rwa [abs_neg]) (Or.inr (neg_ne_zero.2 hl0))
            (Or.inr hp),
          fun q hq s r hr => (F.notMem_strip (j := j) hb hr).2 hq _
            (htip (-l) (by rwa [abs_neg]) (neg_ne_zero.2 hl0))⟩
    obtain ⟨h₁, h₃, h₄⟩ := hoff
    have ha : ∀ i, p ∉ range (F.lower i) := fun i hi => h₁ (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
    have hbb : ∀ i, p ∉ range (F.family A n h i) := fun i hi => h₁ (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
    have hc : ∀ i, p ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i) := fun i hi =>
      h₃ (mem_iUnion.2 ⟨i, hi⟩)
    have hd' := (hG p h₁ _).1 (hmult p ha hbb hc h₄)
    have h0 := (existsUnique_isTriangleMultiplicity ha hbb hc e₀).unique (hzero p hp)
      (hf₀ p ha hbb hc)
    exact ⟨h₁, f p, hpos p hp _ (hf p ha hbb hc), by omega⟩
  obtain ⟨hzo, m, hm, hGz⟩ := hval F.z (Or.inl rfl)
  obtain ⟨-, mT, hmT, hGT⟩ := hval _ (Or.inr (Or.inl rfl))
  obtain ⟨-, mB, hmB, hGB⟩ := hval _ (Or.inr (Or.inr rfl))
  have hdd : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
      (hw.z_notMem A)).HasDegreeDifference x g (-2 * m) :=
    ⟨φ, 0, fun _ => m, by rw [sub_zero] at hφ; exact hφ, fun _ => (hG F.z hzo m).2 hGz.symm, by
      show (-2 * m : ℤ) = maslovDifference 0 fun _ : Fin 1 => m
      simp [maslovDifference]⟩
  have hxx : x ∈ part _ x := ⟨_, hdd.trans hdd.symm⟩
  have hC := abs_le.1 (hdeg x hxx g hg _ hdd)
  obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A j hs.mem
  have hγ := hw.isSmallTranslate.isCurveFamily A
  have hex : ∀ y : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
      (hw.z_notMem A)).Generator, ∃ w : Fin d → Circle,
      SymmetricProductSpace.mk (fun i => F.family A n h i (w i)) = y.1 := fun y => by
    obtain ⟨p, hp, hy⟩ := y.2.2
    choose w hw' using hp
    exact ⟨w, (congrArg SymmetricProductSpace.mk (funext hw')).trans hy⟩
  obtain ⟨wx, hwx⟩ := hex x
  obtain ⟨wg, hwg⟩ := hex g
  obtain ⟨K, hK⟩ := exists_isArcJump hρ hγ hG hwx hwg
  have hbl : ∀ y ∈ part _ x, ∀ w : Fin d → Circle,
      SymmetricProductSpace.mk (fun i => F.family A n h i (w i)) = (y.1 : _) →
      IsBoundedLevel n ρ B (w (F.idx j)) := fun y hy w hw t ht he =>
    hlevel y hy _ hw t ht (F.idx j) (he ▸ hρ.apply_exp t ht)
  obtain ⟨e₁, e₂⟩ := hK.exponent_of_nonneg hρ hγ (mem_lower_of_mem_torus x.2.1 hwx _)
    (mem_lower_of_mem_torus g.2.1 hwg _) (hbl x hxx wx hwx) (hbl g hg wg hwg) hl hln
    (C := C) (by rw [hGz, abs_of_nonneg hm]; omega) hlC (by rw [hGT]; exact hmT)
    (by rw [hGB]; exact hmB)
  have h1 := (isRisenAt_iff_risen hρ hγ hwg).1 hgr
  rw [isRisenAt_iff_risen hρ hγ hwx]
  rcases risen_mem ρ (wx (F.idx j)) with h0 | h0 <;> omega

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
