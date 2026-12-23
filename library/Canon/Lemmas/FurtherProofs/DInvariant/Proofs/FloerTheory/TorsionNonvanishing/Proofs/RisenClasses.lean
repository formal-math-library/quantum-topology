import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TorsionSpanning
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TriangleRisen

/-!
# Torsion of risen generators

A small triangle of index zero, zero at the basepoint and at the turning points, carries a class
of the near generator to itself to one of the risen generator with the same index and the same
multiplicities at these points: the periodic domains of the winding with one index less go over
with their exponents and their indices.  So a risen generator has torsion exactly when the near
one has and one periodic domain with exponent one in the index has index zero at it (Ozsváth and
Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 10).

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_periodic_transfer`:
  the transfer.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.isTorsionAt_erase_of_triangle`:
  torsion near a risen one.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.isTorsionAt_of_erase`:
  torsion of the risen one. -/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ}

/-- **The periodic domains with one index less go over to the risen generator**, with their
exponents and their indices. -/
theorem exists_periodic_transfer (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
    (hw : F.IsWinding n h) (hw' : F.IsWinding n (F.shiftHeights j h η ψ))
    (hb : ∀ q s, |h q s| + 2 * |η| < 1) (hn : n ≠ 0)
    {g : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    {g' : (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
      (hw'.z_notMem _)).Generator}
    {e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) (g.1 : _)
        (F.thetaPoint A j n h ψ) (g'.1 : _)}
    (hμ₀ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ 0)
    (hz₀ : IsTriangleMultiplicity F.z e₀ 0)
    (hturn₀ : ∀ i, IsTriangleMultiplicity (F.turnLeft i) e₀ 0 ∧
      IsTriangleMultiplicity (F.turnRight i) e₀ 0)
    {P' : X → ℤ} (hP' : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ))) {F.z} P') :
    ∃ P : X → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} P ∧
      periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
          P g =
        periodicIndex (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
          (hw'.z_notMem _)) P' g' ∧
      ∀ a ∈ A, F.exponent P a = F.exponent P' a := by
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let D' := hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z (hw'.z_notMem _)
  have hr : range D.w = {F.z} := (range_const : range (fun _ : Fin 1 => F.z) = {F.z})
  have hr' : range D'.w = {F.z} := (range_const : range (fun _ : Fin 1 => F.z) = {F.z})
  have ha := F.isCurveFamily_lower
  have hB := hs.small.isCurveFamily A
  have hC := hs.small_shift.isCurveFamily (A.erase j)
  have hab := hs.small.crosses_lower_family A
  have hac := hs.small_shift.crosses_lower_family (A.erase j)
  -- a class with the domain
  obtain ⟨φ', c, hf'⟩ : ∃ (φ' : WhitneyClass (torus (range ∘ D'.lower))
      (torus (range ∘ D'.upper)) g'.1 g'.1) (c : ℤ),
      IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ' fun p => P' p + c := by
    have : ConnectedSpace D'.Surface := D'.isOfType.connectedSpace
    rcases (show 2 ≤ D'.d ∨ D'.d = 1 by have := D'.d_pos; omega) with h2 | h1
    · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain h2 g' (hr'.symm ▸ hP')
      exact ⟨φ, 0, by simpa using hφ⟩
    · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain h1 g'.2 (hr'.symm ▸ hP')
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D'.isCurveFamily_lower
    D'.isCurveFamily_upper D'.crosses φ'
  have he := Polygon.isTriangleIndex_spliceThird ha hB hC hab hs.crosses hac hμ₀ hμ
  obtain ⟨fe, hfe⟩ := HS.exists_isTriangleMultiplicities (spliceThird e₀ φ')
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities e₀
  obtain ⟨-, ⟨φ₀, -⟩, -⟩ := exists_hasDegreeDifference_periodicIndex (D := D) rfl g
    SpinAdmissible.isPeriodicDomain_zero
  obtain ⟨φ, hφ, hmult⟩ := hs.exists_class_of_triangles (fun q s => (hb q s).le) g.2.1 g.2.2
    g.2.1 g.2.2 g'.2.1 g'.2.2 φ₀ he hμ₀ hfe hf₀
  obtain ⟨G, hG⟩ := exists_isDomain φ
  -- the values at the marked points
  have hval : ∀ p, p ∉ circleSet F.lower ∪ circleSet (F.family A n h) →
      p ∉ circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)) →
      (∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ p) →
      IsTriangleMultiplicity p e₀ 0 → G p = P' p + c := by
    intro p h₁ h₃ h₄ h₅
    have hA : ∀ i, p ∉ range (F.lower i) := fun i hi => h₁ (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
    have hBp : ∀ i, p ∉ range (F.family A n h i) := fun i hi => h₁ (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
    have hCp : ∀ i, p ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i) := fun i hi =>
      h₃ (mem_iUnion.2 ⟨i, hi⟩)
    have hoff' : p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) := by
      rintro (hm | hm)
      · exact h₁ (Or.inl hm)
      · exact h₃ hm
    have hd' := (hG p h₁ _).1 (hmult p hA hBp hCp h₄)
    have h0 := (existsUnique_isTriangleMultiplicity hA hBp hCp e₀).unique h₅ (hf₀ p hA hBp hCp)
    have he' := (existsUnique_isTriangleMultiplicity hA hBp hCp _).unique (hfe p hA hBp hCp)
      (isTriangleMultiplicity_spliceThird hA hBp hCp h₅ ((hf' p hoff' _).2 rfl))
    simp only at he'
    omega
  have hGz : G F.z = c := by
    rw [hval F.z (hw.z_notMem A) (fun hp => hw'.z_notMem _ (Or.inr hp))
      (fun q _ s r hr => (F.notMem_strip (j := j) hb hr).1) hz₀, hP'.2.1 F.z rfl, zero_add]
  refine ⟨fun p => G p - c, hr ▸ D.isPeriodicDomain_sub_const hG fun _ => hGz, ?_, fun a ha' => ?_⟩
  · have hG' : FloerAnalysis.IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ
        fun p => (G p - c) + c := by
      simp only [sub_add_cancel]
      exact hG
    refine (maslov_sub_two_mul_eq_periodicIndex (D := D) rfl g (P := fun p => G p - c) hφ
      hG').symm.trans (Eq.trans ?_ (maslov_sub_two_mul_eq_periodicIndex (D := D') rfl g' hμ hf'))
    simp
  · have hturn : ∀ x : ℝ, |x| = F.gap → IsTriangleMultiplicity (F.dual a (x, -17 / 20)) e₀ 0 →
        G (F.dual a (x, -17 / 20)) = P' (F.dual a (x, -17 / 20)) + c := fun x hx hm =>
      hval _ (hs.small.turn_notMem hn hx) (fun hp => hs.small_shift.turn_notMem hn hx (Or.inr hp))
        (fun q _ s r hr => F.windBand_ne_turn n ha' hx q
          (by linarith [hb q s, abs_sub_abs_le_abs_sub r (h q s)])) hm
    simp only [exponent, turnLeft, turnRight]
    rw [hturn _ (abs_of_pos F.gap_pos) (hturn₀ a).1,
      hturn _ (by rw [abs_neg, abs_of_pos F.gap_pos]) (hturn₀ a).2]
    ring

variable (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d) (hw : F.IsWinding n h)
  (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hb : ∀ q s, |h q s| + 2 * |η| < 1) (hn : n ≠ 0)
  {g : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
  {g' : (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
    (hw'.z_notMem _)).Generator}
  {e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
    (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) (g.1 : _)
      (F.thetaPoint A j n h ψ) (g'.1 : _)}
  (hμ₀ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
    (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ 0)
  (hz₀ : IsTriangleMultiplicity F.z e₀ 0)
  (hturn₀ : ∀ i, IsTriangleMultiplicity (F.turnLeft i) e₀ 0 ∧
    IsTriangleMultiplicity (F.turnRight i) e₀ 0)

include hs hb hn hμ₀ hz₀ hturn₀

/-- **The generator near a torsion generator has torsion.** -/
theorem isTorsionAt_erase_of_triangle
    (hg : IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
      g) :
    IsTorsionAt (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
      (hw'.z_notMem _)) g' := by
  refine (isTorsionAt_iff rfl g').2 fun P' hP' => ?_
  have hr : ∀ p : X, range (fun _ : Fin 1 => p) = {p} := fun p => range_const
  obtain ⟨P, hP, he, -⟩ := hs.exists_periodic_transfer hd hw hw' hb hn hμ₀ hz₀ hturn₀
    (P' := P') ((hr F.z) ▸ hP')
  exact he.symm.trans ((isTorsionAt_iff rfl g).1 hg P ((hr F.z).symm ▸ hP))

/-- **A risen generator over a torsion generator has torsion** when a periodic domain with
exponent one in the index and none in the others has index zero at it. -/
theorem isTorsionAt_of_erase
    (hg' : IsTorsionAt (hw'.isSmallTranslate.diagram hd (A.erase j) (hw'.isPreconnected _) F.z
      (hw'.z_notMem _)) g')
    {Pj : X → ℤ}
    (hPj : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} Pj)
    (hej : ∀ a ∈ A, F.exponent Pj a = if a = j then 1 else 0)
    (h0 : periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
      Pj g = 0) :
    IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A))
      g := by
  classical
  have hr : ∀ p : X, range (fun _ : Fin 1 => p) = {p} := fun p => range_const
  obtain ⟨B, -, -, hB, hBe, -⟩ := hw'.exists_periodicBasis (A.erase j)
  obtain ⟨P, -, -, -, -, hspan, -⟩ := hw.exists_periodicBasis A
  choose Q hQ hQi hQe using fun b (hb' : b ∈ A.erase j) =>
    hs.exists_periodic_transfer hd hw hw' hb hn hμ₀ hz₀ hturn₀ (hB b hb')
  set R : Fin k → X → ℤ := fun b => if hb' : b ∈ A.erase j then Q b hb' else Pj with hR
  have hRj : R j = Pj := dif_neg (Finset.notMem_erase j A)
  have hR0 : ∀ b ∈ A, periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
      (hw.z_notMem A)) (R b) g = 0 := fun b hbA => by
    rcases eq_or_ne b j with rfl | hbj
    · rw [hRj, h0]
    · have hb' := Finset.mem_erase.2 ⟨hbj, hbA⟩
      rw [hR]
      simp only [dif_pos hb']
      rw [hQi b hb']
      exact (isTorsionAt_iff rfl g').1 hg' _ ((hr F.z).symm ▸ hB b hb')
  have hRP : ∀ b ∈ A, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z}
      (R b) := fun b hbA => by
    rcases eq_or_ne b j with rfl | hbj
    · rwa [hRj]
    · simp only [hR, dif_pos (Finset.mem_erase.2 ⟨hbj, hbA⟩)]
      exact hQ b _
  refine isTorsionAt_of_spanning rfl (s := A) (P := R)
    (fun b hbA => (hr F.z).symm ▸ hRP b hbA) hR0 fun (f : X → ℤ) hf => ?_
  -- the exponents of the two bases
  let e : Fin k → ℤ := fun b => if b = j then
      F.exponent f j - ∑ a ∈ A.erase j, F.exponent f a * F.exponent (R a) j
    else F.exponent f b
  have hval : ∀ b ∈ A, ∑ a ∈ A, e a * F.exponent (R a) b = F.exponent f b := fun b hbA => by
    rw [← Finset.add_sum_erase A _ hs.mem]
    have he : ∀ a ∈ A.erase j, e a = F.exponent f a := fun a ha =>
      if_neg (Finset.ne_of_mem_erase ha)
    rw [Finset.sum_congr rfl fun a ha => by rw [he a ha], hRj, hej b hbA]
    rcases eq_or_ne b j with rfl | hbj
    · simp only [e, if_true, mul_one]
      ring
    · have hb' := Finset.mem_erase.2 ⟨hbj, hbA⟩
      have hrow : ∀ a ∈ A.erase j, F.exponent (R a) b = if b = a then 1 else 0 := fun a ha => by
        simp only [hR, dif_pos ha]
        rw [hQe a ha b hbA, hBe b hb' a ha]
      rw [Finset.sum_congr rfl fun a ha => by rw [hrow a ha], if_neg hbj, mul_zero, zero_add]
      simp [hb']
  refine ⟨e, fun (p : X) hp => ?_⟩
  have hp' : p ∉ circleSet F.lower ∪ circleSet (F.family A n h) := hp
  calc f p = ∑ b ∈ A, F.exponent f b * P b p := hspan f ((hr F.z) ▸ hf) p hp'
    _ = ∑ b ∈ A, ∑ a ∈ A, e a * (F.exponent (R a) b * P b p) :=
        Finset.sum_congr rfl fun b hbA => by
          rw [← hval b hbA, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = ∑ a ∈ A, e a * R a p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a ha => by
          rw [← Finset.mul_sum, hspan _ (hRP a ha) p hp']

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

end
