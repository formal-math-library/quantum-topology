/-
Perturbations of cylinders which vanish on a slab have the same maps as others.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Independence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.EndTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Slab

/-!
# Slabs without perturbations and homology

On a union of cylinders we compare two kinds of regular equations for the metric of the cylinders.
The perturbations of the slices act either only on the ends, each from its time one on, or
everywhere but on a slab.  One family contains both of them and leaves a slab free, so self-dual
forms on the slab give a regular path.  The maps of both have the same effect on homology.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.agreeOnHomology_of_isCylinder`: the effect on homology.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot SpincBundle
open FurtherProofs.AdmissibleFloer

/-- **Perturbations which vanish on a slab** have the same effect on homology as those of the
ends. -/
theorem agreeOnHomology_of_isCylinder {m : ℕ} {Y : Fin m → FramedSlice}
    {N : ∀ i, (Y i).FloerData} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}
    {W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N i).toSliceDatum} {c}
    (h : W.IsCylinder c) (hE : finrank ℝ E = 4) {r d o₀} (σ : W.SignSystem r d o₀) {s s' : ℤ}
    (hloss : ∀ {R : S.Family (Unit × ℝ)}
      (hR : R.IsRegularOver W (fun _ _ => ()) {l | |l.2| < 1} 1),
        HasLosses (σ.signs hR.hasRegularEnds.toIsCylindrical) (fun _ _ => ()) {l | |l.2| < 1} s s')
    {P : S.Family Unit} (hP : P.IsOver W) (hP1 : P.metric () = 1)
    (hPn : ∀ m, ∃ k, P.neckTerm m = W.endTerm k) (hr : P.IsRegularOver W (fun _ _ => ()) univ 0)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {δ : ℝ} (hδ : 0 < δ) (hw0 : ∀ t, |t| < δ → w t = 0) {R : ℝ}
    (hw1 : ∀ t, R < |t| → w t = 1) {b : Unit → ℝ} (hb : ContDiff ℝ ∞ b) {η : M → PairSpace}
    (hη : S.IsForm η) (hr' : ∀ x, (((h.family Unit hw).addForm hb hη).problem
      fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) :
    AgreeOnHomology (boundary N) (boundary N)
      (mapOfMatrix (entries (σ.signs hP.isCylindrical) (P.problem fun _ _ => ()) univ))
      (mapOfMatrix (entries (σ.signs ((h.isOn_family hw hw1).addForm hb hη).isCylindrical)
        (((h.family Unit hw).addForm hb hη).problem fun _ _ => ()) univ)) := by
  obtain ⟨Q, hQ, h0, h1, -, hQw⟩ := h.exists_segment_of_isOver hP hP1 hPn hw hw1
    (P' := (h.family Unit hw).addForm hb hη) rfl fun v x => by
      rw [Family.addForm_term, h.family_term_eq_sum, add_comm]
      exact congrArg (· + _) (zero_add _).symm
  have ha : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨K, hK, -, hKQ, hKU⟩ := hQ.exists_isCompact_disjoint (neg_lt_self ha) fun m t ht =>
    hQw m t ((abs_lt.2 ht).le.trans (min_le_right _ _))
      (hw0 t ((abs_lt.2 ht).trans_le (min_le_left _ _)))
  have hN (i : Fin m) := (N i).isRegular
  obtain ⟨g, hg, b', hb', η', hη', -, -, -, h2, h3, h4⟩ := hQ.hasNecks.exists_regular_path
    (Sum.rec hN hN) (fun U hU hne => h.exists_lt_time 0 hU hne) hK hKQ hKU h1 h0 hr'
      (fun x => (hr.isRegularTo x).mono fun z hz => ⟨hz, subset_closure (mem_univ z.1)⟩)
      (A := univ) fun _ _ _ => .of_forall fun _ => mem_univ _
  obtain ⟨_, _, -, h5⟩ := exists_sub_eq_of_isRegularTo hE σ
    ((h.isOn_family hw hw1).addForm hb hη).isCylindrical hP.isCylindrical
    ⟨((hQ.comp hg).addForm hb' hη').hasRegularSlices hN
      (S.theory.isCondition_of_contDiff contDiff_const), Family.keepsAllowed_of_eq_univ
        (Sum.rec (fun _ => rfl) fun _ => rfl)⟩ h2 h3 h4 hloss
  exact agreeOnHomology_of_sub_eq h5

end FurtherProofs.MonopoleKnot.Bordism
