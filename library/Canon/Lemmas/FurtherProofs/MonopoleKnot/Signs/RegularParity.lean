/-
The parity of the linearised monopole equations at regular monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NormalSigns

/-!
# Parities at regular monopoles

At a regular monopole without parameters the linearised equation is an isomorphism.  So the
operators whose limits are those of the monopole have parity zero.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.NormalSigns.parity_eq_zero`: **the parity**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends.NormalSigns

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {r : κ → ℕ}
  {p : ∀ k, (N k).CriticalClass → ZMod 2} {s : ∀ k, (N k).NormalSigns}
  {ρ : ∀ k, (N k).metric.FormTerm} {o : FormSigns T} (σ : W.NormalSigns r p s ρ o)
  (hN : ∀ k, (N k).IsRegular) (d : ∀ k, (N k).OrientationData)
  (hp : ∀ k a, p k a = (((d k).framing a).n + ((d k).framing a).m : ℕ))
include hN hp

/-- **The parity is zero** at the limits of a regular monopole. -/
theorem parity_eq_zero {P : S.Family Unit} (hP : P.IsCylindrical W) {z : Unit × (M → PairSpace)}
    (hz : (P.problem fun _ _ => ()).IsSolution z) (hr : (P.problem fun _ _ => ()).IsRegular z)
    {B : ∀ k, (N k).Monopole} (hB : z.2 ∈ withLimits W.toEnd fun k => (B k).toClass) :
    σ.parity (fun k => .inl (B k)) = 0 := by
  have hb := belongsTo hN hP.hasEnds hP.continuous_metricAt
    ((σ.areClassSigns hN d hp).mem hP) fun k => (B k).toClass
  obtain ⟨g, B', hg⟩ := hb.exists_smul_mem ⟨z, hz, hB⟩
  obtain ⟨(L : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit), hL, hi⟩ := hr
  have h1 := hb.mem hg
  have h2 : corner (bordered L) = (P.problem fun _ _ => ()).fieldOperator z :=
    (corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL hz.isField)
  beta_reduce at h1
  rw [← h2, ← corner_carried] at h1
  replace h1 := (σ.hasParity _ _ h1 (isInvertible_carried (isInvertible_bordered hi))).symm
  rw [Module.finrank_zero_of_subsingleton, add_zero, Nat.cast_zero] at h1
  have h2 : (fun k => (B' k).toClass) = fun k => (B k).toClass := by
    obtain ⟨R, -, hR⟩ := hP.hasEnds.isAdapted.exists_equation_eq W.isEndSystem
    refine eq_of_mem_withLimits W.isEndSystem hN (isField_turn g hz.isField).1
      (W.near_subset B' hg) (IsGaugeEquivalent.mem_withLimits ⟨_, g.2.1, fun x => (g.1 x).norm_coe,
        rfl⟩ hB) (R := R) fun k t y ht => ?_
    have h3 := hR k z.1 (turn g z.2) _ y (isField_turn g hz.isField).1 ht
    rw [← mul_assoc, (W.toEnd k).sign_mul_self, one_mul] at h3
    exact h3.symm.trans (congrFun (isSolution_turn hz g).equation_eq_zero _)
  obtain ⟨c, hc⟩ := W.exists_hasParity hN d hp
  have h3 (B : ∀ k, (N k).Monopole) : σ.parity (fun k => .inl (B k)) =
      c + ∑ k, p k (B k).toClass :=
    (σ.hasParity _ 1).unique (hc _ 1) ((σ.areCoherent.orientsMoving _).isOperatorClass 1)
  rw [h3] at h1 ⊢
  simpa only [← congrFun h2] using h1

end FurtherProofs.MonopoleKnot.SpincBundle.Ends.NormalSigns
