/-
Sections over manifolds and over orbifolds are cut at the same places.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Sections

/-!
# Cuts of manifolds and orbifolds

If orbifolds with bundles are manifolds with bundles, then sections of class `L²_1` over them are
cut off and glued in the same way.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.cutJets_jetEquiv`: sections which are cut off.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isCarried_pieces`: sections which are cut in a long
  neck.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsPlain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {S : InstantonKnot.MetricFrame I M n}
  {T' : MetricFrame I' N n} {S' : InstantonKnot.MetricFrame I' N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {G : InstantonKnot.MetricBundle S V} {F' : MetricBundle T' V}
  {G' : InstantonKnot.MetricBundle S' V} (h : F.IsPlain G) (h' : F'.IsPlain G')

section Cutoff

variable {j : OpenPartialHomeomorph N M} {δ δ' : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  (hc : T'.IsSharedCutoff T j δ χ χ') (hd : S'.IsSharedCutoff S j δ' χ χ')

omit [FiniteDimensional ℝ V] in
/-- Square integrable functions are cut off in the same way. -/
theorem cutLp_lpEquiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Lp W 2 T.volume) :
    hd.cutLp W (h.lpEquiv W f) = h'.lpEquiv W (hc.cutLp W f) := by
  refine Lp.ext ((hd.coeFn_cutLp _).trans ?_)
  rw [h'.coeFn_lpEquiv, h.coeFn_lpEquiv, ← h'.volume_eq]
  exact (hc.coeFn_cutLp f).symm

/-- **Sections of class `L²_1`** are cut off in the same way. -/
theorem cutJets_jetEquiv [T2Space N] (hF : F'.IsIdentification F j) (hG : G'.IsIdentification G j)
    (J : F.jets) : hd.cutJets hG (h.jetEquiv J) = h'.jetEquiv (hc.cutJets hF J) :=
  G'.injective_jetValue <| by
    rw [hd.jetValue_cutJets, h'.jetValue_jetEquiv, hc.jetValue_cutJets, h.jetValue_jetEquiv,
      h.cutLp_lpEquiv h' hc hd]

end Cutoff

variable [T2Space M] [T2Space N] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I'' R] [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R n}
  {S'' : InstantonKnot.MetricFrame I'' R n} {F'' : MetricBundle T'' V}
  {G'' : InstantonKnot.MetricBundle S'' V} (h'' : F''.IsPlain G'')

/-- **Sections are cut in a long neck** in the same way. -/
theorem isCarried_pieces {s s₀ : N → ℝ} {s' s₀' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
    {Y : InstantonKnot.LongNeck S' s₀ S'' s₀' S r} (hs : s₀ = s) (hs' : s₀' = s')
    (hl : Y.left = X.left) (hr : Y.right = X.right) (ht : Y.time = X.time) (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
    (hG' : G'.IsIdentification G Y.left) (hG'' : G''.IsIdentification G Y.right) :
    (X.pieces W hF' hF'').IsCarried (Y.pieces W hG' hG'') h.jetEquiv.toContinuousLinearEquiv
      (h.lpEquiv W).toContinuousLinearEquiv
      (h'.jetEquiv.toContinuousLinearEquiv.prodCongr h''.jetEquiv.toContinuousLinearEquiv)
      ((h'.lpEquiv W).toContinuousLinearEquiv.prodCongr
        (h''.lpEquiv W).toContinuousLinearEquiv) := by
  obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ := Y
  subst hs hs' hl hr ht
  set Y : InstantonKnot.LongNeck S' s₀ S'' s₀' S r := ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩
  refine ⟨fun J => Prod.ext ?_ ?_, fun f => Prod.ext ?_ ?_, fun J => ?_, fun f => ?_⟩
  · exact h.cutJets_jetEquiv h' X.isSharedCutoff Y.isSharedCutoff hF' hG' J
  · exact h.cutJets_jetEquiv h'' X.swap.isSharedCutoff Y.swap.isSharedCutoff hF'' hG'' J
  · exact h.cutLp_lpEquiv h' X.isSharedCutoff Y.isSharedCutoff f
  · exact h.cutLp_lpEquiv h'' X.swap.isSharedCutoff Y.swap.isSharedCutoff f
  · refine (congrArg₂ (· + ·) ?_ ?_).trans (map_add h.jetEquiv _ _).symm
    · exact h'.cutJets_jetEquiv h X.isSharedCutoff.symm Y.isSharedCutoff.symm hF'.symm hG'.symm J.1
    · exact h''.cutJets_jetEquiv h X.swap.isSharedCutoff.symm Y.swap.isSharedCutoff.symm hF''.symm
        hG''.symm J.2
  · refine (congrArg₂ (· + ·) ?_ ?_).trans (map_add (h.lpEquiv W) _ _).symm
    · exact h'.cutLp_lpEquiv h X.isSharedCutoff.symm Y.isSharedCutoff.symm f.1
    · exact h''.cutLp_lpEquiv h X.swap.isSharedCutoff.symm Y.swap.isSharedCutoff.symm f.2

end FurtherProofs.Orbifold.MetricBundle.IsPlain
