/-
Fields which tend to monopoles at the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Fields near their limits

A field on a four-manifold with ends which tends exponentially to monopoles of the slices is near
them, so the signs at these monopoles are its signs.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.sgn_nearSigns`: the signs near given limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic.mem_near`: fields near their limits.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {B : ∀ k, (N k).Monopole} {v : M → PairSpace}

/-- Fields near those which tend to monopoles do so, too. -/
theorem Ends.mem_near_of_isNear {w : M → PairSpace} (h : T.IsNear w v) (hv : v ∈ W.near B) :
    w ∈ W.near B :=
  hv.imp fun _ h1 => h1.imp fun _ h2 => ⟨h2.1, h.trans h2.2.1, h2.2.2⟩

/-- The signs at solutions which tend to `B`. -/
theorem Ends.sgn_nearSigns {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]
    {P : S.Family Λ} {o : ∀ x, P.Signs (withLimits W.toEnd x)} {U : Set Λ}
    {x : ∀ k, (N k).CriticalClass} (hx : (fun k => (B k).toClass) = x) {z : Λ × (M → PairSpace)}
    (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.1 ∈ U ∧ z.2 ∈ W.near B})
    (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ) :
    (W.nearSigns o U B).sgn z L = (o x).sgn z L := by
  subst hx
  exact Problem.Signs.sgn_mono (𝒯 := S.theory) (o fun k => (B k).toClass)
    (fun _ hz => ⟨hz.1, W.near_subset B hz.2.2⟩) hz L

/-- **Fields which tend exponentially to monopoles** are near them. -/
theorem IsAsymptotic.mem_near [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [Finite κ] (h : IsAsymptotic W.toEnd v fun k => (B k).1) : v ∈ W.near B := by
  obtain ⟨v₀, R, hv₀, hR⟩ := exists_isSmooth_eq (Φ := W.toEnd) (x := fun k => (B k).1)
    W.isEndSystem fun k => (B k).2.smooth
  have h1 (k : κ) : ∃ r, ∃ δ > 0, (W.toEnd k).IsAsymptotic (v - v₀) 0 r δ := by
    obtain ⟨r, δ, hδ, hr⟩ := h.2 k
    exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := v₀) (by rwa [add_sub_cancel]) (hR k)⟩
  have h2 := h.1.sub hv₀
  obtain ⟨J, hJ⟩ := exists_isSecondJet_of_isAsymptotic W.isEndSystem h2 h1
  exact ⟨v₀, R, hv₀, ⟨(Lp.memLp _).ae_eq hJ.fst.fst_ae_eq, exists_norm_le_of_isAsymptotic
    W.isEndSystem h2 (fun k => ⟨contMDiff_const, contMDiff_const⟩) h1⟩, hR⟩

end FurtherProofs.MonopoleKnot.SpincBundle
