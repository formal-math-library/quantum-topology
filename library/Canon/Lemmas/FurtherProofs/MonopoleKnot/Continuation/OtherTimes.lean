/-
The equations and continuation maps for another time on the same ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.IsomorphicPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.MapOfEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Stretch

/-!
# Ends with another time

The ends of a four-manifold come with an extension of their time to the whole manifold.  The
equation of the ends does not depend on it, and the continuation maps do so by one sign only.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.equation_eq_of_map_eq`: the equation.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_isMapOf_of_map_eq`: the maps.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **The equation of the ends** does not depend on the time. -/
theorem Ends.equation_eq_of_map_eq {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    {W W' : S.Ends N ε} (h : ∀ k p, W.toEnds.map k p = W'.toEnds.map k p) (G : T.Stretch) :
    W.equation G = W'.equation G := by
  refine congrArg (Equation.mk G) (funext fun v => Finset.sum_congr rfl fun k _ =>
    funext fun x => ?_)
  have h1 : W.map k ≈ W'.map k := ⟨Set.ext fun p => (W.mem_source_map k p).trans
    (W'.mem_source_map k p).symm, fun p _ => h k p⟩
  have h2 : (W.endTerm k).slice v = (W'.endTerm k).slice v :=
    congrArg (fun u => ((N k).pathEquiv.symm u).2) (funext fun p => congrArg v (h k p))
  by_cases hx : x ∈ (W.map k).target
  · have h3 : (W.map k).symm x = (W'.map k).symm x := h1.symm_eqOn_target hx
    refine (if_pos hx).trans (Eq.trans ?_ (if_pos (h1.target_eq ▸ hx)).symm)
    let T (u : ℝ → MonopoleFloer.Field (N k).Slice) (p : ℝ × (N k).Slice) : PairSpace :=
      Real.smoothTransition (ε k * p.1 - 1) •
        (N k).pathEquiv (0, fun t => (N k).perturbation (u t)) p
    exact congrArg₂ T h2 h3
  · exact (if_neg hx).trans (if_neg fun h => hx (h1.target_eq ▸ h)).symm

/-- **The continuation maps** depend on the time by one sign only. -/
theorem Continuation.exists_isMapOf_of_map_eq [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    {N N' : CountedDatum} {W W' : S.Continuation N N'}
    (h : ∀ k p, W.toEnds.map k p = W'.toEnds.map k p) : ∃ χ : ℤˣ,
      ∀ {ζ B F}, S.IsForm ζ → (∀ η ∈ B, S.IsForm η) →
        W.IsMapOf ((Ends.equation W 1).add fun _ => ζ) B F →
          W'.IsMapOf ((Ends.equation W' 1).add fun _ => ζ) B (χ • F) := by
  have hi : S.plus.IsIdentification (S.stretch 1).plus (.refl M) :=
    (S.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).1.of_eqOnSource
      ⟨by simp, fun _ _ => rfl⟩
  let G : S.Transport S := .ofIdentification isCompact_empty (fun _ _ => rfl) hi rfl rfl
  have hG (x : M) (w : PairSpace) : G.value x w = w :=
    Transport.value_ofIdentification _ _ _ _ _ x w
  have h1 : G.IsFlat W W' fun _ _ => 1 := Transport.isFlat_ofIdentification _ _ _ _ _
    (fun _ => Matrix.PosDef.one) (fun k p _ => h k p) fun _ _ => rfl
  obtain ⟨χ, hχ⟩ := h1.exists_hasSign
  refine ⟨χ, fun {ζ B F} hζ hB hF => ?_⟩
  obtain ⟨P, hP, -, -, h2⟩ := Ends.exists_equation_eq W' hζ
  rw [← h2]
  refine hχ.isMapOf h1 ?_ hP hB (fun η hη => ⟨η, hη, fun x => (hG x _).symm⟩) hF
  rw [h2]
  refine ⟨rfl, rfl, fun {u} x hu => ?_⟩
  have h3 := h1.relates_equation.term_eq x hu
  refine (congrArg₂ (· + ·) h3 (hG x (ζ x)).symm).trans (map_add _ _ _).symm

end FurtherProofs.MonopoleKnot.SpincBundle
