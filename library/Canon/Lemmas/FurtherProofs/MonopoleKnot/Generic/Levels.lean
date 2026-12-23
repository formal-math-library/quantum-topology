/-
Generic levels of a function on the solutions of Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConditionMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.GenericConditions

/-!
# Generic levels

Consider the solutions of a family of Seiberg-Witten equations with conditions which are regular up
to some dimension.  Then the solutions on almost all levels of a function are regular, too, as far
as their dimension is at most one.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_isGδ_isRegularTo`
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

/-- **Generic levels.**  On almost all levels of the function `h` the solutions are regular. -/
theorem HasRegularEnds.exists_isGδ_isRegularTo (hE : finrank ℝ E = 4) {P : S.Family Λ}
    {C : Λ → (M → PairSpace) → Φ} (hP : P.HasRegularEnds W C) {k : ℤ} (hk : k ≤ 1)
    (hr : ∀ x, (P.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} (k + 1))
    {h : Λ → (M → PairSpace) → ℝ} (hh : S.theory.IsCondition h) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ ∀ y ∈ G, ∀ x,
      (P.problem fun l v => (C l v, h l v - y)).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} k := by
  let C' (l : Λ × ℝ) (v : M → PairSpace) : Φ × ℝ := (C l.1 v, h l.1 v - l.2)
  have hC' : S.theory.IsCondition C' := (hP.isCondition.precomp contDiff_fst).prodMk
    ((hh.precomp contDiff_fst).comp (f := fun p => p.2 - p.1.2) (by fun_prop))
  have hP' := hP.comp (Λ' := Λ × ℝ) contDiff_fst hC'
  obtain ⟨G, hG, hGd, hg⟩ := hP'.exists_isGδ_surjective hE
  refine ⟨G, hG, hGd, fun y hy x z hz L hL hF hi => ?_⟩
  have hz' : ((P.comp contDiff_fst).problem C').IsSolution ((z.1, y), z.2) :=
    ⟨hz.1.1, hz.1.2, hz.1.3⟩
  obtain ⟨L', hL'⟩ := W.exists_isLinearization hP'.isRegular hP'.hasEnds hz' hC'
  refine hg y hy z hz' ⟨x, hz.2⟩ ⟨L', hL', ?_⟩ L hL hF (hi.trans hk)
  -- without the function
  obtain ⟨L₀, hL₀, hF₀, hi₀⟩ := Problem.HasDimension.of_level (P := P.problem C) (u := h) (a := y)
    ⟨L, hL, hF, rfl⟩
  have h1 := hr x z ⟨⟨hz.1.1, hz.1.2, congrArg Prod.fst hz.1.3⟩, hz.2⟩ L₀ hL₀ hF₀ (by omega)
  have h2 := hL'.comp (Λ' := Λ) (f := fun l => (l, y)) (l' := z.1) (π := .inl ℝ Λ ℝ)
    fun m => Prod.ext rfl (add_zero y).symm
  have h3 : (P.problem fun l v => (C l v, h l v - y)).IsLinearization z
    (L' ∘L (ContinuousLinearMap.inl ℝ Λ ℝ).prodMap (.id ℝ S.pairs.jets)) := h2
  obtain rfl := hL.eq h3
  have h4 : (P.problem C).IsLinearization z ((ContinuousLinearMap.id ℝ _).prodMap (.fst ℝ Φ ℝ) ∘L
    L' ∘L (ContinuousLinearMap.inl ℝ Λ ℝ).prodMap (.id ℝ S.pairs.jets)) :=
      Problem.IsLinearization.of_level (P := P.problem C) (u := h) (a := y) h3
  obtain rfl := hL₀.eq h4
  have h5 : L' ((0, 1), 0) = (0, 0, -1) := by
    refine linearization_comp_apply (f := Prod.fst) (hf := contDiff_fst) hL' (fun s => by simp) ?_
    have h6 (s : ℝ) : C' ((z.1, y) + s • (0, 1)) z.2 = (C z.1 z.2, h z.1 z.2 - y - s) := by
      simp [C', sub_sub]
    refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall h6)
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).const_sub _)
  rintro ⟨a, b, c⟩
  obtain ⟨⟨m, J⟩, hJ⟩ := h1 (a, b)
  refine ⟨((m, (L' ((m, 0), J)).2.2 - c), J), ?_⟩
  have h6 (r : ℝ) : L' ((m, r), J) = L' ((m, 0), J) + r • L' ((0, 1), 0) := by
    rw [← map_smul, ← map_add]
    simp
  rw [h6, h5]
  have h7 : (L' ((m, 0), J)).1 = a := congrArg Prod.fst hJ
  have h8 : (L' ((m, 0), J)).2.1 = b := congrArg Prod.snd hJ
  exact Prod.ext (by simp [h7]) (Prod.ext (by simp [h8]) (by simp))

end FurtherProofs.MonopoleKnot.SpincBundle.Family
