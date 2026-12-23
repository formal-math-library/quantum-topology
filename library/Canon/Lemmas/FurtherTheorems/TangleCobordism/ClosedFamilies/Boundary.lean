/-
The boundary points of a disc in which a tangle is changed.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Arcs
import Canon.Lemmas.Tangle.ReadTriangle

/-!
# Boundary points of a disc

A tangle is changed only over a closed disc, which contains some arcs of it with their ends on the
boundary.  Then the ends do not move.

## Main results

* `FurtherTheorems.TangleCobordism.curve_eq_of_notMem_openDisc`
* `FurtherTheorems.TangleCobordism.changedInDisc`
-/

open Set Diagram Filter
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (proj)
open FurtherTheorems.TangleMovie (disc openDisc SubArc doublePoints)

variable {k l m : ℕ} {T T' : TangleB k l} {c : ℝ × ℝ} {r : ℝ} {A : Fin m → SubArc k l}

theorem continuous_curve (T : TangleB k l) (y : Fin k ⊕ Fin l) : Continuous (T.curve y) := by
  rcases y with i | j
  · exact (T.arc_contDiff i).continuous
  · exact (T.circle_contDiff j).continuous

/-- Over the boundary of the disc, and outside the disc, the tangle is not changed. -/
theorem curve_eq_of_notMem_openDisc (hA : TangleMovie.MeetsDisc T c r A)
    (h : ∀ y s, proj (T.curve y s) ∉ disc c r → T'.curve y s = T.curve y s)
    (hne : ∀ i j, ∀ p ∈ doublePoints T A i j, T.curve (A i).1 p.1 ≠ T.curve (A j).1 p.2)
    (y : Fin k ⊕ Fin l) (s₀ : ℝ) (hs : proj (T.curve y s₀) ∉ openDisc c r) :
    T'.curve y s₀ = T.curve y s₀ := by
  by_contra hs'
  -- the translates of the arcs near the point
  set N : Set (Fin m × ℤ) := {q | (y = (A q.1).1 ∧ (y.isLeft → q.2 = 0)) ∧
    (s₀ - 1 - (A q.1).2.2 ≤ q.2 ∧ (q.2 : ℝ) ≤ s₀ + 1 - (A q.1).2.1)} with hN
  have hNf : N.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (finite_univ (α := Fin m)) fun j _ =>
      ((finite_Icc ⌈s₀ - 1 - (A j).2.2⌉ ⌊s₀ + 1 - (A j).2.1⌋).image fun z => (j, z))) ?_
    rintro ⟨j, z⟩ ⟨-, h1, h2⟩
    exact mem_biUnion (mem_univ j) ⟨z, ⟨Int.ceil_le.2 h1, Int.le_floor.2 h2⟩, rfl⟩
  have hev : ∀ᶠ s in 𝓝 s₀, ∃ q ∈ N, s - (q.2 : ℝ) ∈ Icc (A q.1).2.1 (A q.1).2.2 := by
    have h1 : ∀ᶠ s in 𝓝 s₀, T'.curve y s ≠ T.curve y s :=
      ((continuous_curve T' y).continuousAt.ne_iff_eventually_ne
        (continuous_curve T y).continuousAt).1 hs'
    filter_upwards [h1, Icc_mem_nhds (show s₀ - 1 < s₀ by linarith) (show s₀ < s₀ + 1 by linarith)]
      with s h1 h2
    obtain ⟨j, hj, w, hw, hsw⟩ := (hA y s).1.1 (not_not.1 (mt (h y s) h1))
    obtain ⟨z, hz, rfl⟩ := TangleB.sameParam_iff_exists_int.1 hsw
    refine ⟨(j, z), ⟨⟨hj, hz⟩, ?_, ?_⟩, by simpa using hw⟩
    · linarith [h2.1, hw.2]
    · linarith [h2.2, hw.1]
  have hfr : ∀ f : Filter ℝ, f ≤ 𝓝 s₀ → f.NeBot → ∃ q ∈ N, ∃ᶠ s in f,
      s - (q.2 : ℝ) ∈ Icc (A q.1).2.1 (A q.1).2.2 := by
    intro f hf hb
    by_contra hc
    push Not at hc
    obtain ⟨s, h2, q, hq, h3⟩ := (((eventually_all_finite hNf).2 hc).and (hf hev)).exists
    exact h2 q hq h3
  have hmem : ∀ f : Filter ℝ, f ≤ 𝓝 s₀ → ∀ q : Fin m × ℤ, (∃ᶠ s in f,
      s - (q.2 : ℝ) ∈ Icc (A q.1).2.1 (A q.1).2.2) → s₀ - (q.2 : ℝ) ∈ Icc (A q.1).2.1 (A q.1).2.2 :=
    fun f hf q hq => isClosed_Icc.mem_of_frequently_of_tendsto hq
      (Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) hf)
  have hT : ∀ q ∈ N, TangleB.SameParam y s₀ (s₀ - q.2) := fun q hq =>
    TangleB.sameParam_iff_exists_int.2 ⟨q.2, hq.1.2, by ring⟩
  have hno : ∀ q ∈ N, s₀ - (q.2 : ℝ) ∉ Ioo (A q.1).2.1 (A q.1).2.2 := fun q hq h1 =>
    hs ((hA y s₀).2.2 ⟨q.1, hq.1.1, _, h1, hT q hq⟩)
  obtain ⟨q, hq, hq1⟩ := hfr (𝓝[>] s₀) nhdsWithin_le_nhds inferInstance
  obtain ⟨q', hq', hq1'⟩ := hfr (𝓝[<] s₀) nhdsWithin_le_nhds inferInstance
  have h1 := hmem _ nhdsWithin_le_nhds q hq1
  have h1' := hmem _ nhdsWithin_le_nhds q' hq1'
  -- the point is the beginning of an arc and the end of an arc
  have h2 : s₀ - q.2 = (A q.1).2.1 := by
    obtain ⟨s, h3, h4⟩ := (hq1.and_eventually self_mem_nhdsWithin).exists
    have h5 : s₀ < s := h4
    by_contra h6
    exact hno q hq ⟨lt_of_le_of_ne h1.1 (Ne.symm h6), by linarith [h3.2]⟩
  have h2' : s₀ - q'.2 = (A q'.1).2.2 := by
    obtain ⟨s, h3, h4⟩ := (hq1'.and_eventually self_mem_nhdsWithin).exists
    have h5 : s < s₀ := h4
    by_contra h6
    exact hno q' hq' ⟨by linarith [h3.1], lt_of_le_of_ne h1'.2 h6⟩
  have h3 : T.curve (A q.1).1 (A q.1).2.1 = T.curve (A q'.1).1 (A q'.1).2.2 := by
    rw [← hq.1.1, ← hq'.1.1, ← h2, ← h2', ← T.curve_eq_of_sameParam (hT q hq),
      ← T.curve_eq_of_sameParam (hT q' hq')]
  refine hne q.1 q'.1 ((A q.1).2.1, (A q'.1).2.2) ⟨h2 ▸ h1, h2' ▸ h1', fun e => ?_,
    congrArg proj h3⟩ h3
  obtain ⟨s, h4, h5⟩ := (hq1.and_eventually self_mem_nhdsWithin).exists
  have h6 : s₀ < s := h5
  rw [← e]
  show (A q.1).2.1 < (A q.1).2.2
  linarith [h4.2]

/-- Two links that agree outside the open arcs in a disc have diagrams that are changed in the
disc. -/
theorem changedInDisc {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D D' : PlaneDiagram n} (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    {c : EuclideanSpace ℝ (Fin 2)} {C O : Fin n → ℝ → Prop} (hM : D.MeetsDisc c r C O)
    (hM' : D'.MeetsDisc c r C O) (h : ∀ j u, ¬ O j u → L' j u = L j u) :
    PlaneDiagram.ChangedInDisc D D' c r C O := by
  have key : ∀ {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {D D' : PlaneDiagram n}, D.IsProjectionOf L → D'.IsProjectionOf L' → D.MeetsDisc c r C O →
      (∀ j u, ¬ O j u → L' j u = L j u) → ∀ j u, ¬ O j u → D.IsOver j u → D'.IsOver j u := by
    intro L L' D D' hD hD' hM h j u hj ho
    obtain ⟨i, t, he, hne⟩ := D.isOver_crossing ho
    have hi : ¬ O i t := by
      rw [← hM.2, ← he, hM.2]
      exact hj
    refine (hD'.2 j i u t (by rw [hD'.1, hD'.1, h j u hj, h i t hi, ← hD.1, ← hD.1, he]) hne).2 ?_
    rw [h j u hj, h i t hi]
    exact (hD.2 j i u t he hne).1 ho
  refine ⟨fun j u hj => ⟨by rw [hD'.1, hD.1, h j u hj], ?_, ?_⟩, hM, hM'⟩
  · exact key hD' hD hM' (fun j u hj => (h j u hj).symm) j u hj
  · exact key hD hD' hM h j u hj

end FurtherTheorems.TangleCobordism
