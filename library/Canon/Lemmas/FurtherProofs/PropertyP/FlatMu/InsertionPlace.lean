/-
The place of the insertion in the middle slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInsertion

/-!
# The place of the insertion in the middle slice

The insertion in the middle slice of a line with slices has the function of a place of which all
zeros lie near this slice.  So it is an insertion at this place.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.runsIn_sliceInsertion`: the paths of the insertion.
* `FurtherProofs.PropertyP.IsProductPart.isAt_sliceInsertion`: the place of the insertion.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {ι ν Φ : Type*} {y₀ : N} {γ : ν → PathSystem f G y₀} {w : ν → N → ℝ} {χ : ℝ → ℝ} {O : Set M}
  {p : M → Φ}

/-- The paths of the insertion in the middle slice run near this slice. -/
theorem IsProductPart.runsIn_sliceInsertion (h : IsProductPart G f e univ τ R j) (i : ι) (k : ν) :
    ((h.sliceInsertion ι γ w χ O p).path i k).RunsIn
      ((h.sliceInsertion ι γ w χ O p).region i) := fun x hx s => by
  obtain ⟨z, hz, h1⟩ := ((h.isTransportWeight_liftPaths (a := -1 / 2) (b := 1 / 2) (t₀ := 0)
    (γ := γ) (w := 0) (K := fun _ => ∅) (subset_univ _) (by norm_num) (fun _ => ⟨isCompact_empty,
      empty_subset _⟩) (fun _ _ => False.elim) fun _ _ _ => rfl).2 k).1 x hx s
  have h2 : |τ (j z)| < 1 / 2 := by
    rw [h.height _ (mem_univ _)]
    exact abs_lt.2 ⟨by linarith [hz.1.1], hz.1.2⟩
  exact h1 ▸ h2

end Paths

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {X : Piece G q}
  {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {τ : X → ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) X} {y₀ : N} {ν : Type} {γ : ν → PathSystem f G y₀}
  {w : ν → N → ℝ} {χ : ℝ → ℝ}

/-- **The insertion in the middle slice** is at the place whose function it has. -/
theorem IsProductPart.isAt_sliceInsertion (h : IsProductPart G f X.frame univ τ R j) {l : Place X}
    (hl : l.region = j '' {z | z.1 ∈ Ioo (-1) 1}) (hl0 : ∀ z ∈ l.zeros, |τ z| < 1 / 2) :
    Insertions.IsAt [l]
      (h.sliceInsertion (Fin [l].length) γ w χ {x | |τ x| < 1 / 2} l.toFun) := by
  have : Subsingleton (Fin [l].length) := inferInstanceAs (Subsingleton (Fin 1))
  have h1 : ∀ (g : G) {x : X}, |τ x| < 1 / 2 → |τ (g • x)| < 1 / 2 := fun g x hx => by
    rwa [h.time_smul_line]
  have h2 : {x | |τ x| < 1 / 2} ⊆ l.region := fun x (hx : |τ x| < 1 / 2) => by
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    have h3 := abs_lt.1 hx
    exact hl ▸ ⟨(τ x, y), ⟨by linarith [h3.1], by linarith [h3.2]⟩, hy⟩
  have h3 : ∀ i : Fin [l].length, [l].get i = l := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  refine ⟨fun i g x hx => h1 g hx, fun i g x hx => h1 g hx, fun i => ?_, fun i => ?_,
    fun i g x hx => l.apply_smul g (h2 hx), fun i => ?_, fun {i i'} hi => ?_, fun {i i'} hi => ?_⟩
  · rw [h3]
    exact h2
  · rw [h3]
    exact hl0
  · have h4 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ |τ z.2| < 1 / 2 ∧
        (1 - z.1) • l.toFun z.2 + z.1 • l.toFun z.2 = 0} = Icc 0 1 ×ˢ l.zeros := by
      ext z
      simp only [← add_smul, sub_add_cancel, one_smul]
      exact and_congr_right fun _ => ⟨fun hz => ⟨h2 hz.1, hz.2⟩, fun hz => ⟨hl0 _ hz, hz.2⟩⟩
    rw [h3]
    exact h4 ▸ isCompact_Icc.prod l.isCompact
  · exact (hi (Subsingleton.elim _ _)).elim
  · exact (hi (Subsingleton.elim _ _)).elim

end FurtherProofs.PropertyP
