/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.DecoratedFormula
import Canon.Lemmas.FurtherNotions.WeilPetersson.ExchangeForm
import Canon.Lemmas.FurtherNotions.WeilPetersson.FormUnique

/-!
# The Weil–Petersson form on decorated space is the Kähler form

The Weil–Petersson form on the decorated Teichmüller space is normalised by Wolpert's formula
`∑ dℓᵢ ∧ dτᵢ`.  It is `-1/2` times the pullback of the form that comes from the Petersson product of
quadratic differentials.

## Main statements

* `FurtherTheory.IsDecoratedWeilPeterssonForm.unique`: there is at most one form.
* `FurtherTheory.isForm_neg_triangleTwoForm`: the Kähler form in lambda lengths.
* `FurtherTheory.isDecoratedWeilPeterssonForm_iff_isForm`: the comparison of the two forms.
-/

open Teichmuller FurtherNotions Topology Filter

namespace FurtherTheory

variable {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {g n : ℕ} [Fintype E] {T : Surface.IdealTriangulation S F E}
  {ω ω' : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ}

/-- There is at most one Weil–Petersson form on the decorated space. -/
theorem IsDecoratedWeilPeterssonForm.unique (h : IsDecoratedWeilPeterssonForm T ω)
    (h' : IsDecoratedWeilPeterssonForm T ω') : ω = ω' := by
  obtain ⟨Ψ, hs, hΨ, ⟨m, c, hc⟩, h⟩ := h
  obtain ⟨Ψ', hs', hΨ', -, h'⟩ := h'
  obtain ⟨⟨aR, aL, τ, hτ⟩, h⟩ := h m c hc
  have e : ∀ x, Ψ' x = Ψ x := fun x => funext fun e => (hΨ' x e).trans (hΨ x e).symm
  funext x v w
  rw [(h aR aL τ hτ x).2, ((h' m c hc).2 aR aL τ hτ x).2, e]
  refine weilPeterssonPullback_congr c _ ?_ v w
  filter_upwards [Ψ.open_target.mem_nhds (Ψ.map_source (hs ▸ Set.mem_univ x))] with y hy
  have hy' : Ψ' (Ψ.symm y) = y := (e _).trans (Ψ.right_inv hy)
  exact congrArg DecoratedSpace.forget
    ((Ψ'.left_inv (hs' ▸ Set.mem_univ (Ψ.symm y))).symm.trans (congrArg Ψ'.symm hy'))

variable [Fintype F]

/-- The two-form of an ideal triangulation in lambda lengths, times `-4`, is the pullback of the
Weil–Petersson form of quadratic differentials along the map that forgets the horocycles. -/
theorem isForm_neg_triangleTwoForm (hS : Surface.IsPuncturedSurface ι g n)
    {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (fun e => x.lambdaLength (T.edgeSet e)) = x.forget)
    {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    WeilPetersson.IsForm (positiveCharts T) X y fun v w => 4 * -triangleTwoForm T y v w := by
  convert WeilPetersson.isForm_of_forget hS T (Real.sqrt_pos.2 two_pos) hX hy using 4 with v w
  simp only [triangleTwoForm, dlogWedge, Penner.sideForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three, Pi.div_apply, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  ring

/-- **The Weil–Petersson form on decorated space is the Kähler form**: a form is the one that is
`∑ dℓᵢ ∧ dτᵢ` for every pants decomposition if and only if it is `-1/2` times the pullback of the
Weil–Petersson form of quadratic differentials along the map that forgets the horocycles. -/
theorem isDecoratedWeilPeterssonForm_iff_isForm (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (fun e => x.lambdaLength (T.edgeSet e)) = x.forget) :
    IsDecoratedWeilPeterssonForm T ω ↔ ∀ x : DecoratedSpace ι,
      WeilPetersson.IsForm (positiveCharts T) X (fun e => x.lambdaLength (T.edgeSet e)) fun v w =>
        -2 * ω x v w := by
  have h0 := isDecoratedWeilPeterssonForm_triangleTwoForm (ι := ι) hS hgn T
  have h1 (x : DecoratedSpace ι) := isForm_neg_triangleTwoForm (T := T) hS hX
    (y := fun e => x.lambdaLength (T.edgeSet e)) fun e =>
      mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · rw [h.unique h0]
    convert h1 x using 3
    ring
  · convert h0 using 1
    funext x v w
    have h2 := congrFun₂ ((h x).unique hS (h1 x)) v w
    linarith

end FurtherTheory
