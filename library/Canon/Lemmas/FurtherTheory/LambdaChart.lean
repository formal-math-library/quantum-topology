/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwistPants
import Canon.Teichmuller.LambdaLength

/-!
# The chart of lambda lengths

The lambda lengths of the arcs of an ideal triangulation are one chart of the whole decorated
Teichmüller space.  In this chart the form `∑ dℓᵢ ∧ dτᵢ` of every pants decomposition, with the
twists `τᵢ` as lengths, is Penner's sum over the triangles.

## Main statements

* `FurtherTheory.weilPeterssonPullback_congr`: the pullback of `∑ dℓᵢ ∧ dτᵢ` along a map depends
  only on the germ of the map.
* `FurtherTheory.exists_chart_lambdaLength`: the chart, with Penner's formula in it.
-/

open Teichmuller Topology

namespace FurtherTheory

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The pullback of `∑ dℓᵢ ∧ dτᵢ` at a point depends only on the map near that point. -/
theorem weilPeterssonPullback_congr {κ V : Type*} [Fintype κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ)
    {X Y : V → FiniteAreaSpace S} {y : V} (h : X =ᶠ[𝓝 y] Y) (v w : V) :
    weilPeterssonPullback c τ X y v w = weilPeterssonPullback c τ Y y v w := by
  have key : ∀ f : FiniteAreaSpace S → ℝ,
      fderiv ℝ (fun u => f (X u)) y = fderiv ℝ (fun u => f (Y u)) y := fun f =>
    (h.fun_comp f).fderiv_eq
  simp only [weilPeterssonPullback, key (FiniteAreaSpace.lengthFunction _), key (τ _)]

/-- **Penner's global chart**: the lambda lengths of the arcs of an ideal triangulation are a
homeomorphism of the decorated Teichmüller space onto the positive vectors.  For every pants
decomposition there are twist coordinates in the orientation of the triangulation, and for all of
them, taken as lengths, `∑ dℓᵢ ∧ dτᵢ` in the chart is `-2` times the sum over the triangles, with
sides `a, b, c` in counterclockwise order, of the wedges of `d log λa`, `d log λb` and
`d log λc`. -/
theorem exists_chart_lambdaLength {F E : Type*} [Fintype F] [Fintype E]
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E) :
    ∃ Ψ : OpenPartialHomeomorph (DecoratedSpace ι) (E → ℝ), Ψ.source = Set.univ ∧
      Ψ.target = {y | ∀ e, 0 < y e} ∧ (∀ x e, Ψ x e = x.lambdaLength (T.edgeSet e)) ∧
      ∀ (m : ℕ) (c : Fin m → C(Circle, S)), IsPantsSystem c →
        (∃ (aR aL : Fin m → C(Circle, S)) (τ : Fin m → FiniteAreaSpace S → ℝ),
          ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) ∧
        ∀ (aR aL : Fin m → C(Circle, S)) (τ : Fin m → FiniteAreaSpace S → ℝ),
          (∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) → ∀ x : DecoratedSpace ι,
            (∀ i, DifferentiableAt ℝ
                (fun y => FiniteAreaSpace.lengthFunction (c i) (Ψ.symm y).forget) (Ψ x) ∧
              DifferentiableAt ℝ (fun y => twistLength (c i) (τ i) (Ψ.symm y).forget) (Ψ x)) ∧
            ∀ v w, weilPeterssonPullback c (fun i => twistLength (c i) (τ i))
                (fun y => (Ψ.symm y).forget) (Ψ x) v w = -2 * ∑ f, ∑ k : Fin 3,
                (v (T.side f k) / Ψ x (T.side f k) *
                    (w (T.side f (k + 1)) / Ψ x (T.side f (k + 1))) -
                  w (T.side f k) / Ψ x (T.side f k) *
                    (v (T.side f (k + 1)) / Ψ x (T.side f (k + 1)))) := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength hS T
  have hscale : IsOpenEmbedding fun r : {r : ℝ // 0 < r} => √2 * (r : ℝ) :=
    (Homeomorph.mulLeft₀ (√2) (by positivity)).isOpenEmbedding.comp
      (isOpen_lt continuous_const continuous_id).isOpenEmbedding_subtypeVal
  have hemb := (IsOpenEmbedding.piMap fun _ : E => hscale).comp Φ.isOpenEmbedding
  have : Nonempty (DecoratedSpace ι) := ⟨Φ.symm fun _ => ⟨1, one_pos⟩⟩
  obtain ⟨Ψ, hsource, htarget, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph (DecoratedSpace ι) (E → ℝ),
      Ψ.source = Set.univ ∧ Ψ.target = {y | ∀ e, 0 < y e} ∧
        ∀ x e, Ψ x e = x.lambdaLength (T.edgeSet e) := by
    refine ⟨hemb.toOpenPartialHomeomorph, rfl, ?_, fun x e => congrArg (√2 * ·) (hΦ x e)⟩
    refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, -, rfl⟩ e
      exact mul_pos (by positivity) (Φ x e).2
    · refine ⟨Φ.symm fun e => ⟨y e / √2, div_pos (hy e) (by positivity)⟩, trivial,
        funext fun e => ?_⟩
      simp [Pi.map, mul_div_cancel₀]
  refine ⟨Ψ, hsource, htarget, hΨ, fun m c hc => ?_⟩
  obtain ⟨-, -, hτ, hform⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc
  refine ⟨hτ, fun aR aL τ h x => ?_⟩
  obtain ⟨X, hX, hx⟩ := hform aR aL τ h
  have hval : ∀ (x : DecoratedSpace ι) e,
      √(2 * Real.exp (x.signedLength (T.edgeSet e))) = Ψ x e := fun x e => by
    rw [hΨ, DecoratedSpace.lambdaLength, Real.sqrt_mul zero_le_two, Real.exp_half]
  simp only [hval] at hX hx
  -- near the point the map that forgets the horocycles is `X` in the chart
  have hgerm : (fun y => (Ψ.symm y).forget) =ᶠ[𝓝 (Ψ x)] X := by
    filter_upwards [Ψ.open_target.mem_nhds (Ψ.map_source (hsource ▸ Set.mem_univ x))] with y hy
    exact (hX (Ψ.symm y)).symm.trans (congrArg X (Ψ.right_inv hy))
  refine ⟨fun i => ⟨?_, ?_⟩, fun v w => ?_⟩
  · exact (hgerm.fun_comp (FiniteAreaSpace.lengthFunction (c i))).differentiableAt_iff.2
      ((hx x).1 i).1
  · exact (hgerm.fun_comp (twistLength (c i) (τ i))).differentiableAt_iff.2 ((hx x).1 i).2
  · exact (weilPeterssonPullback_congr c _ hgerm v w).trans ((hx x).2 v w)

end FurtherTheory
