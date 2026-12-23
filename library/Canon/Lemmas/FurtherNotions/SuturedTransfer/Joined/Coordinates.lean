/-
Coordinates of vector fields in the flow coordinates of a diagram.
-/
import Canon.Lemmas.Sutured.CountedSpinc.Readout

/-!
# Coordinates in the flow coordinates

In the flow coordinates about the surface of a diagram the vectors of a continuous family are those
of a continuous family of pairs of a real and a complex number, wherever the field of the surface
that enters has no zero.

## Main results

* `FurtherNotions.SuturedTransfer.exists_coordinates`: the pairs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Sutured Sutured.CountedSpinc

noncomputable section

namespace FurtherNotions.SuturedTransfer

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {Θ : ℝ → M → M} {s : ℝ} {W : Set D.Surface} {ξ : D.Surface → ℂ}

/-- The vector of a pair as a linear map. -/
def readoutMap (D : BalancedDiagram γ) (Θ : ℝ → M → M) (ξ : D.Surface → ℂ) (x : ℝ × D.Surface) :
    ℝ × ℂ →L[ℝ] E3 :=
  ContinuousLinearMap.comp (M₂ := ℝ × ℂ)
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) x)
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((ContinuousLinearMap.mul ℝ ℂ (ξ x.2)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)))

theorem readoutMap_apply (x : ℝ × D.Surface) (a : ℝ × ℂ) :
    readoutMap D Θ ξ x a = readout D Θ ξ x a := by
  show mfderiv _ _ _ x (a.1, ξ x.2 * a.2) = mfderiv _ _ _ x (a.1, a.2 * ξ x.2)
  rw [mul_comm]

/-- The vectors of the pairs are all vectors. -/
theorem isInvertible_readoutMap (h : IsDiagramFlow D v Θ s) {x : ℝ × D.Surface}
    (hξ : ξ x.2 ≠ 0) : (readoutMap D Θ ξ x).IsInvertible := by
  have hi : Injective (readoutMap D Θ ξ x) := (injective_iff_map_eq_zero _).2 fun a ha =>
    by_contra fun h0 => readout_ne_zero h hξ h0 ((readoutMap_apply x a).symm.trans ha)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (readoutMap D Θ ξ x).toLinearMap hi
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv, rfl⟩

/-- **Coordinates of a continuous family of vectors.** -/
theorem exists_coordinates (h : IsDiagramFlow D v Θ s)
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    (hξ0 : ∀ p ∈ W, ξ p ≠ 0) {X : Type*} [TopologicalSpace X] {B : Set X} {π : X → ℝ × D.Surface}
    (hπ : ContinuousOn π B) (hπW : ∀ x ∈ B, (π x).2 ∈ W)
    {u : ∀ x : X, TangentSpace (𝓡∂ 3) (flowMap D Θ (π x))}
    (hu : ContinuousOn (fun x => (⟨flowMap D Θ (π x), u x⟩ : TangentBundle (𝓡∂ 3) M)) B) :
    ∃ a : X → ℝ × ℂ, ContinuousOn a B ∧ ∀ x ∈ B, readout D Θ ξ (π x) (a x) = u x := by
  classical
  have hinv : ∀ x ∈ B, (readoutMap D Θ ξ (π x)).IsInvertible := fun x hx =>
    isInvertible_readoutMap h (hξ0 _ (hπW x hx))
  refine ⟨fun x => (readoutMap D Θ ξ (π x)).inverse (show E3 from u x), fun x₀ hx₀ => ?_,
    fun x hx => ?_⟩
  · set q₀ := flowMap D Θ (π x₀)
    set c := extChartAt (𝓡∂ 3) q₀
    set B' := B ∩ {x | flowMap D Θ (π x) ∈ c.source}
    let T : X → E3 →L[ℝ] E3 := fun x =>
      tangentCoordChange (𝓡∂ 3) (flowMap D Θ (π x)) q₀ (flowMap D Θ (π x))
    -- continuity in the fixed chart
    have hread : ∀ w : ∀ x : X, TangentSpace (𝓡∂ 3) (flowMap D Θ (π x)),
        ContinuousOn (fun x => (⟨flowMap D Θ (π x), w x⟩ : TangentBundle (𝓡∂ 3) M)) B →
          ContinuousOn (fun x => T x (show E3 from w x)) B' := fun w hw => by
      set e := trivializationAt E3 (TangentSpace (𝓡∂ 3) : M → Type _) q₀
      have h1 := (e.continuousOn.comp (hw.mono (inter_subset_left (s := B)
        (t := {x | flowMap D Θ (π x) ∈ c.source}))) fun x hx => e.mem_source.2 (by
          simpa [e, c] using hx.2)).snd
      exact h1
    have hB' : B' ∈ 𝓝[B] x₀ := inter_mem self_mem_nhdsWithin
      (((h.continuous_flowMap.comp_continuousOn hπ) x₀ hx₀).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source q₀).mem_nhds (mem_extChartAt_source q₀)))
    have hL : ContinuousOn (fun x => (T x).comp (readoutMap D Θ ξ (π x))) B' :=
      continuousOn_clm_apply.2 fun a => (hread (fun x => readout D Θ ξ (π x) a)
        (continuousOn_readout h hξ hπ hπW continuousOn_const)).congr fun x _ =>
          congrArg (T x) (readoutMap_apply (π x) a)
    have hT : ∀ x ∈ B', (T x).IsInvertible := fun x hx => by
      have h1 : flowMap D Θ (π x) ∈ (extChartAt (𝓡∂ 3) (flowMap D Θ (π x))).source :=
        mem_extChartAt_source _
      refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := tangentCoordChange (𝓡∂ 3) q₀ (flowMap D Θ (π x)) (flowMap D Θ (π x))) ?_ ?_
      · refine ContinuousLinearMap.ext fun w => ?_
        exact (tangentCoordChange_comp ⟨⟨hx.2, h1⟩, hx.2⟩).trans (tangentCoordChange_self hx.2)
      · refine ContinuousLinearMap.ext fun w => ?_
        exact (tangentCoordChange_comp ⟨⟨h1, hx.2⟩, h1⟩).trans (tangentCoordChange_self h1)
    have hx₀' : x₀ ∈ B' := ⟨hx₀, mem_extChartAt_source q₀⟩
    have hL0 : ((T x₀).comp (readoutMap D Θ ξ (π x₀))).IsInvertible :=
      (hT x₀ hx₀').comp (hinv x₀ hx₀)
    have hc := (ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun x => (T x).comp (readoutMap D Θ ξ (π x)))
      (hL0.contDiffAt_map_inverse (n := 0)).continuousAt (hL x₀ hx₀')).clm_apply
        (hread u hu x₀ hx₀')
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (hc.congr_of_mem (fun x hx => ?_) hx₀') hB'
    exact ((hT x hx).inverse_comp_apply_of_left).trans
      (congrArg _ (((hT x hx).inverse_apply_eq).2 rfl)) |>.symm
  · exact (readoutMap_apply _ _).symm.trans (((hinv x hx).inverse_apply_eq).1 rfl).symm

end FurtherNotions.SuturedTransfer

end
