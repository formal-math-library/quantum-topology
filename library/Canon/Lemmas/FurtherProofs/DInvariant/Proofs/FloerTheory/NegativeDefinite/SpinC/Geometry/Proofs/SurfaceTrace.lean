import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.MemberFields

/-!
# The surface in the trace model

Let the ends of the trace of a saddle flow be fillings of one knot, the outgoing the crossing of
the incoming.  A surface in the complement of the knot lies off the core of the trace model, the
crossing carries its copy in the incoming end to that in the outgoing one, and the change of
frame of the model undoes that of the change of filling there.  Glued fields have no point on an
end.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.surface_traceModelOfFlow`: the
  surface.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.notMem_points_traceModelOfFlow`: the
  ends. -/

open Set Filter Function Topology Manifold

open Canon (coreCircle)

open FloerAnalysis.Surgery (Filling)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
  (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
  (FN : InstantonFloer.Closed.OrientedFrame N.orientation)

/-- **A surface of the complement in the trace model.**  It is off the core, crosses to its copy,
and the change of frame of the model undoes that of the change of filling. -/
theorem surface_traceModelOfFlow {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {p₀ q₀ r₀ s₀ p₁ q₁ r₁ s₁ : ℤ} (F₀ : Filling oY T p₀ q₀ r₀ s₀ M.carrier M.orientation)
    (F₁ : Filling oY T p₁ q₁ r₁ s₁ N.carrier N.orientation)
    (hcore : F₀.coreCircle = coreCircle (lowFoot φ κ b))
    (hcross : ∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y)) {y : Y} (hy : y ∈ K.complement) :
    let D := traceModelOfFlow S FM FN
    F₀.extend y ∉ D.core ∧ D.across (F₀.extend y) = F₁.extend y ∧
      ∀ v, D.transfer (F₀.extend y)
        (frameChange FM.isFrame FN.toFun (fillingChange F₁ F₀) (F₁.extend y) v) = v := by
  intro D
  have hr : F₁.extend y ∈ range F₁.e := ⟨⟨y, hy⟩, (F₁.extend_apply ⟨y, hy⟩).symm⟩
  obtain ⟨hc, hΨ⟩ := crossMap_back_eq_fillingChange S F₀ F₁ hcore hcross hr
  obtain ⟨hV, -, -, -, hback⟩ := crossBack_spec S FM FN
  obtain ⟨h₁, h₂, h₃⟩ := hback _ hc
  have hn : ∀ᶠ z in 𝓝 (F₁.extend y), crossMap φ κ' κ z = fillingChange F₁ F₀ z :=
    eventually_of_mem (F₁.isOpenEmbedding.isOpen_range.mem_nhds hr) fun z hz =>
      (crossMap_back_eq_fillingChange S F₀ F₁ hcore hcross hz).2
  rw [hΨ, fillingChange_extend F₁ F₀ hy] at h₁ h₂ h₃
  refine ⟨h₁, h₂, fun v => ?_⟩
  rw [← frameChange_congr FM.isFrame hn]
  exact h₃ v

/-- **The ends carry no point of glued fields.** -/
theorem notMem_points_traceModelOfFlow {P : Finset (ℝ × M.carrier)}
    (J : (traceModelOfFlow S FM FN).JoinData (P : Set (ℝ × M.carrier)))
    (hP : ∀ v ∈ P, v.2 ∉ (traceModelOfFlow S FM FN).core →
      (𝓡∂ 4).IsInteriorPoint ((traceModelOfFlow S FM FN).phasePoint v)) :
    (∀ q, W.inEnd q ∉ (TraceModel.gluedFields J hP).points) ∧
      ∀ q, W.outEnd q ∉ (TraceModel.gluedFields J hP).points := by
  have hD := isRegular_traceModelOfFlow S FM FN
  refine ⟨fun q h => ?_, fun q h => ?_⟩
  · obtain ⟨h₁, -, h₃, -, -⟩ := traceModelOfFlow_inEnd S FM FN q
    exact hD.lower_end _ h₁ h₃ ((TraceModel.gluedFields J hP).isInterior _ h)
  · obtain ⟨h₁, -, h₃, -, -⟩ := traceModelOfFlow_outEnd S FM FN q
    exact hD.upper_end _ h₁ h₃ ((TraceModel.gluedFields J hP).isInterior _ h)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
