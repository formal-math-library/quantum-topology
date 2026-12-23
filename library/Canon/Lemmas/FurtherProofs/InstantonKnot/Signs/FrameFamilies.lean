/-
Families of metrics and perturbations in other frames and in the given ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FormerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FrameSystems

/-!
# Families in other frames

A family of metrics and perturbations over given ends and a given perturbation is one in the frames
of another metric, if its metrics are positive there, and the other way round.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsOver.inFrames_of_posDef`: **the family in other frames**.
* `FurtherProofs.InstantonKnot.Family.IsOver.exists_former`: **the family in the given frames**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : Family F Λ} {G : T.Stretch}
  (hG : ∀ x, 0 < W.time x → G.toFun x = 1)

/-- The terms of the slices in other frames. -/
theorem Perturbation.isSliceTermAfter_inFrames {k : κ} {r : ℝ}
    (h : (W.toEnd k).IsSliceTermAfter Q.toFun r) :
    ((W.inFrames hG).toEnd k).IsSliceTermAfter (Q.inFrames W hG).toFun (max (r - 0) 0) := by
  intro A hA t y ht
  refine Eq.trans ?_ (W.isSliceTermAfter_stretch le_rfl hG h A hA t y ht)
  conv_lhs => rw [← G.components_components_inv A]
  exact congrFun (Q.stretch_toFun (W.isEndSystem.isCompact_le 0) (fun x hx => hG x (not_le.1 hx)) _)
    _

namespace Family

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The perturbation of a family which does not change, as a constant family. -/
theorem IsOver.family (hP : P.IsOver W Q) : (Q.family Λ').IsOver W Q := by
  have h1 := hP.isAdapted
  obtain ⟨r, h2, -⟩ := hP.exists_isLocalOver
  rw [IsAdapted, hP.fixedTerm_eq] at h1
  rw [hP.fixedTerm_eq] at h2
  exact ⟨⟨fun _ _ => Matrix.PosDef.one, h1, r, h2, Empty.rec⟩, rfl, fun _ _ _ =>
    .of_forall fun _ => rfl⟩

/-- **Families in other frames** are of the same kind if their metrics are positive there. -/
theorem IsOver.inFrames_of_posDef (hP : P.IsOver W Q)
    (hd : ∀ l x, ((P.metric l).toFun x * (G.toFun x)⁻¹).PosDef) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ x ∈ Q.support, R ≤ W.time x) :
    (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) := by
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  have ht : (W.inFrames hG).time = W.time := funext fun x => sub_zero _
  refine ⟨⟨hd, ?_, ?_⟩, congrArg (Perturbation.inFrames W hG) hP.fixedTerm_eq, fun l x hx => ?_⟩
  · obtain ⟨r, hr⟩ := hP.isAdapted
    exact ⟨_, fun k => Perturbation.isSliceTermAfter_inFrames hG (hr k)⟩
  · obtain ⟨r, h1, h2⟩ := hP.exists_isLocalOver
    rw [ht]
    exact ⟨r, h1.stretch hK hG', fun m => (h2 m).stretch hK hG'⟩
  · have h1 : R ≤ W.time x := closure_minimal hQ (isClosed_le continuous_const
      W.isEndSystem.contMDiff.continuous) hx
    filter_upwards [hP.eventually_eq_one l hx, (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).mem_nhds (hR.trans_le h1)] with y h2 h3
    show (P.metric l).toFun y * (G.toFun y)⁻¹ = 1
    rw [h2, hG y h3, inv_one, mul_one]

/-- **Families in the given frames.** -/
theorem IsOver.exists_former [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {hG : ∀ x, 0 < W.time x → G.toFun x = 1} {P : Family (F.stretch G) Λ}
    (hP : P.IsOver (W.inFrames hG) (Q.inFrames W hG))
    (hd : ∀ l x, ((P.metric l).toFun x * G.toFun x).PosDef)
    (h1 : ∀ l x, 0 < W.time x → (P.metric l).toFun x = 1) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀)
    (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R₁) : ∃ P₀ : Family F Λ, P₀.IsOver W Q ∧
      (P₀.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) ∧
      (∀ l x, (P₀.metric l).toFun x = (P.metric l).toFun x * G.toFun x) ∧
        ∀ l, P.CoincidesAt l (P₀.inFrames W hG) l := by
  have hu (x : M) : IsUnit (G.toFun x).det := (G.det_pos x).ne'.isUnit
  obtain ⟨P₁, h2, h3, h4⟩ := hP.toIsCylindrical.exists_former hd
  obtain ⟨P₀, h5, h6⟩ := h2.exists_isOver_of_eventually (R := R₀) (fun {x} hx => by
    filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
      (hR₀.trans_le hx)] with y hy l
    rw [h3, h1 l y hy, hG y hy, one_mul]) hQ hQl hQ₁
  have h7 (l : Λ) (x : M) : (P₀.metric l).toFun x = (P.metric l).toFun x * G.toFun x := by
    rw [(h6 l).1, h3]
  refine ⟨P₀, h5, h5.inFrames_of_posDef hG (fun l x => ?_) hR₀ hQ, h7, fun l =>
    ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A hA => ?_⟩⟩
  · rw [h7, Matrix.mul_nonsing_inv_cancel_right _ _ (hu x)]
    exact hP.posDef l x
  · show _ = (P₀.metric l).toFun x * (G.toFun x)⁻¹
    rw [h7, Matrix.mul_nonsing_inv_cancel_right _ _ (hu x)]
  · rw [← G.components_components_inv A] at hA ⊢
    rw [P₀.term_stretch, (h6 l).2 _ ((F.isConnection_components _).1 hA), h4]

end Family

end FurtherProofs.InstantonKnot
