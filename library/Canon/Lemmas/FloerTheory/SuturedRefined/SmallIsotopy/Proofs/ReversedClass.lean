/-
The Spin^c structures of generators of the reversed diagram.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Mirror
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic

/-!
# Generators and their classes under reversal

Negating fields carries the `Spin^c` structures of a sutured manifold to those of its reversal,
and the structure of a generator to that of the same generator of the reversed diagram.

## Main definitions

* `FarFloer.Sutured.spincReversal`: the map of structures.

## Main results

* `FarFloer.Sutured.spincReversal_spincReversal`: it is an involution.
* `FarFloer.Sutured.isGeneratorSpinc_reversal`, `FarFloer.Sutured.isGeneratorSpinc_of_reversal`.
-/

open scoped Manifold ContDiff Topology
open Set Function Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- The negated compatible field is compatible with the reversal. -/
theorem isBoundaryCompatible_neg (hγ : γ.IsReversal γ') {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : γ.IsBoundaryCompatible v) : γ'.IsBoundaryCompatible fun q => -v q :=
  ⟨Manifold.continuous_tangent_neg (p := id) hv.1, fun q => neg_ne_zero.2 (hv.2.1 q),
    fun q => hγ.isBoundaryVector_neg (hv.2.2.1 q), hγ.tori_eq.trans hv.2.2.2⟩

/-- Negated homologous fields are homologous for the reversal. -/
theorem areHomologousFields_neg (hγ : γ.IsReversal γ') {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (h : γ.AreHomologousFields u v) :
    γ'.AreHomologousFields (fun q => -u q) fun q => -v q := fun x hx => by
  obtain ⟨F, hF, hne, hends⟩ := h x hx
  refine ⟨fun t q => -F t q, Manifold.continuousOn_tangent_neg (p := Prod.snd) hF,
    fun t ht y hy => ⟨neg_ne_zero.2 (hne t ht y hy).1, hγ.isBoundaryVector_neg (hne t ht y hy).2⟩,
    fun y hy => ⟨congrArg Neg.neg (hends y hy).1, congrArg Neg.neg (hends y hy).2⟩⟩

/-- The structures of the reversal, by negating fields. -/
def spincReversal (hγ : γ.IsReversal γ') : γ.Spinc → γ'.Spinc :=
  Quot.map (fun v => ⟨fun q => -v.1 q, isBoundaryCompatible_neg hγ v.2⟩)
    fun _ _ h => areHomologousFields_neg hγ h

/-- Negating twice gives a structure back. -/
theorem spincReversal_spincReversal (hγ : γ.IsReversal γ') (s : γ.Spinc) :
    spincReversal hγ.symm (spincReversal hγ s) = s := by
  induction s using Quot.ind with | _ v =>
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun q => neg_neg (v.1 q)))

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A trajectory run backwards is one of the negated field, with the same closure. -/
theorem isMIntegralCurve_neg {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {c : ℝ → M}
    (hc : IsMIntegralCurve c w) :
    IsMIntegralCurve (fun t => c (-t)) (fun q => -w q) ∧
      range (fun t => c (-t)) = range c := by
  refine ⟨?_, neg_surjective.range_comp c⟩
  have h := hc.comp_mul (-1)
  simp [comp_def, Pi.neg_def] at h
  exact h

/-- The reversed diagram gives a generator the reversed structure. -/
theorem isGeneratorSpinc_reversal (hγ : γ.IsReversal γ') {D : BalancedDiagram γ}
    {x : D.Generator} {x' : (D.reversal hγ).Generator} (hx : x'.1 = x.1) {s : γ.Spinc}
    (h : D.IsGeneratorSpinc x s) :
    (D.reversal hγ).IsGeneratorSpinc x' (spincReversal hγ s) := by
  obtain ⟨p, B, c, hp, hB, hd, hc, v, hv, hag, rfl⟩ := h
  refine ⟨p, B, fun k t => c k (-t), hp.trans hx.symm, hB, hd, fun k => ?_, fun q => -v q,
    isBoundaryCompatible_neg hγ hv, fun q hq => congrArg Neg.neg (hag q hq), rfl⟩
  refine ⟨(isMIntegralCurve_neg (hc k).1).1, ?_, ?_⟩
  · show c k (-0) = _
    rw [neg_zero]
    exact (hc k).2.1
  · rw [(isMIntegralCurve_neg (hc k).1).2]
    exact (hc k).2.2

/-- A structure of the reversed diagram comes from the given one. -/
theorem isGeneratorSpinc_of_reversal (hγ : γ.IsReversal γ') {D : BalancedDiagram γ}
    {x : D.Generator} {x' : (D.reversal hγ).Generator} (hx : x'.1 = x.1) {t : γ'.Spinc}
    (h : (D.reversal hγ).IsGeneratorSpinc x' t) :
    D.IsGeneratorSpinc x (spincReversal hγ.symm t) := by
  obtain ⟨p, B, c, hp, hB, hd, hc, v, hv, hag, rfl⟩ := h
  refine ⟨p, B, fun k t => c k (-t), hp.trans hx, hB, hd, fun k => ?_, fun q => -v q,
    isBoundaryCompatible_neg hγ.symm hv,
    fun q hq => (congrArg Neg.neg (hag q hq)).trans (neg_neg _), rfl⟩
  obtain ⟨h1, h2⟩ := isMIntegralCurve_neg (hc k).1
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 1
    exact funext fun q => (neg_neg (D.field q)).symm
  · show c k (-0) = _
    rw [neg_zero]
    exact (hc k).2.1
  · rw [h2]
    exact (hc k).2.2

end FarFloer.Sutured

end
