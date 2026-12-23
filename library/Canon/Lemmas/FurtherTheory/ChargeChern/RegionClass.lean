/-
The Chern class on a region that is the whole manifold.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.ClosedAction

/-!
# The Chern class on the whole manifold

The relative Chern class of a field on a region without collars that is the whole manifold is the
Chern class of its Euler structure.

## Main results

* `FurtherTheory.ChargeChern.homologous_of_homologousOn_univ`: fields homologous on the whole
  manifold are homologous.
* `FurtherTheory.ChargeChern.isEulerChernClass_of_hasChernClassOn`: the Chern classes agree.
-/

universe u

open scoped Manifold ContDiff
open Set AlgebraicTopology SmoothEulerStructure Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {C : Set (ℝ × ℝ × ℝ → M)} {u v w : ∀ x : M, TangentSpace (𝓡 3) x}

/-- A field without zeros on the whole manifold is a relative vector field. -/
theorem isRelativeVectorField_of_isRelativeOn_univ (h : IsRelativeOn C univ u) :
    IsRelativeVectorField (𝓡 3) u := by
  refine ⟨continuousOn_univ.1 h.1, fun x => h.2.1 x trivial, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

/-- Fields which are homologous on the whole manifold as a region are homologous. -/
theorem homologous_of_homologousOn_univ (h : HomologousOn C univ u v) :
    Homologous (𝓡 3) u v := by
  intro x
  obtain ⟨F, hF, hF0, hF01⟩ := h.2.2 x trivial
  rw [connectedComponentIn_univ] at hF hF0 hF01
  refine ⟨F, hF, fun t ht y hy => ⟨(hF0 t ht).1 y hy, fun hb => ?_⟩, hF01⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact absurd hb (notMem_empty y)

/-- **The relative Chern class of the whole manifold is the Chern class.** -/
theorem isEulerChernClass_of_hasChernClassOn [TopologicalSpace.MetrizableSpace M] [CompactSpace M]
    {l : Knot.Link (𝓡 3) M 1} {V : Knot.Tube l}
    {γ : C(stdSimplex ℝ (Fin 2), M)} (hw : IsRelativeVectorField (𝓡 3) w)
    (hγ : ∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1)) (h : HasChernClassOn ∅ univ V w) :
    IsEulerChernClass o (SmoothEulerStructure.mk w hw)
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ)) := by
  obtain ⟨ū, ⟨w', hww', hopp⟩, u, v, hūu, huv, hvw⟩ := h
  have hu := isRelativeVectorField_of_isRelativeOn_univ hūu.2.1
  have hv := isRelativeVectorField_of_isRelativeOn_univ hvw.1
  have hneg : (fun x => -w' x) = ū := funext fun x =>
    (hopp.2 x trivial fun c hc => absurd hc (notMem_empty c)).symm
  have hw' := isRelativeVectorField_of_isRelativeOn_univ hww'.2.1
  have h0 : SmoothEulerStructure.mk w hw = SmoothEulerStructure.mk w' hw' :=
    Quotient.sound (homologous_of_homologousOn_univ hww')
  have h1 : SmoothEulerStructure.mk (fun x => -w' x) hw'.neg = SmoothEulerStructure.mk u hu :=
    Quotient.sound (homologous_of_homologousOn_univ (hneg ▸ hūu))
  have h2 : SmoothEulerStructure.mk w hw = SmoothEulerStructure.mk v hv :=
    (Quotient.sound (homologous_of_homologousOn_univ hvw)).symm
  refine isEulerChernClass_iff.2 ?_
  rw [show (SmoothEulerStructure.mk w hw).conj = SmoothEulerStructure.mk u hu by
    rw [h0, conj_mk_eq_mk_neg, h1], h2]
  exact .of_isTwistOn V hu hv hγ rfl huv

end FurtherTheory.ChargeChern
