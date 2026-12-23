/-
The Chern class of a presented structure is the combination of the meridians.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Torsor
import Canon.Lemmas.FurtherTheory.ChargeChern.ClosedAction
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.KnotClass
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.OppositeCharge
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.TwistTranslate

/-!
# Turaev's formula (1.5.c)

On a closed connected oriented three-manifold the Chern class of the Euler structure presented by
the charge `k`, the class that carries the opposite structure to it, is `∑ (k j - 1) μ j` for the
classes `μ j` of the meridians.  Both are read in the torsor of Euler structures: the opposite
differs by this sum and a class acts by translation.

## Main results

* `FurtherTheory.ChargeChern.homologyAction_iff`: first homology acts by translation.
* `FurtherTheory.ChargeChern.isChargeChernClass_iff`
* `FurtherTheory.ChargeChern.eq_of_isChargeChernClass`: the class depends on the structure alone.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FurtherTheory.IsEulerChernClass

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **In the coordinates of the torsor a class acts by translation.** -/
theorem homologyAction_iff (o : Manifold.Orientation (𝓡 3) M) {T : TriangulationB M}
    [Topology.CWComplex (univ : Set M)] [Topology.RelCWComplex.Finite (univ : Set M)]
    {e₀ : Topology.CWComplex.EulerStructure M}
    {δ : SmoothEulerStructure (𝓡 3) M ≃ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hcan : ∀ S, SmoothEulerStructure.IsCanonical (𝓡 3) T (δ S +ᵥ e₀) S)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (s t : SmoothEulerStructure (𝓡 3) M) :
    HomologyAction h s t ↔ δ t - δ s = h := by
  constructor
  · intro H
    refine H.induct (motive := fun h t => δ t - δ s = h) (sub_self _) ?_
    intro h g l V γ u v hu hv hγ hg huv ih
    rw [← hg, ← sub_eq_cycleClass_of_isTwistOn o hcan l V γ hγ hu hv huv, ← ih]
    abel
  · rintro rfl
    obtain ⟨l, V, γ, hγ, hc⟩ := exists_knot_of_class o (δ t - δ s)
    obtain ⟨u, v, hu, hv, rfl, htw⟩ := Manifold3.ZeroSurgery.exists_twist V s
    have h1 := sub_eq_cycleClass_of_isTwistOn o hcan l V γ hγ hu hv htw
    rw [show t = SmoothEulerStructure.mk v hv from
      δ.injective (sub_left_injective (hc.symm.trans h1.symm))]
    exact .of_isTwistOn V hu hv hγ h1.symm htw

/-- **Turaev's (1.5.c).**  The Chern class of a presented structure is `∑ (k j - 1) μ j`. -/
theorem isChargeChernClass_iff {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
    (μ : Fin n → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))))
    (σ : SmoothEulerStructure (𝓡 3) M)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    Manifold3.IsChargeChernClass o Tb φ k σ h ↔ Manifold3.IsChargeStructure o Tb φ k σ ∧
      h = ∑ j, (k j - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j)) := by
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, hcan⟩ := SmoothEulerStructure.exists_isCanonical_vadd o hT
  have key : ∀ {u} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -u x),
      Manifold3.IsChargeStructure o Tb φ k (SmoothEulerStructure.mk u hu) →
      δ (SmoothEulerStructure.mk u hu) - δ (SmoothEulerStructure.mk _ hu') =
        ∑ j, (k j - 1) • cycleClass ℤ (singularChainComplexB ℤ M) 1
          (singularChainComplexB.ofSimplex ℤ 1 (μ j)) := fun {u} hu hu' hk => by
    have h2 := sub_eq_sum_of_isChargeStructure (u := fun x => -u x) hcan hu'
      (by simpa only [neg_neg] using hu) (by simpa only [neg_neg] using hk) μ hμ
    simpa only [neg_neg] using h2
  have := Manifold.metrizableSpace (𝓡 3) M
  refine isChargeChernClass_iff_homologyAction.trans (and_congr_right fun hk => ?_)
  obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
  change HomologyAction h (SmoothEulerStructure.mk G hG).conj (SmoothEulerStructure.mk G hG) ↔ _
  rw [SmoothEulerStructure.conj_mk_eq_mk_neg hG, homologyAction_iff o hcan, key hG hG.neg hk]
  exact eq_comm

/-- **The class depends on the structure alone**: neither the presentation nor the knots, the tubes
and the fields matter. -/
theorem eq_of_isChargeChernClass {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {Tb' : Knot.Tube L'} {φ φ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {k : Fin n → ℤ} {k' : Fin n' → ℤ} {σ : SmoothEulerStructure (𝓡 3) M}
    {h h' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hh : Manifold3.IsChargeChernClass o Tb φ k σ h)
    (hh' : Manifold3.IsChargeChernClass o Tb' φ' k' σ h') : h = h' := by
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, hcan⟩ := SmoothEulerStructure.exists_isCanonical_vadd o hT
  have := Manifold.metrizableSpace (𝓡 3) M
  rw [← (homologyAction_iff o hcan _ _ _).1 (isChargeChernClass_iff_homologyAction.1 hh).2,
    ← (homologyAction_iff o hcan _ _ _).1 (isChargeChernClass_iff_homologyAction.1 hh').2]

end FurtherTheory.ChargeChern
