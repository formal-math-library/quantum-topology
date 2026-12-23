/-
Perturbations and connections under isomorphisms twisted by the duals of surfaces.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FreeAutomorphisms

/-!
# Isomorphisms twisted by the duals of surfaces

An isomorphism of marked bifold connections which is twisted by the dual of a surface lifts to
determinant one off the surface.  So it keeps the cylinder functions whose marked loops miss the
surface.  An automorphism of this kind is the identity if the connection is irreducible over a
region off the surface which meets all components.

## Main results

* `FarTopology.Excision.IsTwistedIso.isCompatible`
* `FarTopology.Excision.isInvariantPerturbation_dualClasses`
* `FarTopology.Excision.actsFreely_dualClasses`
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

section Lift

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K w D : Set M} {A : BifoldAtlas n I M K} {c c' : MarkedConnection A univ w}
  {τ : FrameZeroForm A}

/-- **Twisted isomorphisms lift to determinant one** off the surface `D`. -/
theorem IsTwistedIso.isCompatible (hD : IsClosed D) (h : IsTwistedIso (dualClasses D) c c' τ) :
    c.spin.IsCompatible c'.spin ((univ \ (K ∪ w)) \ D) τ :=
  have ⟨_, hs, hs'⟩ := h.2.2
  (hs' _ ((isOpen_of_spinLift c.spin).sdiff hD) sdiff_subset).2 fun x γ hγ =>
    hs x γ fun _ hy => (hγ hy).2

end Lift

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K w D : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K}
  {π : List (ℝ × CylinderDatum A univ w)}

/-- **Perturbations are invariant** if their marked loops miss the surface `D`. -/
theorem isInvariantPerturbation_dualClasses (hD : IsClosed D)
    (h : ∀ t ∈ π, ∀ j, t.2.marked j = true → ∀ τ y, ‖y‖ ≤ 1 → t.2.q j τ y ∉ D) :
    IsInvariantPerturbation (dualClasses D) π := fun c c' τ hτ => by
  exact congrArg List.sum (List.map_congr_left fun t ht => congrArg (t.1 * ·)
    (eval_eq_of_isBundleIso hτ.1 hτ.2.1 c.isConnection c'.isConnection
      ((isOpen_of_spinLift c.spin).sdiff hD) (hτ.isCompatible hD) fun k hk r y hy =>
        ⟨marked_mem t.2 hk hy r, h t ht k hk r y hy⟩))

/-- **Twisted isomorphisms act freely** on connections which are irreducible over a region off the
surface `D` in each component. -/
theorem actsFreely_dualClasses [T2Space Y] [CompactSpace Y] (hD : IsClosed D) (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {R : Set Y}
    (hRD : Disjoint R (K ∪ w ∪ D)) (hR0 : ∀ x, (R ∩ connectedComponent x).Nonempty)
    (h : ∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g π c.spin →
      (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R 0) :
    ActsFreely (dualClasses D) g π := fun c τ hcrit hτ i x hx => by
  have h1 : R ⊆ univ \ (K ∪ w) := fun y hy => ⟨trivial, fun h' => disjoint_left.1 hRD hy (.inl h')⟩
  exact eq_one_of_isCompatible g ho hA c.isConnection hτ.1 hτ.2.1 (hτ.isCompatible hD)
    ((isOpen_of_spinLift c.spin).sdiff hD) (fun y hy =>
      ⟨⟨h1 hy, fun h' => disjoint_left.1 hRD hy (.inr h')⟩, h1 hy⟩) hR0 (h c hcrit) hx

end FarTopology.Excision
