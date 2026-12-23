import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.TorsorAlgebra
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.InvarianceReduction

/-!
# Matched systems of orientations

One move between diagrams of one manifold matches the systems of orientations, keeps their
differences where both diagrams have generators of the `Spin^c` structure and gives isomorphic
homologies.  Such matchings compose.  Where the middle diagram has no generator the three
homologies are zero, for every system, and the systems of the outer diagrams are matched by their
differences from a fixed one.  So a chain of moves, with the torsor property, gives the
invariance for one manifold of Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Theorem 1.1.

## Main definitions

* `HeegaardFloer.HaveMatchedHomologies D D' f s`: the systems of the first diagram are matched
  with systems of the second.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.HaveMatchedHomologies.trans`: composition.
* `FurtherProofs.DInvariant.HeegaardFloer.invariantOnOneManifold_of_chain`: invariance along a
  chain. -/

open scoped Manifold ContDiff Polynomial

open Set

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The systems of orientations of `D` are matched with systems of `D'`, keeping differences
where both diagrams have generators of `s`, with isomorphic homologies for generic paths. -/
def HaveMatchedHomologies (D D' : AnalyticDiagram o) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  ∃ m : D.Orientations → D'.Orientations,
    ((D.spinGenerators s).Nonempty → (D'.spinGenerators s).Nonempty →
      ∀ (or or₂ : D.Orientations) (δ : C(Y, Circle) →* ℤˣ),
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ →
        AnalyticDiagram.HasOrientationDifference (m or) (m or₂) (D'.spinGenerators s) δ) ∧
    D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
      Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
        D'.homology J' f (D'.spinGenerators s)) ∧
      ∀ or : D.Orientations,
        Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
          D'.integralHomology (m or) J' f (D'.spinGenerators s))

namespace AnalyticDiagram

open _root_.HeegaardFloer.AnalyticDiagram

variable {D : AnalyticDiagram o} {G : Set D.Generator} {or or' or'' : D.Orientations}
  {δ a : C(Y, Circle) →* ℤˣ}

omit [CompactSpace Y] in
/-- Differences multiply along three systems. -/
theorem HasOrientationDifference.trans (h : HasOrientationDifference or or' G a)
    (h' : HasOrientationDifference or' or'' G δ) :
    HasOrientationDifference or or'' G (δ * a) :=
  fun x hx φ P θ h0 h1 h2 J h3 r h4 b h5 => by
    rw [h' x hx φ P θ h0 h1 h2 J h3 r h4 b h5, h x hx φ P θ h0 h1 h2 J h3 r h4 b h5,
      MonoidHom.mul_apply, Units.val_mul, mul_assoc]

omit [CompactSpace Y] in
/-- Differences from one system cancel. -/
theorem HasOrientationDifference.cancel (h : HasOrientationDifference or or' G a)
    (h' : HasOrientationDifference or or'' G (δ * a)) :
    HasOrientationDifference or' or'' G δ :=
  fun x hx φ P θ h0 h1 h2 J h3 r h4 b h5 => by
    rw [h' x hx φ P θ h0 h1 h2 J h3 r h4 b h5, h x hx φ P θ h0 h1 h2 J h3 r h4 b h5,
      MonoidHom.mul_apply, Units.val_mul, mul_assoc]

end AnalyticDiagram

variable {D D' D'' : AnalyticDiagram o} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Matchings compose.**  The systems of the first diagram are to have unique differences, and
the last diagram is to be matched back to the middle one. -/
theorem HaveMatchedHomologies.trans
    (htor : (D.spinGenerators s).Nonempty → ∀ or or₂ : D.Orientations,
      ∃! δ : C(Y, Circle) →* ℤˣ,
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ)
    (h : HaveMatchedHomologies D D' f s) (h' : HaveMatchedHomologies D' D'' f s)
    (hback : HaveMatchedHomologies D'' D' f s) : HaveMatchedHomologies D D'' f s := by
  classical
  obtain ⟨m, hm, hiso⟩ := h
  obtain ⟨m', hm', hiso'⟩ := h'
  obtain ⟨n, -, hback⟩ := hback
  by_cases hne : (D'.spinGenerators s).Nonempty
  · refine ⟨fun or => m' (m or), fun hD hD'' or or₂ δ hd =>
      hm' hne hD'' _ _ δ (hm hD hne or or₂ δ hd), ?_⟩
    refine AnalyticDiagram.holdsForGenericPath_mono hiso fun J hJ => ?_
    obtain ⟨J', ⟨⟨e₂⟩, he⟩, hJ'⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and hJ hiso')
    exact AnalyticDiagram.holdsForGenericPath_mono hJ' fun J'' ⟨⟨e₂'⟩, he'⟩ =>
      ⟨⟨e₂.trans e₂'⟩, fun or => (he or).elim fun e => (he' (m or)).elim fun e' => ⟨e.trans e'⟩⟩
  -- without generators in the middle all three homologies are zero
  have hzero := fun (or : D'.Orientations) J => AnalyticDiagram.subsingleton_integralHomology
    or J f hne
  have hmatch : ∃ m'' : D.Orientations → D''.Orientations, (D.spinGenerators s).Nonempty →
      ∀ (or or₂ : D.Orientations) (δ : C(Y, Circle) →* ℤˣ),
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ →
        AnalyticDiagram.HasOrientationDifference (m'' or) (m'' or₂) (D''.spinGenerators s) δ := by
    by_cases hD : (D.spinGenerators s).Nonempty
    swap
    · exact ⟨fun or => m' (m or), fun h => absurd h hD⟩
    rcases isEmpty_or_nonempty D.Orientations with hO | ⟨⟨or₀⟩⟩
    · exact ⟨fun or => isEmptyElim or, fun _ or => isEmptyElim or⟩
    choose a ha using fun or => (htor hD or₀ or).exists
    choose v hv using fun or => FloerAnalysis.Orientation.exists_hasOrientationDifference D''
      (m' (m or₀)) (D''.spinGenerators s) (a or)
    refine ⟨v, fun _ or or₂ δ hd => ?_⟩
    have e : a or₂ = δ * a or := (htor hD or₀ or₂).unique (ha or₂) ((ha or).trans hd)
    exact (hv or).cancel (e ▸ hv or₂)
  obtain ⟨m'', hm''⟩ := hmatch
  refine ⟨m'', fun hD _ => hm'' hD, AnalyticDiagram.holdsForGenericPath_mono hiso fun J hJ => ?_⟩
  obtain ⟨J', ⟨⟨e₂⟩, he⟩, hJ'⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hJ hiso')
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticDiagram.holdsForGenericPath_and hJ' hback) fun J'' ⟨⟨⟨e₂'⟩, _⟩, hJ''⟩ =>
      ⟨⟨e₂.trans e₂'⟩, fun or => ?_⟩
  obtain ⟨K, -, hK⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath hJ''
  obtain ⟨e⟩ := he or
  obtain ⟨e'⟩ := hK (m'' or)
  have := hzero (m or) J'
  have := hzero (n (m'' or)) K
  have := e.toEquiv.subsingleton
  have := e'.toEquiv.subsingleton
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **Invariance for one manifold along a chain of diagrams**: each step matches the systems both
ways, the systems of the first diagram have unique differences, and equivalent ones have
isomorphic homologies. -/
theorem invariantOnOneManifold_of_chain {Step : AnalyticDiagram o → AnalyticDiagram o → Prop}
    (hstep : ∀ A B, Step A B → HaveMatchedHomologies A B f s ∧ HaveMatchedHomologies B A f s)
    (hchain : Relation.ReflTransGen Step D D') (hor : Nonempty D.Orientations)
    (hself : HaveMatchedHomologies D D f s)
    (htor : (D.spinGenerators s).Nonempty → ∀ or or₂ : D.Orientations,
      ∃! δ : C(Y, Circle) →* ℤˣ,
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ)
    (hequiv : ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) →
      D.HoldsForGenericPath fun J => D.HoldsForGenericPath fun J₂ =>
        Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
          D.integralHomology or₂ J₂ f (D.spinGenerators s))) :
    InvariantOnOneManifold D D' f s := by
  have h : HaveMatchedHomologies D D' f s := by
    induction hchain with
    | refl => exact hself
    | tail _ hAB ih => exact ih.trans htor (hstep _ _ hAB).1 (hstep _ _ hAB).2
  obtain ⟨m, hm, hiso⟩ := h
  refine ⟨hor, fun hD => ⟨htor hD,
    fun or δ => FloerAnalysis.Orientation.exists_hasOrientationDifference D or _ δ,
    fun or or₂ => FloerAnalysis.Orientation.areEquivalent_iff_hasOrientationDifference_one
      D or or₂ _⟩, ⟨m, fun hD or or₂ δ hd => ?_, hiso⟩, hequiv⟩
  by_cases hD' : (D'.spinGenerators s).Nonempty
  · exact hm hD hD' or or₂ δ hd
  · exact fun x hx => absurd ⟨x, hx⟩ hD'

end FurtherProofs.DInvariant.HeegaardFloer

end
