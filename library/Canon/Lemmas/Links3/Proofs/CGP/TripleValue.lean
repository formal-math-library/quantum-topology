/-
The invariant of connected admissible triples of the proofs is the official one.
-/
import Canon.Bridge.Proofs.Export.CGP.TripleValue
import Canon.Lemmas.Links3.Proofs.CGP.TripleReading

/-!
# The invariant of connected admissible triples

Let a coloured triple read a ribbon graph with a class.  Its values of the invariant of Costantino,
Geer and Patureau-Mirand, extended to all connected admissible triples, are the values of the
official invariant of the ribbon graph with the class, which must be admissible and lie in a
connected manifold.

## Main results

* `Published3.Links.isAdmissible_of_isTripleDiffeomorphism`
* `Published3.Links.isExtendedCGPInvariant_iff_isTripleValue`
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

section Diffeomorphism

universe u

variable {r : ℕ} [NeZero r] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} {f : M ≃ₘ^∞⟮I, I'⟯ M'}
  {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {T' : InManifold (WeightModuleB r) o'}
  {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A diffeomorphism of triples carries admissible triples to admissible triples. -/
theorem isAdmissible_of_isTripleDiffeomorphism (h : CGP.IsTripleDiffeomorphism f T w T' w')
    (hT : CGP.IsAdmissible r T w) : CGP.IsAdmissible r T' w' := by
  refine ⟨h.isCompatible_iff.2 hT.1, fun y => ?_⟩
  have hsub : f '' connectedComponent (f.symm y) ⊆ connectedComponent y := by
    have := f.continuous.image_connectedComponent_subset (f.symm y)
    rwa [f.apply_symm_apply] at this
  refine (hT.2 (f.symm y)).imp ?_ ?_
  · rintro ⟨x, γ, hx, hne⟩
    obtain ⟨hm, hw⟩ := h.2.2
    refine ⟨_, γ.map ((f.continuous.comp continuous_subtype_val).subtype_mk
      fun p => hm p.2), hsub ⟨_, hx, rfl⟩, fun n hn => hne n ?_⟩
    rw [← hw, singularCohomologyB.evalLoop_map]
    exact hn
  · rintro ⟨z, hz, hx, hp⟩
    exact ⟨_, (InManifold.carries_iff.1 h.2.1).1.superset ⟨z, hz, rfl⟩, hsub ⟨_, hx, rfl⟩, hp⟩

end Diffeomorphism

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X : Canon.ColouredTriple r}
  {T : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
  {U : InManifold (WeightModuleB r) o}
  {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ X.manifold.carrier}

/-- **The invariant of connected admissible triples.**  Let the coloured triple `X` read the ribbon
graph `T` with the class `w`, and let `f` be a diffeomorphism of triples from `(M, U, u)` to it.
Then `x` is a value of the invariant of `X` exactly when `M` is connected, `(M, U, u)` is
admissible and `x` is a value of its official invariant. -/
theorem isExtendedCGPInvariant_iff_isTripleValue (hf : CGP.IsTripleDiffeomorphism f U u T w)
    (hX : CGP.IsTripleReading X T w) (x : ℂ) :
    X.IsExtendedCGPInvariant x ↔
      ConnectedSpace M ∧ CGP.IsAdmissible r U u ∧ CGP.IsTripleValue U u x := by
  constructor
  · intro hx
    have hcon := hx.1
    have hadm := (isAdmissible_iff_of_isTripleReading hX).1 hx.2.1
    have : ConnectedSpace M := f.symm.surjective.connectedSpace f.symm.continuous
    have : T2Space M := f.symm.toHomeomorph.t2Space
    have : CompactSpace M := f.symm.toHomeomorph.compactSpace
    have : BoundarylessManifold (𝓡∂ (2 + 1)) M := f.symm.boundarylessManifold (by simp)
    have h4 : ¬ 4 ∣ r := by
      rcases hx.2.2 with h | ⟨G, hG, θ, -, h⟩ <;> exact h.2.1
    have hU := isAdmissible_of_isTripleDiffeomorphism hf.symm hadm
    obtain ⟨y, hy⟩ := Export.CGPTriple.exists_isTripleValue h4 hU
    refine ⟨inferInstance, hU, ?_⟩
    rwa [(Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant h4 X hcon hx.2.1).unique hx
      (hf.isExtendedCGPInvariant hX hcon hx.2.1 hadm.1 hy)]
  · rintro ⟨hM, hadm, hx⟩
    have hadm' := isAdmissible_of_isTripleDiffeomorphism hf hadm
    exact hf.isExtendedCGPInvariant hX (f.surjective.connectedSpace f.continuous)
      ((isAdmissible_iff_of_isTripleReading hX).2 hadm') hadm'.1 hx

end Published3.Links

end
