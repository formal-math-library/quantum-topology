/-
The homology of slices over orbifolds with isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CutCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MiddleSlice
import Canon.Lemmas.FurtherProofs.SingularForms.Isomorphism

/-!
# The homology depends on the bundle alone

A slice with an isomorphic bundle, another metric and another perturbation may be put into the
middle of a cylinder.  So the homology of each of the two slices is a quotient of that of the other
one.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.exists_surjective`: slices with isomorphic bundles.
* `FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_presents`: **independence**.
-/

open Function Manifold Set SingularInstanton
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- Two finitely generated groups, each of which is a quotient of the other one, are isomorphic. -/
theorem nonempty_equiv_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] {f : A →+ B} {g : B →+ A} (hf : Surjective f) (hg : Surjective g) :
    Nonempty (A ≃+ B) :=
  ⟨.ofBijective f ⟨.of_comp (f := g) (IsNoetherian.injective_of_surjective_endomorphism
    (g.comp f).toIntLinearMap (hg.comp hf)), hf⟩⟩

variable {N K : FloerSlice} {φ : OpenPartialHomeomorph K.Space N.Space}
  {U : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Slices with isomorphic bundles: the homology of one is a quotient of that of the other. -/
theorem FloerSlice.exists_surjective (hs : φ.source = univ) (ht : φ.target = univ)
    (h : K.frame.IsPositive N.frame φ) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : K.bundle.IsCovered N.bundle.toMetricBundle φ U) :
    ∃ f : K.homology →+ N.homology, Surjective f := by
  have : ConnectedSpace (SliceType.datum N).Slice := N.connectedSpace
  obtain ⟨X, L, R, Y, left, right, b, b', j, V, hX, hY, hV⟩ :=
    SliceType.exists_isComposite_middle (N := N) (K := K)
      N.isLocallyDouble.hasIndexStep hs ht h hU hF
  exact hX.exists_surjective hY hV

/-- **Independence**: the homology depends on the link and the arc alone. -/
theorem FloerSlice.nonempty_equiv_of_presents {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : N.bundle.Presents Γ)
    (h' : K.bundle.Presents Γ) : Nonempty (N.homology ≃+ K.homology) := by
  obtain ⟨_, _, hs, ht, hj, hU, hF⟩ := h.exists_isCovered h'
  obtain ⟨_, hf⟩ := exists_surjective hs ht hj hU hF
  obtain ⟨_, _, hs, ht, hj, hU, hF⟩ := h'.exists_isCovered h
  obtain ⟨_, hg⟩ := exists_surjective hs ht hj hU hF
  exact nonempty_equiv_of_surjective hf hg

end FurtherProofs.Orbifold
