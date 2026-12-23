/-
Pieces of an oriented manifold: construction and uniqueness.
-/
import Canon.Lemmas.Links2.Manifold.ImmersionLift
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Published2.Bordism.OrientedPiece

/-!
# Pieces of an oriented manifold

A bordism with a smooth injective map into an oriented manifold that preserves orientation is a
piece of the manifold.  A piece is determined by its points and, as a bordism, by its collars near
the ends.

## Main results

* `Published2.Bordism.OrientedPiece.ofPreserves`: the piece given by a map that preserves
  orientation.
* `Published2.Bordism.OrientedPiece.whole`: an oriented bordism as a piece of its own manifold.
* `Published2.Bordism.OrientedPiece.exists_diffeomorph`: two pieces with the same points are
  diffeomorphic over the manifold, by a diffeomorphism that preserves orientation.
* `Published2.Bordism.OrientedPiece.equiv_of_range_eq`: if their collars agree near the ends, they
  are equivalent as bordisms.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Bordism.OrientedPiece

open BordismB

variable {m : ℕ} {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {o : Manifold.Orientation I X} {A B C D : ClosedOrientedManifold m}

/-- The differential of a map that preserves orientation at a point is bijective there. -/
theorem bijective_mfderiv_of_preservesAt {E' H' Y : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y]
    [ChartedSpace H' Y] [IsManifold J 1 Y] {o' : Manifold.Orientation J Y} {f : Y → X} {y : Y}
    (h : o'.PreservesAt o f y) : Bijective (mfderiv J I f y) := by
  obtain ⟨e, he, -⟩ := h
  rw [show ⇑(mfderiv J I f y) = e from funext fun v => (he v).symm]
  exact e.bijective

/-- The differentials of the embedding of a piece are bijective. -/
theorem bijective_mfderiv_incl (P : OrientedPiece o A B) (x : P.carrier) :
    Bijective (mfderiv (𝓡∂ (m + 1)) I P.incl x) :=
  bijective_mfderiv_of_preservesAt (P.isDomain_incl.2.2.2 x)

/-- A bordism with a smooth injective map into an oriented manifold that preserves orientation is a
piece of the manifold. -/
def ofPreserves [FiniteDimensional ℝ E] [T2Space X] (W : BordismB A B) (ι : W.carrier → X)
    (hι : Injective ι) (hs : ContMDiff (𝓡∂ (m + 1)) I ∞ ι) (ho : W.orientation.Preserves o ι) :
    OrientedPiece o A B where
  toBordismB := W
  incl := ι
  isDomain_incl := ⟨hι, hs, fun _ _ _ _ f s hf => contMDiffAt_of_comp_of_injective_mfderiv hs
    (hs.continuous.isClosedEmbedding hι).isEmbedding.isInducing
    (bijective_mfderiv_of_preservesAt (ho (f s))).injective hf, ho⟩

/-- An oriented bordism is a piece of its own manifold. -/
def whole (W : BordismB A B) : OrientedPiece W.orientation A B :=
  ofPreserves W id injective_id contMDiff_id fun x => Manifold.Orientation.preservesAt_id _ x

/-- Two pieces with the same points are diffeomorphic over the manifold, by a diffeomorphism that
preserves orientation. -/
theorem exists_diffeomorph (P : OrientedPiece o A B) (Q : OrientedPiece o C D)
    (h : range P.incl = range Q.incl) :
    ∃ ψ : P.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Q.carrier,
      P.orientation.Preserves Q.orientation ψ ∧ ∀ x, Q.incl (ψ x) = P.incl x := by
  let e : P.carrier ≃ Q.carrier := (Equiv.ofInjective _ P.isDomain_incl.1).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective _ Q.isDomain_incl.1).symm)
  have he : ∀ x, Q.incl (e x) = P.incl x := fun x =>
    Equiv.apply_ofInjective_symm Q.isDomain_incl.1 _
  have he' : ∀ y, P.incl (e.symm y) = Q.incl y := fun y => by rw [← he, e.apply_symm_apply]
  let ψ : P.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Q.carrier :=
    ⟨e, fun x => Q.isDomain_incl.2.2.1 (𝓡∂ (m + 1)) e x
        (by rw [show Q.incl ∘ e = P.incl from funext he]; exact P.isDomain_incl.2.1 x),
      fun y => P.isDomain_incl.2.2.1 (𝓡∂ (m + 1)) e.symm y
        (by rw [show P.incl ∘ e.symm = Q.incl from funext he']; exact Q.isDomain_incl.2.1 y)⟩
  refine ⟨ψ, fun x => ?_, he⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Q.incl) (Q.isDomain_incl.2.2.2 _) ?_
    ((Q.isDomain_incl.2.1 _).mdifferentiableAt (by simp))
    ((ψ.contMDiff x).mdifferentiableAt (by simp))
  rw [show Q.incl ∘ ψ = P.incl from funext he]
  exact P.isDomain_incl.2.2.2 x

/-- Two pieces with the same points, whose collars agree near the ends, are equivalent as
bordisms. -/
theorem equiv_of_range_eq (P Q : OrientedPiece o A B) (h : range P.incl = range Q.incl)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      P.incl (P.inCollar p) = Q.incl (Q.inCollar p))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 < ε →
      P.incl (P.outCollar p) = Q.incl (Q.outCollar p)) : P.toBordismB.Equiv Q.toBordismB := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_diffeomorph P Q h
  obtain ⟨ε, hε, hin⟩ := hin
  obtain ⟨ε', hε', hout⟩ := hout
  exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => Q.isDomain_incl.1 ((hψ' _).trans (hin p hp))⟩,
    ⟨ε', hε', fun p hp => Q.isDomain_incl.1 ((hψ' _).trans (hout p hp))⟩⟩

end Published2.Bordism.OrientedPiece
