import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.SmoothPointsAux
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPrestack

/-!
# The charts of two glued copies of an affine scheme

Two copies of the spectrum of the ground ring, glued along an open set, are covered by the two
copies.  These are affine and, as isomorphic to the base, smooth over it.

## Main results

* `FurtherNotions.exists_smooth_cover_doubledPrestack`
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (U : (Spec (CommRingCat.of k)).Opens)

/-- **The two copies are smooth affine opens and cover the glued prestack.** -/
theorem exists_smooth_cover_doubledPrestack : ∃ y : Bool → (doubledPrestack U).points _⦋0⦌,
    (∀ i, (doubledPrestack U).IsAffineOpenPoint (y i) ∧
      animatedAlgebras.IsSmoothOverBase ((doubledPrestack U).proj.app _ (y i))) ∧
        ∀ x, IsField (pointRing (animatedAlgebras.piZero k) (doubledPrestack U).proj x) →
          ∃ i, Nonempty (SSet.Edge (y i) x) := by
  have key (s : Over.mk (𝟙 _) ⟶ doubledScheme U) (_ : IsOpenImmersion s.left) :
      ∃ y : (doubledPrestack U).points _⦋0⦌, ((doubledPrestack U).IsAffineOpenPoint y ∧
        animatedAlgebras.IsSmoothOverBase ((doubledPrestack U).proj.app _ y)) ∧
          ∀ x, elementAt x = sectionPoint s _ → Nonempty (SSet.Edge y x) := by
    obtain ⟨c, hc, hk⟩ := exists_isStronglyInitial_elementsIn (map_sectionPoint s)
    refine ⟨c.1, ⟨⟨_, isZariskiOpen_elementsIn (exists_opens_sectionPoint s), c.2, hc⟩,
      (SSet.Edge.id _).ofEq rfl hk.symm, animatedAlgebras.isSmooth_σ _⟩, fun x hx => ?_⟩
    obtain ⟨e⟩ := hc.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    exact ⟨e.map (InfinityCat.fullSubcomplex _ _).ι⟩
  obtain ⟨y₁, h₁, h₁'⟩ := key (firstCopy U) inferInstance
  obtain ⟨y₂, h₂, h₂'⟩ := key (secondCopy U) inferInstance
  refine ⟨fun b => cond b y₁ y₂, Bool.forall_bool.2 ⟨h₂, h₁⟩, fun x hx => ?_⟩
  let := hx.toField
  exact (eq_sectionPoint_or U (elementAt x)).elim (fun h => ⟨true, h₁' x h⟩) fun h =>
    ⟨false, h₂' x h⟩

end FurtherNotions

end
