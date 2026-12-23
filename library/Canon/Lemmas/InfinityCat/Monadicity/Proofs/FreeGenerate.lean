import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeResolution

/-!
# Free objects generate under colimits

If a conservative functor with a left adjoint preserves colimits of simplicial objects, which exist
in its source, then every object of the source is such a colimit of free objects.  So a collection
of objects that holds the free ones and is closed under these colimits holds all objects.

## Main results

* `InfinityCat.Adjunction.forall_mem_of_free`: the free objects generate.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **Free objects generate**: a collection of objects of `D` that holds the values of the left
adjoint of a conservative functor preserving colimits of simplicial objects, and is closed under
such colimits, holds every object. -/
theorem forall_mem_of_free (adj : InfinityCat.Adjunction F G) (hcons : IsConservative G.hom)
    (hD : HasColimitsOfShape (NDelta.{u} 1) D.obj)
    (hG : PreservesColimitsOfShape (NDelta.{u} 1) G.hom) {P : Set (D.obj _⦋0⦌)}
    (hfree : ∀ x, F.hom.app _ x ∈ P)
    (hclosed : ∀ (c : NDelta.{u} 1 ⊗ Δ[1] ⟶ D.obj) (y : D.obj _⦋0⦌), IsColimitCocone c y →
      (∀ k, (ι₀ ≫ c).app _ k ∈ P) → y ∈ P) :
    ∀ y, y ∈ P := by
  intro y
  obtain ⟨h, hh, -, hval⟩ := adj.exists_colimit_of_free hcons (fun V _ => by
    obtain ⟨c, z, hc₀, hc⟩ := hD V
    exact ⟨c, z, hc₀, hc, hG c z hc⟩) y
  refine hclosed h y hh fun k => ?_
  obtain ⟨x, hx, -⟩ := hval k
  exact hx ▸ hfree x

end InfinityCat.Adjunction
