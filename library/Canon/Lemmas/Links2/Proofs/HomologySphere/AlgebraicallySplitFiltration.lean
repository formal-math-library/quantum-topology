/-
The algebraically split filtration of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.HomologySphere.FiniteType

/-!
# The algebraically split filtration

Both `HomologySphere.algebraicallySplitFiltration R d`, the official notion, and
`Canon.algebraicallySplitFiltration R d`, that of the proofs, are spanned by the alternating sums of
surgeries on the algebraically split unit-framed links with `d` components in integral homology
3-spheres.  They lie in different modules: officially homology spheres are taken up to
orientation-preserving diffeomorphism, in the proofs up to orientation-preserving homeomorphism.
These classes correspond to each other, and so do the filtrations.

## Main statements

* `Published2.Links.HomologySphere.exists_equiv_forall_map_eq`: one bijection of the classes, which
  keeps the manifold, carries each term of the official filtration onto that of the proofs.
-/

open scoped Manifold

namespace Published2.Links.HomologySphere

/-- The classes of oriented integral homology 3-spheres up to diffeomorphism are in bijection with
those up to homeomorphism, each class going to the class of the same manifolds, and for every
commutative ring `R` and every `d` the induced isomorphism of the free modules carries the term of
index `d` of the official algebraically split filtration onto that of the filtration of the
proofs. -/
theorem exists_equiv_forall_map_eq :
    ∃ e : Manifold3.HomologySphereClass ≃ Canon.HomologySphereClass,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
        e (.mk M h) = (Canon.OrientedHomologySphere.ofBundled M h).toClass) ∧
      ∀ (R : Type) [CommRing R] (d : ℕ),
        (HomologySphere.algebraicallySplitFiltration R d).map
            (Finsupp.domLCongr e : (_ →₀ R) ≃ₗ[R] (_ →₀ R)).toLinearMap =
          Canon.algebraicallySplitFiltration R d := by
  refine ⟨Manifold3.HomologySphereClass.otherEquiv, fun M h => rfl, fun R _ d => ?_⟩
  rw [← Manifold3.map_asFiltration_eq R d]
  congr 1
  ext
  simp

end Published2.Links.HomologySphere
