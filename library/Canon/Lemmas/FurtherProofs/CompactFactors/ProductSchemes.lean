/-
Products of affine group schemes from coproducts of their algebras of functions.
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products of affine group schemes

If the functions on an affine group scheme are the coproduct of the functions on others, then it is
the product of these group schemes.

## Main results

* `FurtherProofs.CompactFactors.exists_isLimit_fan`
-/

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace FurtherProofs.CompactFactors

variable {k A : Type u} [CommRing k] [CommRing A] [Bialgebra k A] {J : Type*} {B : J → Type u}
  [∀ j, CommRing (B j)] [∀ j, Bialgebra k (B j)]

/-- The spectrum of a coproduct of algebras is the product of the group schemes. -/
theorem exists_isLimit_fan (f : ∀ j, B j →ₐc[k] A)
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] (u : ∀ j, B j →ₐ[k] R),
      ∃! v : A →ₐ[k] R, ∀ j, v.comp (f j : B j →ₐ[k] A) = u j) :
    ∃ (p : ∀ j, (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of (B j))).asOver (Spec (CommRingCat.of k))) (_ : ∀ j, IsMonHom (p j)),
      (∀ j, (p j).left = Spec.map (CommRingCat.ofHom (f j : B j →+* A))) ∧
        Nonempty (IsLimit (Fan.mk _ p)) := by
  have h : IsLimit (Fan.mk (op (CommAlgCat.of k A))
      fun j => (CommAlgCat.ofHom (f j : B j →ₐ[k] A)).op) := by
    have hv (s : Fan fun j => op (CommAlgCat.of k (B j))) :=
      (hf s.pt.unop fun j => (s.proj j).unop.hom).choose_spec
    exact Fan.IsLimit.mk _ (fun s => (CommAlgCat.ofHom (hf s.pt.unop _).choose).op)
      (fun s j => Quiver.Hom.unop_inj (CommAlgCat.hom_ext ((hv s).1 j))) fun s m hm =>
        Quiver.Hom.unop_inj (CommAlgCat.hom_ext ((hv s).2 m.unop.hom fun j =>
          congrArg (fun q => q.unop.hom) (hm j)))
  have : PreservesLimitsOfShape (Discrete J) (algSpec (.of k)) :=
    preservesLimitsOfSize_algSpec.preservesLimitsOfShape
  refine ⟨fun j => ((bialgSpec (.of k)).map (CommBialgCat.ofHom (f j)).op).hom, fun j =>
    ((bialgSpec (.of k)).map (CommBialgCat.ofHom (f j)).op).isMonHom_hom, fun j => rfl, ⟨?_⟩⟩
  exact isLimitMapConeFanMkEquiv (algSpec (.of k)) _ _ (isLimitOfPreserves (algSpec (.of k)) h)

end FurtherProofs.CompactFactors
