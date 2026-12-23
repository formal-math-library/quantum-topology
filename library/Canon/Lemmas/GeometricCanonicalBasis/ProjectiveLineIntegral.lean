/-
Affine lines over the spectrum of a ring, and projective lines over integral schemes.
-/
import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLine

/-!
# Lines over integral schemes

The affine line over the spectrum of a ring is the spectrum of the polynomial ring, and a projective
line over an integral scheme is integral.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The affine line over the spectrum of a ring is the spectrum of the polynomial ring. -/
theorem exists_isIso_affineLine (A : Type u) [CommRing A] :
    ∃ e : Spec (.of A[X]) ⟶ 𝔸(PUnit.{u + 1}; Spec (.of A)), IsIso e ∧
      e ≫ 𝔸(PUnit.{u + 1}; Spec (.of A)) ↘ Spec (.of A) = Spec.map (CommRingCat.ofHom C) := by
  let φ : MvPolynomial PUnit.{u + 1} A ≃ₐ[A] A[X] := MvPolynomial.uniqueAlgEquiv A PUnit
  refine ⟨Spec.map φ.toRingEquiv.toCommRingCatIso.hom ≫ (AffineSpace.SpecIso PUnit (.of A)).inv,
    inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))

/-- A projective line over an integral scheme is integral. -/
theorem ProjectiveLine.isIntegral {P S : Scheme.{u}} {f : P ⟶ S} (L : ProjectiveLine f)
    [IsIntegral S] : IsIntegral P := by
  have : ∀ b, IsReduced ((twoCover L.range_union).X b) := fun b : Bool ↦ match b with
    | true => inferInstanceAs (IsReduced 𝔸(PUnit.{u + 1}; S))
    | false => inferInstanceAs (IsReduced 𝔸(PUnit.{u + 1}; S))
  have : IsReduced P := .of_openCover _ (twoCover L.range_union)
  let p : S ⟶ 𝔸(PUnit.{u + 1}; S) := affinePoint (𝟙 _) 1
  have hp : p ≫ L.z = p ≫ L.w := (L.eq_iff _ _ _).2 (mul_one 1)
  let c (b : Bool) : 𝔸(PUnit.{u + 1}; S) ⟶ P := cond b L.z L.w
  have : IrreducibleSpace P := irreducibleSpace_of_isOpenEmbedding (f := fun b ↦ c b)
    (x := L.z (p (genericPoint S))) (fun b ↦ match b with
      | true => L.z.isOpenEmbedding
      | false => L.w.isOpenEmbedding)
    (fun x ↦ (L.range_union.ge (Set.mem_univ x)).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩)
    fun b ↦ match b with
      | true => ⟨_, rfl⟩
      | false => ⟨p (genericPoint S), congr($hp.symm (genericPoint S))⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced P

end ComparisonTheorems.GeometricCanonicalBasis
