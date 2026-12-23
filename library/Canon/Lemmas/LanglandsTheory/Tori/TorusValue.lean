import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points

/-!
# Points of a group equal to its torus

The points of the torus of a Borel pair over an algebra are the homomorphisms of the characters
into the units, and when the torus is the whole group these are all points of the group.

## Main results

* `LanglandsTheory.torusValue`: the homomorphism into the points of the group.
* `LanglandsTheory.torusValue_bijective`: for a torus it is bijective.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  LanglandsStatement
open scoped MonObj

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {R R' : CommAlgCat.{u} k}

/-- The point of the group that a homomorphism of the characters into the units gives. -/
def torusValue (R : CommAlgCat.{u} k) :
    (Multiplicative Λ →* (R : Type u)ˣ) →* (testScheme R ⟶ hopfGroup k H) :=
  MonoidHom.mk' (fun f => algHomEquivSpec ((SplitTorus.convEquiv k R f).ofConv.comp
      (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) fun f g => by
    refine Eq.trans (congrArg algHomEquivSpec ?_)
      (algHomEquivSpec_mul (WithConv.toConv _) (WithConv.toConv _))
    rw [map_mul]
    exact AlgHom.convMul_comp_bialgHom_distrib _ _ P.torus

/-- The point is natural in the algebra. -/
theorem testHom_torusValue (φ : R ⟶ R') (f : Multiplicative Λ →* (R : Type u)ˣ) :
    testHom φ ≫ torusValue P R f =
      torusValue P R' ((Units.map φ.hom.toRingHom.toMonoidHom).comp f) := by
  rw [testHom_eq_algHomEquivSpec]
  refine (algHomEquivSpec_comp φ.hom _).symm.trans ?_
  rw [← AlgHom.comp_assoc]
  refine congrArg (fun g => algHomEquivSpec (AlgHom.comp g _)) ?_
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  simp [SplitTorus.convEquiv]

/-- The value of a cocharacter is the point of its powers. -/
theorem cocharacterPoint_eq_torusValue (l : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P l v =
      torusValue P R ((zpowersHom (R : Type u)ˣ v).comp l.toMultiplicative) := by
  rw [cocharacterPoint_eq]
  refine congrArg (fun g => algHomEquivSpec (AlgHom.comp g _)) ?_
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [cocharacterValue_single]
  simp [SplitTorus.convEquiv]

/-- For a torus every point of the group is a point of the torus, of one homomorphism. -/
theorem torusValue_bijective (hT : Function.Injective P.torus) :
    Function.Bijective (torusValue P R) := by
  refine algHomEquivSpec.bijective.comp (Function.Bijective.comp
    (g := fun φ : WithConv (AddMonoidAlgebra k Λ →ₐ[k] R) =>
      φ.ofConv.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) ?_
    ((SplitTorus.convEquiv k (M := Λ) R).bijective))
  let τ := AlgEquiv.ofBijective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) ⟨hT, P.torus_surjective⟩
  exact ((WithConv.equiv _).trans (AlgEquiv.arrowCongr τ.symm AlgEquiv.refl)).bijective

end LanglandsTheory

end
