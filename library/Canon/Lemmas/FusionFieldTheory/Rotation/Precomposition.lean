/-
Precomposition of coherent transformations with maps equivariant along a homomorphism.
-/
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Coherent transformations and equivariant maps along a homomorphism

A simplicial group acts on the coherent transformations out of a diagram on which it acts, and a
map of diagrams that is equivariant along a homomorphism of simplicial groups restricts these
transformations equivariantly along the homomorphism.

## Main results

* `FusionFieldTheory.Rotation.precomp_smulApp`: restriction is equivariant along the homomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory.Rotation

variable {D : Type} [SmallCategory D] {G H : SSet.{u}} [GrpObj G] [GrpObj H] (φ : H ⟶ G)
  [IsMonHom φ] {F F' : D ⥤ SSet.{u}} [∀ d, ModObj G (F.obj d)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)] [∀ d, ModObj H (F'.obj d)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom H (F'.map f)]

/-- A homomorphism of simplicial groups keeps inverses of simplices. -/
theorem app_invApp (c : SimplexCategoryᵒᵖ) (h : H.obj c) :
    φ.app c (invApp H h) = invApp G (φ.app c h) :=
  congrArg (fun ψ : H ⟶ G ↦ ψ.app c h) (GrpObj.inv_hom φ)

variable (α : F' ⟶ F) (hα : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (h : H.obj c)
  (x : (F'.obj d).obj c),
    (α.app d).app c (smulApp H (F'.obj d) h x) =
      smulApp G (F.obj d) (φ.app c h) ((α.app d).app c x))
  (C : D ⥤ SSet.{u})

include hα in
/-- **Precomposition is equivariant along the homomorphism.** -/
theorem precomp_smulApp (c : SimplexCategoryᵒᵖ) (h : H.obj c) (Z : (coherentNat F C).obj c) :
    letI := coherentNat.modObj G F C
    letI := coherentNat.modObj H F' C
    (coherentNat.precomp α C).app c (smulApp G (coherentNat F C) (φ.app c h) Z) =
      smulApp H (coherentNat F' C) h ((coherentNat.precomp α C).app c Z) := by
  refine Subtype.ext (funext fun m ↦ funext fun σ ↦ ?_)
  ext c' ⟨x, a, k⟩
  change (Z.1 m σ).app c' (smulApp G (F.obj σ.left)
      (invApp G ((SSet.yonedaEquiv.symm (φ.app c h)).app c' k)) ((α.app σ.left).app c' x), a, k) =
    (Z.1 m σ).app c' ((α.app σ.left).app c' (smulApp H (F'.obj σ.left)
      (invApp H ((SSet.yonedaEquiv.symm h).app c' k)) x), a, k)
  rw [hα, app_invApp]
  exact congrArg (fun g ↦ (Z.1 m σ).app c'
      (smulApp G (F.obj σ.left) (invApp G g) ((α.app σ.left).app c' x), a, k))
    (NatTrans.naturality_apply φ (SSet.stdSimplex.objEquiv k).op h).symm

end FusionFieldTheory.Rotation
