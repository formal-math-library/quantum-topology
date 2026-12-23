import Canon.Lemmas.HigherFusion.Condensation.Proofs.BimoduleArrow

/-!
# The condensation monad on the composite of two bimodules

Let `b₁` and `b₂` be composable bimodules between condensation monads in a higher category `C`.
Where the monads come from condensations of objects `X_i` onto objects `Y_i`, with arrows `f_i` and
`g_i`, and the bimodules from arrows `ν₀₁` and `ν₁₂` between the `Y_i`, the composite
`g₂ ν₁₂ f₁ g₁ ν₀₁ f₀` of their arrows condenses onto `g₂ ν₁₂ ν₀₁ f₀`, because `f₁ g₁` condenses onto
the identity of `Y₁`. The monad of this condensation lives in `C`; its condensate is the tensor
product of `b₁` and `b₂`.

## Main definitions

* `HigherFusion.Condensation.IsTensorMonad`: the condensation monad on the composite of the arrows
  of two bimodules.
* `HigherFusion.Condensation.IsCondensateOf φ t`: the object `t` is a condensate of the monad `φ`.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The edge `α` of a chain, restricted to the objects `X_j`: a bimodule. -/
noncomputable def chainBimodule {K : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ}
    (G : (walkingChains.{u} n).obj (firstIndex n ⦋m⦌) ⟶ K) (α : ⦋1⦌ ⟶ ⦋m⦌) :
    walkingBimodules.{u} n ⟶ K :=
  (walkingBimoduleStrings n).map (firstHom n α) ≫ (walkingBimoduleStringsι n).app _ ≫ G

/-- The ends of a bimodule of a chain are the objects `X_j`. -/
theorem objMap_chainBimodule {K : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ}
    (G : (walkingChains.{u} n).obj (firstIndex n ⦋m⦌) ⟶ K) (α : ⦋1⦌ ⟶ ⦋m⦌) (v : Fin 2)
    {i : Fin (m + 1)} (hi : α.toOrderHom v = i) :
    objMap (chainBimodule G α) (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩) =
      objMap G (chainX (firstIndex n ⦋m⦌) ⟨i⟩) :=
  congrArg (fun x => objMap ((walkingBimoduleStringsι n).app _ ≫ G) x) (objMap_stringsObj α v hi)

/-- The end of a chain whose edge is the image of a bimodule `b` is the image of the end of `b`. -/
theorem objMap_chainX_eq {C K : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ}
    {G : (walkingChains.{u} n).obj (firstIndex n ⦋m⦌) ⟶ K} {α : ⦋1⦌ ⟶ ⦋m⦌} {j : C ⟶ K}
    {b : walkingBimodules.{u} n ⟶ C} (e : chainBimodule G α = b ≫ j) (v : Fin 2) {i : Fin (m + 1)}
    (hi : α.toOrderHom v = i) {x : C.Obj}
    (h : objMap b (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩) = x) :
    objMap G (chainX (firstIndex n ⦋m⦌) ⟨i⟩) = objMap j x :=
  (objMap_chainBimodule G α v hi).symm.trans
    ((congrArg (fun t => objMap t (stringsObj (firstIndex n ⦋1⦌) ⟨v⟩)) e).trans
      (congrArg (objMap j) h))

/-- **The condensation monad of two composable bimodules.** For bimodules `b₁` and `b₂` in `C`,
from `x₀` and to `x₂`, a condensation monad `ε` in the category of arrows from `x₀` to `x₂` that in
every locally condensation complete category `K` under `C`, for every chain of condensations and
arrows `ν` in `K` that gives the images of `b₁` and `b₂`, is the monad of the condensation of
`g₂ ν₁₂ (f₁ g₁) ν₀₁ f₀` onto `g₂ ν₁₂ ν₀₁ f₀`. -/
def IsTensorMonad {C : NUpleSimplicialSpace.{u} (n + 1)} (b₁ b₂ : walkingBimodules.{u} n ⟶ C)
    {x₀ x₂ : C.Obj} (h₀ : objMap b₁ (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) = x₀)
    (h₂ : objMap b₂ (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = x₂)
    (ε : SSet.π₀ (coherentNat (walkingCondensationMonad.{u} n) (C.homSpace x₀ x₂))) : Prop :=
  ∀ (K : NUpleSimplicialSpace.{u} (n + 1)), IsCompleteNFoldSegal K →
    IsLocallyCondensationComplete K → ∀ (j : C ⟶ K)
    (G : (walkingChains.{u} n).obj (firstIndex n ⦋2⦌) ⟶ K)
    (e₁ : chainBimodule G (SimplexCategory.δ (2 : Fin 3)) = b₁ ≫ j)
    (e₂ : chainBimodule G (SimplexCategory.δ (0 : Fin 3)) = b₂ ≫ j),
      SSet.mapπ₀ (coherentNat.postcomp _ (homSpaceMap j x₀ x₂)) ε =
        SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι n) _)
          (SSet.mapπ₀ (coherentNat.postcomp _ (homSpaceMapOfEq G
            (objMap_chainX_eq e₁ 0 rfl h₀) (objMap_chainX_eq e₂ 1 rfl h₂))) (tensorCondensation n))

/-- The object `t`, given up to equivalence, is a condensate of the condensation monad `φ`: some
condensation with this monad has the condensate `t`. -/
def IsCondensateOf {H : NUpleSimplicialSpace.{u} n}
    (φ : SSet.π₀ (coherentNat (walkingCondensationMonad.{u} n) H))
    (t : SSet.π₀ (H.obj (op (zeroIndex n)))) : Prop :=
  ∃ ψ : SSet.π₀ (coherentNat (condensationShape.{u} n) H),
    SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι n) H) ψ = φ ∧
      SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n)) (condensationShapeY n)) ψ = t

/-- The object `X` of the walking condensation monad. -/
noncomputable def walkingMonadObj (n : ℕ) : (walkingCondensationMonad.{u} n).Obj :=
  ⟨condensationShapeX n, fun v => mem_componentsSubcomplex_zero.2 (by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    exact rfl)⟩

end HigherFusion.Condensation
