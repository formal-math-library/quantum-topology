import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.Looping
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal

/-!
# The arrows of an n-fold Segal space form an n-fold Segal space

A levelwise homotopy fibre product of n-fold Segal spaces is an n-fold Segal space, and so is a
levelwise product. Consequently the space of arrows between two objects of an (n+1)-fold Segal
space, which is a levelwise homotopy fibre of the map sending an arrow to its source and target,
is an n-fold Segal space.

## Main statements

* `HigherCat.isNFoldSegal_hoPullbackFunctor`: levelwise homotopy fibre products.
* `HigherCat.isNFoldSegal_tensor`: levelwise products.
* `HigherCat.IsNFoldSegal.homSpace`: the space of arrows.
* `HigherCat.IsNFoldSegal.iteratedLooping`: iterated loopings.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A levelwise homotopy fibre product of n-fold Segal spaces is an n-fold Segal space. -/
theorem isNFoldSegal_hoPullbackFunctor {F G H : NUpleSimplicialSpace.{u} n} (f : F ⟶ H)
    (g : G ⟶ H) (hF : IsNFoldSegal F) (hH : IsNFoldSegal H) (hG : IsNFoldSegal G) :
    IsNFoldSegal (hoPullbackFunctor f g) := by
  refine ⟨fun i K => isSegalSpace_hoPullbackFunctor
    (Functor.whiskerLeft (sliceFunctor i K).op f) (Functor.whiskerLeft (sliceFunctor i K).op g)
    (hF.1 i K) (hH.1 i K) (hG.1 i K), fun i k l => ?_⟩
  have kF : ∀ x, SSet.KanComplex (((freezeFunctor i k).op ⋙ F).obj (op x)) :=
    fun x => hF.1.kanComplex_obj i _
  have kG : ∀ x, SSet.KanComplex (((freezeFunctor i k).op ⋙ G).obj (op x)) :=
    fun x => hG.1.kanComplex_obj i _
  have kH : ∀ x, SSet.KanComplex (((freezeFunctor i k).op ⋙ H).obj (op x)) :=
    fun x => hH.1.kanComplex_obj i _
  have := kF l
  have := kF (zeroIndex n)
  have := kG l
  have := kG (zeroIndex n)
  have := kH l
  have := kH (zeroIndex n)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hF.2 i k l) (hG.2 i k l)
    (hH.2 i k l) (f.naturality _).symm (g.naturality _).symm

/-- The homotopy fibre product of two simplicial sets over a terminal simplicial set is their
product: the map with components the two projections is an isomorphism. -/
noncomputable def hoPullbackIsoTensor {X Y T : SSet.{u}} (hT : IsTerminal T) (f : X ⟶ T)
    (g : Y ⟶ T) : hoPullback f g ≅ X ⊗ Y where
  hom := lift (hoPullback.fst f g) (hoPullback.snd f g)
  inv := hoPullback.lift (a := fst X Y) (b := snd X Y) (hT.hom_ext _ _)
  hom_inv_id := hoPullback.hom_ext
    (by rw [Category.assoc, hoPullback.lift_fst, lift_fst, Category.id_comp])
    (by rw [Category.assoc, hoPullback.lift_snd, lift_snd, Category.id_comp])
    ((pathSpace.isTerminal hT).hom_ext _ _)
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, hoPullback.lift_fst, Category.id_comp])
    (by rw [Category.assoc, lift_snd, hoPullback.lift_snd, Category.id_comp])

/-- The isomorphism from a homotopy fibre product over a terminal simplicial set to the product
is natural in the two factors. -/
theorem hoPullback_map_comp_hoPullbackIsoTensor_hom {X Y T X' Y' T' : SSet.{u}}
    (hT : IsTerminal T) (hT' : IsTerminal T') {f : X ⟶ T} {g : Y ⟶ T} {f' : X' ⟶ T'}
    {g' : Y' ⟶ T'} (α : X ⟶ X') (β : Y ⟶ Y') (γ : T ⟶ T') (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') :
    hoPullback.map α β γ hf hg ≫ (hoPullbackIsoTensor hT' f' g').hom =
      (hoPullbackIsoTensor hT f g).hom ≫ (α ⊗ₘ β) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [hoPullbackIsoTensor, Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
    exact hoPullback.map_fst _ _ _ _ _
  · simp only [hoPullbackIsoTensor, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
    exact hoPullback.map_snd _ _ _ _ _

/-- The map from a diagram of simplicial sets to the constant diagram on the point. -/
def toPoint {J : Type*} [Category J] (A : J ⥤ SSet.{u}) :
    A ⟶ (Functor.const J).obj (Δ[0] : SSet.{u}) where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The levelwise homotopy fibre product of two diagrams of simplicial sets over the constant
diagram on the point is their levelwise product. -/
noncomputable def hoPullbackFunctorToPointIso {J : Type*} [Category J] (A B : J ⥤ SSet.{u}) :
    hoPullbackFunctor (toPoint A) (toPoint B) ≅ A ⊗ B :=
  NatIso.ofComponents
    (fun j => hoPullbackIsoTensor SSet.stdSimplex.isTerminalObj₀ ((toPoint A).app j)
      ((toPoint B).app j))
    (fun φ => hoPullback_map_comp_hoPullbackIsoTensor_hom _ _ (A.map φ) (B.map φ) _
      ((toPoint A).naturality φ).symm ((toPoint B).naturality φ).symm)

/-- A levelwise product of n-fold Segal spaces is an n-fold Segal space. -/
theorem isNFoldSegal_tensor {A B : NUpleSimplicialSpace.{u} n} (hA : IsNFoldSegal A)
    (hB : IsNFoldSegal B) : IsNFoldSegal (A ⊗ B) :=
  (isNFoldSegal_hoPullbackFunctor (toPoint A) (toPoint B) hA
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) hB).of_iso
    (hoPullbackFunctorToPointIso A B)

/-- The arrows of an (n+1)-fold Segal space form an n-fold Segal space: for two objects `x`,
`y` of an (n+1)-fold Segal space `X`, the n-uple simplicial space of arrows from `x` to `y` is
an n-fold Segal space. -/
theorem IsNFoldSegal.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (x y : X.Obj) : IsNFoldSegal (X.homSpace x y) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj ⦋1⦌)
    (isNFoldSegal_tensor (hX.curry_obj ⦋0⦌) (hX.curry_obj ⦋0⦌))
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)

/-- The iterated loopings of a fold Segal space are fold Segal spaces: the `k`-fold looping of
an (n+k)-fold Segal space at an object is an n-fold Segal space. -/
theorem IsNFoldSegal.iteratedLooping :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}, IsNFoldSegal X →
      ∀ x : X.Obj, IsNFoldSegal (X.iteratedLooping k x)
  | 0, _, _, hX, _ => hX
  | k + 1, _, X, hX, x =>
    IsNFoldSegal.iteratedLooping k (hX.homSpace x x) (X.idHom x)

end HigherCat
