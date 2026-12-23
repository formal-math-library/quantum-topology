import Canon.CobordismLurie.MappingSpaceAction
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Published2.HomotopyFixedPoints.FixedPoints
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Actions on paths and on homotopy fibres

A simplicial group that acts on a simplicial set acts on its paths, and with them on the homotopy
fibre of an equivariant map over a fixed vertex. These are the rules that such an action needs.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

namespace Published2.SimplicialAction

variable {G X Z : SSet.{u}} {f : X ⟶ Z} {z : Z _⦋0⦌}

/-- A simplex of a homotopy fibre is determined by its point and its path. -/
theorem hoFiber_ext {n : SimplexCategoryᵒᵖ} {x y : (hoFiber f z).obj n}
    (h₁ : (hoPullback.fst f _).app n x = (hoPullback.fst f _).app n y)
    (h₂ : (hoPullback.path f _).app n x = (hoPullback.path f _).app n y) : x = y := by
  have key {W : SSet.{u}} (p : hoFiber f z ⟶ W) (h : p.app n x = p.app n y) :
      SSet.yonedaEquiv (n := n.unop).symm x ≫ p = SSet.yonedaEquiv (n := n.unop).symm y ≫ p :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (p.app n) (Equiv.apply_symm_apply _ _)).trans (h.trans
        ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (p.app n) (Equiv.apply_symm_apply _ _))).symm)))
  refine SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext (key _ h₁) ?_ (key _ h₂))
  ext

variable [GrpObj G] [ModObj G Z]

/-- The ends of the translate of a path are the translates of its ends, if the group acts trivially
on the interval. -/
theorem isModHom_pathSpace_ev (i : Fin 2) :
    letI := ModObj.trivialAction G (Δ[1] : SSet.{u})
    letI := CobordismLurie.mappingSpaceModObj G Δ[1] Z
    IsModHom G (pathSpace.ev Z i) := by
  let := ModObj.trivialAction G (Δ[1] : SSet.{u})
  let := CobordismLurie.mappingSpaceModObj G Δ[1] Z
  refine (isModHom_iff_smulApp G _ _ _).2 fun n g a => ?_
  change smulApp G Z (G.map (𝟙 n) g) _ = _
  rw [Functor.map_id_apply]
  rfl

variable [ModObj G (pathSpace Z)]

/-- The translate of a path that ends at a fixed vertex ends there. -/
theorem snd_snd_comp_const (h : IsModHom G (pathSpace.ev Z 1))
    (hz : z ∈ (HomotopyFixedPoints.fixedPoints G Z).obj (op ⦋0⦌)) :
    (snd G _ ≫ hoPullback.snd f (SSet.const z : Δ[0] ⟶ Z)) ≫ SSet.const z =
      (G ◁ hoPullback.path f (SSet.const z : Δ[0] ⟶ Z) ≫ ModObj.smul (M := G) (X := pathSpace Z)) ≫
        pathSpace.ev Z 1 := by
  ext n x
  exact (hz _ _ x.1).symm.trans
    ((congrArg (smulApp G Z x.1) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (hoPullback.condition₁ f (SSet.const z : Δ[0] ⟶ Z)) n) x.2)).trans
        ((isModHom_iff_smulApp G _ _ _).1 h n x.1 _).symm)

variable [ModObj G X]

/-- The translate of a path that starts at `f x` starts at the image of the translate of `x`. -/
theorem whiskerLeft_fst_smul_comp [IsModHom G f] (h : IsModHom G (pathSpace.ev Z 0)) :
    (G ◁ hoPullback.fst f (SSet.const z : Δ[0] ⟶ Z) ≫ ModObj.smul (M := G) (X := X)) ≫ f =
      (G ◁ hoPullback.path f (SSet.const z : Δ[0] ⟶ Z) ≫ ModObj.smul (M := G) (X := pathSpace Z)) ≫
        pathSpace.ev Z 0 := by
  ext n x
  exact ((isModHom_iff_smulApp G _ _ f).1 inferInstance n x.1 _).trans
    ((congrArg (smulApp G Z x.1) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (hoPullback.condition₀ f (SSet.const z : Δ[0] ⟶ Z)) n) x.2)).trans
        ((isModHom_iff_smulApp G _ _ _).1 h n x.1 _).symm)

variable {s : G ⊗ hoFiber f z ⟶ hoFiber f z}
  (h₁ : s ≫ hoPullback.fst f _ = G ◁ hoPullback.fst f _ ≫ ModObj.smul (M := G) (X := X))
  (h₂ : s ≫ hoPullback.path f _ = G ◁ hoPullback.path f _ ≫ ModObj.smul (M := G) (X := pathSpace Z))

include h₁ h₂

omit [ModObj G Z] in
/-- The unit acts trivially on the homotopy fibre, since it does so on points and paths. -/
theorem one_hoFiber_smul : MonObj.one (X := G) ▷ hoFiber f z ≫ s = (λ_ (hoFiber f z)).hom := by
  have h₁' {n} (k) := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) k
  have h₂' {n} (k) := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) k
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun k => hoFiber_ext ?_ ?_)
  · exact (h₁' (oneApp G n, k.2)).trans (oneApp_smulApp G X _)
  · exact (h₂' (oneApp G n, k.2)).trans (oneApp_smulApp G (pathSpace Z) _)

omit [ModObj G Z] in
/-- Products act on the homotopy fibre as they should, since they do so on points and paths. -/
theorem mul_hoFiber_smul : MonObj.mul (X := G) ▷ hoFiber f z ≫ s =
    (α_ G G (hoFiber f z)).hom ≫ G ◁ s ≫ s := by
  have h₁' {n} (k) := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) k
  have h₂' {n} (k) := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) k
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun k => hoFiber_ext ?_ ?_)
  · exact (h₁' (mulApp G k.1.1 k.1.2, k.2)).trans ((mulApp_smulApp G X _ _ _).trans
      ((congrArg (smulApp G X k.1.1) (h₁' (k.1.2, k.2)).symm).trans (h₁' (k.1.1, _)).symm))
  · exact (h₂' (mulApp G k.1.1 k.1.2, k.2)).trans ((mulApp_smulApp G (pathSpace Z) _ _ _).trans
      ((congrArg (smulApp G (pathSpace Z) k.1.1) (h₂' (k.1.2, k.2)).symm).trans
        (h₂' (k.1.1, _)).symm))

end Published2.SimplicialAction
