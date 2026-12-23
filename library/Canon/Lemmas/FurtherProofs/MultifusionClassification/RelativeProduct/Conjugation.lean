/-
Conjugation by an object of the second factor of a relative tensor product.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Conjugation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Over

/-!
# Conjugation in relative tensor products

Let the endomorphisms `κ i` of the objects of `D` commute strictly with all morphisms of `D`, while
the objects of `E` pass them by an involution `θ`.  In a relative tensor product of `X` and `D` the
pairs `(1, κ i)` then conjugate as `θ` does.

* `FurtherProofs.RelativeProduct.conjugates_relativeProduct`: this statement.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (Conjugates cell_functor)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E)
  {D : CentralCat.{w, u} k ι E} {κ : ∀ i, D.toGrayCat.hom i i} {θ : MonoidalInvolution E}

theorem value_twist (i j : ι) (x : X.toGrayCat.hom i j) (e : E) :
    cell ((EquivariantFun.ofHom (overIdentity ((CentralCat.twist θ).app X)) i j).iso x e).hom =
      actMap X x (θ.natIso.hom.app e) := by
  refine (value_eq (overIdentity ((CentralCat.twist θ).app X)) x e).trans ?_
  rw [actMap_eq]
  exact congrArg _ (congrArg cell (CentralCat.Hom.twist_app θ X i e))

theorem commutes_twist (i j : ι) :
    (EquivariantFun.tensorLeft X (X.toGrayCat.unit i) j).Commutes (EquivariantFun.id X i j)
      (EquivariantFun.ofHom (overIdentity ((CentralCat.twist θ).app X)) i j)
      (EquivariantFun.tensorRight X i (X.toGrayCat.unit j)) (fun e => θ.natIso.app e) where
  fn α := (cell_functor (X.toGrayCat.unit_tensor _) (X.toGrayCat.unit_tensor _)
    (X.toGrayCat.left_unit _ _) α).trans (cell_functor (X.toGrayCat.tensor_unit _)
      (X.toGrayCat.tensor_unit _) (X.toGrayCat.right_unit _ _) α).symm
  iso x e := by
    have h : cell ((EquivariantFun.tensorLeft X (X.toGrayCat.unit i) j).iso x e).hom = 1 :=
      passLeft_unitObj X e x
    have h' : mapFun (EquivariantFun.tensorRight X i (X.toGrayCat.unit j)).fn
        (actMap X x (θ.natIso.hom.app e)) = actMap X (X.toGrayCat.tensor x (X.toGrayCat.unit j))
          (θ.natIso.hom.app e) := tensorRight_actMap X x _ _
    rw [h, map_one, one_mul, EquivariantFun.cell_id_iso, one_mul, value_twist,
      EquivariantFun.cell_tensorRight_iso, mul_one, h']
    exact congrArg (fun y => actMap X y (θ.natIso.hom.app e))
      ((X.toGrayCat.unit_tensor x).trans (X.toGrayCat.tensor_unit x).symm)

theorem commutes_conjugate (h : Conjugates D.toGrayCat κ (𝟙 _))
    (hθ : ∀ (e : E) (i : ι), half D e (κ i) = actMap D (κ i) (θ.natIso.hom.app e)) (i j : ι) :
    (EquivariantFun.tensorLeft D (κ i) j).Commutes (EquivariantFun.id D i j)
      (EquivariantFun.ofHom (overIdentity (𝟙 D)) i j)
      (EquivariantFun.tensorRight D i (κ j)) (fun e => θ.natIso.app e) where
  fn α := h α
  iso x e := by
    have h₀ : halfInv D e (κ i) = actMap D (κ i) (θ.natIso.hom.app e) :=
      left_inv_eq_right_inv (halfInv_mul_half D e (κ i)) (by
        rw [hθ, ← actMap_comp]
        exact (congrArg _ (θ.toIdInvolution.square e)).trans (actMap_id D _ e))
    have h₁ : cell ((EquivariantFun.tensorLeft D (κ i) j).iso x e).hom =
        actMap D (D.toGrayCat.tensor (κ i) x) (θ.natIso.hom.app e) :=
      (cell_passLeft D e (κ i) x).trans ((congrArg _ h₀).trans (tensorRight_actMap D (κ i) x _))
    have h₂ : cell ((EquivariantFun.ofHom (overIdentity (𝟙 D)) i j).iso x e).hom = 1 :=
      (value_eq (overIdentity (𝟙 D)) x e).trans ((congrArg _ (cell_compatIso_id D i e)).trans
        (map_one _))
    rw [EquivariantFun.cell_id_iso, mul_one, EquivariantFun.cell_tensorRight_iso, mul_one, h₂,
      map_one, h₁]
    refine (congrArg (· * _) (mapFun_id _)).trans ((actMap_comp D _ _ _).symm.trans ?_)
    exact (congrArg _ (θ.toIdInvolution.square e)).trans (actMap_id D _ e)

variable [IsAlgClosed k] [IsMultifusion k E]

/-- The pairs `(1, κ i)` of a relative tensor product conjugate as the involution of `E` does. -/
theorem conjugates_relativeProduct (h : Conjugates D.toGrayCat κ (𝟙 _))
    (hθ : ∀ (e : E) (i : ι), half D e (κ i) = actMap D (κ i) (θ.natIso.hom.app e)) :
    Conjugates (relativeProduct X D) (fun i => Pair.mk (X.toGrayCat.unit i) (κ i))
      (mapProduct (overIdentity ((CentralCat.twist θ).app X)) (overIdentity (𝟙 D))) :=
  fun {i j _ _ _ _} α => (cell_map_id _).symm.trans
    (cell_map_map (commutes_twist X i j) (commutes_conjugate h hθ i j) α)

end FurtherProofs.RelativeProduct
