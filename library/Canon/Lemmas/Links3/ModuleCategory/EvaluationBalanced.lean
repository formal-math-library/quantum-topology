/-
Evaluation of module functors as a balanced functor.
-/
import Canon.Lemmas.Links3.ModuleCategory.ModuleFunctorAction
import Canon.Published3.TensorCat.BimoduleBalancedFunctor

/-!
# Evaluation of module functors as a balanced functor

Let `M` be a `(C, D)`-bimodule category, `L` a `(C, E)`-bimodule category and `N` a
`(D, E)`-bimodule category. A functor `Φ` from `N` to the category of `C`-module functors from `M`
to `L` that commutes with the actions of `D` and `E` gives the functor `(m, n) ↦ Φ n m` of two
variables, which is balanced and commutes with the outer actions.

* `Published3.ModuleFunctorAction.evaluation`: this functor.
-/

namespace Published3.ModuleFunctorAction

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open Functor.LeftLinear Functor.RightLinear

universe w v u

variable {C D E M L N : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E] [Category.{v} M] [Category.{v} L]
  [Category.{v} N] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M] [MonoidalLeftAction C L] [MonoidalRightAction E L]
  [TensorCat.BimoduleCategory C E L] [MonoidalLeftAction D N] [MonoidalRightAction E N]
  [TensorCat.BimoduleCategory D E N]

/-- The functor from module functors to functors. -/
@[simps]
def forget : ModuleFunctor C M L ⥤ M ⥤ L where
  obj F := F.toFunctor
  map η := η.natTrans

attribute [local instance] leftAction rightAction

variable (Φ : N ⥤ ModuleFunctor C M L) [Φ.LeftLinear D] [Φ.RightLinear E]

/-- The isomorphism `Φ n (m ⊙ᵣ d) = (d ⊙ₗ Φ n) m ≅ Φ (d ⊙ₗ n) m`. -/
def balancing (m : M) (d : D) (n : N) :
    (Φ.obj n).toFunctor.obj (m ⊙ᵣ d) ≅ (Φ.obj (d ⊙ₗ n)).toFunctor.obj m where
  hom := (μₗ Φ d n).natTrans.app m
  inv := (δₗ Φ d n).natTrans.app m
  hom_inv_id := congrArg (fun η => η.natTrans.app m) (μₗ_comp_δₗ Φ d n)
  inv_hom_id := congrArg (fun η => η.natTrans.app m) (δₗ_comp_μₗ Φ d n)

/-- The isomorphism `balancing` is natural in the object of `M`. -/
@[reassoc]
theorem balancing_naturality_left {m m' : M} (f : m ⟶ m') (d : D) (n : N) :
    (Φ.obj n).toFunctor.map (f ⊵ᵣ d) ≫ (balancing Φ m' d n).hom =
      (balancing Φ m d n).hom ≫ (Φ.obj (d ⊙ₗ n)).toFunctor.map f :=
  (μₗ Φ d n).natTrans.naturality f

/-- The isomorphism `balancing` is natural in the object of `D`. -/
@[reassoc]
theorem balancing_naturality_mid (m : M) {d d' : D} (g : d ⟶ d') (n : N) :
    (Φ.obj n).toFunctor.map (m ⊴ᵣ g) ≫ (balancing Φ m d' n).hom =
      (balancing Φ m d n).hom ≫ (Φ.map (g ⊵ₗ n)).natTrans.app m :=
  congrArg (fun η => η.natTrans.app m) (μₗ_naturality_left Φ g n)

/-- The isomorphism `balancing` is natural in the object of `N`. -/
@[reassoc]
theorem balancing_naturality_right (m : M) (d : D) {n n' : N} (h : n ⟶ n') :
    (Φ.map h).natTrans.app (m ⊙ᵣ d) ≫ (balancing Φ m d n').hom =
      (balancing Φ m d n).hom ≫ (Φ.map (d ⊴ₗ h)).natTrans.app m :=
  congrArg (fun η => η.natTrans.app m) (μₗ_naturality_right Φ d h)

/-- The functor `n ↦ Φ n m` commutes with the right actions of `E`. -/
@[instance_reducible]
def rightLinearEvaluation (m : M) : ((Φ ⋙ forget).flip.obj m).RightLinear E where
  μᵣ n e := (μᵣ Φ n e).natTrans.app m
  δᵣ n e := (δᵣ Φ n e).natTrans.app m
  μᵣ_naturality_left f e := congrArg (fun η => η.natTrans.app m) (μᵣ_naturality_left Φ f e)
  μᵣ_naturality_right n _ _ f := congrArg (fun η => η.natTrans.app m) (μᵣ_naturality_right Φ n f)
  μᵣ_associativity n e e' := congrArg (fun η => η.natTrans.app m) (μᵣ_associativity Φ n e e')
  μᵣ_unitality n :=
    congrArg (fun η : Φ.obj n ⊙ᵣ 𝟙_ E ⟶ Φ.obj n => η.natTrans.app m) (μᵣ_unitality Φ n)
  δᵣ_naturality_left f e := congrArg (fun η => η.natTrans.app m) (δᵣ_naturality_left Φ f e)
  δᵣ_naturality_right n _ _ f := congrArg (fun η => η.natTrans.app m) (δᵣ_naturality_right Φ n f)
  δᵣ_associativity n e e' := congrArg (fun η => η.natTrans.app m) (δᵣ_associativity Φ n e e')
  δᵣ_unitality_inv n :=
    congrArg (fun η : Φ.obj n ⟶ Φ.obj n ⊙ᵣ 𝟙_ E => η.natTrans.app m) (δᵣ_unitality_inv Φ n)
  μᵣ_comp_δᵣ n e := congrArg (fun η => η.natTrans.app m) (μᵣ_comp_δᵣ Φ n e)
  δᵣ_comp_μᵣ n e := congrArg (fun η => η.natTrans.app m) (δᵣ_comp_μᵣ Φ n e)

variable {k : Type w} [Field k] [Preadditive M] [Linear k M] [Preadditive L] [Linear k L]
  [Preadditive N] [Linear k N]

/-- Evaluation `(m, n) ↦ Φ n m` is a `D`-balanced functor. -/
def balancedEvaluation (h : TensorCat.IsRightExactBilinear k (Φ ⋙ forget).flip) :
    TensorCat.BalancedFunctor k D M N L where
  functor := (Φ ⋙ forget).flip
  isRightExactBilinear := h
  balancing m d n := balancing Φ m d n
  balancing_naturality {m m' d d' n n'} f g h := by
    change (Φ.obj n).toFunctor.map (f ⊙ᵣₘ g) ≫ (Φ.map h).natTrans.app (m' ⊙ᵣ d') ≫
        (balancing Φ m' d' n').hom =
      (balancing Φ m d n).hom ≫ (Φ.obj (d ⊙ₗ n)).toFunctor.map f ≫
        (Φ.map (g ⊙ₗₘ h)).natTrans.app m'
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def, Functor.map_comp,
      Functor.map_comp, ModuleFunctor.comp_natTrans, NatTrans.comp_app, balancing_naturality_right,
      Category.assoc, balancing_naturality_mid_assoc, balancing_naturality_left_assoc]
  pentagon m d d' n :=
    (congrArg (fun η => η.natTrans.app m) (μₗ_associativity Φ d d' n)).symm
  triangle m n :=
    (congrArg (fun η : 𝟙_ D ⊙ₗ Φ.obj n ⟶ Φ.obj n => η.natTrans.app m) (μₗ_unitality Φ n)).symm

/-- **Evaluation** `(m, n) ↦ Φ n m` is a balanced functor of bimodule categories if `Φ` is a functor
of bimodule categories. -/
def evaluation (h : TensorCat.IsRightExactBilinear k (Φ ⋙ forget).flip)
    (hΦ : ∀ (d : D) (n : N) (e : E),
      Φ.map (TensorCat.BimoduleCategory.middleAssocIso d n e).hom ≫ δₗ Φ d (n ⊙ᵣ e) ≫
          d ⊴ₗ δᵣ Φ n e =
        δᵣ Φ (d ⊙ₗ n) e ≫ δₗ Φ d n ⊵ᵣ e ≫ (bimoduleStructure.middle d (Φ.obj n) e).hom) :
    BimoduleBalancedFunctor k C D E M N L where
  toBalancedFunctor := balancedEvaluation Φ h
  leftLinear n := (Φ.obj n).leftLinear
  rightLinear m := rightLinearEvaluation Φ m
  isBimoduleBalanced := by
    refine ⟨fun c m _ _ g => (Φ.map g).comm c m, fun f n e => (δᵣ Φ n e).natTrans.naturality f,
      fun c m n e => ((δᵣ Φ n e).comm c m).symm, fun c m d n => ((μₗ Φ d n).comm c m).trans
        (Category.assoc _ _ _), fun m d n e => ?_⟩
    have key : μₗ Φ d (n ⊙ᵣ e) ≫ Φ.map (TensorCat.BimoduleCategory.middleAssocIso d n e).inv ≫
        δᵣ Φ (d ⊙ₗ n) e =
      d ⊴ₗ δᵣ Φ n e ≫ (bimoduleStructure.middle d (Φ.obj n) e).inv ≫ μₗ Φ d n ⊵ᵣ e := by
      rw [← cancel_epi (Φ.map (TensorCat.BimoduleCategory.middleAssocIso d n e).hom ≫
        δₗ Φ d (n ⊙ᵣ e))]
      simp only [Category.assoc, δₗ_comp_μₗ_assoc, Iso.map_hom_inv_id_assoc]
      rw [reassoc_of% hΦ d n e, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
        δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    exact (congrArg (fun η => η.natTrans.app m) key).trans
      (congrArg ((δᵣ Φ n e).natTrans.app (m ⊙ᵣ d) ≫ ·) (Category.id_comp _))

end Published3.ModuleFunctorAction
