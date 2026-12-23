import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.EquivariantNerve

/-!
# Homotopy fixed points of a trivial action

The nerve of a discrete group is the quotient of its universal space.  So the homotopy fixed points
of a trivial action of the group are the maps out of the nerve.

## Main definitions

* `HigherCat.nerveToFixedPoints`: the map from the maps out of the nerve to the homotopy fixed
  points.

## Main statements

* `HigherCat.isIso_nerveToFixedPoints`: it is an isomorphism.
* `HigherCat.nerveToFixedPoints_forget`: the underlying point is the value at the vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable {Γ : Type u} [Group Γ]

/-- The map from the universal space of a discrete group to its nerve. -/
abbrev universalSpaceQuotient (Γ : Type u) [Group Γ] :
    universalSpace (discreteSSet Γ) ⟶ nerve (SingleObj Γ) :=
  universalSpaceToNerve (MonoidHom.id Γ)

/-- Translates of a simplex have the same image in the nerve. -/
theorem universalSpaceQuotient_smulApp {c : SimplexCategoryᵒᵖ} (g : (discreteSSet Γ).obj c)
    (p : (universalSpace (discreteSSet Γ)).obj c) :
    (universalSpaceQuotient Γ).app c (smulApp (discreteSSet Γ) _ g p) =
      (universalSpaceQuotient Γ).app c p :=
  letI := Mod.scalarRestriction (toUnit (discreteSSet Γ)) (nerve (SingleObj Γ))
  (isModHom_iff_smulApp _ _ _ _).1 (isModHom_universalSpaceToNerve (MonoidHom.id Γ)) c g p

variable {Y : SSet.{u}} [ModObj (discreteSSet Γ) Y]

/-- The homotopy fixed points of a trivial action that a map out of the nerve gives. -/
def nerveToFixedPoints (hY : ∀ (c : SimplexCategoryᵒᵖ) (g : (discreteSSet Γ).obj c) (y : Y.obj c),
      smulApp (discreteSSet Γ) Y g y = y) :
    (ihom (nerve (SingleObj Γ))).obj Y ⟶ homotopyFixedPoints (discreteSSet Γ) Y :=
  SSet.Subcomplex.lift (ihomPrecomp (universalSpaceQuotient Γ) Y) (by
    rintro n _ ⟨a, rfl⟩ c b g p
    exact (congrArg (a.app c b) (universalSpaceQuotient_smulApp g p)).trans (hY c g _).symm)

/-- Every simplex of the nerve comes from the universal space. -/
theorem universalSpaceQuotient_surjective (c : SimplexCategoryᵒᵖ) :
    Function.Surjective ((universalSpaceQuotient Γ).app c) := by
  intro x
  let x' : Fin (c.unop.len + 1) ⥤ SingleObj Γ := x
  let a (i : Fin (c.unop.len + 1)) : Γ := x'.map (homOfLE (Fin.zero_le i))
  refine ⟨fun i => discreteSSet.ofPoint c (a i)⁻¹, ?_⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : a j = (x'.map f : Γ) * a i := x'.map_comp (homOfLE (Fin.zero_le i)) f
  change ((a j)⁻¹)⁻¹ * (a i)⁻¹ = (x'.map f : Γ)
  rw [inv_inv, h, mul_inv_cancel_right]

/-- Simplices of the universal space with the same image in the nerve are translates. -/
theorem exists_smulApp_eq_of_quotient_eq {c : SimplexCategoryᵒᵖ}
    {p q : (universalSpace (discreteSSet Γ)).obj c}
    (h : (universalSpaceQuotient Γ).app c p = (universalSpaceQuotient Γ).app c q) :
    ∃ g : (discreteSSet Γ).obj c, smulApp (discreteSSet Γ) _ g p = q := by
  let a (i : Fin (c.unop.len + 1)) : Γ := discreteSSet.toPoint (p i)
  let b (i : Fin (c.unop.len + 1)) : Γ := discreteSSet.toPoint (q i)
  refine ⟨discreteSSet.ofPoint c (b 0 * (a 0)⁻¹), funext fun i => ?_⟩
  have e : (a i)⁻¹ * a 0 = (b i)⁻¹ * b 0 := by
    have := CategoryTheory.Functor.congr_hom h (homOfLE (Fin.zero_le i))
    exact this.trans ((Category.id_comp _).trans (Category.comp_id _))
  change b 0 * (a 0)⁻¹ * a i = b i
  rw [← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, e, mul_inv_cancel_right]

/-- **The homotopy fixed points of a trivial action are the maps out of the nerve.** -/
theorem isIso_nerveToFixedPoints (hY : ∀ (c : SimplexCategoryᵒᵖ) (g : (discreteSSet Γ).obj c)
    (y : Y.obj c), smulApp (discreteSSet Γ) Y g y = y) : IsIso (nerveToFixedPoints hY) := by
  have h (n : SimplexCategoryᵒᵖ) : Function.Bijective ((nerveToFixedPoints hY).app n) := by
    constructor
    · intro a b e
      refine Functor.HomObj.ext (funext fun c => funext fun θ => ConcreteCategory.hom_ext _ _
        fun x => ?_)
      obtain ⟨p, rfl⟩ := universalSpaceQuotient_surjective c x
      exact congrArg (fun k : (homotopyFixedPoints (discreteSSet Γ) Y).obj n => k.1.app c θ p) e
    · rintro ⟨a, ha⟩
      let s (c : SimplexCategoryᵒᵖ) :=
        Function.surjInv (universalSpaceQuotient_surjective (Γ := Γ) c)
      have hs {c : SimplexCategoryᵒᵖ} (θ : n ⟶ c) (p : (universalSpace (discreteSSet Γ)).obj c) :
          a.app c θ (s c ((universalSpaceQuotient Γ).app c p)) = a.app c θ p := by
        obtain ⟨g, hg⟩ := exists_smulApp_eq_of_quotient_eq
          (Function.surjInv_eq (universalSpaceQuotient_surjective c)
            ((universalSpaceQuotient Γ).app c p)).symm
        exact (congrArg (a.app c θ) hg.symm).trans ((ha c θ g p).trans (hY c g _))
      refine ⟨{ app := fun c θ => ↾fun x => a.app c θ (s c x), naturality := ?_ }, ?_⟩
      · intro c d φ θ
        ext x
        obtain ⟨p, rfl⟩ := universalSpaceQuotient_surjective c x
        refine (congrArg (fun z => a.app d (θ ≫ φ) (s d z))
          ((universalSpaceQuotient Γ).naturality_apply φ p).symm).trans ?_
        refine (hs _ _).trans ((congrArg (fun k => k p) (a.naturality φ θ)).trans ?_)
        exact (congrArg (Y.map φ) (hs θ p)).symm
      · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ =>
          ConcreteCategory.hom_ext _ _ fun p => ?_))
        exact hs θ p
  have (n : SimplexCategoryᵒᵖ) : IsIso ((nerveToFixedPoints hY).app n) :=
    (isIso_iff_bijective _).2 (h n)
  exact NatIso.isIso_of_isIso_app _

/-- **The underlying point of a homotopy fixed point of a trivial action is the value at the vertex
of the nerve.** -/
theorem nerveToFixedPoints_forget (hY : ∀ (c : SimplexCategoryᵒᵖ) (g : (discreteSSet Γ).obj c)
    (y : Y.obj c), smulApp (discreteSSet Γ) Y g y = y) (v : (nerve (SingleObj Γ)) _⦋0⦌) :
    nerveToFixedPoints hY ≫ homotopyFixedPoints.forget (discreteSSet Γ) Y =
      ihomEvalAt (nerve (SingleObj Γ)) Y v := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_)
  have h : (universalSpaceQuotient Γ).app n (fun _ => oneApp (discreteSSet Γ) n) =
      (nerve (SingleObj Γ)).map (n.unop.const ⦋0⦌ 0).op v := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (inv_mul_cancel (1 : Γ)).trans (v.map_id 0).symm
  exact (homotopyFixedPoints.forget_app_apply _ _ n ((nerveToFixedPoints hY).app n a)).trans
    (congrArg (a.app n (𝟙 n)) h)

end HigherCat
