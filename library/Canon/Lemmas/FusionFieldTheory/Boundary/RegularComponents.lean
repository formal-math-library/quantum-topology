/-
The value at a generator of a half of the regular boundary, read from its adjoint.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularInvariants
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint

/-!
# The components of a half of the regular boundary

Let a half `u` into the regular boundary of `Vec_G^ω ⊠ (Vec_G^ω)ᵐᵒᵖ` have a left adjoint whose
value at the unit is a generator moved by one line, and let in each second degree exactly one
pair of lines fix the generator. Then `u` at the generator receives one pair in each second
degree, once, so it is the sum of these pairs.

* `FusionFieldTheory.Boundary.exists_components_of_adjunction`: the pairs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite

open scoped MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} {u : c ⟶ vectRegular E} {L : vectRegular E ⟶ c}

set_option backward.isDefEq.respectTransparency false in
/-- The left adjoint of a half identifies the maps from a pair of lines to the value at an object
with those from the value at the unit moved by the pair. -/
theorem exists_linearEquiv_of_adjunction (adj : Bicategory.Adjunction L u) (o : c.carrier)
    {y : c.carrier} (eL : L.toFunctor.obj (𝟙_ E.carrier) ≅ y) (e : E.carrier) :
    Nonempty ((e ⟶ (show E.carrier from u.toFunctor.obj o)) ≃ₗ[k] (y ⊙ᵣ e ⟶ o)) := by
  let F : E.carrier ⥤ c.carrier := L.toFunctor
  let U : c.carrier ⥤ E.carrier := u.toFunctor
  let _ : F.RightLinear E.carrier := L.rightLinear
  have : F.Additive := L.isRightExactLinear.1
  have : F.Linear k := L.isRightExactLinear.2.1
  let A : F ⊣ U :=
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle_components := adjunction_left_triangle_app adj
      right_triangle_components := adjunction_right_triangle_app adj }
  let i : y ⊙ᵣ e ≅ F.obj e :=
    (MonoidalRightAction.actionRight c.carrier e).mapIso eL.symm ≪≫
      Functor.RightLinear.μᵣIso F (𝟙_ E.carrier) e ≪≫ F.mapIso (λ_ e)
  exact ⟨{ toFun := fun x => i.hom ≫ (A.homEquiv e o).symm x
           invFun := fun x => A.homEquiv e o (i.inv ≫ x)
           map_add' := fun x x' => by
             rw [A.homEquiv_counit, A.homEquiv_counit, A.homEquiv_counit, F.map_add,
               Preadditive.add_comp, Preadditive.comp_add]
           map_smul' := fun r x => by
             rw [A.homEquiv_counit, A.homEquiv_counit, F.map_smul, Linear.smul_comp,
               Linear.comp_smul, RingHom.id_apply]
           left_inv := fun x => by simp
           right_inv := fun x => by simp }⟩

/-- **The components.** A half with left adjoint one moved generator receives, at the generator,
one pair of lines in each second degree, once. -/
theorem exists_components_of_adjunction (adj : Bicategory.Adjunction L u) {o : c.carrier} (x : G)
    (eL : L.toFunctor.obj (𝟙_ E.carrier) ≅
      o ⊙ᵣ P.functor.obj (single k ω x, mop (single k ω 1)))
    (hne : 𝟙 o ≠ 0) (ho : ∀ e : o ⟶ o, ∃ r : k, e = r • 𝟙 o)
    (hc : ∀ b, ∃ a, Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o) ∧
      ∀ a', a' ≠ a → ∀ e : o ⊙ᵣ P.functor.obj (single k ω a', mop (single k ω b)) ⟶ o, e = 0) :
    ∃ (a : G → G) (ι : ∀ b, P.functor.obj (single k ω (a b), mop (single k ω b)) ⟶
        (show E.carrier from u.toFunctor.obj o)),
      (∀ b, ι b ≠ 0) ∧ (∀ a' b, a' ≠ a b → ∀ f : P.functor.obj (single k ω a', mop (single k ω b)) ⟶
        (show E.carrier from u.toFunctor.obj o), f = 0) ∧
      ∀ b (f : P.functor.obj (single k ω (a b), mop (single k ω b)) ⟶
        (show E.carrier from u.toFunctor.obj o)), ∃ r : k, f = r • ι b := by
  choose a ha ha' using hc
  have hmove : ∀ a' b, Nonempty ((o ⊙ᵣ P.functor.obj (single k ω x, mop (single k ω 1))) ⊙ᵣ
      P.functor.obj (single k ω a', mop (single k ω b)) ≅
        o ⊙ᵣ P.functor.obj (single k ω (x * a'), mop (single k ω b))) := fun a' b => by
    obtain ⟨lx⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) x a'
    exact ⟨(MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier o).mapIso (Functor.Monoidal.μIso P.functor _ _ ≪≫
        P.functor.mapIso (lx.prod ((ρ_ _).mop)))⟩
  have key : ∀ a' b, Nonempty ((P.functor.obj (single k ω a', mop (single k ω b)) ⟶
      (show E.carrier from u.toFunctor.obj o)) ≃ₗ[k]
        (o ⊙ᵣ P.functor.obj (single k ω (x * a'), mop (single k ω b)) ⟶ o)) := fun a' b => by
    obtain ⟨ε⟩ := exists_linearEquiv_of_adjunction adj o eL
      (P.functor.obj (single k ω a', mop (single k ω b)))
    obtain ⟨i⟩ := hmove a' b
    exact ⟨ε.trans (Linear.homCongr k i (Iso.refl o))⟩
  let ε a' b := (key a' b).some
  let j (b : G) : o ⊙ᵣ P.functor.obj (single k ω (x * (x⁻¹ * a b)), mop (single k ω b)) ≅ o :=
    eqToIso (by rw [mul_inv_cancel_left]) ≪≫ (ha b).some
  refine ⟨fun b => x⁻¹ * a b, fun b => (ε _ b).symm (j b).hom,
    fun b h0 => hne ?_, fun a' b hne f => ?_, fun b f => ?_⟩
  · rw [← (j b).inv_hom_id, show (j b).hom = 0 from
      ((ε _ b).apply_symm_apply _).symm.trans ((congrArg (ε _ b) h0).trans (map_zero (ε _ b))),
      comp_zero]
  · refine (ε a' b).injective ((ha' b (x * a') (fun h => hne ?_) _).trans (map_zero _).symm)
    show a' = x⁻¹ * a b
    rw [← h, inv_mul_cancel_left]
  · obtain ⟨r, hr⟩ := ho ((j b).inv ≫ ε _ b f)
    refine ⟨r, (ε _ b).injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, ← cancel_epi (j b).inv, hr, Linear.comp_smul,
      Iso.inv_hom_id]

end FusionFieldTheory.Boundary
