/-
Invertible module categories are indecomposable.
-/
import Canon.Lemmas.TensorCat.Picard.AlphaEquivalence
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# A braided fusion category acts transitively on an invertible module category

Any two nonzero objects `m` and `m'` of an invertible module category are joined by a nonzero
morphism `m ⟶ b ⊙ m'`: with a nonzero object `n` of the inverse, the nonzero objects `m ⊠ n` and
`m' ⊠ n` of `C` are, and morphisms of products come from morphisms of the first factor.

* `FurtherTheory.exists_actionHom_ne_zero`: the morphism.
-/

noncomputable section

namespace FurtherTheory

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory CategoryTheory.Limits
  MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier]

/-- Any two nonzero objects of a fusion category are joined after tensoring. -/
theorem exists_tensorHom_ne_zero {x y : C.carrier} (hx : ¬ IsZero x) (hy : ¬ IsZero y) :
    ∃ (b : C.carrier) (g : b ⊗ x ⟶ y), g ≠ 0 := by
  obtain ⟨_⟩ := C.rigid
  have : IsFiniteAbelian k C.carrier := C.isFiniteAbelian
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := C.carrier)
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  let ε : (xᘁ : C.carrier) ⊗ x ⟶ 𝟙_ C.carrier := ε_ x (xᘁ : C.carrier)
  have hε : ε ≠ 0 := fun h => hx <| (IsZero.iff_id_eq_zero x).2 <| by
    have hz := ExactPairing.evaluation_coevaluation x (xᘁ : C.carrier)
    rw [show ε_ x (xᘁ : C.carrier) = 0 from h, MonoidalPreadditive.whiskerLeft_zero, comp_zero,
      comp_zero] at hz
    rw [← (λ_ x).inv_hom_id, ← cancel_mono (ρ_ x).inv, Category.assoc, ← hz, comp_zero, zero_comp]
  have : Epi ε := epi_of_nonzero_to_simple hε
  obtain ⟨⟨s, hs⟩⟩ := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k ε
  refine ⟨y ⊗ (xᘁ : C.carrier), (α_ _ _ _).hom ≫ y ◁ ε ≫ (ρ_ y).hom, fun h => hy ?_⟩
  refine (IsZero.iff_id_eq_zero y).2 ?_
  have h' := congrArg (fun f => (ρ_ y).inv ≫ y ◁ s ≫ (α_ y (xᘁ : C.carrier) x).inv ≫ f) h
  simpa [← whiskerLeft_comp_assoc, hs] using h'

variable [BraidedCategory C.carrier] {M N : SemisimpleModuleCat k C}

/-- **An invertible module category is indecomposable**: any two of its nonzero objects are joined
by a nonzero morphism after the action of some object. -/
theorem exists_actionHom_ne_zero (c : Product M N (self C)) {m m' : M.toBimod.carrier}
    (hm : ¬ IsZero m) (hm' : ¬ IsZero m') : ∃ (b : C.carrier) (f : m ⟶ b ⊙ₗ m'), f ≠ 0 := by
  obtain ⟨_⟩ := C.rigid
  have : IsFiniteAbelian k C.carrier := C.isFiniteAbelian
  have : IsFiniteAbelian k M.toBimod.carrier := M.toBimod.isFiniteAbelian
  have : IsFiniteAbelian k N.toBimod.carrier := N.toBimod.isFiniteAbelian
  have : IsSemisimple N.toBimod.carrier := N.isSemisimple
  have : ActionLinear k C.carrier M.toBimod.carrier :=
    actionLinear_of_isRightExactBilinear M.toBimod.leftAction_bilinear
  have hfin : ∀ X Y : N.toBimod.carrier, Module.Finite k (X ⟶ Y) :=
    IsLocallyFinite.finite_hom (k := k)
  have : HasFiniteColimits N.toBimod.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := N.toBimod.carrier)
    infer_instance
  obtain ⟨-, n, hn⟩ := exists_not_isZero_of_product_self c
  obtain ⟨h⟩ := nonempty_internalHom_of_isFiniteAbelian hfin N.toBimod.leftAction_bilinear n n
  obtain ⟨b, g, hg⟩ := exists_tensorHom_ne_zero (C := C) (not_isZero_obj_obj c hm hn)
    (not_isZero_obj_obj c hm' hn)
  let L := Functor.LeftLinear.μₗIso (c.1.functor.functor.flip.obj n) b m
  obtain ⟨x, hx⟩ := (IsRelativeDeligneProduct.bijective_homMap.{w, w, w + 1}
    (IsMultitensor.rigid (k := k)) M.toBimod.rightAction_bilinear
    N.toBimod.leftAction_bilinear c.1.isRelativeDeligneProduct (b ⊙ₗ m) m' h).2 (L.inv ≫ g)
  let x' : b ⊙ₗ m ⟶ h.obj ⊙ₗ m' := x
  let E := InternalHom.actionHomEquiv (ᘁb : C.carrier) b m (h.obj ⊙ₗ m')
  have h0 : E 0 = 0 := (InternalHom.actionHomEquiv_apply _ _ _).trans (by
    rw [ActionLinear.actionHomRight_zero k, comp_zero])
  refine ⟨(ᘁb : C.carrier) ⊗ h.obj, E x' ≫ (αₗ (ᘁb : C.carrier) h.obj m').inv, fun hf => hg ?_⟩
  have hx0 : x = 0 :=
    E.injective (((cancel_mono (αₗ _ _ m').inv).1 (hf.trans zero_comp.symm)).trans h0.symm)
  have hz : c.1.functor.homMap h (0 : b ⊙ₗ m ⟶ m' ⊙ᵣ h.obj) = 0 := by
    obtain ⟨_, -, -⟩ := c.1.functor.isRightExactBilinear.2 n
    have h' : (c.1.functor.functor.map (0 : b ⊙ₗ m ⟶ m' ⊙ᵣ h.obj)).app n = 0 :=
      (c.1.functor.functor.flip.obj n).map_zero _ _
    rw [BalancedFunctor.homMap, h', zero_comp]
  rw [hx0, hz] at hx
  rw [← L.hom_inv_id_assoc g, ← hx, comp_zero]
  rfl

end FurtherTheory

end
