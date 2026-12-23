/-
The Drinfeld centre of the representations of a finite group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CenterFlux
import Canon.Lemmas.TensorCat.Gauging.RegularAlgebra
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor
import Canon.Lemmas.TensorCat.Gauging.SemisimpleExact
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.Functor

/-!
# The centre of the representations of a finite group

Over an algebraically closed field of characteristic zero the Drinfeld centre of the
representations of a finite group `G` is a braided fusion category. It contains the
representations, each with its flips as half-braiding.

A central element `z` of `G` gives a module over the functions on `G` in this centre. The double
braiding of the functions with this module is translation by `z⁻¹`, and the braiding of this
module with the functions descends to the tensor product over the functions only when these are
translated by `z`.

* `FurtherNotions.isTensorFunctor_centerRep k G`: the embedding of the representations in their centre
  is a tensor functor.
* `FurtherNotions.eq_of_braiding_descends`, `FurtherNotions.eq_one_of_inverse_braiding_descends`: when the
  braiding and its inverse descend.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Limits
open scoped MonObj

universe v u

namespace FurtherNotions

section Braided

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- A map out of `M ⊗ A` that does not tell an action `p` on `M` from the multiplication of `A` is
determined by its values on the unit of `A`. -/
theorem comp_unit_eq {A M Z : D} [MonObj A] (p : M ⊗ A ⟶ M) (f : M ⊗ A ⟶ Z)
    (h : p ▷ A ≫ f = (α_ M A A).hom ≫ M ◁ μ[A] ≫ f) :
    p ≫ (ρ_ M).inv ≫ M ◁ η[A] ≫ f = f := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, MonObj.mul_one]
  simp

/-- Let `q : M ⊗ A → P` not tell an action `p` on `M` from the multiplication of `A`. A map out of
`P` that undoes `q` on the unit of `A` carries `q` to `p`. -/
theorem comp_eq_of_unit {A M P : D} [MonObj A] (p : M ⊗ A ⟶ M) (q : M ⊗ A ⟶ P)
    (h : p ▷ A ≫ q = (α_ M A A).hom ≫ M ◁ μ[A] ≫ q) (e : P ⟶ M)
    (he : M ◁ η[A] ≫ q ≫ e = (ρ_ M).hom) : q ≫ e = p := by
  rw [← comp_unit_eq p (q ≫ e) (by rw [reassoc_of% h]), he, Iso.inv_hom_id, Category.comp_id]

/-- Let `a` be an action on `M` of a commutative algebra `A`. If a map `b : M ⊗ A → A ⊗ M` that
exchanges the unit of `A` with `M` descends to the tensor product over `A`, the first factor of the
target being translated by `r'`, then `b` and translation back by `r` followed by `a` is the action
from the right. -/
theorem smul_eq_of_descends [BraidedCategory D] {A M P Q : D} [MonObj A] [IsCommMonObj A]
    (a : A ⊗ M ⟶ M) (ha : η[A] ▷ M ≫ a = (λ_ M).hom)
    (ha' : μ[A] ▷ M ≫ a = (α_ A A M).hom ≫ A ◁ a ≫ a) {r r' : A ⟶ A} [IsMonHom r]
    (hr : r' ≫ r = 𝟙 A) (p : M ⊗ A ⟶ P) (q : A ⊗ M ⟶ Q)
    (hp : ((β_ A M).inv ≫ a) ▷ A ≫ p = (α_ M A A).hom ≫ M ◁ μ[A] ≫ p)
    (w : ((β_ A A).inv ≫ r' ▷ A ≫ μ[A]) ▷ M ≫ q = ((α_ A A M).hom ≫ A ◁ a) ≫ q)
    (hq : IsColimit (Cofork.ofπ q w)) (c : P ⟶ Q) (b : M ⊗ A ⟶ A ⊗ M)
    (hb : (ρ_ M).inv ≫ M ◁ η[A] ≫ b = (λ_ M).inv ≫ η[A] ▷ M) (hc : p ≫ c = b ≫ q) :
    b ≫ r ▷ M ≫ a = (β_ A M).inv ≫ a := by
  have hh : ((β_ A A).inv ≫ r' ▷ A ≫ μ[A]) ▷ M ≫ r ▷ M ≫ a =
      ((α_ A A M).hom ≫ A ◁ a) ≫ r ▷ M ≫ a := by
    have h1 : (β_ A A).inv ≫ r' ▷ A ≫ μ[A] ≫ r = r ▷ A ≫ μ[A] := by
      rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc,
        ← comp_whiskerRight_assoc, hr, id_whiskerRight, Category.id_comp,
        ← BraidedCategory.braiding_inv_naturality_left_assoc, IsCommMonObj.mul_comm']
    rw [← comp_whiskerRight_assoc, Category.assoc, Category.assoc, h1, comp_whiskerRight_assoc,
      ha', associator_naturality_left_assoc, Category.assoc, ← whisker_exchange_assoc]
  obtain ⟨e, he⟩ : ∃ e : Q ⟶ M, q ≫ e = r ▷ M ≫ a :=
    ⟨Cofork.IsColimit.desc hq _ hh, Cofork.IsColimit.π_desc' hq _ hh⟩
  have hf : p ≫ c ≫ e = b ≫ r ▷ M ≫ a := by rw [reassoc_of% hc, he]
  have key := comp_unit_eq ((β_ A M).inv ≫ a) (p ≫ c ≫ e) (by rw [reassoc_of% hp])
  rw [hf, reassoc_of% hb, ← comp_whiskerRight_assoc, IsMonHom.one_hom, ha, Iso.inv_hom_id,
    Category.comp_id] at key
  exact key.symm

end Braided

section Fusion

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] (G : Type v) [Group G] [Finite G]

/-- The centre of the representations is a fusion category. -/
theorem isFusion_centerRep : IsFusion k (DrinfeldCenter (Rep.FinDim k G)) :=
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have := Equivariant.isFusion_repFinDim k G
  DrinfeldCenter.isFusion_of_isFusion_of_charZero k

/-- The embedding of the representations in their centre is a tensor functor. -/
theorem isTensorFunctor_centerRep :
    IsTensorFunctor k (DrinfeldCenter.ofBraided (Rep.FinDim k G)) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have := Equivariant.isFusion_repFinDim k G
  have := isFusion_centerRep k G
  have : (DrinfeldCenter.ofBraided (Rep.FinDim k G)).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have h := Gauging.exact_of_isSemisimple k (DrinfeldCenter.ofBraided (Rep.FinDim k G))
  exact ⟨this, ⟨fun _ _ => rfl⟩, ⟨fun h => congrArg Center.Hom.f h⟩, h.1, h.2⟩

/-- The centre of the representations, being fusion, is idempotent complete. -/
instance isIdempotentComplete_centerRep :
    IsIdempotentComplete (DrinfeldCenter (Rep.FinDim k G)) := by
  have := isFusion_centerRep k G
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := DrinfeldCenter (Rep.FinDim k G))
  exact Idempotents.isIdempotentComplete_of_abelian _

end Fusion

section Flux

variable (k : Type v) [Field k] {G : Type v} [Group G] [Finite G]

variable (G) in
/-- The functions on `G` in the centre of the representations. -/
abbrev centerFunctions : Center (Rep.FinDim k G) :=
  (CenterFlux.algebra (k := k) (G := G)).X

instance : IsCommMonObj (centerFunctions k G) :=
  letI := CenterFlux.braidedOfBraided k G
  Functor.isCommMonObj_obj (F := Center.ofBraided (Rep.FinDim k G))
    (M := (Rep.FinDim.regularAlgebraMon k G).X)

/-- Right translation by `g` on the functions on `G` in the centre of the representations. -/
def centerTranslation (g : G) : centerFunctions k G ⟶ centerFunctions k G :=
  ((Center.ofBraided (Rep.FinDim k G)).mapMon.map
    (Rep.FinDim.regularAlgebraTranslation k G g)).hom

instance (g : G) : IsMonHom (centerTranslation k g) :=
  ((Center.ofBraided (Rep.FinDim k G)).mapMon.map
    (Rep.FinDim.regularAlgebraTranslation k G g)).isMonHom_hom

/-- The translations multiply as the elements of the group. -/
theorem centerTranslation_comp (g h : G) :
    centerTranslation k g ≫ centerTranslation k h = centerTranslation k (h * g) :=
  congrArg Mon.Hom.hom (((Center.ofBraided (Rep.FinDim k G)).mapMon.map_comp _ _).symm.trans
    (congrArg _ (Rep.FinDim.regularAlgebraTranslation_comp k G g h)))

/-- Translation by the unit element is the identity. -/
theorem centerTranslation_one : centerTranslation k (1 : G) = 𝟙 _ :=
  congrArg Mon.Hom.hom ((congrArg _ (Rep.FinDim.regularAlgebraTranslation_one k G)).trans
    ((Center.ofBraided (Rep.FinDim k G)).mapMon.map_id _))

variable {k} in
/-- A map out of the tensor product of `M` with the functions that does not tell an action `p` on
`M` from the multiplication of functions takes the same value at `v` and at the tensor product of
`p v` with the constant function one. -/
theorem apply_smul_one {M P : Center (Rep.FinDim k G)} (p : M ⊗ centerFunctions k G ⟶ M)
    (f : M ⊗ centerFunctions k G ⟶ P)
    (h : p ▷ centerFunctions k G ≫ f = (α_ M _ _).hom ≫ M ◁ μ[centerFunctions k G] ≫ f)
    (v : (M ⊗ centerFunctions k G).1.obj) :
    f.f.hom.hom.toLinearMap (p.f.hom.hom.toLinearMap v ⊗ₜ[k] (1 : G → k)) =
      f.f.hom.hom.toLinearMap v := by
  have e := congrArg Center.Hom.f (comp_unit_eq p f h)
  rw [Center.comp_f, Center.comp_f, Center.comp_f, Center.rightUnitor_inv_f,
    Center.whiskerLeft_f] at e
  exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
    (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom e))) v

variable (z : G) (hz : ∀ h : G, z * h = h * z)

/-- The functions act on the module given by `z` from the right, through the inverse of their
braiding with it, by multiplication. -/
theorem fluxModule_right_smul_apply (a b : G → k) (c : k) :
    ((β_ (centerFunctions k G) (CenterFlux.fluxModule z hz).X).inv ≫
      γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]).f.hom.hom.toLinearMap
        ((b ⊗ₜ[k] c) ⊗ₜ[k] a) = (a * b : G → k) ⊗ₜ[k] c := by
  have e := congrArg Center.Hom.f
    ((β_ (centerFunctions k G) (CenterFlux.fluxModule z hz).X).hom_inv_id_assoc
      γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X])
  rw [Center.comp_f] at e
  exact (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
    (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom e)))
      (a ⊗ₜ[k] (b ⊗ₜ[k] c))).trans (CenterFlux.fluxModule_smul_apply z hz a b c)

/-- The functions act on the module given by `z` from the right, through its braiding with them, by
multiplication with translated functions. -/
theorem fluxModule_braiding_smul_apply (a b : G → k) (c : k) :
    ((β_ (CenterFlux.fluxModule z hz).X (centerFunctions k G)).hom ≫
      γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]).f.hom.hom.toLinearMap
        ((b ⊗ₜ[k] c) ⊗ₜ[k] a) = ((fun x => a (x * z⁻¹)) * b : G → k) ⊗ₜ[k] c := by
  rw [Center.comp_f]
  exact (CenterFlux.fluxModule_smul_apply z hz
    (TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G) z
      ((show k from c) • (show G → k from a))) b 1).trans
        (CenterFlux.leftRegular_central_tmul z hz _ _ _)

/-- On the module given by `z` the double braiding of the functions on `G` followed by the action
is the action of the functions translated by `z⁻¹`. -/
theorem fluxModule_doubleBraiding :
    (β_ (centerFunctions k G) (CenterFlux.fluxModule z hz).X).hom ≫
        (β_ (CenterFlux.fluxModule z hz).X (centerFunctions k G)).hom ≫
          γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X] =
      centerTranslation k z⁻¹ ▷ (CenterFlux.fluxModule z hz).X ≫
        γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X] := by
  refine Center.ext _ _ ?_
  rw [Center.comp_f, Center.comp_f, Center.comp_f]
  refine ObjectProperty.hom_ext _ ?_
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun a x => ?_))
  induction x using TensorProduct.induction_on with
  | zero => exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans ((map_zero _).trans
      ((congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)).symm)
  | tmul b c =>
    refine Eq.trans (b := ((LinearMap.funLeft k k (· * z⁻¹) (show G → k from a) *
        (show G → k from b) : G → k) ⊗ₜ[k] (show k from c))) ?_
      (CenterFlux.fluxModule_smul_apply z hz _ _ _).symm
    refine (CenterFlux.fluxModule_smul_apply z hz
      (TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G) z
        ((show k from c) • (show G → k from a))) b 1).trans ?_
    exact CenterFlux.leftRegular_central_tmul z hz _ _ _
  | add p q hp hq => exact (congrArg _ (TensorProduct.tmul_add a p q)).trans ((map_add _ _ _).trans
      (((congrArg₂ (· + ·) hp hq).trans (map_add _ _ _).symm).trans
        (congrArg _ (TensorProduct.tmul_add a p q).symm)))

/-- Different translations of the functions act differently on the module given by `z`. -/
theorem centerTranslation_smul_injective {g h : G}
    (e : centerTranslation k g ▷ (CenterFlux.fluxModule z hz).X ≫
        γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X] =
      centerTranslation k h ▷ (CenterFlux.fluxModule z hz).X ≫
        γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]) : g = h := by
  classical
  have e' := congrArg Center.Hom.f e
  rw [Center.comp_f, Center.comp_f] at e'
  let δ : G → k := Pi.single 1 1
  have he := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
    (congrArg Rep.Hom.hom (congrArg InducedCategory.Hom.hom e')))
    (δ ⊗ₜ[k] ((1 : G → k) ⊗ₜ[k] (1 : k)))
  replace he :=
    (CenterFlux.fluxModule_smul_apply z hz (LinearMap.funLeft k k (· * g) δ) 1 1).symm.trans
      (he.trans (CenterFlux.fluxModule_smul_apply z hz (LinearMap.funLeft k k (· * h) δ) 1 1))
  have he' := congrFun (congrArg (TensorProduct.rid k (G → k)) he) g⁻¹
  simp [δ, LinearMap.funLeft_apply, Pi.single_apply] at he'
  exact inv_mul_eq_one.1 he'

variable {P Q : Center (Rep.FinDim k G)}
  (p : (CenterFlux.fluxModule z hz).X ⊗ centerFunctions k G ⟶ P)
  (q : centerFunctions k G ⊗ (CenterFlux.fluxModule z hz).X ⟶ Q) (s : G)
  (hp : ((β_ (centerFunctions k G) (CenterFlux.fluxModule z hz).X).inv ≫
        γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]) ▷ centerFunctions k G ≫ p =
      (α_ _ _ _).hom ≫ (CenterFlux.fluxModule z hz).X ◁ μ[centerFunctions k G] ≫ p)
  (w : ((β_ (centerFunctions k G) (centerFunctions k G)).inv ≫
        centerTranslation k s⁻¹ ▷ centerFunctions k G ≫ μ[centerFunctions k G]) ▷ _ ≫ q =
      ((α_ _ _ _).hom ≫
        centerFunctions k G ◁ γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]) ≫ q)
  (hq : IsColimit (Cofork.ofπ q w)) (c : P ⟶ Q)

include hp hq

/-- The braiding of the module given by `z` with the functions descends to the tensor product over
the functions, those in the target being translated by `s`, only for `s = z`. -/
theorem eq_of_braiding_descends (hc : p ≫ c = (β_ _ _).hom ≫ q) : s = z := by
  have e := smul_eq_of_descends γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]
    (ModObj.one_smul_self _ _) (ModObj.mul_smul_self _ _) (r := centerTranslation k s)
    (by rw [centerTranslation_comp, mul_inv_cancel, centerTranslation_one]) p q hp w hq c
    (β_ _ _).hom (by rw [BraidedCategory.braiding_naturality_right, rightUnitor_inv_braiding_assoc])
    hc
  rw [Iso.eq_inv_comp, ← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, fluxModule_doubleBraiding,
    ← comp_whiskerRight_assoc, centerTranslation_comp] at e
  have := centerTranslation_smul_injective k z hz (g := z⁻¹ * s) (h := 1)
    (e.trans (by rw [centerTranslation_one, id_whiskerRight, Category.id_comp]))
  exact (inv_mul_eq_one.1 this).symm

/-- The inverse braiding of the functions with the module given by `z` descends to the tensor
product over the functions, those in the target being translated by `s`, only for `s = 1`. -/
theorem eq_one_of_inverse_braiding_descends (hc : p ≫ c = (β_ _ _).inv ≫ q) : s = 1 := by
  have e := smul_eq_of_descends γ[centerFunctions k G, (CenterFlux.fluxModule z hz).X]
    (ModObj.one_smul_self _ _) (ModObj.mul_smul_self _ _) (r := centerTranslation k s)
    (by rw [centerTranslation_comp, mul_inv_cancel, centerTranslation_one]) p q hp w hq c
    (β_ _ _).inv (by
      rw [BraidedCategory.braiding_inv_naturality_right, ← leftUnitor_inv_braiding_assoc,
        Iso.hom_inv_id_assoc]) hc
  exact centerTranslation_smul_injective k z hz (((cancel_epi _).1 e).trans
    (by rw [centerTranslation_one, id_whiskerRight, Category.id_comp]))

end Flux

end FurtherNotions

end
