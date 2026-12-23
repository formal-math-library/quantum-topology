/-
The norm of a class of even degree for a smash product with a finite group.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.ComapComp
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Blocks
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Invariant
import Canon.Lemmas.RingTheory.ExtAlgebra.InternalHom

/-!
# Norms of classes

For a smash product `A` of `K` and a finite group `Γ` and a class of `K` of even positive degree
`d`, the product over `Γ` of the conjugated functionals is invariant on the cube complex over
`Γ × Fin d`, so the product of the conjugates is the restriction of a class of `A`.

## Main results

* `GarsideBaxter.FiniteGeneration.SmashData.exists_norm`: the norm.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open Coalgebra (counit)
open Bialgebra (trivialModule trivialModuleEquiv moduleRep tensorObj)
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

/-- The factors of the tensor power for a class of degree `d`. -/
def Slot (Γ : Type u) (d : ℕ) : Type u := Γ × Fin d

namespace Slot

variable {Γ : Type u} {d : ℕ}

instance [Fintype Γ] : Fintype (Slot Γ d) := inferInstanceAs (Fintype (Γ × Fin d))

instance [DecidableEq Γ] : DecidableEq (Slot Γ d) := inferInstanceAs (DecidableEq (Γ × Fin d))

variable [Group Γ]

instance : MulAction Γ (Slot Γ d) where
  smul g s := (g * s.1, s.2)
  one_smul s := Prod.ext (one_mul s.1) rfl
  mul_smul g h s := Prod.ext (mul_assoc g h s.1) rfl

variable [Fintype Γ] [DecidableEq Γ]

/-- For even `d` the translations are even permutations. -/
theorem sign_toPerm (hd : Even d) (γ : Γ) :
    Equiv.Perm.sign (MulAction.toPerm γ : Equiv.Perm (Slot Γ d)) = 1 := by
  refine (Equiv.Perm.sign_prodCongrLeft (β := Γ) (fun _ : Fin d => Equiv.mulLeft γ)).trans ?_
  obtain ⟨e, rfl⟩ := hd
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add, Int.units_mul_self]

/-- The numbering of the factors by blocks. -/
def order {N : ℕ} (e : Fin N ≃ Γ) : Slot Γ d ≃ Fin (d * N) :=
  ((e.symm.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv).trans
    (finCongr (mul_comm N d))

omit [Group Γ] [Fintype Γ] [DecidableEq Γ] in
/-- The factor at a position of a block. -/
theorem order_symm_blockIndex {N : ℕ} (e : Fin N ≃ Γ) (b : Fin N) (r : Fin d) :
    (order e).symm (blockIndex b r) = (e b, r) := by
  refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
  show d * (b : ℕ) + r = (finProdFinEquiv (e.symm (e b), r) : ℕ)
  rw [Equiv.symm_apply_apply, finProdFinEquiv_apply_val, add_comm]

end Slot

variable {k K A Γ : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring A] [HopfAlgebra k A]
  [Group Γ] [Fintype Γ] (D : SmashData k K A Γ)

namespace SmashData

/-- Multiplication by a group element as a map over its action on `K`. -/
def pointTwist (P : Augmented k A) (g : Γ) :
    (P.restrict D.incl).MapOver (D.act g) (P.restrict D.incl) where
  toHom := ModuleCat.ofHom (X := (P.restrict D.incl).obj)
    (Y := (ModuleCat.restrictScalars (ringHomOf (D.act g))).obj (P.restrict D.incl).obj)
    { toFun := fun v => restrictVal P D.incl (D.point g • (show P.obj from v))
      map_add' := fun v w => smul_add (D.point g) (show P.obj from v) (show P.obj from w)
      map_smul' := fun a v => by
        show D.point g • (D.incl a • (show P.obj from v)) =
          D.incl (D.act g a) • (D.point g • (show P.obj from v))
        rw [← mul_smul, D.point_mul_incl, mul_smul] }
  functional_toHom v := by
    refine (P.functional_smul (D.point g) (show P.obj from v)).trans ?_
    rw [(D.isGroupLikeElem_point g).counit_eq_one, one_mul]
    rfl

/-- The regular module with the counit. -/
def regularAugmented : Augmented k A where
  obj := ModuleCat.of A A
  aug := ModuleCat.ofHom (X := ModuleCat.of A A) (Y := trivialModule k A)
    { toFun := fun a => (trivialModuleEquiv k A).symm (counit (R := k) (A := A) a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a b => (trivialModuleEquiv k A).injective (by
        rw [RingHom.id_apply, LinearEquiv.apply_symm_apply, smul_eq_mul, Bialgebra.counit_mul]
        exact ((Bialgebra.trivialModuleEquiv_smul (k := k) a _).trans
          (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm) }
  gen := (1 : A)
  aug_gen := (LinearEquiv.apply_symm_apply _ _).trans Bialgebra.counit_one

/-- The restricted regular module tensored with any module is projective. -/
theorem projective_tensorObj_regularAugmented [FiniteDimensional k A] (G : ModuleCat.{u} K) :
    Projective (tensorObj k ((regularAugmented (k := k) (A := A)).restrict D.incl).obj G) := by
  have hP : Projective (ModuleCat.of A A) := (IsProjective.iff_projective _).1 inferInstance
  have : Projective ((regularAugmented (k := k) (A := A)).restrict D.incl).obj :=
    projective_restrictScalars_of_injective D.incl D.incl_injective (ModuleCat.of A A)
  exact Bialgebra.projective_tensorRightFunctor_obj _ G

variable [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k K] [DecidableEq Γ] (P : Augmented k A)
  {d : ℕ} (f : tower k (P.restrict D.incl).omega (trivialModule k K) d ⟶ trivialModule k K)

/-- The value of a conjugated functional on one block of a family of vectors. -/
def blockValue (p : Slot Γ d → P.obj) (g : Γ) : k :=
  trivialModuleEquiv k K (f (pureOver k (P.restrict D.incl).omega (trivialModule k K) d
    (fun r => (D.pointTwist P g⁻¹).omegaHom
      ((P.restrict D.incl).toOmega (restrictVal P D.incl (p (g, r)))))
    ((trivialModuleEquiv k K).symm 1)))

/-- The functionals of the blocks. -/
def conjugateFunctional {N : ℕ} (e : Fin N ≃ Γ) (b : ℕ) :
    tower k (P.restrict D.incl).omega (trivialModule k K) d ⟶ trivialModule k K :=
  if h : b < N then (D.pointTwist P (e ⟨b, h⟩)⁻¹).pull f else 0

omit [Coalgebra.IsCocomm k A] [DecidableEq Γ] in
/-- The product of the conjugated functionals on a pure tensor. -/
theorem blockFunctional_read_tprod {N : ℕ} (e : Fin N ≃ Γ) (p : Slot Γ d → P.obj) :
    trivialModuleEquiv k K ((P.restrict D.incl).blockFunctional (D.conjugateFunctional P f e) N
      ((P.restrict D.incl).towerRetract (d * N) (positionRead P D.incl (Slot.order e) (d * N) le_rfl
        (PiTensorProduct.tprod k p)))) = ∏ g, D.blockValue P f p g := by
  have hempty : (Finset.univ.filter fun m : Fin (d * N) => d * N ≤ (m : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun m _ => by omega
  rw [positionRead_tprod, hempty, Finset.prod_empty, one_smul,
    (P.restrict D.incl).towerRetract_pureOver, Augmented.blockFunctional_pureOver]
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [conjugateFunctional, dif_pos b.isLt, Augmented.MapOver.pull_pureOver]
  refine congrArg (fun q => trivialModuleEquiv k K (f (pureOver k _ _ d q _))) (funext fun r => ?_)
  show (D.pointTwist P (e b)⁻¹).omegaHom ((P.restrict D.incl).toOmega (restrictVal P D.incl
    (p ((Slot.order e).symm (blockIndex b r))))) = _
  rw [Slot.order_symm_blockIndex]

omit [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k K] [DecidableEq Γ] in
/-- Moving the group-like element into the twist. -/
theorem omegaHom_point_smul (g γ : Γ) (v : P.obj) (hv : P.functional v = 0) :
    (D.pointTwist P g⁻¹).omegaHom
        ((P.restrict D.incl).toOmega (restrictVal P D.incl (D.point γ • v))) =
      (D.pointTwist P (γ⁻¹ * g)⁻¹).omegaHom
        ((P.restrict D.incl).toOmega (restrictVal P D.incl v)) := by
  have hto : ∀ w : P.obj, P.functional w = 0 → (P.restrict D.incl).omegaInclusion
      ((P.restrict D.incl).toOmega (restrictVal P D.incl w)) = restrictVal P D.incl w :=
      fun w hw => by
    rw [Augmented.omegaInclusion_toOmega,
      show (P.restrict D.incl).functional (restrictVal P D.incl w) = 0 from hw, zero_smul, sub_zero]
  have hγ : P.functional (D.point γ • v) = 0 := by
    show P.functional (moduleRep (k := k) P.obj (D.point γ) v) = 0
    rw [P.functional_smul, hv, mul_zero]
  refine Subtype.ext ?_
  show D.point g⁻¹ • (show P.obj from (P.restrict D.incl).omegaInclusion _) =
    D.point (γ⁻¹ * g)⁻¹ • (show P.obj from (P.restrict D.incl).omegaInclusion _)
  rw [hto _ hγ, hto v hv]
  show D.point g⁻¹ • D.point γ • v = D.point (γ⁻¹ * g)⁻¹ • v
  rw [← mul_smul, ← map_mul, mul_inv_rev, inv_inv]

omit [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k K] [DecidableEq Γ] in
/-- The value on a translated block. -/
theorem blockValue_point_smul (γ : Γ) (q : Slot Γ d → P.obj) (hq : ∀ i, P.functional (q i) = 0)
    (g : Γ) :
    D.blockValue P f (fun i => D.point γ • q (γ⁻¹ • i)) g = D.blockValue P f q (γ⁻¹ * g) :=
  congrArg (fun p => trivialModuleEquiv k K (f (pureOver k (P.restrict D.incl).omega
    (trivialModule k K) d p ((trivialModuleEquiv k K).symm 1))))
    (funext fun _ => D.omegaHom_point_smul P g γ _ (hq _))

omit [Coalgebra.IsCocomm k A] in
/-- The product of the conjugated functionals is invariant. -/
theorem blockFunctional_read_invariant {N : ℕ} (e : Fin N ≃ Γ) (γ : Γ)
    (z : ⨂[k] _ : Slot Γ d, P.obj) (hz : ∀ i, killFactor P.functional P.gen i z = 0) :
    trivialModuleEquiv k K ((P.restrict D.incl).blockFunctional (D.conjugateFunctional P f e) N
      ((P.restrict D.incl).towerRetract (d * N) (positionRead P D.incl (Slot.order e) (d * N) le_rfl
        (PiTensorProduct.map (fun _ => moduleRep (k := k) P.obj (D.point γ))
          (permPower k P.obj (Slot Γ d) γ z))))) =
    trivialModuleEquiv k K ((P.restrict D.incl).blockFunctional (D.conjugateFunctional P f e) N
      ((P.restrict D.incl).towerRetract (d * N)
        (positionRead P D.incl (Slot.order e) (d * N) le_rfl z))) := by
  let G : (⨂[k] _ : Slot Γ d, P.obj) →ₗ[k] k := (trivialModuleEquiv k K).toLinearMap ∘ₗ
    ((P.restrict D.incl).blockFunctional (D.conjugateFunctional P f e) N).hom.restrictScalars k ∘ₗ
      (P.restrict D.incl).towerRetract (d * N) ∘ₗ
        positionRead P D.incl (Slot.order e) (d * N) le_rfl
  have key : (G ∘ₗ PiTensorProduct.map (fun _ : Slot Γ d => moduleRep (k := k) P.obj (D.point γ)) ∘ₗ
      permPower k P.obj (Slot Γ d) γ) ∘ₗ fixPrefix P (Slot.order e) (d * N) =
      G ∘ₗ fixPrefix P (Slot.order e) (d * N) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, fixPrefix_tprod,
      permPower_tprod, PiTensorProduct.map_tprod, Fin.is_lt, if_true]
    let q : Slot Γ d → P.obj := fun i => p i - P.functional (p i) • P.gen
    refine (D.blockFunctional_read_tprod P f e _).trans (Eq.trans ?_
      (D.blockFunctional_read_tprod P f e _).symm)
    refine (Finset.prod_congr rfl fun g _ => D.blockValue_point_smul P f γ q (fun i => ?_) g).trans
      (Equiv.prod_comp (Equiv.mulLeft γ⁻¹) (D.blockValue P f q))
    show P.functional (p i - P.functional (p i) • P.gen) = 0
    rw [map_sub, map_smul, P.functional_gen, smul_eq_mul, mul_one, sub_self]
  have := LinearMap.congr_fun key z
  simp only [LinearMap.comp_apply, fixPrefix_eq_self P (Slot.order e) (d * N) fun i _ => hz i]
    at this
  exact this

omit [DecidableEq Γ] in
/-- **The norm.** The product of the conjugates of a class of `K` of even positive degree is the
restriction of a class of `A`. -/
theorem exists_norm [FiniteDimensional k A] (β : EvenClass k K) (hβ : 0 < β.degree) :
    ∃ ψ : EvenClass k A, 0 < ψ.degree ∧ (ψ.comap D.incl).element =
      classEval (fun g => β.comap (D.act g)) (∏ g, MvPolynomial.X g) := by
  classical
  let P : Augmented k A := regularAugmented
  obtain ⟨d, hd, c⟩ := β
  obtain ⟨f, rfl⟩ := (P.restrict D.incl).exists_pushClass
    (D.projective_tensorObj_regularAugmented) c
  let e : Fin (Fintype.card Γ) ≃ Γ := (Fintype.equivFin Γ).symm
  have hpos : 0 < d * Fintype.card Γ := Nat.mul_pos hβ Fintype.card_pos
  obtain ⟨θ, hθ⟩ := D.exists_class_of_invariant P hpos (Slot.order e)
    (Slot.sign_toPerm hd) ((P.restrict D.incl).blockFunctional (D.conjugateFunctional P f e) _)
    (D.blockFunctional_read_invariant P f e)
  refine ⟨⟨d * Fintype.card Γ, hd.mul_right _, θ⟩, hpos, ?_⟩
  show ExtAlgebra.of (d * Fintype.card Γ) (ExtAlgebra.mapToComponent k _ _ _ θ) = _
  rw [hθ, Augmented.of_pushClass_blockFunctional _ _ hd, ← Equiv.prod_comp (e.trans (Equiv.inv Γ))
    (fun g : Γ => (MvPolynomial.X g : MvPolynomial Γ k)), Finset.prod_range]
  have hren : ∀ {J : Type} {J' : Type u} (χ : J → EvenClass k K) (h : Fin (Fintype.card Γ) → J)
      (χ' : J' → EvenClass k K) (h' : Fin (Fintype.card Γ) → J'),
      (∀ b, χ (h b) = χ' (h' b)) → classEval χ (∏ b, MvPolynomial.X (h b)) =
        classEval χ' (∏ b, MvPolynomial.X (h' b)) := fun χ h χ' h' hh => by
    have key : (classEval χ).comp (MvPolynomial.rename h) =
        (classEval χ').comp (MvPolynomial.rename h') := MvPolynomial.algHom_ext fun b => by
      simp [classEval_X, hh]
    simpa using AlgHom.congr_fun key (∏ b, MvPolynomial.X b)
  refine hren _ _ _ _ fun b => congrArg (EvenClass.mk d hd) ?_
  rw [conjugateFunctional, dif_pos b.isLt]
  exact ((D.pointTwist P (e b)⁻¹).comap_pushClass f).symm

end SmashData

end GarsideBaxter.FiniteGeneration

end
