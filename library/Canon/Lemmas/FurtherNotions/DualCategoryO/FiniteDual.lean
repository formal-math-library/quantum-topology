/-
The module of finite linear forms on a module over the Borel algebra.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.GradedDual
import Canon.Lemmas.QuantumAffine.TensorRestriction

/-!
# The module of finite forms

The linear forms on a module over the Borel algebra that vanish on all but finitely many weight
spaces are stable under the transposed action, so every anti-homomorphism of the Borel algebra makes
them a module.  For the inverse of the antipode this is the graded dual; for the antipode it is a
module whose graded dual is the given one.

## Main definitions

* `FurtherNotions.GradedDual.finiteDual σ M`: the module of finite forms.

## Main statements

* `FurtherNotions.GradedDual.exists_isGradedDual`: every diagonalisable module has a graded dual.
* `FurtherNotions.GradedDual.exists_isGradedDual_eq`: every module of category `O` is a graded dual.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open scoped ModuleCat

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The linear forms that vanish on all but finitely many weight spaces. -/
noncomputable def finiteForms (M : ModuleCat.{0} (borel C q)) : Submodule ℂ (Dual ℂ M) where
  carrier := {l | {ω : I → ℂˣ | ∃ v ∈ QuantumAffine.Borel.weightSpace C q M ω, l v ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := fun {l l'} h h' => (h.union h').subset fun ω ⟨v, hv, hne⟩ => by
    by_contra h0
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at h0
    exact hne (by rw [LinearMap.add_apply, h0.1 v hv, h0.2 v hv, add_zero])
  smul_mem' := fun c l h => h.subset fun ω ⟨v, hv, hne⟩ =>
    ⟨v, hv, fun h0 => hne (by rw [LinearMap.smul_apply, h0, smul_zero])⟩

/-- A generator moves all weight spaces by one weight. -/
theorem exists_shift (y : GenName C) : ∃ χ : I → ℂˣ, ∀ (M : ModuleCat.{0} (borel C q))
    (ω : I → ℂˣ), ∀ v ∈ QuantumAffine.Borel.weightSpace C q M ω,
      generatorMap C q y • v ∈ QuantumAffine.Borel.weightSpace C q M (ω * χ) := by
  have key : ∀ (b : borel C q) (χ : I → ℂˣ),
      (∀ i, toLoop C q (QuantumAffine.k C q 1 i) * b =
        (χ i : ℂ) • ((b : QuantumLoop C q) * toLoop C q (QuantumAffine.k C q 1 i))) →
      ∀ (M : ModuleCat.{0} (borel C q)) (ω : I → ℂˣ),
        ∀ v ∈ QuantumAffine.Borel.weightSpace C q M ω,
          b • v ∈ QuantumAffine.Borel.weightSpace C q M (ω * χ) := fun b χ h M ω v hv => by
    simpa using act_apply_mem_weightSpace b.2 h hv
  rcases y with ⟨s, i⟩ | i | p
  · refine ⟨1, key _ 1 fun j => ?_⟩
    rw [Pi.one_apply, Units.val_one, one_smul]
    exact ((commute_k_of_commute (k_mul_k_comm i j) s).symm.map (toLoop C q)).eq
  · exact ⟨_, key _ _ fun j => toLoop_k_mul_x 1 j i 0⟩
  · exact ⟨fun i => qPow C q i ^ (-C.toWeight (pathSum p.1.1 p.1.2) i),
      key _ _ fun i => (map_mul _ _ _).symm.trans ((congrArg (toLoop C q)
        (QuantumAffine.k_mul_eZero p.1.1 p.1.2 i)).trans (by rw [map_smul, map_mul]; rfl))⟩

/-- The action transposes finite forms to finite forms. -/
theorem comp_smul_mem_finiteForms {M : ModuleCat.{0} (borel C q)} (b : borel C q) :
    ∀ l ∈ finiteForms C q M, (Algebra.lsmul ℂ ℂ M b).dualMap l ∈ finiteForms C q M := by
  obtain ⟨x, rfl⟩ := generatorHom_surjective C q b
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro l hl
    convert (finiteForms C q M).smul_mem r hl using 1
    exact LinearMap.ext fun v => by simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    intro l hl
    convert (finiteForms C q M).add_mem (hx l hl) (hy l hl) using 1
    exact LinearMap.ext fun v => by simp
  | mul x y hx hy =>
    intro l hl
    convert hy _ (hx l hl) using 1
    exact LinearMap.ext fun v => by simp
  | grade1 y =>
    intro l hl
    obtain ⟨χ, hχ⟩ := exists_shift (q := q) y
    rw [generatorHom, FreeAlgebra.lift_ι_apply]
    exact (Set.Finite.preimage (f := (· * χ)) (mul_left_injective χ).injOn hl).subset
      fun ω ⟨v, hv, hne⟩ => ⟨_, hχ M ω v hv, hne⟩

/-- The action on the finite forms through an anti-homomorphism `σ`: `x l` is `l ∘ σ(x)`. -/
noncomputable def finiteRep (σ : borel C q →ₐ[ℂ] (borel C q)ᵐᵒᵖ) (M : ModuleCat.{0} (borel C q)) :
    borel C q →ₐ[ℂ] End ℂ (finiteForms C q M) :=
  AlgHom.ofLinearMap
    { toFun := fun b => (Algebra.lsmul ℂ ℂ M (unop (σ b))).dualMap.restrict
        (comp_smul_mem_finiteForms (unop (σ b)))
      map_add' := fun a b => LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun m => by simp)
      map_smul' := fun c b => LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun m => by simp) }
    (LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun m => by simp))
    fun a b => LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun m => by simp)

section antipode

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Every diagonalisable module has a graded dual.** -/
theorem exists_isGradedDual (V : ModuleCat.{0} (borel C q))
    (htop : (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤) :
    ∃ D : ModuleCat.{0} (borel C q), IsGradedDual C q V D := by
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind hq
  let σ : borel C q →ₐ[ℂ] (borel C q)ᵐᵒᵖ :=
    ((AlgEquiv.opOp ℂ (borel C q)).trans (AlgEquiv.op S.symm)).toAlgHom
  have hσ : ∀ x y, S y = op x → unop (σ x) = y := fun x y h => by
    change S.symm (op x) = y
    rw [← h, S.symm_apply_apply]
  let t := RepModule.toCat (finiteRep σ V)
  have ht : ∀ x d v, (t.symm (x • d) : Dual ℂ V) v = (t.symm d : Dual ℂ V) (unop (σ x) • v) :=
    fun x d v => rfl
  have hkk : QuantumAffine.Borel.kZero C q 1 * QuantumAffine.Borel.kZero C q (-1) = 1 :=
    kZero_mul_kZero_neg
  have hSk0 : S (QuantumAffine.Borel.kZero C q (-1)) = op (QuantumAffine.Borel.kZero C q 1) := by
    simpa using kZero_induction (P := fun x y => S x = op y) (map_one S) hSk
      (fun h h' => by rw [map_mul, h, h', op_mul]) (-1)
  refine ⟨RepModule.cat (finiteRep σ V), htop, (finiteForms C q V).subtype ∘ₗ t.symm.toLinearMap,
    Subtype.val_injective.comp t.symm.injective, fun l => ?_,
      fun u v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range t.symm), Submodule.range_subtype]
    rfl
  · refine (ht _ _ _).trans
      (congrArg (fun x : borel C q => (t.symm u : Dual ℂ V) (x • v)) (hσ _ _ ?_))
    rw [hSk, neg_neg]
  · refine (ht _ _ _).trans ((congrArg (fun x : borel C q => (t.symm u : Dual ℂ V) (x • v))
      (hσ _ (-(QuantumAffine.Borel.e C q i * QuantumAffine.Borel.k C q (-1) i)) ?_)).trans ?_)
    · rw [map_neg, map_mul, hSe, hSk, neg_neg, ← op_mul, mul_neg, ← mul_assoc,
        borel_k_mul_k_neg, one_mul, op_neg, neg_neg]
    · rw [neg_smul, map_neg, mul_smul]
      rfl
  · refine (ht _ _ _).trans ((congrArg (fun x : borel C q => (t.symm u : Dual ℂ V) (x • v))
      (hσ _ (-(eNought C q ⟨(l, j), h⟩ * QuantumAffine.Borel.kZero C q (-1))) ?_)).trans ?_)
    · rw [map_neg, map_mul, hS0, hSk0, ← op_mul, mul_neg, ← mul_assoc, hkk, one_mul, op_neg,
        neg_neg]
      rfl
    · rw [neg_smul, map_neg, mul_smul]
      rfl

/-- **Every module of category `O` is the graded dual of a module.** -/
theorem exists_isGradedDual_eq (M : ModuleCat.{0} (borel C q))
    (hM : QuantumAffine.Borel.IsCategoryO C q M) :
    ∃ V : ModuleCat.{0} (borel C q), IsGradedDual C q V M := by
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind hq
  let t := RepModule.toCat (finiteRep S.toAlgHom M)
  have ht : ∀ x d m, (t.symm (x • d) : Dual ℂ M) m = (t.symm d : Dual ℂ M) (unop (S x) • m) :=
    fun x d v => rfl
  have hkk : QuantumAffine.Borel.kZero C q 1 * QuantumAffine.Borel.kZero C q (-1) = 1 :=
    kZero_mul_kZero_neg
  have hSk0 : S (QuantumAffine.Borel.kZero C q (-1)) = op (QuantumAffine.Borel.kZero C q 1) := by
    simpa using kZero_induction (P := fun x y => S x = op y) (map_one S) hSk
      (fun h h' => by rw [map_mul, h, h', op_mul]) (-1)
  let ψ : RepModule.cat (finiteRep S.toAlgHom M) →ₗ[ℂ] Dual ℂ M :=
    (finiteForms C q M).subtype ∘ₗ t.symm.toLinearMap
  have hψ : Function.Injective ψ := Subtype.val_injective.comp t.symm.injective
  have hrange : ∀ l : Dual ℂ M, l ∈ LinearMap.range ψ ↔
      {ω : I → ℂˣ | ∃ m ∈ QuantumAffine.Borel.weightSpace C q M ω, l m ≠ 0}.Finite := fun l => by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range t.symm), Submodule.range_subtype]
    rfl
  have hr := mem_weightSpace_inv_iff (φ := ψ) (fun v m s i => by
    refine (ht _ _ _).trans ?_
    rw [hSk, unop_op]
    rfl) hM.1 hψ
  have := hM.2.1
  have hind' := iSupIndep_weightSpace C q M
  refine ⟨RepModule.cat (finiteRep S.toAlgHom M), ?_, ψ.flip,
    FiniteForms.flip_injective hind' hM.1 hrange hr, fun l => ?_, fun m v => ⟨fun s i => ?_,
      fun i => ?_, fun l j h => ?_⟩⟩
  · rw [← (Equiv.inv (I → ℂˣ)).iSup_comp]
    exact FiniteForms.iSup_eq_top hind' hM.1 hψ hrange hr
  · rw [FiniteForms.mem_range_flip_iff hind' hM.1 hψ hrange hr]
    exact Set.finite_inv
      (s := {ω : I → ℂˣ | ∃ v ∈ QuantumAffine.Borel.weightSpace C q _ ω, l v ≠ 0})
  · rw [LinearMap.flip_apply, LinearMap.flip_apply]
    refine Eq.trans ?_ (ht _ _ _).symm
    rw [hSk, neg_neg]
    rfl
  · rw [LinearMap.flip_apply, LinearMap.flip_apply]
    refine Eq.trans ?_ (congrArg Neg.neg ((ht _ _ _).trans (ht _ _ _))).symm
    rw [hSk, neg_neg, hSe, unop_op, unop_op, neg_smul, smul_neg, map_neg, neg_neg, ← mul_smul,
      ← mul_assoc, borel_k_mul_k_neg, one_mul]
    rfl
  · rw [LinearMap.flip_apply, LinearMap.flip_apply]
    refine Eq.trans ?_ (congrArg Neg.neg ((ht _ _ _).trans (ht _ _ _))).symm
    change ψ v (eNought C q ⟨(l, j), h⟩ • m) = -(t.symm v : Dual ℂ M)
      (unop (S (QuantumAffine.Borel.kZero C q (-1))) • unop (S (eNought C q ⟨(l, j), h⟩)) • m)
    rw [hSk0, hS0, unop_op, unop_op, neg_smul, smul_neg, map_neg, neg_neg, ← mul_smul,
      ← mul_assoc, hkk, one_mul]
    rfl

end antipode

end FurtherNotions.GradedDual
