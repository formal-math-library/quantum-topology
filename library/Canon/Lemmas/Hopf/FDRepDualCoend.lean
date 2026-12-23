import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.TensorCat.DoubleDualLoop

/-!
# Matrix coefficients and the coadjoint representation of a finite-dimensional Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field `k` with antipode `S`.  The dual space
`A*` carries the *coadjoint* action `(h • ψ) x = ∑ ψ (S h₂ * x * h₁)` (`Hopf.coadjointRep`),
and for every finite-dimensional representation `L` the matrix coefficients
`l ⊗ φ ↦ (x ↦ φ (x • l))` are a homomorphism of representations from `L ⊗ L*` to `A*`
(`Hopf.FDRep.coendLeg`).  They are dinatural for the transpose
(`Hopf.FDRep.whiskerRight_comp_coendLeg`) and universal among the dinatural families
(`Hopf.FDRep.existsUnique_coendLeg_comp`): the dual space of `A` is the coend `∫ L ⊗ L*` of
the category of finite-dimensional representations.  The family `dim L • i_L`, which is
compatible with the endomorphisms of each object only, does not factor through them
(`Hopf.FDRep.not_exists_coendLeg_comp_eq_finrank_smul`).

With a braiding, the dual `L*` with the action through `S` is a left dual of `L`, and the
transpose for these left duals is the transpose for the right duals
(`TensorCat.leftAdjointMate_eq_rightAdjointMate_of_braidedDuals`).
-/

universe u

open scoped TensorProduct

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- With the left duals that the braiding makes of the right duals, the transpose `ᘁf` of a
morphism for the left duals is its transpose `fᘁ` for the right duals. -/
theorem leftAdjointMate_eq_rightAdjointMate_of_braidedDuals {X Y : C} (f : X ⟶ Y) :
    @leftAdjointMate C _ _ X Y hasLeftDualOfHasRightDual hasLeftDualOfHasRightDual f = fᘁ := by
  apply @eq_of_whiskerLeft_comp_evaluation_eq C _ _ _ X (Xᘁ : C) (exactPairing_swap X (Xᘁ : C))
  refine (@leftAdjointMate_comp_evaluation C _ _ X Y hasLeftDualOfHasRightDual
    hasLeftDualOfHasRightDual f).trans ?_
  change f ▷ (Yᘁ : C) ≫ (β_ Y (Yᘁ : C)).hom ≫ ε_ Y (Yᘁ : C) =
    X ◁ fᘁ ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)
  rw [braiding_naturality_right_assoc, rightAdjointMate_comp_evaluation,
    braiding_naturality_left_assoc]

end TensorCat

namespace Hopf

open HopfAlgebra

section Coadjoint

variable (k A : Type*) [CommSemiring k] [Semiring A] [HopfAlgebra k A]

/-- The action of `A` on its dual space by right translations: `(a • ψ) x = ψ (x * a)`. -/
noncomputable def dualMulRightRep : A →ₐ[k] Module.End k (Module.Dual k A) :=
  AlgHom.ofLinearMap (Module.Dual.transpose (R := k) ∘ₗ (LinearMap.mul k A).flip)
    (by ext ψ; simp [Module.Dual.transpose_apply])
    (fun a b => by ext ψ x; simp [Module.Dual.transpose_apply, mul_assoc])

variable {k A} in
/-- The right translation of a functional: `(a • ψ) x = ψ (x * a)`. -/
theorem dualMulRightRep_apply (a : A) (ψ : Module.Dual k A) (x : A) :
    dualMulRightRep k A a ψ x = ψ (x * a) := rfl

/-- The right translations of functionals on `A` commute with the dual of the left regular
representation. -/
theorem commute_dualMulRightRep_dualRep (a b : A) :
    Commute (dualMulRightRep k A a) (dualRep (Algebra.lmul k A) b) := by
  refine LinearMap.ext fun ψ => LinearMap.ext fun x => ?_
  change ψ (antipode k b * (x * a)) = ψ (antipode k b * x * a)
  rw [mul_assoc]

/-- The action of `A ⊗ A` on the dual space of `A` in which `a ⊗ b` sends `ψ` to
`x ↦ ψ (S b * x * a)`. -/
noncomputable def biTranslationRep : A ⊗[k] A →ₐ[k] Module.End k (Module.Dual k A) :=
  Algebra.TensorProduct.lift (dualMulRightRep k A) (dualRep (Algebra.lmul k A))
    (commute_dualMulRightRep_dualRep k A)

variable {k A} in
/-- The action of a pure tensor: `((a ⊗ b) • ψ) x = ψ (S b * x * a)`. -/
theorem biTranslationRep_tmul_apply (a b : A) (ψ : Module.Dual k A) (x : A) :
    biTranslationRep k A (a ⊗ₜ[k] b) ψ x = ψ (antipode k b * x * a) := by
  rw [biTranslationRep, Algebra.TensorProduct.lift_tmul]
  change ψ (antipode k b * (x * a)) = _
  rw [mul_assoc]

/-- The coadjoint representation of a Hopf algebra `A` on its dual space:
`(h • ψ) x = ∑ ψ (S h₂ * x * h₁)` for `Δ h = ∑ h₁ ⊗ h₂`. -/
noncomputable def coadjointRep : A →ₐ[k] Module.End k (Module.Dual k A) :=
  (biTranslationRep k A).comp (Bialgebra.comulAlgHom k A)

variable {k A} in
/-- The coadjoint action in terms of a decomposition `Δ h = ∑ aᵢ ⊗ bᵢ` of the coproduct:
`(h • ψ) x = ∑ ψ (S bᵢ * x * aᵢ)`. -/
theorem coadjointRep_apply_of_comul_eq {ι : Type*} {s : Finset ι} {a b : ι → A} {h : A}
    (hh : Coalgebra.comul (R := k) h = ∑ i ∈ s, a i ⊗ₜ[k] b i) (ψ : Module.Dual k A) (x : A) :
    coadjointRep k A h ψ x = ∑ i ∈ s, ψ (antipode k (b i) * x * a i) := by
  change biTranslationRep k A (Coalgebra.comul (R := k) h) ψ x = _
  rw [hh, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => biTranslationRep_tmul_apply _ _ _ _

variable {k A} in
/-- A group-like element acts on a functional by conjugation: `(h • ψ) x = ψ (S h * x * h)`. -/
theorem coadjointRep_apply_of_comul_eq_tmul {h : A}
    (hh : Coalgebra.comul (R := k) h = h ⊗ₜ[k] h) (ψ : Module.Dual k A) (x : A) :
    coadjointRep k A h ψ x = ψ (antipode k h * x * h) := by
  change biTranslationRep k A (Coalgebra.comul (R := k) h) ψ x = _
  rw [hh, biTranslationRep_tmul_apply]

end Coadjoint

section Leg

variable {k A V : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [AddCommMonoid V]
  [Module k V]

/-- The matrix coefficients of a representation `ρ` of `A` on `V`: the linear map from
`V ⊗ V*` to the dual space of `A` that sends `l ⊗ φ` to the functional `x ↦ φ (ρ x l)`. -/
noncomputable def matrixCoeff (ρ : A →ₐ[k] Module.End k V) :
    V ⊗[k] Module.Dual k V →ₗ[k] Module.Dual k A :=
  TensorProduct.lift ((LinearMap.llcomp k A V k).flip ∘ₗ ρ.toLinearMap.flip)

/-- The matrix coefficient of `l ⊗ φ` is `x ↦ φ (ρ x l)`. -/
theorem matrixCoeff_tmul_apply (ρ : A →ₐ[k] Module.End k V) (l : V) (φ : Module.Dual k V)
    (x : A) : matrixCoeff ρ (l ⊗ₜ[k] φ) x = φ (ρ x l) := rfl

/-- The matrix coefficients turn the action of `a ⊗ b` on `V ⊗ V*`, by `a` on `V` and by the
transpose of `S b` on `V*`, into the action of `a ⊗ b` on the dual space of `A`. -/
theorem matrixCoeff_comp_map (ρ : A →ₐ[k] Module.End k V) (t : A ⊗[k] A) :
    matrixCoeff ρ ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ (dualRep ρ) t) =
      biTranslationRep k A t ∘ₗ matrixCoeff ρ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext' fun l φ => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, biTranslationRep_tmul_apply,
      matrixCoeff_tmul_apply, map_mul, map_mul]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The matrix coefficients of `ρ` are a homomorphism of representations from the tensor
product of `ρ` with its dual to the coadjoint representation. -/
theorem isRepHom_matrixCoeff (ρ : A →ₐ[k] Module.End k V) :
    IsRepHom (tensorRep ρ (dualRep ρ)) (coadjointRep k A) (matrixCoeff ρ) :=
  fun h => matrixCoeff_comp_map ρ (Coalgebra.comul (R := k) h)

/-- The matrix coefficient of `1 ⊗ ψ` for the left regular representation is `ψ`. -/
theorem matrixCoeff_lmul_one_tmul (ψ : Module.Dual k A) :
    matrixCoeff (Algebra.lmul k A) ((1 : A) ⊗ₜ[k] ψ) = ψ :=
  LinearMap.ext fun x => congrArg ψ (mul_one x)

end Leg

namespace FDRep

open CategoryTheory MonoidalCategory

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

variable (k A) in
/-- The dual space of a finite-dimensional Hopf algebra `A` with the coadjoint action
`(h • ψ) x = ∑ ψ (S h₂ * x * h₁)`, as a finite-dimensional representation. -/
noncomputable abbrev coadjoint : FDRep k A where
  V := Module.Dual k A
  ρ := coadjointRep k A

variable (k A) in
/-- The left regular representation on the space `A` itself, which lies in the universe of
`k`: the element `a` acts by left multiplication. -/
noncomputable abbrev leftRegular : FDRep k A where
  V := A
  ρ := Algebra.lmul k A

/-- The matrix coefficients of a finite-dimensional representation `L`, as a morphism of
representations from `L ⊗ L*` to the coadjoint representation: `l ⊗ φ ↦ (x ↦ φ (x • l))`. -/
noncomputable def coendLeg (L : FDRep k A) : L ⊗ (Lᘁ : FDRep k A) ⟶ coadjoint k A :=
  ⟨matrixCoeff L.ρ, isRepHom_matrixCoeff L.ρ⟩

/-- The matrix coefficient of `l ⊗ φ` is the functional `x ↦ φ (x • l)`. -/
theorem coendLeg_val_tmul_apply (L : FDRep k A) (l : L.V) (φ : Module.Dual k L.V) (x : A) :
    (coendLeg L).1 (l ⊗ₜ[k] φ) x = φ (L.ρ x l) := rfl

/-- The matrix coefficients are dinatural for the transpose: for `f : L ⟶ M`, acting with `f`
on the first factor of `L ⊗ M*` and then taking matrix coefficients of `M` is the same as
acting with the transpose of `f` on the second factor and taking matrix coefficients of
`L`. -/
theorem whiskerRight_comp_coendLeg {L M : FDRep k A} (f : L ⟶ M) :
    f ▷ (Mᘁ : FDRep k A) ≫ coendLeg M = L ◁ fᘁ ≫ coendLeg L := by
  refine hom_ext (TensorProduct.ext' fun l φ => LinearMap.ext fun x => ?_)
  rw [comp_val, comp_val, whiskerRight_val, whiskerLeft_val, rightAdjointMate_val]
  exact congrArg (fun y => (show Module.Dual k M.V from φ) y)
    (LinearMap.congr_fun (f.2 x) l).symm

/-- For a vector `l` of a representation `L`, the map `x ↦ x • l` is a morphism from the
left regular representation to `L`. -/
private noncomputable def orbitHom (L : FDRep k A) (l : L.V) : leftRegular k A ⟶ L :=
  ⟨L.ρ.toLinearMap.flip l, fun a => LinearMap.ext fun x =>
    (LinearMap.congr_fun (map_mul L.ρ a x) l)⟩

/-- Right multiplication by `a` is an endomorphism of the left regular representation. -/
private noncomputable def mulRightHom (a : A) : leftRegular k A ⟶ leftRegular k A :=
  ⟨(LinearMap.mul k A).flip a, fun b => LinearMap.ext fun x => mul_assoc b x a⟩

section Universal

variable {Z : FDRep k A} (g : ∀ L : FDRep k A, L ⊗ (Lᘁ : FDRep k A) ⟶ Z)
  (hg : ∀ ⦃L M : FDRep k A⦄ (f : L ⟶ M), f ▷ (Mᘁ : FDRep k A) ≫ g M = L ◁ fᘁ ≫ g L)

include hg

/-- A dinatural family is determined by its member at the left regular representation: its
value at `l ⊗ φ` is the value of that member at `1` tensor the matrix coefficient of
`l ⊗ φ`. -/
private theorem val_tmul_eq_val_leftRegular (L : FDRep k A) (l : L.V) (φ : Module.Dual k L.V) :
    (g L).1 (l ⊗ₜ[k] φ) =
      (g (leftRegular k A)).1 ((1 : A) ⊗ₜ[k] matrixCoeff L.ρ (l ⊗ₜ[k] φ)) := by
  have h := congrArg Subtype.val (hg (orbitHom L l))
  rw [comp_val, comp_val, whiskerRight_val, whiskerLeft_val, rightAdjointMate_val] at h
  have h' := LinearMap.congr_fun h ((1 : A) ⊗ₜ[k] φ)
  have e : (orbitHom L l).1 (1 : A) = l := LinearMap.congr_fun (map_one L.ρ) l
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    e] at h'
  exact h'

/-- The member of a dinatural family at the left regular representation, restricted to the
tensors `1 ⊗ ψ`, turns the action of `a ⊗ b` on `A ⊗ A*` into its action on the dual space of
`A`. -/
private theorem val_leftRegular_comp_map (t : A ⊗[k] A) :
    (g (leftRegular k A)).1 ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (Algebra.lmul k A) (dualRep (Algebra.lmul k A)) t) ∘ₗ
        TensorProduct.mk k A (Module.Dual k A) 1 =
      (g (leftRegular k A)).1 ∘ₗ TensorProduct.mk k A (Module.Dual k A) 1 ∘ₗ
        biTranslationRep k A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine LinearMap.ext fun ψ => ?_
    have h := congrArg Subtype.val (hg (mulRightHom (k := k) a))
    rw [comp_val, comp_val, whiskerRight_val, whiskerLeft_val, rightAdjointMate_val] at h
    have h' := LinearMap.congr_fun h ((1 : A) ⊗ₜ[k] dualRep (Algebra.lmul k A) b ψ)
    have e : (mulRightHom (k := k) a).1 (1 : A) = Algebra.lmul k A a 1 :=
      (one_mul a).trans (mul_one a).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      e] at h'
    rw [biTranslationRep, Algebra.TensorProduct.lift_tmul]
    exact h'
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The morphism from the coadjoint representation that a dinatural family induces:
`ψ ↦ g (1 ⊗ ψ)` for the member `g` of the family at the left regular representation. -/
private noncomputable def coendDesc : coadjoint k A ⟶ Z :=
  ⟨(g (leftRegular k A)).1 ∘ₗ TensorProduct.mk k A (Module.Dual k A) 1, fun h => by
    have h1 := (g (leftRegular k A)).2 h
    rw [← LinearMap.comp_assoc, ← h1]
    exact (val_leftRegular_comp_map g hg (Coalgebra.comul (R := k) h)).symm⟩

/-- The coadjoint representation with the matrix coefficients is universal among the dinatural
families: every family `g_L : L ⊗ L* ⟶ Z` with `g_M ∘ (f ⊗ M*) = g_L ∘ (L ⊗ f*)` for all
`f : L ⟶ M` factors through the matrix coefficients by exactly one morphism. -/
theorem existsUnique_coendLeg_comp :
    ∃! h : coadjoint k A ⟶ Z, ∀ L : FDRep k A, coendLeg L ≫ h = g L := by
  refine ⟨coendDesc g hg, fun L => hom_ext (TensorProduct.ext' fun l φ => ?_),
    fun h' hh' => hom_ext (LinearMap.ext fun ψ => ?_)⟩
  · exact (val_tmul_eq_val_leftRegular g hg L l φ).symm
  · have h := LinearMap.congr_fun (congrArg Subtype.val (hh' (leftRegular k A)))
      ((1 : A) ⊗ₜ[k] ψ)
    rw [comp_val, LinearMap.comp_apply] at h
    change h'.1 (matrixCoeff (Algebra.lmul k A) ((1 : A) ⊗ₜ[k] ψ)) = _ at h
    rw [matrixCoeff_lmul_one_tmul] at h
    exact h

end Universal

/-- The matrix coefficient of `1 ⊗ ψ` for the left regular representation is `ψ`: every
functional on `A` is a matrix coefficient of a finite-dimensional representation. -/
theorem coendLeg_leftRegular_one_tmul (ψ : Module.Dual k A) :
    (coendLeg (leftRegular k A)).1 ((1 : A) ⊗ₜ[k] ψ) = ψ :=
  matrixCoeff_lmul_one_tmul ψ

/-- The matrix coefficient of the unit object is the counit. -/
theorem coendLeg_unit_one_tmul_id :
    (coendLeg (𝟙_ (FDRep k A))).1 ((1 : k) ⊗ₜ[k] LinearMap.id) = Coalgebra.counit :=
  LinearMap.ext fun x => mul_one (Coalgebra.counit x)

/-- The family `dim L • i_L` of multiples of the matrix coefficients does not factor through
the matrix coefficients when the dimension of `A` is not `1` in `k`: on the counit, a matrix
coefficient both of the unit object and of the left regular representation, a factorisation
would be multiplication by `1` and by `dim A`. -/
theorem not_exists_coendLeg_comp_eq_finrank_smul (hA : (Module.finrank k A : k) ≠ 1) :
    ¬ ∃ h : coadjoint k A ⟶ coadjoint k A,
      ∀ L : FDRep k A, coendLeg L ≫ h = (Module.finrank k L.V : k) • coendLeg L := by
  rintro ⟨h, hh⟩
  have h1 := LinearMap.congr_fun (congrArg Subtype.val (hh (leftRegular k A)))
    ((1 : A) ⊗ₜ[k] Coalgebra.counit)
  have h2 := LinearMap.congr_fun (congrArg Subtype.val (hh (𝟙_ (FDRep k A))))
    ((1 : k) ⊗ₜ[k] LinearMap.id)
  rw [comp_val, smul_val, LinearMap.comp_apply, LinearMap.smul_apply,
    coendLeg_leftRegular_one_tmul] at h1
  rw [comp_val, smul_val, LinearMap.comp_apply, LinearMap.smul_apply,
    coendLeg_unit_one_tmul_id] at h2
  have h3 : (Module.finrank k A : k) • (Coalgebra.counit : Module.Dual k A) =
      (Module.finrank k k : k) • (Coalgebra.counit : Module.Dual k A) := h1.symm.trans h2
  have h4 := LinearMap.congr_fun h3 (1 : A)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Bialgebra.counit_one, Module.finrank_self,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, Nat.cast_one] at h4
  exact hA h4

end FDRep

end Hopf
