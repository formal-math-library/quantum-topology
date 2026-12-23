import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Action

/-!
# The grading of an affine scheme with an action of the multiplicative group

An action of the multiplicative group on an affine scheme over the complex numbers is a coaction of
the Laurent polynomials on its functions, that is a grading by the weights.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.affineCoaction`: the coaction of an action.
* `FurtherTheory.EquivariantSheaf.isCoaction_affineCoaction`
* `FurtherTheory.EquivariantSheaf.lift_unitPoint_comp`: it gives the action back.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LaurentPolynomial LaurentCoaction TensorProduct
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The comorphism of a morphism of affine schemes over the complex numbers. -/
def algebraHom (f : (Spec (.of B)).asOver (Spec (.of ℂ)) ⟶ (Spec (.of A)).asOver (Spec (.of ℂ))) :
    A →ₐ[ℂ] B where
  toRingHom := (Spec.preimage (show Spec (.of B) ⟶ Spec (.of A) from f.left)).hom
  commutes' r := by
    have h : CommRingCat.ofHom (algebraMap ℂ A) ≫
        Spec.preimage (show Spec (.of B) ⟶ Spec (.of A) from f.left) =
          CommRingCat.ofHom (algebraMap ℂ B) := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage]
      exact Over.w f)
    exact congrArg (fun g => g.hom r) h

/-- A morphism of affine schemes is given by its comorphism. -/
theorem specOver_algebraHom
    (f : (Spec (.of B)).asOver (Spec (.of ℂ)) ⟶ (Spec (.of A)).asOver (Spec (.of ℂ))) :
    specOver (algebraHom f) = f :=
  Over.OverMorphism.ext (Spec.map_preimage (show Spec (.of B) ⟶ Spec (.of A) from f.left))

/-- Different maps of algebras have different morphisms of spectra. -/
theorem specOver_injective : Function.Injective (specOver (A := A) (B := B)) := fun _ _ h =>
  AlgHom.ext fun a => congrArg (fun g => g.hom a)
    (Spec.map_injective (congrArg (fun g => g.left) h))

/-- The identity of an affine scheme. -/
theorem specOver_id : specOver (AlgHom.id ℂ A) = 𝟙 _ :=
  Over.OverMorphism.ext (Spec.map_id (.of A))

/-- A point of the multiplicative group, as an invertible element. -/
def unitPoint (t : Aˣ) : ℂ[T;T⁻¹] →ₐ[ℂ] A where
  toRingHom := eval₂ (algebraMap ℂ A) t
  commutes' r := by
    simp [LaurentPolynomial.algebraMap_apply]

/-- The value of a power of the coordinate. -/
theorem unitPoint_T (t : Aˣ) (n : ℤ) : unitPoint t (T n) = (t ^ n : Aˣ) :=
  eval₂_T _ _ n

/-- Maps from the Laurent polynomials agree if they agree on the powers of the coordinate. -/
theorem eq_unitPoint {f : ℂ[T;T⁻¹] →ₐ[ℂ] A} {t : Aˣ} (h : ∀ n, f (T n) = (t ^ n : Aˣ)) :
    f = unitPoint t :=
  AddMonoidAlgebra.algHom_ext (fun n => (h n).trans (unitPoint_T t n).symm)
    (Subsingleton.elim _ _)

/-- A map of algebras carries the point of a unit into that of its image. -/
theorem comp_unitPoint (f : A →ₐ[ℂ] B) (t : Aˣ) :
    f.comp (unitPoint t) = unitPoint (Units.map (f : A →* B) t) :=
  eq_unitPoint fun n => by
    rw [AlgHom.comp_apply, unitPoint_T, ← map_zpow]
    rfl

open WithConv

/-- The unit of the group is the number one. -/
theorem specOver_unitPoint_one : specOver (unitPoint (1 : Aˣ)) =
    (1 : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ multiplicativeGroup) := by
  have h : toConv (unitPoint (1 : Aˣ)) = 1 := by
    refine congrArg toConv (eq_unitPoint (f := (1 : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] A)).ofConv)
      fun n => ?_).symm
    show algebraMap ℂ A (Coalgebra.counit (T n : ℂ[T;T⁻¹])) = _
    rw [counit_T, map_one, one_zpow, Units.val_one]
  exact (congrArg Spec.mapMulEquiv h).trans (map_one Spec.mapMulEquiv)

/-- The product of the group is the product of units. -/
theorem specOver_unitPoint_mul (s t : Aˣ) : specOver (unitPoint (s * t)) =
    (specOver (unitPoint s) * specOver (unitPoint t) :
      (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ multiplicativeGroup) := by
  have h : toConv (unitPoint (s * t)) = toConv (unitPoint s) * toConv (unitPoint t) := by
    refine congrArg toConv (eq_unitPoint
      (f := (toConv (unitPoint s) * toConv (unitPoint t)).ofConv) fun n => ?_).symm
    show (toConv (unitPoint s) * toConv (unitPoint t)) (T n) = _
    rw [AlgHom.convMul_apply, comul_T, mul_zpow, Units.val_mul, ← unitPoint_T, ← unitPoint_T]
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  exact (congrArg Spec.mapMulEquiv h).trans (map_mul Spec.mapMulEquiv _ _)

/-- The constants among the Laurent polynomials. -/
def constantHom (A : Type) [CommRing A] [Algebra ℂ A] : A →ₐ[ℂ] A[T;T⁻¹] where
  toRingHom := C
  commutes' r := by
    simp [LaurentPolynomial.algebraMap_apply]

/-- The value of a Laurent polynomial at a unit. -/
def laurentValue (x : A →ₐ[ℂ] B) (t : Bˣ) : A[T;T⁻¹] →ₐ[ℂ] B where
  toRingHom := eval₂ x.toRingHom t
  commutes' r := by
    simp [LaurentPolynomial.algebraMap_apply]

/-- The value of a constant. -/
theorem laurentValue_comp_constantHom (x : A →ₐ[ℂ] B) (t : Bˣ) :
    (laurentValue x t).comp (constantHom A) = x :=
  AlgHom.ext fun a => eval₂_C x.toRingHom t a

/-- The value of the coordinate. -/
theorem map_laurentValue_unitT (x : A →ₐ[ℂ] B) (t : Bˣ) :
    Units.map (laurentValue x t : A[T;T⁻¹] →* B) (unitT A) = t :=
  Units.ext ((congrArg (laurentValue x t) coe_unitT).trans ((eval₂_T _ _ 1).trans (by
    rw [zpow_one])))

/-- The coaction on the functions of an affine scheme given by a morphism from its product with the
multiplicative group: the action of the inverse of the coordinate on the universal point. -/
def affineCoaction (a : multiplicativeGroup ⊗ (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶
    (Spec (.of A)).asOver (Spec (.of ℂ))) : A →ₐ[ℂ] A[T;T⁻¹] :=
  algebraHom (lift (specOver (unitPoint (unitT A)⁻¹)) (specOver (constantHom A)) ≫ a)

section Action

variable (a : multiplicativeGroup ⊗ (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶
    (Spec (.of A)).asOver (Spec (.of ℂ)))

/-- **The coaction gives the action on the points back.** -/
theorem lift_unitPoint_comp (t : Bˣ) (x : A →ₐ[ℂ] B) :
    lift (specOver (unitPoint t)) (specOver x) ≫ a =
      specOver ((laurentValue x t⁻¹).comp (affineCoaction a)) := by
  rw [specOver_comp, affineCoaction, specOver_algebraHom, ← Category.assoc, comp_lift,
    ← specOver_comp, ← specOver_comp, laurentValue_comp_constantHom, comp_unitPoint, map_inv,
    map_laurentValue_unitT, inv_inv]

variable {X : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup X]
  {j : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ X} [Mono j]
  (ha : a ≫ j = multiplicativeGroup ◁ j ≫ γ[multiplicativeGroup, X])
include ha

omit [Mono j] in
/-- The restriction of an action, on points. -/
theorem lift_comp_eq_smul {S : Over (Spec (.of ℂ))} (t : S ⟶ multiplicativeGroup)
    (x : S ⟶ (Spec (.of A)).asOver (Spec (.of ℂ))) : (lift t x ≫ a) ≫ j = t • (x ≫ j) := by
  rw [Category.assoc, ha, ← Category.assoc, lift_whiskerLeft, Hom.smul_def]

/-- **An action on an affine scheme is a grading of its functions.** -/
theorem isCoaction_affineCoaction : IsCoaction (affineCoaction a) := by
  refine isCoaction_of_comp_eq (fun r => ?_) fun r => ?_
  · have h : (laurentValue (AlgHom.id ℂ A) 1).comp (affineCoaction a) = AlgHom.id ℂ A := by
      refine specOver_injective ((cancel_mono j).1 ?_)
      have h1 := lift_unitPoint_comp a 1 (AlgHom.id ℂ A)
      rw [inv_one] at h1
      rw [← h1, lift_comp_eq_smul a ha, specOver_unitPoint_one, one_smul]
    exact DFunLike.congr_fun h r
  · let x : A →ₐ[ℂ] A[T;T⁻¹][T;T⁻¹] := (constantHom A[T;T⁻¹]).comp (constantHom A)
    let s : (A[T;T⁻¹][T;T⁻¹])ˣ := Units.map (C : A[T;T⁻¹] →+* _) (unitT A)
    let t : (A[T;T⁻¹][T;T⁻¹])ˣ := unitT A[T;T⁻¹]
    have h : (laurentValue ((laurentValue x s).comp (affineCoaction a)) t).comp
        (affineCoaction a) = (laurentValue x (s * t)).comp (affineCoaction a) := by
      refine specOver_injective ((cancel_mono j).1 ?_)
      have h1 := lift_unitPoint_comp a s⁻¹ x
      have h2 := lift_unitPoint_comp a t⁻¹ ((laurentValue x s).comp (affineCoaction a))
      have h3 := lift_unitPoint_comp a (s * t)⁻¹ x
      rw [inv_inv] at h1 h2 h3
      rw [← h2, ← h3, lift_comp_eq_smul a ha, lift_comp_eq_smul a ha, ← h1,
        lift_comp_eq_smul a ha, mul_inv_rev, specOver_unitPoint_mul, mul_smul]
    have h4 : laurentValue x s = constantHom A[T;T⁻¹] := AlgHom.ext fun p => by
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | C_mul_T n a =>
        refine (eval₂_C_mul_T _ _ a n).trans ?_
        rw [← map_zpow, Units.coe_map, coe_unitT_zpow]
        exact (map_mul (C : A[T;T⁻¹] →+* _) (C a) (T n)).symm
    rw [h4] at h
    exact DFunLike.congr_fun h r

end Action

section Restriction

variable {X : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup X]
  {a : multiplicativeGroup ⊗ (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶
    (Spec (.of A)).asOver (Spec (.of ℂ))}
  {b : multiplicativeGroup ⊗ (Spec (.of B)).asOver (Spec (.of ℂ)) ⟶
    (Spec (.of B)).asOver (Spec (.of ℂ))}
  {i : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ X} {j : (Spec (.of B)).asOver (Spec (.of ℂ)) ⟶ X}

/-- An equivariant map respects the gradings. -/
theorem affineCoaction_apply_eq [Mono i]
    (ha : a ≫ i = multiplicativeGroup ◁ i ≫ γ[multiplicativeGroup, X])
    (hb : b ≫ j = multiplicativeGroup ◁ j ≫ γ[multiplicativeGroup, X])
    {φ : A →ₐ[ℂ] B} (hφ : specOver φ ≫ i = j) (f : A) : affineCoaction b (φ f) =
      eval₂ (C.comp φ.toRingHom) (unitT B) (affineCoaction a f) := by
  have h : (affineCoaction b).comp φ =
      (laurentValue ((constantHom B).comp φ) (unitT B)).comp (affineCoaction a) := by
    refine specOver_injective ((cancel_mono i).1 ?_)
    have h1 := lift_unitPoint_comp a (unitT B)⁻¹ ((constantHom B).comp φ)
    rw [inv_inv] at h1
    rw [← h1, lift_comp_eq_smul a ha, specOver_comp, Category.assoc, hφ, affineCoaction,
      specOver_algebraHom, lift_comp_eq_smul b hb, specOver_comp, Category.assoc, hφ]
  exact DFunLike.congr_fun h f

end Restriction

/-- The action on the product of the group with the affine scheme, on functions. -/
theorem lift_includeLeft_includeRight_comp
    (a : multiplicativeGroup ⊗ (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶
      (Spec (.of A)).asOver (Spec (.of ℂ))) :
    lift (specOver (Algebra.TensorProduct.includeLeft : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A))
      (specOver (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A)) ≫ a =
        specOver ((laurentTensor A).comp (affineCoaction a)) := by
  let t : (ℂ[T;T⁻¹] ⊗[ℂ] A)ˣ :=
    Units.map (Algebra.TensorProduct.includeLeftRingHom : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹] ⊗[ℂ] A) (unitT ℂ)
  have h1 : (Algebra.TensorProduct.includeLeft : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A) = unitPoint t :=
    eq_unitPoint fun n => by
      rw [← map_zpow, Units.coe_map, coe_unitT_zpow]
      rfl
  have h2 : laurentTensor A = laurentValue Algebra.TensorProduct.includeRight t⁻¹ :=
    AlgHom.ext fun p => congrArg (fun s => eval₂ (Algebra.TensorProduct.includeRight :
      A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A).toRingHom s p) (map_inv _ _)
  rw [h1, h2, lift_unitPoint_comp]

end FurtherTheory.EquivariantSheaf
