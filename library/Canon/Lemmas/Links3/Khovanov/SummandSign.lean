import Canon.Lemmas.Links3.Khovanov.SummandProduct

/-!
# The change of sign of `X` on the summands of the arc algebra

The ring `A = ℤ[X]/(X²)` has the automorphism `X ↦ -X`.  It acts on all tensor powers of `A` and so
on the rings `_b(Hⁿ)_a`, and it commutes with the maps that merge circles.
-/

open KhovanovArc EdgeProduct Published3.ArcMerge
open scoped TensorProduct DualNumber

noncomputable section

namespace Published3.ArcAlgebra

variable {C D : Type*}

/-- The automorphism `X ↦ -X` of `A`. -/
def signA : ℤ[ε] →ₐ[ℤ] ℤ[ε] :=
  TrivSqZeroExt.map (-LinearMap.id)

theorem signA_signA (x : ℤ[ε]) : signA (signA x) = x := by
  ext <;> simp [signA]

/-- The automorphism `X ↦ -X` of `A` on every factor of a tensor power. -/
def signMap (C : Type*) : (⨂[ℤ] _ : C, ℤ[ε]) →ₐ[ℤ] ⨂[ℤ] _ : C, ℤ[ε] :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod ℤ).compLinearMap fun _ => signA.toLinearMap)
    (congrArg (PiTensorProduct.tprod ℤ) (funext fun _ => map_one signA))
    (fun x y => (congrArg (PiTensorProduct.tprod ℤ)
      (funext fun i => map_mul signA (x i) (y i))).trans (PiTensorProduct.tprod_mul_tprod _ _).symm)

theorem signMap_single [DecidableEq C] (i : C) (x : ℤ[ε]) :
    signMap C (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : C => ℤ[ε]) i x) =
      PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : C => ℤ[ε]) i (signA x) := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply]
  refine (PiTensorProduct.lift.tprod _).trans
    (congrArg (PiTensorProduct.tprod ℤ) (funext fun j => ?_))
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem signMap_signMap [Finite C] (x : ⨂[ℤ] _ : C, ℤ[ε]) : signMap C (signMap C x) = x := by
  classical
  have h : (signMap C).comp (signMap C) = AlgHom.id ℤ _ := by
    refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, signMap_single, signMap_single, signA_signA]
    rfl
  exact DFunLike.congr_fun h x

theorem push_signMap [Fintype C] [DecidableEq C] [DecidableEq D] [Finite D] (f : C → D)
    (x : ⨂[ℤ] _ : C, ℤ[ε]) :
    push ℤ ℤ[ε] f (signMap C x) = signMap D (push ℤ ℤ[ε] f x) := by
  have h : (push ℤ ℤ[ε] f).comp (signMap C) = (signMap D).comp (push ℤ ℤ[ε] f) := by
    refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      signMap_single, push_single, push_single, signMap_single]
  exact DFunLike.congr_fun h x

variable {n : ℕ}

/-- The automorphism `X ↦ -X` of the ring `_b(Hⁿ)_a`. -/
def signEquiv (b a : Matching n) : summand b a ≃+* summand b a :=
  RingEquiv.ofRingHom
    ((summandEquiv b a).symm.toRingHom.comp
      ((signMap _).toRingHom.comp (summandEquiv b a).toRingHom))
    ((summandEquiv b a).symm.toRingHom.comp
      ((signMap _).toRingHom.comp (summandEquiv b a).toRingHom))
    (RingHom.ext fun x => by
      simp [signMap_signMap])
    (RingHom.ext fun x => by
      simp [signMap_signMap])

/-- The automorphism of `_b(Hⁿ)_a` in tensors. -/
theorem tensorEquiv_signEquiv (b a : Matching n) (x : summand b a) :
    tensorEquiv b a (signEquiv b a x) = signMap _ (tensorEquiv b a x) :=
  (tensorEquiv b a).apply_symm_apply _

/-- The change of sign twice is the identity. -/
theorem signEquiv_signEquiv (b a : Matching n) (x : summand b a) :
    signEquiv b a (signEquiv b a x) = x :=
  (signEquiv b a).apply_symm_apply x

/-- The change of sign moves the element with the label `X` on one circle. -/
theorem exists_signEquiv_ne {b a : Matching n} (C : Circle (vertical n) (verticalState n) a b) :
    ∃ x : summand b a, signEquiv b a x ≠ x := by
  let single := PiTensorProduct.singleAlgHom (R := ℤ)
    (A := fun _ : Circle (vertical n) (verticalState n) a b => ℤ[ε]) C
  refine ⟨(summandEquiv b a).symm (single ε), fun h => ?_⟩
  have h1 : single (signA ε) = single ε := by
    refine (signMap_single C ε).symm.trans ?_
    have h2 := congrArg (summandEquiv b a) h
    rw [RingEquiv.apply_symm_apply] at h2
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ ((summandEquiv b a).apply_symm_apply _).symm
    exact congrArg (signMap _) ((summandEquiv b a).apply_symm_apply _).symm
  have h3 : ∀ x, LabelTensor.evalAt (fun C' => decide (C' = C)) (single x) =
      LabelTensor.coeff true x := fun x => by
    refine (LabelTensor.evalAt_tprod _ _).trans
      ((Fintype.prod_eq_single C fun C' h' => ?_).trans ?_)
    · simp [h', LabelTensor.coeff]
    · simp
  have h4 := congrArg (LabelTensor.evalAt fun C' => decide (C' = C)) h1
  rw [h3, h3] at h4
  revert h4
  simp [LabelTensor.coeff, signA]

end Published3.ArcAlgebra
