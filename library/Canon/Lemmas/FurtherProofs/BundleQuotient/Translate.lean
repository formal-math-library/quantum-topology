/-
Points of a free action with the same image in the quotient, and tangent vectors of orbits.
-/
import Canon.Lemmas.InvariantTheory.Comodule.FreeAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.Orbit
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# Translates and tangent vectors of orbits

Let a group with a normalised integral act on an affine scheme.

## Main results

* `RightComodule.IsAlgebraCoaction.existsUnique_translate`: two points of a free action with the
  same image in the affine quotient differ by exactly one group element.
* `RightComodule.IsAlgebraCoaction.exists_pointDerivation`: a tangent vector at a closed orbit with
  trivial stabiliser that kills the invariants is tangent to the orbit.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k}

section OrbitForm

variable {M : Type*} [AddCommGroup M] [Module k M] (P : RightComodule k H M) (φ : M →ₗ[k] k)

/-- The function `g ↦ φ (m g)` on the group. -/
def orbitForm : M →ₗ[k] H := TensorProduct.lid k H ∘ₗ φ.rTensor H ∘ₗ P.coact

theorem rTensor_orbitForm_coact (m : M) :
    (P.orbitForm φ).rTensor H (P.coact m) = comul (R := k) (P.orbitForm φ m) := by
  have h (z : (M ⊗[k] H) ⊗[k] H) : (TensorProduct.lid k H ∘ₗ φ.rTensor H).rTensor H z =
      TensorProduct.lid k _ (φ.rTensor _ (TensorProduct.assoc k M H H z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [smul_tmul']
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
    | add z w hz hw => simp only [map_add, hz, hw]
  have h' (z : M ⊗[k] H) : TensorProduct.lid k _ (φ.rTensor _ ((comul (R := k)).lTensor M z)) =
      comul (R := k) (TensorProduct.lid k H (φ.rTensor H z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add z w hz hw => simp only [map_add, hz, hw]
  calc (P.orbitForm φ).rTensor H (P.coact m)
      = (TensorProduct.lid k H ∘ₗ φ.rTensor H).rTensor H (P.coact.rTensor H (P.coact m)) := by
        rw [← LinearMap.rTensor_comp_apply]
        rfl
    _ = _ := by
        rw [h, P.assoc_rTensor_coact, h']
        rfl

theorem counit_orbitForm (m : M) : counit (R := k) (P.orbitForm φ m) = φ m := by
  have h (z : M ⊗[k] H) : counit (R := k) (TensorProduct.lid k H (φ.rTensor H z)) =
      φ (TensorProduct.rid k M ((counit (R := k)).lTensor M z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]
  exact (h _).trans (congrArg φ (P.rid_lTensor_counit_coact m))

/-- The value of a form on the average of `m`. -/
theorem apply_reynolds (m : M) : φ (P.reynolds μ m) = μ (P.orbitForm φ m) := by
  have h (z : M ⊗[k] H) : φ (TensorProduct.rid k M (μ.lTensor M z)) =
      μ (TensorProduct.lid k H (φ.rTensor H z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]
  exact (congrArg φ (P.reynolds_apply μ m)).trans (h _)

end OrbitForm

namespace IsAlgebraCoaction

variable {B : Type*} [CommRing B] [Algebra k B] {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)

/-- For a free action two points with the same image differ by exactly one group element. -/
theorem existsUnique_translate (hμ : IsNormalizedIntegral μ) (hfree : Function.Surjective hP.shear)
    {R : Type*} [CommRing R] [Algebra k R] {x y : B →ₐ[k] R}
    (h : ∀ b ∈ P.invariants, x b = y b) :
    ∃! g : H →ₐ[k] R,
      (Algebra.TensorProduct.lift x g fun _ _ ↦ Commute.all _ _).comp hP.algHom = y := by
  let _ : Algebra hP.invariantSubalgebra R := (x.comp hP.invariantSubalgebra.val).toAlgebra
  let x' : B →ₐ[hP.invariantSubalgebra] R := { x with commutes' := fun _ ↦ rfl }
  let y' : B →ₐ[hP.invariantSubalgebra] R := { y with commutes' := fun b ↦ (h b b.2).symm }
  let e := AlgEquiv.ofBijective hP.shear (hP.bijective_shear hμ hfree)
  let θ : B ⊗[k] H →+* R :=
    ((Algebra.TensorProduct.lift x' y' fun _ _ ↦ Commute.all _ _).comp e.symm.toAlgHom).toRingHom
  have hθ (z) : θ (hP.shear z) = Algebra.TensorProduct.lift x' y' (fun _ _ ↦ Commute.all _ _) z :=
    congrArg _ (e.symm_apply_apply z)
  have hx (b : B) : θ (b ⊗ₜ 1) = x b := by
    have := hθ (b ⊗ₜ 1)
    rw [shear_tmul, hP.coact_one, mul_one, Algebra.TensorProduct.lift_tmul, map_one,
      mul_one] at this
    exact this
  have hy (b : B) : θ (P.coact b) = y b := by
    have := hθ (1 ⊗ₜ b)
    rw [shear_tmul, ← Algebra.TensorProduct.one_def, one_mul, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul] at this
    exact this
  let g : H →ₐ[k] R :=
    { θ.comp (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H).toRingHom with
      commutes' := fun c ↦ by
        have := hx (algebraMap k B c)
        rw [x.commutes, ← Algebra.TensorProduct.algebraMap_apply] at this
        exact (congrArg θ (AlgHom.commutes _ c)).trans this }
  have hg (z) : Algebra.TensorProduct.lift x g (fun _ _ ↦ Commute.all _ _) z = θ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b a =>
      rw [Algebra.TensorProduct.lift_tmul, ← hx]
      exact (map_mul θ (b ⊗ₜ 1) (1 ⊗ₜ a)).symm.trans (by simp)
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  refine ⟨g, AlgHom.ext fun b ↦ (hg _).trans (hy b), fun g' hg' ↦ AlgHom.ext fun a ↦ ?_⟩
  have key (z) : Algebra.TensorProduct.lift x g' (fun _ _ ↦ Commute.all _ _) (hP.shear z) =
      θ (hP.shear z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [shear_tmul, map_mul, map_mul, hx, hy]
      exact congrArg₂ _ (by simp) (DFunLike.congr_fun hg' c)
    | add z w hz hw => simp only [map_add, hz, hw]
  obtain ⟨z, hz⟩ := hfree (1 ⊗ₜ a)
  simpa [hz, g] using key z

section Tangent

variable {x : B →ₐ[k] k} {δ : B →ₗ[k] k} (hδ : ∀ a b, δ (a * b) = x a * δ b + x b * δ a)

include hP hδ

theorem orbitForm_mul (a b : B) : P.orbitForm δ (a * b) =
    P.orbitForm x.toLinearMap a * P.orbitForm δ b +
      P.orbitForm δ a * P.orbitForm x.toLinearMap b := by
  have h (u v : B ⊗[k] H) : TensorProduct.lid k H (δ.rTensor H (u * v)) =
      TensorProduct.lid k H (x.toLinearMap.rTensor H u) * TensorProduct.lid k H (δ.rTensor H v) +
        TensorProduct.lid k H (δ.rTensor H u) *
          TensorProduct.lid k H (x.toLinearMap.rTensor H v) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul b d => simp [hδ, add_smul, smul_smul, mul_comm]
      | add u v hu hv =>
        simp only [mul_add, map_add, hu, hv]
        ring
    | add u u' hu hu' =>
      simp only [add_mul, map_add, hu, hu']
      ring
  exact (congrArg (fun z ↦ TensorProduct.lid k H (δ.rTensor H z)) (hP.coact_mul a b)).trans (h _ _)

/-- A tangent vector that kills the invariants kills a function that vanishes on the orbit, if the
inverses of the coefficients of its translates are functions on the orbit. -/
theorem eq_zero_of_orbitForm_eq_zero (hμ : IsNormalizedIntegral μ) (h : ∀ b ∈ P.invariants, δ b = 0)
    {b : B} (hb : P.orbitForm x.toLinearMap b = 0)
    (hx : (HopfAlgebra.antipode k).lTensor B (P.coact b) ∈
      LinearMap.range ((P.orbitForm x.toLinearMap).lTensor B)) : δ b = 0 := by
  set o := P.orbitForm x.toLinearMap with ho
  obtain ⟨s, hs⟩ := o.rangeRestrict.exists_rightInverse_of_surjective o.range_rangeRestrict
  obtain ⟨τ, hτ⟩ := s.exists_extend
  have hτo : o ∘ₗ τ ∘ₗ o = o := LinearMap.ext fun c ↦ by
    have h1 := LinearMap.congr_fun hτ (o.rangeRestrict c)
    exact (congrArg o h1).trans (congrArg Subtype.val (LinearMap.congr_fun hs (o.rangeRestrict c)))
  have key (z : B ⊗[k] H) : μ (LinearMap.mul' k H (TensorProduct.map o
      (P.orbitForm δ ∘ₗ τ ∘ₗ HopfAlgebra.antipode k) z)) + μ (LinearMap.mul' k H
        (TensorProduct.map (P.orbitForm δ) (o ∘ₗ τ ∘ₗ HopfAlgebra.antipode k) z)) = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      have := h _ (P.reynolds_mem_invariants hμ (a * τ (HopfAlgebra.antipode k c)))
      rwa [apply_reynolds, orbitForm_mul hP hδ, map_add] at this
    | add z w hz hw => simp only [map_add, add_add_add_comm, hz, hw, add_zero]
  obtain ⟨w, hw⟩ := hx
  have h1 : TensorProduct.map (P.orbitForm δ) (o ∘ₗ τ ∘ₗ HopfAlgebra.antipode k) (P.coact b) =
      TensorProduct.map (P.orbitForm δ) (HopfAlgebra.antipode k) (P.coact b) := by
    rw [← LinearMap.rTensor_comp_lTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_apply, ← hw,
      ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, hτo]
  have h' := key (P.coact b)
  rw [h1, ← LinearMap.lTensor_comp_rTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
    LinearMap.comp_apply, rTensor_orbitForm_coact, rTensor_orbitForm_coact, hb, map_zero, map_zero,
    map_zero, map_zero, zero_add, HopfAlgebra.mul_antipode_lTensor_comul_apply, counit_orbitForm,
    Algebra.algebraMap_eq_smul_one, map_smul, hμ.map_one, smul_eq_mul, mul_one] at h'
  exact h'

/-- **A tangent vector that kills the invariants is tangent to the orbit**, if this is closed with
trivial stabiliser. -/
theorem exists_pointDerivation (hμ : IsNormalizedIntegral μ)
    (hx : Function.Surjective (hP.orbitMap x)) (h : ∀ b ∈ P.invariants, δ b = 0) :
    ∃ ξ : HopfAlgebra.PointDerivation k H, ∀ b, δ b =
      TensorProduct.rid k k
      (TensorProduct.map x.toLinearMap (HopfAlgebra.PointDerivation.toForm k H ξ) (P.coact b)) := by
  have hψ (z : k ⊗[k] B) : TensorProduct.lid k H (hP.orbitMap x z) =
      P.orbitForm x.toLinearMap (TensorProduct.lid k B z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r b =>
      rw [TensorProduct.lid_tmul, map_smul, orbitMap_tmul]
      refine (map_mul (Algebra.TensorProduct.lid k H) _ _).trans ?_
      rw [Algebra.TensorProduct.lid_tmul, smul_one_mul]
      rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have hx' : Function.Surjective (P.orbitForm x.toLinearMap) := fun c ↦ by
    obtain ⟨z, hz⟩ := hx (1 ⊗ₜ c)
    exact ⟨_, (hψ z).symm.trans (by simp [hz])⟩
  have hmul (a b) : P.orbitForm x.toLinearMap (a * b) =
      P.orbitForm x.toLinearMap a * P.orbitForm x.toLinearMap b :=
    map_mul ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      ((Algebra.TensorProduct.map x (AlgHom.id k H)).comp hP.algHom)) a b
  obtain ⟨τ, hτ⟩ := (P.orbitForm x.toLinearMap).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hx')
  have key (b) : δ (τ (P.orbitForm x.toLinearMap b)) = δ b := by
    rw [← sub_eq_zero, ← map_sub]
    refine eq_zero_of_orbitForm_eq_zero hP hδ hμ h ?_ (LinearMap.lTensor_surjective B hx' _)
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hτ _
  refine ⟨.mk (δ ∘ₗ τ) fun a c ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hx' a
    obtain ⟨c, rfl⟩ := hx' c
    rw [← hmul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, key, key, key, hδ,
      counit_orbitForm, counit_orbitForm, mul_comm (δ a)]
    rfl
  · have h' (ξ : H →ₗ[k] k) (z : B ⊗[k] H) :
        TensorProduct.rid k k (TensorProduct.map x.toLinearMap ξ z) =
          ξ (TensorProduct.lid k H (x.toLinearMap.rTensor H z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a c => simp [mul_comm]
      | add z w hz hw => simp only [map_add, hz, hw]
    exact (key b).symm.trans (h' (δ ∘ₗ τ) (P.coact b)).symm

end Tangent

end IsAlgebraCoaction

end RightComodule
