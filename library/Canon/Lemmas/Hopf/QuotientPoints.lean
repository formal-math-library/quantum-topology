/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.GeometricPoints
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# A closed subgroup as a group of its own

Let `I` be a Hopf ideal of the Hopf algebra `A` over a field `k`, so that `A ⧸ I` is the
coordinate ring of a closed subgroup `H` of the group `G = Spec A`, and let `K` be an extension
of `k`.

* `HopfPoint.baseChangeMk I K`: restriction of functions from `G` to `H`, after base change to
  `K`; a surjective homomorphism of bialgebras with kernel the base change of `I`.
* `HopfPoint.quotientBaseChangeEquiv I K`: the coordinate ring of the base change of `H` is the
  quotient of that of `G` by the base change of `I`.
* `HopfPoint.pointsOfQuotient I R`: the points of `H` are points of `G`; this homomorphism of
  groups is injective and its image consists of the points that vanish on `I`.
-/

open scoped TensorProduct

open WithConv

noncomputable section

namespace HopfPoint

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
  [I.IsHopfIdeal k] (K : Type*) [Field K] [Algebra k K]

/-- Restriction of functions from a group to the closed subgroup cut out by the Hopf ideal `I`,
after base change to `K`: a homomorphism of bialgebras. -/
def baseChangeMk : K ⊗[k] A →ₐc[K] K ⊗[k] (A ⧸ I) :=
  Bialgebra.TensorProduct.map (BialgHom.id K K) (Bialgebra.Quotient.mkBialgHom I)

/-- On a pure tensor `c ⊗ₜ a`, `baseChangeMk` replaces `a` by its class modulo `I`. -/
theorem baseChangeMk_tmul (c : K) (a : A) :
    baseChangeMk k I K (c ⊗ₜ[k] a) = c ⊗ₜ[k] Ideal.Quotient.mk I a :=
  rfl

/-- As a map, `baseChangeMk` is the base change to `K` of the quotient map of `I`. -/
theorem baseChangeMk_apply (b : K ⊗[k] A) :
    baseChangeMk k I K b =
      Algebra.TensorProduct.map (AlgHom.id k K) (Ideal.Quotient.mkₐ k I) b := by
  induction b using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c a => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The map `baseChangeMk` is surjective. -/
theorem baseChangeMk_surjective : Function.Surjective (baseChangeMk k I K) := fun y => by
  obtain ⟨b, rfl⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id k K)
    (Ideal.Quotient.mkₐ k I) Function.surjective_id (Ideal.Quotient.mkₐ_surjective k I) y
  exact ⟨b, baseChangeMk_apply k I K b⟩

/-- The functions that vanish on the base change of the subgroup are those of the base change
of its ideal. -/
theorem baseChangeMk_eq_zero_iff (b : K ⊗[k] A) :
    baseChangeMk k I K b = 0 ↔
      b ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) := by
  have h := Algebra.TensorProduct.lTensor_ker (A := K) (g := Ideal.Quotient.mkₐ k I)
    (Ideal.Quotient.mkₐ_surjective k I)
  have hk : RingHom.ker (Ideal.Quotient.mkₐ k I) = I := Ideal.ext fun a => by
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rw [hk] at h
  rw [← h, RingHom.mem_ker, baseChangeMk_apply]

/-- Restriction of functions to the base change of the subgroup, on the quotient by the base
change of its ideal. -/
def quotientBaseChangeHom :
    ((K ⊗[k] A) ⧸ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) →ₐ[K]
      K ⊗[k] (A ⧸ I) :=
  Ideal.Quotient.liftₐ _ (baseChangeMk k I K : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ I))
    fun b hb => (baseChangeMk_eq_zero_iff k I K b).2 hb

/-- On the class of `b`, `quotientBaseChangeHom` is `baseChangeMk` of `b`. -/
theorem quotientBaseChangeHom_mk (b : K ⊗[k] A) :
    quotientBaseChangeHom k I K (Ideal.Quotient.mk _ b) = baseChangeMk k I K b :=
  rfl

/-- The map `quotientBaseChangeHom`, from the quotient by the base change of `I` to the base change
of the quotient by `I`, is bijective. -/
theorem quotientBaseChangeHom_bijective : Function.Bijective (quotientBaseChangeHom k I K) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [quotientBaseChangeHom_mk, baseChangeMk_eq_zero_iff] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.2 hy
  · obtain ⟨b, rfl⟩ := baseChangeMk_surjective k I K y
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩

/-- The coordinate ring of the base change of a closed subgroup is the quotient of the
coordinate ring of the base change of the group by the base change of the ideal. -/
def quotientBaseChangeEquiv :
    ((K ⊗[k] A) ⧸ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) ≃ₐ[K]
      K ⊗[k] (A ⧸ I) :=
  AlgEquiv.ofBijective (quotientBaseChangeHom k I K) (quotientBaseChangeHom_bijective k I K)

/-- On the class of `b`, `quotientBaseChangeEquiv` is `baseChangeMk` of `b`. -/
theorem quotientBaseChangeEquiv_mk (b : K ⊗[k] A) :
    quotientBaseChangeEquiv k I K (Ideal.Quotient.mk _ b) = baseChangeMk k I K b :=
  rfl

variable {K} (R : Type*) [CommRing R] [Algebra K R]

/-- Composed with `baseChangeMk`, the unit for convolution of the algebra maps from `K ⊗[k] (A ⧸ I)`
to `R` is the unit for convolution of the algebra maps from `K ⊗[k] A` to `R`. -/
theorem one_comp_baseChangeMk :
    ((1 : WithConv (K ⊗[k] (A ⧸ I) →ₐ[K] R)).ofConv.comp
      (baseChangeMk k I K : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ I))) =
      (1 : WithConv (K ⊗[k] A →ₐ[K] R)).ofConv := by
  refine AlgHom.ext fun b => ?_
  have h : Coalgebra.counit (R := K) (baseChangeMk k I K b) = Coalgebra.counit (R := K) b :=
    CoalgHomClass.counit_comp_apply (baseChangeMk k I K) b
  exact congrArg (algebraMap K R) h

/-- A point of a closed subgroup is a point of the group: the homomorphism from the group of
points of the subgroup, a group scheme of its own, to the group of points of the group. -/
def pointsOfQuotient :
    (WithConv (K ⊗[k] (A ⧸ I) →ₐ[K] R))ˣ →* (WithConv (K ⊗[k] A →ₐ[K] R))ˣ :=
  Units.map
    { toFun := fun f => toConv (f.ofConv.comp
        (baseChangeMk k I K : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ I)))
      map_one' := WithConv.ofConv_injective (one_comp_baseChangeMk k I R)
      map_mul' := fun f g => WithConv.ofConv_injective
        (AlgHom.convMul_comp_bialgHom_distrib f g (baseChangeMk k I K)) }

variable {k I R}

/-- The value of `pointsOfQuotient k I R u` at `b` is the value of `u` at `baseChangeMk k I K b`. -/
theorem pointsOfQuotient_apply (u : (WithConv (K ⊗[k] (A ⧸ I) →ₐ[K] R))ˣ) (b : K ⊗[k] A) :
    (pointsOfQuotient k I R u).val.ofConv b = u.val.ofConv (baseChangeMk k I K b) :=
  rfl

/-- The homomorphism `pointsOfQuotient` from the points of a closed subgroup to the points of the
group is injective. -/
theorem pointsOfQuotient_injective :
    Function.Injective (pointsOfQuotient k I (K := K) R) := fun u v h =>
  ext fun y => by
    obtain ⟨b, rfl⟩ := baseChangeMk_surjective k I K y
    rw [← pointsOfQuotient_apply, ← pointsOfQuotient_apply, h]

/-- A point of the subgroup vanishes on the ideal of the subgroup. -/
theorem pointsOfQuotient_apply_eq_zero (u : (WithConv (K ⊗[k] (A ⧸ I) →ₐ[K] R))ˣ)
    {b : K ⊗[k] A}
    (hb : b ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) :
    (pointsOfQuotient k I R u).val.ofConv b = 0 := by
  rw [pointsOfQuotient_apply, (baseChangeMk_eq_zero_iff k I K b).2 hb, map_zero]

/-- Every point of the group that vanishes on the ideal of the subgroup is a point of the
subgroup. -/
theorem exists_pointsOfQuotient_eq {h : (WithConv (K ⊗[k] A →ₐ[K] R))ˣ}
    (hh : ∀ b ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A),
      h.val.ofConv b = 0) :
    ∃ u, pointsOfQuotient k I R u = h :=
  ⟨ofAlgHom ((Ideal.Quotient.liftₐ _ h.val.ofConv hh).comp
      (quotientBaseChangeEquiv k I K).symm.toAlgHom), ext fun b => by
    rw [pointsOfQuotient_apply]
    change Ideal.Quotient.liftₐ _ h.val.ofConv hh
      ((quotientBaseChangeEquiv k I K).symm (baseChangeMk k I K b)) = _
    rw [← quotientBaseChangeEquiv_mk, AlgEquiv.symm_apply_apply]
    rfl⟩

end HopfPoint
