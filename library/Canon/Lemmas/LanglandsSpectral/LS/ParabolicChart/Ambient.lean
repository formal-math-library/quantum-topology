import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# A closed subgroup with a quasi-affine orbit

A closed subgroup of a group with a normalised integral is a closed subgroup of its product with
the multiplicative group, which still has a normalised integral, in which its cosets are
quasi-affine: its semi-invariants become invariants after twisting by the character.

## Main results

* `LanglandsSpectral.exists_ambient_orbitChart`
-/

noncomputable section

universe u

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction DerivedGeometry

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

/-- A pair of a map of Hopf algebras and a grouplike unit is a map from the functions on the product
with the multiplicative group. -/
theorem exists_bialgHom_prod_multiplicative (π : H →ₐc[k] H') {u : H'ˣ}
    (hu : comul (R := k) (u : H') = (u : H') ⊗ₜ[k] (u : H')) (hε : counit (R := k) (u : H') = 1) :
    ∃ π' : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₐc[k] H', ∀ (h : H) (n : ℤ),
      π' (h ⊗ₜ AddMonoidAlgebra.single n 1) = π h * ((u ^ n : H'ˣ) : H') := by
  let χ : AddMonoidAlgebra k ℤ →ₐ[k] H' :=
    AddMonoidAlgebra.lift k H' ℤ ((Units.coeHom H').comp (zpowersHom _ u))
  have hχ : ∀ n : ℤ, χ (AddMonoidAlgebra.single n 1) = ((u ^ n : H'ˣ) : H') := fun n ↦ by
    simp [χ]
  let f : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₐ[k] H' :=
    Algebra.TensorProduct.lift (π : H →ₐ[k] H') χ fun _ _ ↦ Commute.all _ _
  have hΔ : ∀ n : ℤ, comul (R := k) ((u ^ n : H'ˣ) : H') =
      ((u ^ n : H'ˣ) : H') ⊗ₜ[k] ((u ^ n : H'ˣ) : H') := fun n ↦ by
    have e : Units.map (Bialgebra.comulAlgHom k H' : H' →* H' ⊗[k] H') u =
        Units.map (Algebra.TensorProduct.includeLeft : H' →ₐ[k] H' ⊗[k] H').toMonoidHom u *
          Units.map (Algebra.TensorProduct.includeRight : H' →ₐ[k] H' ⊗[k] H').toMonoidHom u :=
      Units.ext (by simpa using hu)
    have := congrArg (fun x : (H' ⊗[k] H')ˣ ↦ ((x ^ n : (H' ⊗[k] H')ˣ) : H' ⊗[k] H')) e
    simpa [mul_zpow, ← map_zpow] using this
  have hεn : ∀ n : ℤ, counit (R := k) ((u ^ n : H'ˣ) : H') = 1 := fun n ↦ by
    have e : Units.map (Bialgebra.counitAlgHom k H' : H' →* k) u = 1 :=
      Units.ext (by simpa using hε)
    have := congrArg (fun x : kˣ ↦ ((x ^ n : kˣ) : k)) e
    simpa [← map_zpow] using this
  refine ⟨BialgHom.ofAlgHom f ?_ ?_, fun h n ↦ ?_⟩
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun h ↦ ?_)
      (AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _))
    · simp [f]
    · simpa [f, hχ, TensorProduct.counit_tmul, AddMonoidAlgebra.counit_single] using hεn n
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun h ↦ ?_)
      (AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _))
    · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Bialgebra.comulAlgHom_apply]
      rw [show f (h ⊗ₜ[k] 1) = π h by simp [f],
        ← CoalgHomClass.map_comp_comul_apply π h, TensorProduct.comul_tmul,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      induction comul (R := k) h using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
      | tmul a b => simp [f]
    · simp [f, hχ, hΔ, TensorProduct.comul_tmul,
        Algebra.TensorProduct.one_def]
  · simp [f, hχ]

/-- The product with the multiplicative group has a normalised integral. -/
theorem exists_isNormalizedIntegral_prod_multiplicative {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) :
    ∃ μ' : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₗ[k] k, IsNormalizedIntegral μ' := by
  let δ : AddMonoidAlgebra k ℤ →ₗ[k] k :=
    Finsupp.lapply (0 : ℤ) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hδ : ∀ n : ℤ, δ (AddMonoidAlgebra.single n 1) = if n = 0 then 1 else 0 := fun n ↦ by
    simp [δ, Finsupp.single_apply]
  let ν : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map μ δ
  refine ⟨ν, ⟨by simp [ν, hμ.map_one, AddMonoidAlgebra.one_def, hδ, Algebra.TensorProduct.one_def],
    fun x ↦ ?_⟩⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | tmul h p =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, add_smul, ha, hb]
    | single n r =>
      have key : TensorProduct.rid k (H ⊗[k] AddMonoidAlgebra k ℤ)
          (ν.lTensor (H ⊗[k] AddMonoidAlgebra k ℤ)
          (comul (h ⊗ₜ AddMonoidAlgebra.single n (1 : k)))) =
          ν (h ⊗ₜ AddMonoidAlgebra.single n (1 : k)) • (1 : (H ⊗[k] AddMonoidAlgebra k ℤ)) := by
        have h₁ : ∀ z : H ⊗[k] H, TensorProduct.rid k (H ⊗[k] AddMonoidAlgebra k ℤ)
            (ν.lTensor (H ⊗[k] AddMonoidAlgebra k ℤ)
            (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k H H
              (AddMonoidAlgebra k ℤ)
              (AddMonoidAlgebra k ℤ) (z ⊗ₜ (AddMonoidAlgebra.single n (1 : k) ⊗ₜ
                AddMonoidAlgebra.single n (1 : k))))) =
            TensorProduct.rid k H (μ.lTensor H z) ⊗ₜ
              (δ (AddMonoidAlgebra.single n 1) • AddMonoidAlgebra.single n (1 : k)) := fun z ↦ by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
          | tmul a b =>
            simp [-AddMonoidAlgebra.smul_single, ν,
              smul_tmul', tmul_smul, smul_smul, mul_comm]
        rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single]
        simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
          TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
        rw [h₁, hμ.contract]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [ν, hδ, smul_tmul', AddMonoidAlgebra.one_def]
        · simp [ν, hδ, hn]
      rw [show AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        tmul_smul, map_smul, map_smul, map_smul, key, map_smul, smul_smul, smul_eq_mul]

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]

/-- **A closed subgroup is a closed subgroup with quasi-affine cosets in a group with a normalised
integral.** -/
theorem exists_ambient_orbitChart (π : H →ₐc[k] H') (hπ : Function.Surjective π) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) :
    ∃ (G : Type u) (_ : CommRing G) (_ : HopfAlgebra k G) (_ : Algebra.FiniteType k G)
      (π' : G →ₐc[k] H') (μ' : G →ₗ[k] k),
      Function.Surjective π' ∧ IsNormalizedIntegral μ' ∧ Nonempty (OrbitChart π') := by
  have : Algebra.FiniteType k H' :=
    (inferInstance : Algebra.FiniteType k H).of_surjective (π : H →ₐ[k] H') hπ
  obtain ⟨_, m, v, e, ⟨u, rfl⟩, hΔ, hε, he, hve, hvu, hspan, hint⟩ := exists_semiInvariants π hπ
  obtain ⟨π', hπ'⟩ := exists_bialgHom_prod_multiplicative π hΔ hε
  obtain ⟨μ', hμ'⟩ := exists_isNormalizedIntegral_prod_multiplicative hμ
  let i : H →ₐ[k] (H ⊗[k] AddMonoidAlgebra k ℤ) := Algebra.TensorProduct.includeLeft
  have hi : ∀ h, π' (i h) = π h := fun h ↦ by
    simpa [i, AddMonoidAlgebra.one_def] using hπ' h 0
  have hπ's : Function.Surjective π' := fun y ↦ ⟨i (hπ y).choose, (hi _).trans (hπ y).choose_spec⟩
  let t : AddMonoidAlgebra k ℤ := AddMonoidAlgebra.single (-1) 1
  let b : Fin m → (H ⊗[k] AddMonoidAlgebra k ℤ) := fun j ↦ v j ⊗ₜ t
  have hiΔ : ∀ h, Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] AddMonoidAlgebra k ℤ))
      (π' : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₐ[k] H') (comul (i h)) =
      i.toLinearMap.rTensor H' ((subgroupCoaction π).coact h) := fun h ↦ by
    show Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] AddMonoidAlgebra k ℤ))
      (π' : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₐ[k] H') (comul (h ⊗ₜ 1)) = _
    rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    show _ = i.toLinearMap.rTensor H'
      (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] H') (comul h))
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, add_tmul, ha, hc]
    | tmul a c =>
      simp only [Algebra.TensorProduct.map_tmul,
        LinearMap.rTensor_tmul]
      exact congrArg (_ ⊗ₜ ·) (hi c)
  have hbe : ∀ j, comul (R := k) (b j) = ∑ l, (e j l ⊗ₜ[k] t) ⊗ₜ[k] b l := fun j ↦ by
    simp [b, t, TensorProduct.comul_tmul, hve, sum_tmul, map_sum]
  have hb : ∀ j, (subgroupCoaction π').coact (b j) = b j ⊗ₜ 1 := fun j ↦ by
    have h1 : b j = i (v j) * ((1 : H) ⊗ₜ[k] t) := by simp [b, i]
    show Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] AddMonoidAlgebra k ℤ))
      (π' : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₐ[k] H') (comul (b j)) = _
    rw [h1, Bialgebra.comul_mul, map_mul, hiΔ, hvu]
    have h2 : Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] AddMonoidAlgebra k ℤ))
        (π' : (H ⊗[k] AddMonoidAlgebra k ℤ) →ₐ[k] H')
        (comul ((1 : H) ⊗ₜ[k] t)) = ((1 : H) ⊗ₜ[k] t) ⊗ₜ[k] ((u ^ (-1 : ℤ) : H'ˣ) : H') := by
      simp [t, TensorProduct.comul_tmul, hπ',
        Algebra.TensorProduct.one_def]
    rw [h2, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, zpow_neg_one,
      Units.mul_inv]
    rfl
  have ht : IsUnit ((1 : H) ⊗ₜ[k] t) := IsUnit.of_mul_eq_one
    ((1 : H) ⊗ₜ[k] AddMonoidAlgebra.single (1 : ℤ) (1 : k))
    (by simp [t, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def,
      Algebra.TensorProduct.one_def])
  have hspan' : Ideal.span (Set.range b) = ⊤ := by
    rw [show Set.range b = (fun x ↦ x * ((1 : H) ⊗ₜ[k] t)) '' Set.range fun j ↦ i (v j) from by
        rw [← Set.range_comp]; exact congrArg Set.range (funext fun j ↦ by simp [b, i])]
    refine top_le_iff.1 ((congrArg (Ideal.map i) hspan).ge.trans' (Ideal.map_top _).ge |>.trans ?_)
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact (Ideal.mul_unit_mem_iff_mem _ ht).1 (Ideal.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    Algebra.FiniteType.trans (A := (H ⊗[k] AddMonoidAlgebra k ℤ))
      (inferInstance : Algebra.FiniteType k H)
      (inferInstance : Algebra.FiniteType H (H ⊗[k] AddMonoidAlgebra k ℤ))
  refine ⟨(H ⊗[k] AddMonoidAlgebra k ℤ), inferInstance, inferInstance, this, π', μ', hπ's, hμ',
    exists_orbitChart π' hπ's (m := m) (b := b) (e := fun j l ↦ e j l ⊗ₜ t) ⟨fun j l ↦ ?_,
      fun j l ↦ ?_⟩ hbe hb hspan' fun j ↦ ?_⟩
  · simp [t, TensorProduct.comul_tmul, he.1, sum_tmul, map_sum]
  · simp [t, TensorProduct.counit_tmul, he.2]
  · have hvs : (subgroupCoaction π).IsSemiInvariant (v j) := ⟨u, u.isUnit, hvu j⟩
    obtain ⟨φ, hφ⟩ := hint j hvs
    have hf : IsUnit
        (algebraMap (H ⊗[k] AddMonoidAlgebra k ℤ) (Localization.Away (b j)) (i (v j))) := by
      have h := IsLocalization.Away.algebraMap_isUnit (b j) (S := Localization.Away (b j))
      rw [show b j = i (v j) * ((1 : H) ⊗ₜ[k] t) by simp [b, i]] at h ⊢
      rw [map_mul] at h
      exact isUnit_of_mul_isUnit_left h
    exact exists_isTotalIntegral_away_map (isAlgebraCoaction_subgroupCoaction π)
      (isAlgebraCoaction_subgroupCoaction π') i
      (LinearMap.ext fun h ↦ (hiΔ h).symm) hvs _ hf hφ

end LanglandsSpectral
