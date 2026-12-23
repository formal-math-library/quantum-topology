/-
The radical of a group and the radical of its Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Solvable
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SolvableLie
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The radical of a group and of its Lie algebra

In characteristic zero the radical of the Lie algebra of a group generates a smooth connected
solvable normal subgroup, and such a subgroup has a solvable ideal as its Lie algebra.  So the
radical of the group is trivial exactly when that of the Lie algebra is.

## Main results

* `HopfAlgebra.isLeast_ker_counit_iff`: the statement over an algebraically closed field.
* `HopfAlgebra.isRadical_ker_counit_iff`: the statement for the radical over an algebraic closure.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

/-- A semilinear isomorphism of Lie algebras carries a trivial radical to a trivial radical. -/
theorem LieAlgebra.HasTrivialRadical.of_semilinear {R S L M : Type*} [CommRing R] [CommRing S]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra S M] [LieAlgebra.HasTrivialRadical R L]
    (σ : R → S) (ψ : L ≃+ M) (hsmul : ∀ r x, ψ (r • x) = σ r • ψ x)
    (hlie : ∀ x y, ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆) : LieAlgebra.HasTrivialRadical S M := by
  refine (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals S M).2 fun I hI ↦ ?_
  let J : LieIdeal R L :=
    { carrier := {x | ψ x ∈ I}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ show ψ (a + b) ∈ I from (map_add ψ a b).symm ▸ add_mem ha hb
      smul_mem' := fun r x hx ↦ show ψ (r • x) ∈ I from (hsmul r x).symm ▸ I.smul_mem _ hx
      lie_mem := fun {x y} hy ↦ show ψ ⁅x, y⁆ ∈ I from (hlie x y).symm ▸ I.lie_mem hy }
  have hJ : IsLieAbelian J := ⟨fun x y ↦ Subtype.ext (ψ.injective (by
    have := congrArg Subtype.val (hI.trivial ⟨ψ x, x.2⟩ ⟨ψ y, y.2⟩)
    simpa [hlie] using this))⟩
  have h := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals R L).1 inferInstance J hJ
  refine eq_bot_iff.2 fun y hy ↦ ?_
  have h1 : ψ.symm y ∈ J := show ψ (ψ.symm y) ∈ I by rwa [ψ.apply_symm_apply]
  rw [h, LieSubmodule.mem_bot] at h1
  simpa using h1

namespace HopfAlgebra

section BaseChange

variable {k K H : Type*} [Field k] [Field K] [Algebra k K] [CommRing H] [HopfAlgebra k H]

/-- The point derivations of a base change along an isomorphism of fields are those of the
group. -/
def pointDerivationBaseChange (e : k ≃ₐ[k] K) :
    PointDerivation K (K ⊗[k] H) ≃+ PointDerivation k H where
  toFun ξ := PointDerivation.mk (e.symm.toLinearMap ∘ₗ
      (PointDerivation.toForm K (K ⊗[k] H) ξ).restrictScalars k ∘ₗ TensorProduct.mk k K H 1)
    fun a b ↦ by
      have h := PointDerivation.toForm_mul ξ ((1 : K) ⊗ₜ[k] a) (1 ⊗ₜ[k] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
      have he : ∀ c : k, e.symm (algebraMap k K c) = c := e.symm.commutes
      simp [h, Algebra.smul_def, he]
  invFun η := PointDerivation.mk
      (LinearMap.liftBaseChange K (e.toLinearMap ∘ₗ PointDerivation.toForm k H η)) fun a b ↦ by
    have he : ∀ c : k, e c = algebraMap k K c := e.commutes
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
    | tmul c x =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]; ring
      | tmul d y =>
        simp [PointDerivation.toForm_mul, Algebra.smul_def, he]
        ring
  left_inv ξ := PointDerivation.ext fun a ↦ by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c x =>
      have h := map_smul (PointDerivation.toForm K (K ⊗[k] H) ξ) c (1 ⊗ₜ[k] x)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
      exact (LinearMap.liftBaseChange_tmul ..).trans
        ((congrArg (c • ·) (e.apply_symm_apply _)).trans h.symm)
  right_inv η := PointDerivation.ext fun a ↦
    (congrArg e.symm ((LinearMap.liftBaseChange_tmul ..).trans (one_smul K _))).trans
      (e.symm_apply_apply _)
  map_add' ξ η := PointDerivation.ext fun a ↦ map_add e.symm _ _

/-- The values of a point derivation of a base change. -/
theorem toForm_pointDerivationBaseChange (e : k ≃ₐ[k] K) (ξ : PointDerivation K (K ⊗[k] H))
    (a : H) : PointDerivation.toForm k H (pointDerivationBaseChange e ξ) a =
      e.symm (PointDerivation.toForm K (K ⊗[k] H) ξ (1 ⊗ₜ[k] a)) :=
  rfl

/-- The comparison with a base change is semilinear. -/
theorem pointDerivationBaseChange_smul (e : k ≃ₐ[k] K) (c : K)
    (ξ : PointDerivation K (K ⊗[k] H)) :
    pointDerivationBaseChange e (c • ξ) = e.symm c • pointDerivationBaseChange e ξ :=
  PointDerivation.ext fun a ↦ by simp [toForm_pointDerivationBaseChange]

/-- The comparison with a base change preserves brackets. -/
theorem pointDerivationBaseChange_lie (e : k ≃ₐ[k] K) (ξ η : PointDerivation K (K ⊗[k] H)) :
    pointDerivationBaseChange e ⁅ξ, η⁆ =
      ⁅pointDerivationBaseChange e ξ, pointDerivationBaseChange e η⁆ := by
  have h : ∀ (ξ η : PointDerivation K (K ⊗[k] H)) (a : H),
      e.symm ((toConv (PointDerivation.toForm K (K ⊗[k] H) ξ) *
        toConv (PointDerivation.toForm K (K ⊗[k] H) η)).ofConv (1 ⊗ₜ[k] a)) =
      (toConv (PointDerivation.toForm k H (pointDerivationBaseChange e ξ)) *
        toConv (PointDerivation.toForm k H (pointDerivationBaseChange e η))).ofConv a :=
    fun ξ η a ↦ by
      rw [LinearMap.convMul_apply, LinearMap.convMul_apply, TensorProduct.comul_tmul,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul x y => simp [toForm_pointDerivationBaseChange]
  exact PointDerivation.ext fun a ↦ by
    rw [toForm_pointDerivationBaseChange, PointDerivation.toForm_lie, PointDerivation.toForm_lie,
      map_sub]
    exact congrArg₂ (· - ·) (h ξ η a) (h η ξ a)

end BaseChange

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

attribute [local instance 100] LieRing.ofAssociativeRing

omit [CharZero k] [IsAlgClosed k] in
/-- The adjoint action of a point of the group keeps the radical of the Lie algebra. -/
theorem adjoint_mem_radical (g : H →ₐ[k] k) {ξ : PointDerivation k H}
    (hξ : ξ ∈ LieAlgebra.radical k (PointDerivation k H)) :
    PointDerivation.adjoint g ξ ∈ LieAlgebra.radical k (PointDerivation k H) := by
  let ψ : PointDerivation k H →ₗ⁅k⁆ PointDerivation k H :=
    { PointDerivation.adjoint (pointInv g) with
      map_lie' := PointDerivation.adjoint_bracket _ _ _ }
  have hψ : ∀ η, ψ (PointDerivation.adjoint g η) = η := PointDerivation.adjoint_pointInv_adjoint g
  have hinj : Function.Injective ψ := LinearMap.injective_iff_surjective.2 fun η ↦ ⟨_, hψ η⟩
  let I := LieIdeal.comap ψ (LieAlgebra.radical k (PointDerivation k H))
  let f : I →ₗ⁅k⁆ LieAlgebra.radical k (PointDerivation k H) :=
    { toFun := fun y ↦ ⟨ψ y, y.2⟩
      map_add' := fun y z ↦ Subtype.ext (map_add ψ _ _)
      map_smul' := fun c y ↦ Subtype.ext (map_smul ψ c _)
      map_lie' := fun {y z} ↦ Subtype.ext (LieHom.map_lie ψ _ _) }
  have hf : Function.Injective f := fun y z h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
  refine (LieAlgebra.LieIdeal.solvable_iff_le_radical k _ I).1 hf.lieAlgebra_isSolvable ?_
  change ψ (PointDerivation.adjoint g ξ) ∈ LieAlgebra.radical k (PointDerivation k H)
  rwa [hψ]

/-- A subspace of the Lie algebra that the adjoint action keeps generates a smooth connected
normal subgroup. -/
theorem isSmoothConnectedNormal_generatedIdeal {s : Submodule k (PointDerivation k H)}
    (hs : ∀ g : H →ₐ[k] k, ∀ ξ ∈ s, PointDerivation.adjoint g ξ ∈ s) :
    IsSmoothConnectedNormal k (generatedIdeal s) where
  isHopfIdeal := isHopfIdeal_generatedIdeal s
  smooth := smooth_generatedIdeal s
  connected := connectedSpace_generatedIdeal s
  normal := generatedIdeal_normal s hs

omit [CharZero k] [Algebra.FiniteType k H] in
/-- Conjugation by a point keeps the ideal of a normal subgroup. -/
theorem IsSmoothConnectedNormal.pointConjugation_mem {J : Ideal H}
    (hJ : IsSmoothConnectedNormal k J) (g : H →ₐ[k] k) {a : H} (ha : a ∈ J) :
    pointConjugation g a ∈ J := by
  have := hJ.smooth
  let u : WithConv (H →ₐ[k] k) → (WithConv (H →ₐ[k] k))ˣ := fun x ↦
    ⟨x, x⁻¹, mul_inv_cancel x, inv_mul_cancel x⟩
  have key : ∀ h : H →ₐ[k] k, (∀ b ∈ J, h b = 0) → h (pointConjugation g a) = 0 := fun h hh ↦ by
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact (apply_rightShift (pointInv g) (toConv g * toConv h).ofConv a).trans
      (hJ.normal k (u (toConv g)) (u (toConv h)) hh a ha)
  exact Ideal.Quotient.eq_zero_iff_mem.1
    (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun p ↦
      key (p.comp (Ideal.Quotient.mkₐ k J)) fun b hb ↦
        (congrArg p (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans (map_zero p))

/-- The Lie algebra of a normal subgroup is an ideal. -/
theorem IsSmoothConnectedNormal.lie_mem_idealLie {J : Ideal H} [J.IsHopfIdeal k]
    (hJ : IsSmoothConnectedNormal k J) (ξ : PointDerivation k H) {η : PointDerivation k H}
    (hη : η ∈ idealLie k J) : ⁅ξ, η⁆ ∈ idealLie k J := fun a ha ↦ by
  have : IsReduced H := isReduced_of_charZero (k := k)
  have h0 : adjointCoefficient η a = 0 := OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g ↦ by
    rw [apply_adjointCoefficient, PointDerivation.adjoint_apply]
    exact hη _ (hJ.pointConjugation_mem g ha)
  exact (pointDerivation_tmul_conjugationCoaction ξ η a).symm.trans
    ((congrArg _ h0).trans (map_zero _))

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The zero subspace generates the trivial subgroup. -/
theorem generatedIdeal_bot : generatedIdeal (⊥ : Submodule k (PointDerivation k H)) =
    RingHom.ker (Bialgebra.counitAlgHom k H) := by
  refine le_antisymm (generatedIdeal_le_ker_counit _) fun a ha ↦
    (mem_generatedIdeal _).2 fun φ hφ ↦ ?_
  have h0 : (fun ξ : PointDerivation k H ↦ toConv (PointDerivation.toForm k H ξ)) ''
      ((⊥ : Submodule k (PointDerivation k H)) : Set (PointDerivation k H)) = {0} := by
    simp
  rw [generatedDistributions, h0] at hφ
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (by simpa using hφ)
  rw [LinearMap.convAlgebraMap_apply, show counit (R := k) a = 0 from ha, map_zero, smul_zero]

/-- Over an algebraically closed field of characteristic zero the trivial subgroup is the largest
smooth connected normal subgroup with solvable points exactly when the Lie algebra has no solvable
ideal besides zero. -/
theorem isLeast_ker_counit_iff :
    IsLeast {J : Ideal H | IsSmoothConnectedNormal k J ∧ Group.IsSolvable (pointsOn k J)}
        (RingHom.ker (Bialgebra.counitAlgHom k H)) ↔
      LieAlgebra.HasTrivialRadical k (PointDerivation k H) := by
  refine ⟨fun h ↦ ⟨eq_bot_iff.2 fun ξ hξ ↦ ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · let L := (LieAlgebra.radical k (PointDerivation k H)).toLieSubalgebra
    have : LieAlgebra.IsSolvable L :=
      inferInstanceAs (LieAlgebra.IsSolvable (LieAlgebra.radical k (PointDerivation k H)))
    have hle := h.2 ⟨isSmoothConnectedNormal_generatedIdeal fun g _ hξ ↦ adjoint_mem_radical g hξ,
      isSolvable_closure_generatedIdeal L⟩
    refine (Submodule.mem_bot k).2 (PointDerivation.ext fun x ↦ ?_)
    have h1 := toForm_eq_zero_of_mem_generatedIdeal L.toSubmodule
      (hle (x := x - algebraMap k H (counit x)) (by
        rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
        exact sub_self _)) hξ
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero,
      sub_zero] at h1
    simpa using h1
  · have : LieAlgebra.IsSolvable (⊥ : LieIdeal k (PointDerivation k H)).toLieSubalgebra :=
      LieAlgebra.isSolvableBot _ _
    rw [← generatedIdeal_bot]
    exact ⟨isSmoothConnectedNormal_generatedIdeal (by simp),
      isSolvable_closure_generatedIdeal (⊥ : LieIdeal k (PointDerivation k H)).toLieSubalgebra⟩
  · rintro J ⟨hJ, hs⟩
    have := hJ.isHopfIdeal
    have := hJ.connected
    have hI := isSolvable_idealLie ⟨hJ.isHopfIdeal, hJ.smooth, hJ.connected⟩ hs
    let I : LieIdeal k (PointDerivation k H) :=
      { (idealLie k J).toSubmodule with lie_mem := fun {ξ η} hη ↦ hJ.lie_mem_idealLie ξ hη }
    have hI' : I = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I (hI := hI)
    rw [← generatedIdeal_bot, ← show (idealLie k J).toSubmodule = ⊥ from
      congrArg LieSubmodule.toSubmodule hI']
    exact (eq_generatedIdeal_idealLie J).ge

/-- The radical of a group over an algebraically closed field of characteristic zero is trivial
exactly when that of its Lie algebra is. -/
theorem isRadical_ker_counit_iff [Algebra.Smooth k H] :
    IsRadical k (RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure k)
        (AlgebraicClosure k ⊗[k] H))) ↔
      LieAlgebra.HasTrivialRadical k (PointDerivation k H) := by
  let e : k ≃ₐ[k] AlgebraicClosure k := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : CharZero (AlgebraicClosure k) := charZero_of_injective_algebraMap e.injective
  refine (isLeast_ker_counit_iff (k := AlgebraicClosure k)).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact .of_semilinear _ (pointDerivationBaseChange e) (pointDerivationBaseChange_smul e)
      (pointDerivationBaseChange_lie e)
  · exact .of_semilinear e (pointDerivationBaseChange e).symm
      (fun r x ↦ (pointDerivationBaseChange e).injective (by
        simp [pointDerivationBaseChange_smul]))
      fun x y ↦ (pointDerivationBaseChange e).injective (by simp [pointDerivationBaseChange_lie])

end HopfAlgebra

end
