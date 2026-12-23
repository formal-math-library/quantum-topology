import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Signature
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Extension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Invariant

/-!
# Adding handles and the cocycles of the core

Adding handles changes neither Meyer's signature of two actions, as the new handles lie in the
radical of Meyer's form, nor the cocycle of the crossed homomorphism.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.sigma_addHandles`
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.pairCocycle_addHandles`
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.IsCoreFun.comp_addHandles`
-/

open Matrix LinearMap.BilinForm

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

/-- Meyer's signature is unchanged by a summand on which the second isometry is the identity. -/
theorem meyerFormSig_of_projection {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {Ω₀ : LinearMap.BilinForm ℝ W} {Ω₁ : LinearMap.BilinForm ℝ V} (π : V →ₗ[ℝ] W)
    (j : W →ₗ[ℝ] V) (hπj : ∀ w, π (j w) = w) {A B : W ≃ₗ[ℝ] W} {A' B' : V ≃ₗ[ℝ] V}
    (hA : ∀ v, π (A' v) = A (π v)) (hB : ∀ v, π (B' v) = B (π v))
    (hA' : ∀ w, A' (j w) = j (A w)) (hB' : ∀ w, B' (j w) = j (B w))
    (hΩ : ∀ u v, Ω₁ u (v - B' v) = Ω₀ (π u) (π (v - B' v))) :
    meyerFormSig Ω₁ A' B' = meyerFormSig Ω₀ A B := by
  have hA1 : ∀ v, π (A'.symm v) = A.symm (π v) := fun v => by
    rw [LinearEquiv.eq_symm_apply, ← hA, LinearEquiv.apply_symm_apply]
  have hA2 : ∀ w, A'.symm (j w) = j (A.symm w) := fun w => by
    rw [LinearEquiv.symm_apply_eq, hA', LinearEquiv.apply_symm_apply]
  let F : meyerSpace A' B' →ₗ[ℝ] meyerSpace A B :=
    ((π.prodMap π).comp (meyerSpace A' B').subtype).codRestrict _ fun p => by
      have h := congrArg π (mem_meyerSpace.1 p.2)
      rw [mem_meyerSpace]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.prodMap_apply]
      rw [← hA1, ← hB, ← map_add, ← map_sub]
      exact h
  have hF : Function.Surjective F := fun p => by
    have h := congrArg j (mem_meyerSpace.1 p.2)
    rw [map_sub, map_add, ← hA2, ← hB'] at h
    exact ⟨⟨(j p.1.1, j p.1.2), mem_meyerSpace.2 h⟩, Subtype.ext (Prod.ext (hπj _) (hπj _))⟩
  have hQ : (meyerForm Ω₁ A' B').toQuadraticMap = (meyerForm Ω₀ A B).toQuadraticMap.comp F := by
    ext p
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.comp_apply, meyerForm_apply]
    rw [hΩ, map_add, map_sub, hB]
    rfl
  have hneg : -((meyerForm Ω₀ A B).toQuadraticMap.comp F) =
      (-(meyerForm Ω₀ A B).toQuadraticMap).comp F := by
    ext p
    rfl
  rw [meyerFormSig, meyerFormSig, hQ, Goeritz.sigPos_comp_of_surjective _ _ hF,
    ← sigPos_neg, hneg, Goeritz.sigPos_comp_of_surjective _ _ hF, sigPos_neg]

variable {g n : ℕ}

/-- The matrix of an extended automorphism at a new generator. -/
theorem classMatrix_addHandlesAut_new (α : Aut g) {a : Fin (g + n) ⊕ Fin (g + n)}
    (ha : ∀ b, inclusion g n b ≠ a) (p : Fin (g + n) ⊕ Fin (g + n)) :
    classMatrix (addHandlesAut g n α) p a = (1 : Matrix _ _ ℤ) p a := by
  rw [classMatrix, addHandlesAut_of]
  rcases a with j | j <;> induction j using Fin.addCases with
  | left i => first | exact absurd rfl (ha (.inl i)) | exact absurd rfl (ha (.inr i))
  | right i => simp [addImages, Matrix.one_apply, Pi.single_apply]

/-- The matrix of an extended automorphism at an old generator. -/
theorem classMatrix_addHandlesAut_old (α : Aut g) (a : Fin g ⊕ Fin g)
    (p : Fin (g + n) ⊕ Fin (g + n)) :
    classMatrix (addHandlesAut g n α) p (inclusion g n a) =
      (inclusionMatrix g n * classMatrix α) p a := by
  rw [← classMatrix_addHandlesAut, Matrix.mul_apply, Finset.sum_eq_single (inclusion g n a)]
  · simp [inclusionMatrix]
  · intro q _ hq
    simp [inclusionMatrix, hq]
  · simp

/-- The form with more handles. -/
theorem meyerSymplecticForm_add (u v : Fin (g + n) ⊕ Fin (g + n) → ℝ)
    (hv : ∀ j : Fin n, v (.inl (Fin.natAdd g j)) = 0 ∧ v (.inr (Fin.natAdd g j)) = 0) :
    Matrix.meyerSymplecticForm (Fin (g + n)) u v =
      Matrix.meyerSymplecticForm (Fin g) (u ∘ inclusion g n) (v ∘ inclusion g n) := by
  have hne : ∀ (i : Fin g) (j : Fin n), Fin.natAdd g j ≠ Fin.castAdd n i := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [hne, Matrix.meyerSymplecticForm, Matrix.toBilin'_apply', Matrix.J, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_add, inclusion, hv]

/-- **Meyer's signature is unchanged by adding handles.** -/
theorem sigma_addHandles (α β : wordStabilizer g) :
    sigma (addHandles g n α) (addHandles g n β) = sigma α β := by
  classical
  have hinj : Function.Injective (inclusion g n) :=
    (Fin.castAdd_injective g n).sumMap (Fin.castAdd_injective g n)
  let π := LinearMap.funLeft ℝ ℝ (inclusion g n)
  let j : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] (Fin (g + n) ⊕ Fin (g + n) → ℝ) :=
    Matrix.toLin' ((inclusionMatrix g n).map (Int.castRingHom ℝ))
  have hπj : ∀ w, π (j w) = w := fun w => by
    funext a
    simp [π, j, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, inclusionMatrix, hinj.eq_iff]
  have hval : ∀ (γ : wordStabilizer g) v, realEquiv (g + n) (addHandles g n γ) v =
      ((classMatrix (addHandlesAut g n (γ : Aut g))).map (Int.castRingHom ℝ)) *ᵥ v :=
    fun γ v => rfl
  have hj : ∀ (γ : wordStabilizer g) w,
      realEquiv (g + n) (addHandles g n γ) (j w) = j (realEquiv g γ w) := fun γ w => by
    simp only [j, Matrix.toLin'_apply, coe_addHandles, realEquiv, MonoidHom.comp_apply,
      Matrix.linearEquivHom_apply, coe_realHom, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      classMatrix_addHandlesAut]
  have hnew : ∀ (γ : wordStabilizer g) v p, (∀ b, inclusion g n b ≠ p) →
      realEquiv (g + n) (addHandles g n γ) v p = v p := fun γ v p hp => by
    rw [hval, Matrix.mulVec, dotProduct, Finset.sum_eq_single p]
    · simp [classMatrix_addHandlesAut_new _ hp]
    · intro q _ hq
      by_cases hq' : ∃ b, inclusion g n b = q
      · obtain ⟨b, rfl⟩ := hq'
        have : ∀ x, inclusionMatrix g n p x = 0 := fun x => by simp [inclusionMatrix, (hp x).symm]
        simp [classMatrix_addHandlesAut_old, Matrix.mul_apply, this]
      · simp [classMatrix_addHandlesAut_new _ (fun b hb => hq' ⟨b, hb⟩), Ne.symm hq]
    · simp
  have hπ : ∀ (γ : wordStabilizer g) v,
      π (realEquiv (g + n) (addHandles g n γ) v) = realEquiv g γ (π v) := fun γ v => by
    funext a
    simp only [π, LinearMap.funLeft_apply, coe_addHandles, realEquiv, MonoidHom.comp_apply,
      Matrix.linearEquivHom_apply, coe_realHom, Matrix.mulVec, dotProduct]
    refine (Finset.sum_of_injOn (inclusion g n) hinj.injOn (by simp) (fun q _ hq => ?_)
      fun b _ => ?_).symm
    · simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists] at hq
      simp [classMatrix_addHandlesAut_new _ hq, hq a]
    · simp [classMatrix_addHandlesAut_old, Matrix.mul_apply, inclusionMatrix, hinj.eq_iff]
  rw [sigma, sigma]
  refine meyerFormSig_of_projection π j hπj (hπ α) (hπ β) (hj α) (hj β) fun u v => ?_
  refine meyerSymplecticForm_add u _ fun i => ⟨?_, ?_⟩ <;>
    rw [Pi.sub_apply, hnew β v _ ?_, sub_self] <;>
    · rintro (b | b) hb
      all_goals simp [inclusion, Fin.ext_iff] at hb
      all_goals omega

/-- The crossed vector of an extended automorphism. -/
theorem crossed_addHandles (α : wordStabilizer g) :
    crossed (addHandles g n α : Aut (g + n)) = inclusionMatrix g n *ᵥ crossed (α : Aut g) := by
  have h := contractFirst_act (omega_inclusionMatrix (g := g) (n := n)) (tensor (α : Aut g))
  rw [← tensor_addHandles, contractFirst_tensor, contractFirst_tensor, Matrix.mulVec_smul] at h
  exact smul_right_injective _ (by norm_num : (-2 : ℤ) ≠ 0) h

/-- **The cocycle of the crossed homomorphism is unchanged by adding handles.** -/
theorem pairCocycle_addHandles (α β : wordStabilizer g) :
    pairCocycle (addHandles g n α) (addHandles g n β) = pairCocycle α β := by
  rw [pairCocycle, pairCocycle, ← Subgroup.coe_inv, ← map_inv, crossed_addHandles,
    crossed_addHandles, omega_inclusionMatrix, Subgroup.coe_inv]

/-- A function for the equation restricts along adding handles. -/
theorem IsCoreFun.comp_addHandles {r : ℚ} {d : wordStabilizer (g + n) → ℚ}
    (hd : IsCoreFun r d) : IsCoreFun r (fun α => d (addHandles g n α)) := fun α β => by
  simp only [map_mul, hd _ _, pairCocycle_addHandles, sigma_addHandles]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
