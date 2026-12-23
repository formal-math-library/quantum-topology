import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.SelfSubfactor
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness

/-!
# Subfactors with and without a Hilbert space

A `Canon.Subfactor` lies in a II₁ factor given as a C⋆-algebra with a trace; no Hilbert space is
chosen. Elsewhere a subfactor is an inclusion `N ≤ R` of von Neumann algebras on a Hilbert space
that are factors of type II₁. The two are compared through isomorphisms that carry one pair of
algebras onto the other, and each pair of either kind corresponds to one of the other kind.

## Main definitions and results

* `Published.Links.SubfactorModels.IsCopy`: an isomorphism carries a `Canon.Subfactor` onto an
  inclusion of von Neumann algebras.
* `Published.Links.SubfactorModels.isCopy_onL2`: every `Canon.Subfactor` of `M` is a copy of an
  inclusion, acting on `L²(M)` by left multiplication.
* `Published.Links.SubfactorModels.exists_isCopy`: every inclusion has a copy.
* `Published.Links.SubfactorModels.tr_eq`: such isomorphisms preserve the traces.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace

universe u v

namespace Published.Links.SubfactorModels

open Canon Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]

/-- The von Neumann algebra of the left multiplications by a subfactor `P` of `M` on `L²(M)`. -/
def onL2 (P : Canon.Subfactor M) : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := P.toStarSubalgebra.map leftMul
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    have hr : ∀ a, rightMul a ∈ Set.centralizer (P.toStarSubalgebra.map leftMul).carrier := by
      rintro a _ ⟨b, -, rfl⟩
      exact leftMul_comp_rightMul b a
    have he : P.jonesProjection ∈ Set.centralizer (P.toStarSubalgebra.map leftMul).carrier := by
      rintro _ ⟨b, hb, rfl⟩
      exact (P.jonesProjection_mul_leftMul ⟨b, hb⟩).symm
    obtain ⟨m, rfl⟩ := exists_leftMul_eq (T := T) fun a => (hT _ (hr a)).symm
    have h : P.jonesProjection (leftMul m (toL2 1)) = leftMul m (P.jonesProjection (toL2 1)) :=
      congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) (hT _ he)
    rw [P.jonesProjection_toL2_one, leftMul_toL2, mul_one, P.jonesProjection_toL2] at h
    exact ⟨m, toL2_injective h ▸ (P.condExp m).2, rfl⟩

theorem mem_onL2 {P : Canon.Subfactor M} {T : L2 M →L[ℂ] L2 M} :
    T ∈ onL2 P ↔ ∃ a ∈ P, leftMul a = T := Iff.rfl

theorem leftMul_mem_onL2 {P : Canon.Subfactor M} {a : M} : leftMul a ∈ onL2 P ↔ a ∈ P :=
  leftMul_injective.mem_set_image

theorem onL2_le (P : Canon.Subfactor M) : onL2 P ≤ onL2 (Canon.Subfactor.self M) := fun T hT => by
  obtain ⟨a, -, rfl⟩ := mem_onL2.1 hT
  exact leftMul_mem_onL2.2 (Canon.Subfactor.mem_self a)

/-- The vector state of `1` is a trace. -/
theorem isTrace_onL2 (P : Canon.Subfactor M) :
    (onL2 P).IsTrace fun T => ⟪toL2 (1 : M), T (toL2 1)⟫_ℂ := by
  have htr : ∀ a : M, ⟪toL2 (1 : M), leftMul a (toL2 1)⟫_ℂ = tr a := fun a => by
    rw [leftMul_toL2, inner_toL2, star_one, one_mul, mul_one]
  refine ⟨⟨Pi.single 0 (toL2 1), ?_, fun T _ => ?_⟩, ?_, fun S hS T hT => ?_, fun T hT h => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hn)]
  · rw [tsum_eq_single 0 fun n hn => by simp [Pi.single_eq_of_ne hn], Pi.single_eq_same]
  · simp only [← map_one (leftMul (M := M)), htr, tr_one]
  · obtain ⟨a, -, rfl⟩ := mem_onL2.1 hS
    obtain ⟨b, -, rfl⟩ := mem_onL2.1 hT
    simp only [← map_mul, htr]
    exact tr_mul_comm a b
  · obtain ⟨a, -, rfl⟩ := mem_onL2.1 hT
    simp only [← map_star, ← map_mul, htr] at h
    rw [eq_zero_of_trace_star_mul_self_re_le_zero (a := a) (by rw [h]; rfl), map_zero]

/-- A subfactor, acting on `L²(M)`, is a factor of type II₁. -/
theorem isIIOneFactor_onL2 (P : Canon.Subfactor M) : (onL2 P).IsIIOneFactor := by
  refine ⟨fun T hT hc => ?_, fun h => P.not_finiteDimensional' ?_, _, isTrace_onL2 P⟩
  · obtain ⟨z, hz, rfl⟩ := mem_onL2.1 hT
    have hzc : (⟨z, hz⟩ : P.toStarSubalgebra) ∈ Set.center P.toStarSubalgebra :=
      Semigroup.mem_center_iff.2 fun a => Subtype.ext <| leftMul_injective <| by
        change leftMul ((a : M) * z) = leftMul (z * a)
        rw [map_mul, map_mul]
        exact VonNeumannAlgebra.mem_commutant_iff.1 hc _ (leftMul_mem_onL2.2 a.2)
    rw [P.center_eq'] at hzc
    obtain ⟨c, hc⟩ := hzc
    refine ⟨c, ?_⟩
    rw [← map_one leftMul, ← map_smul, ← Algebra.algebraMap_eq_smul_one]
    exact congrArg leftMul (congrArg Subtype.val hc).symm
  · let f : P.toStarSubalgebra →ₗ[ℂ] (onL2 P).toStarSubalgebra :=
      ((leftMul.comp P.toStarSubalgebra.subtype).codRestrict (onL2 P).toStarSubalgebra
        fun a => leftMul_mem_onL2.2 a.2).toAlgHom.toLinearMap
    exact Module.Finite.of_injective f fun a b h =>
      Subtype.ext (leftMul_injective (congrArg Subtype.val h))

/-- The isomorphism of `M` onto its left multiplications on `L²(M)`. -/
def leftMulEquiv : M ≃⋆ₐ[ℂ] (onL2 (Canon.Subfactor.self M)).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    (leftMul.codRestrict _ fun a => leftMul_mem_onL2.2 (Canon.Subfactor.mem_self a))
    ⟨fun _ _ h => leftMul_injective (congrArg Subtype.val h), fun T => by
      obtain ⟨a, -, ha⟩ := mem_onL2.1 T.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem coe_leftMulEquiv (a : M) : (leftMulEquiv a : L2 M →L[ℂ] L2 M) = leftMul a := rfl

/-- `P ⊆ M` is a copy of an inclusion `N ≤ R` of factors of type II₁ on a Hilbert space: the
isomorphism `θ` carries `M` onto `R` and `P` onto `N`. -/
structure IsCopy {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N R : VonNeumannAlgebra H) (P : Canon.Subfactor M) (θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra) :
    Prop where
  isIIOneFactor_fst : N.IsIIOneFactor
  isIIOneFactor_snd : R.IsIIOneFactor
  le : N ≤ R
  mem_iff (x : M) : (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P

/-- **Every subfactor is a copy of an inclusion on a Hilbert space**, namely on `L²(M)`. -/
theorem isCopy_onL2 (P : Canon.Subfactor M) :
    IsCopy (onL2 P) (onL2 (Canon.Subfactor.self M)) P leftMulEquiv where
  isIIOneFactor_fst := isIIOneFactor_onL2 P
  isIIOneFactor_snd := isIIOneFactor_onL2 _
  le := onL2_le P
  mem_iff _ := leftMul_mem_onL2

section

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N R : VonNeumannAlgebra H}

/-- **Every inclusion of factors of type II₁ on a Hilbert space has a copy.** -/
theorem exists_isCopy (hN : N.IsIIOneFactor) (hR : R.IsIIOneFactor) (hle : N ≤ R) :
    ∃ (M : Type v) (_ : CStarAlgebra M) (_ : Canon.FiniteVonNeumannAlgebra M)
      (_ : Canon.IIOneFactor M) (P : Canon.Subfactor M) (θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra),
      IsCopy N R P θ := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨M, _, _, _, θ, P, -, hP⟩ := VonNeumannAlgebra.exists_other_model hN hR hle hτ
  exact ⟨M, _, _, _, P, θ, hN, hR, hle, hP⟩

/-- An isomorphism of a factor of type II₁ with one on a Hilbert space preserves the traces. -/
theorem tr_eq {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra) (x : M) :
    tr x = τ (θ x) := by
  let φ : M →ₗ[ℂ] ℂ :=
    { toFun := fun x => τ (θ x)
      map_add' := fun a b => by
        rw [_root_.map_add]
        exact hτ.map_add (θ a).2 (θ b).2
      map_smul' := fun c a => by
        rw [_root_.map_smul]
        exact hτ.map_smul c (θ a).2 }
  refine (LinearMap.congr_fun (eq_tr_of_tracial φ (fun a => ?_) ?_ fun a b => ?_) x).symm
  · obtain ⟨r, hr, e⟩ := hτ.isFaithfulTracialState.star_mul_self_nonneg (θ a).2
    change 0 ≤ τ (θ (star a * a))
    rw [map_mul, map_star]
    exact e ▸ Complex.zero_le_real.2 hr
  · change τ (θ 1) = 1
    rw [map_one]
    exact hτ.map_one
  · change τ (θ (a * b)) = τ (θ (b * a))
    rw [map_mul, map_mul]
    exact hτ.mul_comm (θ a).2 (θ b).2

end

end Published.Links.SubfactorModels
