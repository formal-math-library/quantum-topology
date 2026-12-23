import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Other.Proofs.Lemmas.Subfactor.SelfSubfactor
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm

/-!
# Subfactors with and without a Hilbert space

A subfactor is written in the library in two ways: as an inclusion `N ≤ M` of factors of type II₁
on a Hilbert space (`VonNeumannAlgebra.IsIIOneFactor`), and as a subalgebra `P : Canon.Subfactor M'`
of a II₁ factor `M'`, a C⋆-algebra with a trace and without a Hilbert space. The second is a model
of the first when an isomorphism of `M'` with `M` carries `P` to `N` and the trace of `M'` to that
of `M` (`IsModel`). Every inclusion has a model, and every subfactor `P` is a model of an inclusion:
`M'` and `P` act by left multiplication on the Hilbert space `L²(M')` of the trace.

## Main definitions

* `Published.Links.StandardForm.IsModel`: a subfactor without a Hilbert space is a model of an
  inclusion of von Neumann algebras.
* `Published.Links.StandardForm.leftAlgebra P`: the von Neumann algebra of the left
  multiplications by `P` on `L²(M')`.

## Main results

* `Published.Links.StandardForm.exists_isModel`: every inclusion has a model.
* `Published.Links.StandardForm.isModel_leftAlgebra`: every subfactor is a model of its standard
  form.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Published.Links.StandardForm

open Canon Canon.FiniteVonNeumannAlgebra

universe u v

/-- The subfactor `P` of the II₁ factor `M'`, given without a Hilbert space, is a **model** of the
inclusion `N ≤ M` of factors of type II₁ on a Hilbert space, where `M` has the trace `τ`: the
isomorphism `θ` of `M'` with `M` carries the trace of `M'` to `τ` and `P` onto `N`. -/
structure IsModel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) {M' : Type v} [CStarAlgebra M']
    [FiniteVonNeumannAlgebra M'] [IIOneFactor M'] (P : Canon.Subfactor M')
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) : Prop where
  /-- The smaller algebra is a factor of type II₁. -/
  isIIOneFactor_left : N.IsIIOneFactor
  /-- The larger algebra is a factor of type II₁. -/
  isIIOneFactor_right : M.IsIIOneFactor
  /-- The smaller algebra lies in the larger one. -/
  le : N ≤ M
  /-- `τ` is the trace of `M`. -/
  isTrace : M.IsTrace τ
  /-- The isomorphism preserves the traces. -/
  tr_eq : ∀ x, tr x = τ (θ x)
  /-- The isomorphism carries the subfactor `P` onto `N`. -/
  mem_iff : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P

/-- Every inclusion of factors of type II₁ on a Hilbert space has a model without a Hilbert
space. -/
theorem exists_isModel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hle : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    ∃ (M' : Type u) (_ : CStarAlgebra M') (_ : FiniteVonNeumannAlgebra M') (_ : IIOneFactor M')
      (P : Canon.Subfactor M') (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra), IsModel N M τ P θ := by
  obtain ⟨M', _, _, _, θ, P, hθ, hP⟩ := VonNeumannAlgebra.exists_other_model hN hM hle hτ
  exact ⟨M', _, _, _, P, θ, hN, hM, hle, hτ, hθ, hP⟩

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (P : Canon.Subfactor M)

/-- The von Neumann algebra on `L²(M)` of the left multiplications by the elements of a subfactor
`P` of `M`. -/
def leftAlgebra : VonNeumannAlgebra (L2 M) where
  toStarSubalgebra := P.toStarSubalgebra.map leftMul
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    have hcomm : ∀ S : L2 M →L[ℂ] L2 M, (∀ p : P, leftMul (p : M) * S = S * leftMul (p : M)) →
        S * T = T * S := fun S hS => hT S (by
      rintro _ ⟨p, hp, rfl⟩
      exact hS ⟨p, hp⟩)
    obtain ⟨m, rfl⟩ := exists_leftMul_eq fun a =>
      (hcomm (rightMul a) fun p => leftMul_comp_rightMul (p : M) a).symm
    have h := hcomm P.jonesProjection fun p => (P.jonesProjection_mul_leftMul p).symm
    have h1 := congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) h
    simp only [mul_apply_eq_comp, P.jonesProjection_toL2_one, leftMul_toL2, mul_one,
      P.jonesProjection_toL2] at h1
    exact ⟨m, toL2_injective h1 ▸ (P.condExp m).2, rfl⟩

/-- Left multiplication by an element of `M` lies in the algebra of `P` exactly when the element
lies in `P`. -/
theorem leftMul_mem_leftAlgebra_iff {x : M} : leftMul x ∈ leftAlgebra P ↔ x ∈ P :=
  ⟨fun ⟨_, hy, h⟩ => leftMul_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

omit [IIOneFactor M] in
/-- The vector functional of the unit vector of `L²(M)` is the trace on `M`. -/
theorem inner_leftMul_toL2_one (x : M) : ⟪toL2 1, leftMul x (toL2 (1 : M))⟫_ℂ = tr x := by
  rw [leftMul_toL2, mul_one, inner_toL2, star_one, one_mul]

/-- The vector functional of the unit vector is a trace on the algebra of every subfactor. -/
theorem isTrace_leftAlgebra :
    (leftAlgebra P).IsTrace fun T => ⟪toL2 1, T (toL2 (1 : M))⟫_ℂ := by
  have h0 : ∀ T : L2 M →L[ℂ] L2 M, ∀ n, n ≠ 0 →
      ⟪(Pi.single 0 (toL2 1) : ℕ → L2 M) n, T ((Pi.single 0 (toL2 1) : ℕ → L2 M) n)⟫_ℂ = 0 :=
    fun T n hn => by simp [Pi.single_eq_of_ne hn]
  refine ⟨⟨Pi.single 0 (toL2 1), summable_of_ne_finset_zero (s := {0}) fun n hn => ?_,
    fun T _ => ?_⟩, ?_, ?_, ?_⟩
  · simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hn)]
  · rw [tsum_eq_single 0 (h0 T), Pi.single_eq_same]
  · exact (inner_toL2 1 1).trans (by rw [star_one, one_mul, tr_one])
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    change ⟪toL2 1, (leftMul x * leftMul y) (toL2 1)⟫_ℂ = ⟪toL2 1, (leftMul y * leftMul x) (toL2 1)⟫_ℂ
    rw [← map_mul, ← map_mul, inner_leftMul_toL2_one, inner_leftMul_toL2_one, tr_mul_comm]
  · rintro _ ⟨x, -, rfl⟩ h
    change ⟪toL2 1, (star (leftMul x) * leftMul x) (toL2 1)⟫_ℂ = 0 at h
    rw [← map_star, ← map_mul, inner_leftMul_toL2_one] at h
    by_contra hx
    exact (tr_star_mul_self_pos x fun h0 => hx (by rw [h0]; exact map_zero leftMul)).ne' h

/-- The left multiplications by a subfactor form a factor of type II₁. -/
theorem isIIOneFactor_leftAlgebra : (leftAlgebra P).IsIIOneFactor := by
  refine ⟨?_, fun h => P.not_finiteDimensional' ?_, _, isTrace_leftAlgebra P⟩
  · rintro _ ⟨z, hz, rfl⟩ hz'
    have hc : (⟨z, hz⟩ : P.toStarSubalgebra) ∈ Set.center P.toStarSubalgebra :=
      Semigroup.mem_center_iff.2 fun y => Subtype.ext (leftMul_injective (by
        have h := VonNeumannAlgebra.mem_commutant_iff.1 hz' _
          ((leftMul_mem_leftAlgebra_iff P).2 y.2)
        change leftMul ((y : M) * z) = leftMul (z * y)
        rw [map_mul, map_mul]
        exact h))
    rw [P.center_eq'] at hc
    obtain ⟨c, hc⟩ := hc
    refine ⟨c, ?_⟩
    obtain rfl : algebraMap ℂ M c = z := congrArg Subtype.val hc
    rw [Algebra.algebraMap_eq_smul_one]
    exact (map_smul leftMul c 1).trans (by rw [map_one])
  · let f : P.toStarSubalgebra →ₗ[ℂ] (leftAlgebra P).toStarSubalgebra :=
      { toFun := fun x => ⟨leftMul (x : M), (leftMul_mem_leftAlgebra_iff P).2 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add leftMul (x : M) y)
        map_smul' := fun c x => Subtype.ext (map_smul leftMul c (x : M)) }
    exact FiniteDimensional.of_injective f fun x y hxy =>
      Subtype.ext (leftMul_injective (congrArg Subtype.val hxy))

/-- The isomorphism of a II₁ factor `M` with the algebra of its left multiplications. -/
def leftEquiv : M ≃⋆ₐ[ℂ] (leftAlgebra (Canon.Subfactor.self M)).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    (leftMul.codRestrict (leftAlgebra (Canon.Subfactor.self M)).toStarSubalgebra fun _ =>
      (leftMul_mem_leftAlgebra_iff _).2 StarSubalgebra.mem_top)
    ⟨fun _ _ h => leftMul_injective (congrArg Subtype.val h), fun ⟨_, x, _, h⟩ =>
      ⟨x, Subtype.ext h⟩⟩

/-- The isomorphism sends an element to its left multiplication. -/
theorem coe_leftEquiv (x : M) : (leftEquiv x : L2 M →L[ℂ] L2 M) = leftMul x := rfl

/-- Every subfactor `P` of a II₁ factor `M` without a Hilbert space is a model of an inclusion on
the Hilbert space `L²(M)`: that of the left multiplications by `P` and by `M`. -/
theorem isModel_leftAlgebra :
    IsModel (leftAlgebra P) (leftAlgebra (Canon.Subfactor.self M))
      (fun T => ⟪toL2 1, T (toL2 (1 : M))⟫_ℂ) P leftEquiv where
  isIIOneFactor_left := isIIOneFactor_leftAlgebra P
  isIIOneFactor_right := isIIOneFactor_leftAlgebra _
  le := by
    rintro _ ⟨x, _, rfl⟩
    exact (leftMul_mem_leftAlgebra_iff _).2 StarSubalgebra.mem_top
  isTrace := isTrace_leftAlgebra _
  tr_eq x := (inner_leftMul_toL2_one x).symm
  mem_iff _ := leftMul_mem_leftAlgebra_iff P

end Published.Links.StandardForm
