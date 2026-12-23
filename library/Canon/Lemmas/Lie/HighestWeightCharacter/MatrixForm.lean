/-
Irreducible matrix representations of highest weight.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Simple
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Trace

/-!
# Irreducible matrix representations of highest weight

A matrix representation of a semisimple Lie algebra without invariant subspaces and with a
highest weight vector of weight `μ` exists for every dominant integral `μ`, and the trace of the
exponential of an element of the Cartan subalgebra in it is the value of the formal character.

## Main statements

* `LieAlgebra.IsKilling.exists_irreducible_highest_matrix`: existence.
* `LieAlgebra.IsKilling.trace_exp_of_highest`: the trace of the exponential on the Cartan
  subalgebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

/-- The exponential of a matrix multiplies an eigenvector by the exponential of its eigenvalue. -/
theorem Matrix.exp_mulVec_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {w : n → ℂ} {a : ℂ} (h : A.mulVec w = a • w) :
    (NormedSpace.exp A).mulVec w = Complex.exp a • w := by
  let T : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) := (Matrix.mulVecBilin ℂ ℂ).flip w
  have hpow : ∀ i : ℕ, (A ^ i).mulVec w = a ^ i • w := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul,
        pow_succ]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map T
    T.continuous_of_finiteDimensional
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const w
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun fun i => ?_)
  simp [T, Function.comp_apply, hpow, smul_smul]

namespace LieAlgebra.IsKilling

open formalCharacter

section Existence

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}

/-- For every dominant integral weight there is a matrix representation without invariant
subspaces with a highest weight vector of that weight. -/
theorem exists_irreducible_highest_matrix {μ : Dual K H} (hμ : IsDominantWeight H b μ) :
    ∃ (k : ℕ) (ρ : L →ₗ[K] Matrix (Fin k) (Fin k) K), 0 < k ∧
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ W : Submodule K (Fin k → K), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ v : Fin k → K, v ≠ 0 ∧
        (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), (ρ x).mulVec v = 0) ∧
        ∀ h : H, (ρ (h : L)).mulVec v = μ h • v := by
  let V := ShiftedSimpleModule H b (μ + halfSumPos H b)
  have : FiniteDimensional K V := finiteDimensional_shiftedSimpleModule H hμ
  have : IsSimpleModule (UniversalEnvelopingAlgebra K L) V :=
    isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  let B := Module.finBasis K V
  let ρ : L →ₗ[K] Matrix (Fin (finrank K V)) (Fin (finrank K V)) K :=
    (LinearMap.toMatrixAlgEquiv B).toLinearMap ∘ₗ (envelopingAction K L V).toLinearMap
  have hρ : ∀ (x : L) (v : V), (ρ x).mulVec (B.equivFun v) = B.equivFun (ι K x • v) := fun x v =>
    LinearMap.toMatrix_mulVec_repr B B (envelopingAction K L V x) v
  refine ⟨finrank K V, ρ, Module.finrank_pos_iff_exists_ne_zero.2 ⟨g, hg⟩, fun x y => ?_,
    fun W hW => ?_, B.equivFun g, B.equivFun.map_ne_zero_iff.2 hg, fun α hα x hx => ?_,
    fun h => ?_⟩
  · change LinearMap.toMatrixAlgEquiv B (envelopingAction K L V ⁅x, y⁆) = _
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
    rfl
  · let W' : Submodule K V := W.comap B.equivFun.toLinearMap
    have hstab : ∀ (u : UniversalEnvelopingAlgebra K L), ∀ v ∈ W', u • v ∈ W' := by
      intro u
      induction u using UniversalEnvelopingAlgebra.induction_left with
      | one => intro v hv; rwa [one_smul]
      | smul r a ha => intro v hv; rw [smul_assoc]; exact W'.smul_mem r (ha v hv)
      | add a c ha hc => intro v hv; rw [add_smul]; exact W'.add_mem (ha v hv) (hc v hv)
      | ι_mul x a ha =>
        intro v hv
        rw [mul_smul, Submodule.mem_comap, LinearEquiv.coe_coe, ← hρ]
        exact hW x _ (ha v hv)
    let S : Submodule (UniversalEnvelopingAlgebra K L) V :=
      { W'.toAddSubmonoid with smul_mem' := hstab }
    refine (eq_bot_or_eq_top S).imp (fun h => (Submodule.eq_bot_iff _).2 fun w hw => ?_)
      fun h => Submodule.eq_top_iff'.2 fun w => ?_
    · have h1 : B.equivFun.symm w ∈ S := show B.equivFun (B.equivFun.symm w) ∈ W by
        rwa [LinearEquiv.apply_symm_apply]
      rw [h, Submodule.mem_bot] at h1
      rw [← B.equivFun.apply_symm_apply w, h1, map_zero]
    · have h1 : B.equivFun.symm w ∈ S := h ▸ Submodule.mem_top
      have h2 : B.equivFun (B.equivFun.symm w) ∈ W := h1
      rwa [LinearEquiv.apply_symm_apply] at h2
  · rw [hρ, hn α hα x hx, map_zero]
  · rw [hρ, hh, map_smul]

end Existence

/-- A module over the enveloping algebra in which `x` acts by the matrix `ρ x` is simple when no
nontrivial subspace is stable under all `ρ x`. -/
theorem isSimpleModule_of_forall_stable {R M : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]
    {k : ℕ} [Nontrivial (Fin k → R)] [Module (UniversalEnvelopingAlgebra R M) (Fin k → R)]
    [IsScalarTower R (UniversalEnvelopingAlgebra R M) (Fin k → R)]
    {ρ : M → Matrix (Fin k) (Fin k) R}
    (hact : ∀ (x : M) (w : Fin k → R), ι R x • w = (ρ x).mulVec w)
    (hirr : ∀ W : Submodule R (Fin k → R), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤) :
    IsSimpleModule (UniversalEnvelopingAlgebra R M) (Fin k → R) := by
  rw [isSimpleModule_iff]
  refine ⟨fun S => ?_⟩
  refine (hirr (S.restrictScalars R) fun x w hw => ?_).imp (fun hW => ?_) fun hW => ?_
  · rw [← hact]; exact S.smul_mem _ hw
  · exact SetLike.ext fun w => SetLike.ext_iff.1 hW w
  · exact SetLike.ext fun w => SetLike.ext_iff.1 hW w

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {μ : Dual ℂ H}

/-- In a matrix representation without invariant subspaces with a highest weight vector of
weight `μ` the trace of the exponential of an element `h` of the Cartan subalgebra is the value
at `h` of the formal character of `V_μ`. -/
theorem trace_exp_of_highest {k : ℕ}
    (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin k → ℂ} (hv : v ≠ 0)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0)
    (hwt : ∀ h : H, (ρ (h : L)).mulVec v = μ h • v) (h : H) :
    (NormedSpace.exp (ρ (h : L))).trace =
      (highestWeightCharacter H b μ).coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν h) := by
  classical
  let φ : L →ₗ⁅ℂ⁆ Module.End ℂ (Fin k → ℂ) :=
    { Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ ρ with
      map_lie' := fun {x y} => by
        change Matrix.toLinAlgEquiv' (ρ ⁅x, y⁆) = _
        rw [hρ, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
        rfl }
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ φ).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ φ) c u) w⟩
  have hact : ∀ (x : L) (w : Fin k → ℂ), ι ℂ x • w = (ρ x).mulVec w := fun x w =>
    LinearMap.congr_fun (lift_ι_apply ℂ φ x) w
  have : Nontrivial (Fin k → ℂ) := ⟨⟨v, 0, hv⟩⟩
  have hsimple := isSimpleModule_of_forall_stable hact hirr
  have hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), ι ℂ x • v = 0 :=
    fun α hα x hx => (hact x v).trans (hpos α hα x hx)
  have hh : ∀ h : H, ι ℂ (h : L) • v = μ h • v := fun h => (hact _ v).trans (hwt h)
  have hgen : ∀ w, ∃ u : UniversalEnvelopingAlgebra ℂ L, u • v = w := fun w =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra ℂ L) hv w
  obtain ⟨e⟩ := nonempty_linearEquiv_of_highest H b hv hn hh
  have hcoeff : ∀ ν, (highestWeightCharacter H b μ).coeff ν =
      finrank ℂ (weightSpace H (Fin k → ℂ) ν) := fun ν => by
    rw [highestWeightCharacter, formalCharacter_eq_of_linearEquiv e, coeff_formalCharacter]
  set S := (finite_setOf_weightSpace_ne_bot (H := H) (M := Fin k → ℂ)).toFinset
  have hsup : ⨆ ν : S, weightSpace H (Fin k → ℂ) (ν : Dual ℂ H) = ⊤ := by
    rw [eq_top_iff, ← iSup_weightSpace_lowered_eq_top hn hh hgen]
    refine iSup₂_le fun ν _ => ?_
    by_cases hν : weightSpace H (Fin k → ℂ) ν = ⊥
    · rw [hν]; exact bot_le
    · exact le_iSup (fun ν : S => weightSpace H (Fin k → ℂ) (ν : Dual ℂ H))
        ⟨ν, (Set.Finite.mem_toFinset _).2 hν⟩
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightSpace H (Fin k → ℂ)).comp (f := ((↑) : S → Dual ℂ H))
      Subtype.val_injective) hsup
  have hexp : ∀ (ν : Dual ℂ H), ∀ w ∈ weightSpace H (Fin k → ℂ) ν,
      (NormedSpace.exp (ρ (h : L))).mulVec w = Complex.exp (ν h) • w := fun ν w hw =>
    Matrix.exp_mulVec_of_mulVec_eq_smul
      ((hact _ w).symm.trans (mem_weightSpace_iff.1 hw h))
  have hmaps : ∀ ν : S, Set.MapsTo (Matrix.toLin' (NormedSpace.exp (ρ (h : L))))
      (weightSpace H (Fin k → ℂ) (ν : Dual ℂ H)) (weightSpace H (Fin k → ℂ) (ν : Dual ℂ H)) :=
    fun ν w hw => by
      rw [SetLike.mem_coe, Matrix.toLin'_apply, hexp _ w hw]
      exact Submodule.smul_mem _ _ hw
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict hint hmaps,
    Finsupp.sum_of_support_subset _ (s := S) (fun ν hν => ?_) _ (fun _ _ => by simp),
    ← Finset.sum_coe_sort S]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    have hscalar : LinearMap.restrict (Matrix.toLin' (NormedSpace.exp (ρ (h : L)))) (hmaps ν) =
        Complex.exp ((ν : Dual ℂ H) h) • LinearMap.id :=
      LinearMap.ext fun w => Subtype.ext (hexp _ w w.2)
    rw [hscalar, map_smul, LinearMap.trace_id, hcoeff, smul_eq_mul, Int.cast_natCast, mul_comm]
    rfl
  · rw [Set.Finite.mem_toFinset]
    intro hbot
    refine Finsupp.mem_support_iff.1 hν ?_
    rw [hcoeff, hbot, finrank_bot, Nat.cast_zero]

end LieAlgebra.IsKilling

end
