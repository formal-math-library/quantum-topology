import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Distribution
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Structure.Components
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Infinitesimal Hopf algebras inside the Frobenius kernels of the general linear group

In characteristic `p`, a finite-dimensional cocommutative Hopf algebra `K` whose dual algebra is
local with residue field `k` embeds into the group algebra of a Frobenius kernel of the general
linear group, by the matrix coefficients of its regular representation.
-/

noncomputable section

universe u

open Coalgebra TensorProduct

namespace GarsideBaxter.FiniteGeneration

variable {k K : Type u} [Field k] [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]
  [Coalgebra.IsCocomm k K]

/-- The matrix coefficients of left multiplication, in a basis. -/
def regularCoeff {n : ℕ} (b : Module.Basis (Fin n) k K) (i j : Fin n) : Hopf.Dual k K :=
  (Hopf.Dual.linearEquiv k K).symm
    (LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ (Algebra.leftMulMatrix b).toLinearMap)

omit [FiniteDimensional k K] [Coalgebra.IsCocomm k K] in
/-- The values of the matrix coefficients. -/
theorem regularCoeff_apply {n : ℕ} (b : Module.Basis (Fin n) k K) (i j : Fin n) (x : K) :
    regularCoeff b i j x = Algebra.leftMulMatrix b x i j := rfl

/-- **An infinitesimal cocommutative Hopf algebra embeds into a Frobenius kernel** of the
general linear group. -/
theorem exists_injective_distribution (p : ℕ) [Fact p.Prime] [CharP k p]
    (hloc : ∀ f : Hopf.Dual k K, f 1 = 0 → IsNilpotent f) :
    ∃ (n r : ℕ) (ψ : K →ₐc[k] GeneralLinear.Distribution k (Fin n) p r), 1 ≤ r ∧
      Function.Injective ψ := by
  classical
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) k K) := ⟨_, ⟨Module.finBasis k K⟩⟩
  let δ : Matrix (Fin n) (Fin n) (Hopf.Dual k K) := 1
  have hnil : ∀ a : Fin n × Fin n, IsNilpotent (regularCoeff b a.1 a.2 - δ a.1 a.2) := fun a => by
    refine hloc _ ?_
    rw [Hopf.Dual.sub_apply, regularCoeff_apply, map_one]
    rcases eq_or_ne a.1 a.2 with h | h
    · rw [h]
      simp [δ]
    · simp [δ, Matrix.one_apply_ne h]
  choose N hN using hnil
  obtain ⟨r, hr1, hr⟩ : ∃ r, 1 ≤ r ∧ ∀ a, N a ≤ p ^ r :=
    ⟨∑ a, N a + 1, by omega, fun a =>
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (N a)) (Finset.mem_univ a)).trans
        (Nat.le_succ _)).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le⟩
  have hpow : (Matrix.of (regularCoeff b)).map (· ^ p ^ r) = 1 := by
    rw [← GeneralLinear.Coordinate.map_pow_one (T := Hopf.Dual k K) (p := p) r]
    ext1 i j
    refine sub_eq_zero.1 ?_
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [← GeneralLinear.sub_pow_prime_pow k]
    exact pow_eq_zero_of_le (hr (i, j)) (hN (i, j))
  let φ := GeneralLinear.Coordinate.lift (k := k) (p := p) (r := r)
    (Matrix.of (regularCoeff b)) hpow
  have hφΔ : (Bialgebra.comulAlgHom k (Hopf.Dual k K)).comp φ =
      (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom k _) := by
    refine GeneralLinear.Coordinate.algHom_ext fun i j => ?_
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      GeneralLinear.Coordinate.comul_entry, map_sum, Algebra.TensorProduct.map_tmul]
    refine (Hopf.Dual.comul_eq_iff k K _ _).2 fun x y => ?_
    simp [φ, regularCoeff_apply, Matrix.mul_apply]
  have hφΔ' : ∀ (f : GeneralLinear.Coordinate k (Fin n) p r) (x y : K),
      Hopf.Dual.dualDistrib k K (TensorProduct.map φ.toLinearMap φ.toLinearMap (comul (R := k) f))
        (x ⊗ₜ y) = φ f (x * y) := fun f x y => by
    rw [← Hopf.Dual.dualDistrib_comul_tmul k K (φ f) x y]
    exact congrArg (fun t => Hopf.Dual.dualDistrib k K t (x ⊗ₜ y))
      (AlgHom.congr_fun hφΔ f).symm
  have hφε : ∀ f : GeneralLinear.Coordinate k (Fin n) p r, φ f 1 = counit (R := k) f := fun f => by
    refine AlgHom.congr_fun (φ₁ := (evalPoint (1 : GroupLike k K)).comp φ)
      (φ₂ := Bialgebra.counitAlgHom k (GeneralLinear.Coordinate k (Fin n) p r))
      (GeneralLinear.Coordinate.algHom_ext fun i j => ?_) f
    simp [φ, regularCoeff_apply, GeneralLinear.Coordinate.counit_entry]
  let Ψ : K →ₗ[k] GeneralLinear.Distribution k (Fin n) p r :=
    { toFun := fun x => (Hopf.Dual.linearEquiv k _).symm
        { toFun := fun f => φ f x
          map_add' := fun f g => by rw [map_add, Hopf.Dual.add_apply]
          map_smul' := fun c f => by
            rw [map_smul, Hopf.Dual.smul_apply, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun x y => Hopf.Dual.ext fun f => map_add (φ f) x y
      map_smul' := fun c x => Hopf.Dual.ext fun f => map_smul (φ f) c x }
  have hΨ : ∀ x f, Ψ x f = φ f x := fun _ _ => rfl
  refine ⟨n, r, BialgHom.ofAlgHom (AlgHom.ofLinearMap Ψ ?_ fun x y => ?_) ?_ ?_, hr1, ?_⟩
  · refine Hopf.Dual.ext fun f => ?_
    rw [hΨ, hφε, Hopf.Dual.one_apply]
  · refine Hopf.Dual.ext fun f => ?_
    rw [hΨ, ← hφΔ', Hopf.Dual.mul_apply_eq_dualDistrib]
    generalize comul (R := k) f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul f g => simp [hΨ]
  · refine AlgHom.ext fun x => ?_
    change Ψ x 1 = counit x
    rw [hΨ, map_one, Hopf.Dual.one_apply]
  · refine AlgHom.ext fun x => ?_
    refine Hopf.Dual.tensor_ext fun f g => ?_
    change Hopf.Dual.dualDistrib k _ (TensorProduct.map Ψ Ψ (comul (R := k) x)) (f ⊗ₜ g) =
      Hopf.Dual.dualDistrib k _ (comul (R := k) (Ψ x)) (f ⊗ₜ g)
    refine Eq.trans ?_ (Hopf.Dual.dualDistrib_comul_tmul k _ (Ψ x) f g).symm
    rw [hΨ, map_mul, Hopf.Dual.mul_apply_eq_dualDistrib]
    generalize comul (R := k) x = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul p q => simp [hΨ]
  · intro x y hxy
    refine Algebra.leftMulMatrix_injective b (Matrix.ext fun i j => ?_)
    have h := DFunLike.congr_fun hxy (GeneralLinear.Coordinate.entry k (Fin n) p r i j)
    change φ _ x = φ _ y at h
    simpa [φ, regularCoeff_apply] using h

end GarsideBaxter.FiniteGeneration

end
