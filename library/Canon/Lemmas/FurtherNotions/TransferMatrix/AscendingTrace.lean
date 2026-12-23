/-
Coefficients of transfer matrices of ladder modules of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.Ascending

/-!
# Traces over the lines of a ladder module

For a module with a basis `v_j`, `j ≥ 0`, of weights `j α` the coefficient of `u^{jα}` of the
transfer matrix acts on a line of `W` by the diagonal leg at `v_j`, times the Cartan factor.

## Main statements

* `FurtherNotions.TransferMatrix.eigen_eq_span`: the lines of an eigenbasis are the eigenspaces.
* `FurtherNotions.TransferMatrix.twistedTrace_ascending`: the coefficients.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.TransferMatrix

section eigenbasis

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {ι : Type*} (v : Basis ι ℂ A) {K : End ℂ A}
  {χ : ι → ℂˣ} (hK : ∀ j, K (v j) = (χ j : ℂ) • v j)

include hK

/-- The eigenvectors of an operator with an eigenbasis. -/
theorem mem_eigen_iff (x : A) (c : ℂˣ) : K x = (c : ℂ) • x ↔ ∀ j, v.coord j x ≠ 0 → χ j = c := by
  have h1 (j) : v.coord j ∘ₗ K = (χ j : ℂ) • v.coord j := v.ext fun i => by
    obtain rfl | h := eq_or_ne i j <;> simp_all
  rw [← v.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun j => ?_
  have h2 : v.repr (K x) j = χ j * v.coord j x := LinearMap.congr_fun (h1 j) x
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul, ← v.coord_apply, mul_eq_mul_right_iff,
    Units.val_inj, or_iff_not_imp_right]

/-- For distinct eigenvalues the eigenspaces are the lines of the basis. -/
theorem eigen_eq_span (hχ : Function.Injective χ) {p : ℂˣ → Submodule ℂ A}
    (hp : ∀ c x, x ∈ p c ↔ K x = (c : ℂ) • x) (j : ι) :
    p (χ j) = ℂ ∙ v j ∧ ∀ c ≠ χ j, ∀ x ∈ p c, v.coord j x = 0 := by
  refine ⟨le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ((hp _ _).2 (hK j))), fun c hc x hx => ?_⟩
  · rw [hp, mem_eigen_iff v hK] at hx
    refine Submodule.mem_span_singleton.2 ⟨v.coord j x, v.ext_elem fun i => ?_⟩
    obtain rfl | h := eq_or_ne i j
    · simp
    · have := not_not.1 (mt (hx i) (hχ.ne h))
      simp_all
  · rw [hp, mem_eigen_iff v hK] at hx
    exact not_not.1 (mt (hx j) hc.symm)

end eigenbasis

section transfer

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
  {e₀ : borel slTwo q} {f₀ : QuantumLoop slTwo q}
  {Θ : (Option (Fin 1) → ℕ) → borel slTwo q ⊗[ℂ] QuantumLoop slTwo q}
  (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ Θ)
  {V : ModuleCat.{0} (borel slTwo q)} (v : Basis ℕ ℂ V)
  (hv : ∀ j, Borel.k slTwo q 1 0 • v j = ((q ^ (2 * (j : ℤ)) : ℂˣ) : ℂ) • v j)

include hq hv

omit hq in
/-- The weight spaces of a module with weights `jα`, `j ≥ 0`. -/
theorem borel_mem_weightSpace_iff (x : V) (ω : Fin 1 → ℂˣ) :
    x ∈ Borel.weightSpace slTwo q V ω ↔
      ∀ j, v.coord j x ≠ 0 → q ^ (2 * (j : ℤ)) = ω 0 := by
  simp only [Borel.weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Fin.forall_fin_one]
  exact mem_eigen_iff v (K := Algebra.lsmul ℂ ℂ V (Borel.k slTwo q 1 0)) hv x (ω 0)

/-- The transfer coefficient at the weight `jα` on a line of `W` is the diagonal leg times the
Cartan factor. -/
theorem twistedTrace_ascending (hh : Complex.exp h = q)
    (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ Θ) {W : TypeOneModule slTwo q}
    {z : Fin 1 → ℤ} {w : W} (hw : QuantumAffine.weightSpace slTwo q W z = ℂ ∙ w)
    {ψ : W →ₗ[ℂ] ℂ} (hψw : ψ w = 1)
    (hψ : ∀ z' ≠ z, ∀ b ∈ QuantumAffine.weightSpace slTwo q W z', ψ b = 0) {m j : ℕ}
    {c : ℂ} (hc : leg (thetaMode V W Θ m) ψ w (v j) = c • v j) :
    twistedTrace slTwo q Θ h V W m (j • fun _ => 2) w =
      (((q ^ (-(z 0)) : ℂˣ) : ℂ) ^ j * c) • w := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hχ : Function.Injective fun j : ℕ => q ^ (2 * (j : ℤ)) := fun i j hij => by
    have := injective_zpow_iff_not_isOfFinOrder.2 hq hij
    omega
  have hy : Borel.weightCharacter slTwo q (j • fun _ => 2) = fun _ => q ^ (2 * (j : ℤ)) :=
    funext fun i => by
      rw [Borel.weightCharacter, Fin.eq_zero i, FurtherTheory.SlTwoNode.qPow_eq]
      simp [mul_comm]
  obtain ⟨h1, h2⟩ := eigen_eq_span v (K := Algebra.lsmul ℂ ℂ V (Borel.k slTwo q 1 0)) hv
    hχ (p := fun c => Borel.weightSpace slTwo q V fun _ => c) (fun c x => by
      simp only [Borel.weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
        Fin.forall_fin_one]) j
  have htop : ⨆ ω, Borel.weightSpace slTwo q V ω = ⊤ := by
    refine top_unique (v.span_eq.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem (fun _ => q ^ (2 * (i : ℤ))) ?_
    simp only [Borel.weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
        Fin.forall_fin_one]
    exact hv i
  rw [transferCoefficient_apply_eq hC hq hΘ h
    (GarsideBaxter.Borel.iSupIndep_weightSpace slTwo q V) htop (hy ▸ h1)
    (φ := v.coord j) (by simp) (fun ω hω x hx => ?_) hw hψw hψ]
  · have h3 : pairCoord (v.coord j) ψ =
        v.coord j ∘ₗ (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ψ.lTensor V :=
      TensorProduct.ext' fun a b => by simp [mul_comm]
    have h4 : pairCoord (v.coord j) ψ (thetaMode V W Θ m (v j ⊗ₜ w)) = c := by
      rw [h3]
      exact (congrArg (v.coord j) hc).trans (by simp)
    have h5 : (j • fun _ => 2 : Fin 1 → ℤ) = slTwo.toWeight fun _ => (j : ℤ) :=
      funext fun i => by
        simp [CartanDatum.toWeight, CartanDatum.simpleRoot, Fin.eq_zero i,
          slTwo.cartan_diag, mul_comm]
    rw [h4, h5, exp_weightPairing_toWeight hC hh, Fin.sum_univ_one,
      show slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul, neg_mul, mul_comm (j : ℤ)]
  · rw [hy] at hω
    exact h2 (ω 0) (fun h => hω (funext fun i => by rw [Fin.eq_zero i, h])) x
      (by rwa [show (fun _ => ω 0) = ω from funext fun i => by rw [Fin.eq_zero i]])

end transfer

end FurtherNotions.TransferMatrix
