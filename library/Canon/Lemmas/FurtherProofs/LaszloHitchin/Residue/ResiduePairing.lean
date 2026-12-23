/-
Residues of matrix functions against Laurent polynomials.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.LaurentWords

/-!
# Residues against Laurent polynomials

The residues of the traces of its products with the Laurent polynomials determine a holomorphic
traceless matrix function.  So as many Laurent polynomials as half the number of the functions
separate the real combinations of given functions.

## Main results

* `LaszloHitchin.eventuallyEq_zero_of_residue`: the residue pairing is not degenerate.
* `LaszloHitchin.exists_laurent_dual`: Laurent polynomials that are independent as functionals.
-/

open Filter Topology LieAlgebra.SpecialLinear
open TopologicalRecursion (residue)
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloHitchin

variable {N : ℕ}

/-- **The residue pairing is not degenerate**: a holomorphic traceless matrix function without
residues against Laurent polynomials vanishes. -/
theorem eventuallyEq_zero_of_residue {θ : ℂ → Matrix (Fin N) (Fin N) ℂ} (hθ : AnalyticAt ℂ θ 0)
    (htr : ∀ᶠ s in 𝓝 0, (θ s).trace = 0)
    (h0 : ∀ X, residue (fun s => (θ s * laurentValue s X).trace) 0 = 0) : ∀ᶠ s in 𝓝 0, θ s = 0 := by
  by_contra hn
  obtain ⟨m, H, hH, hH0, he⟩ := hθ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hn
  simp only [sub_zero] at he
  have hT : ∀ {F : ℂ → Matrix (Fin N) (Fin N) ℂ}, AnalyticAt ℂ F 0 →
      AnalyticAt ℂ (fun s => (F s).trace) 0 := fun hF =>
    ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)).analyticAt _).comp hF
  have hHtr : (H 0).trace = 0 := by
    refine tendsto_nhds_unique ((hT hH).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (tendsto_const_nhds.congr' (f₁ := fun _ => (0 : ℂ)) ?_)
    filter_upwards [nhdsWithin_le_nhds he, nhdsWithin_le_nhds htr, self_mem_nhdsWithin]
      with s hs hs' hs0
    rw [hs, Matrix.trace_smul, smul_eq_mul, mul_eq_zero] at hs'
    exact (hs'.resolve_left (pow_ne_zero _ hs0)).symm
  let y : sl (Fin N) ℂ := ⟨(H 0).conjTranspose, by
    change (H 0).conjTranspose.trace = 0
    rw [Matrix.trace_conjTranspose, hHtr, star_zero]⟩
  have h1 := h0 (Finsupp.single (-(m + 1 : ℕ) : ℤ) y)
  have h2 : residue (fun s => (H s * y.1).trace / (s - 0)) 0 = (H 0 * y.1).trace :=
    TopologicalRecursion.residue_div_sub (hT (hH.mul analyticAt_const))
  refine hH0 (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 (h2.symm.trans (Eq.trans
    (TopologicalRecursion.residue_congr ?_) h1)))
  filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with s hs hs0
  have h3 : laurentValue s (Finsupp.single (-(m + 1 : ℕ) : ℤ) y) = s ^ (-(m + 1 : ℕ) : ℤ) • y.1 :=
    Finsupp.sum_single_index (map_zero _)
  rw [h3, hs, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul, sub_zero,
    zpow_neg, zpow_natCast, pow_succ]
  have hs1 : s ≠ 0 := hs0
  field_simp

/-- The values of a Laurent polynomial are meromorphic. -/
theorem meromorphicAt_laurentValue (X : ℤ →₀ sl (Fin N) ℂ) (i j : Fin N) :
    MeromorphicAt (fun s => laurentValue s X i j) 0 := by
  simp only [laurentValue_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact .fun_sum fun n _ => ((MeromorphicAt.id 0).zpow n).mul (.const _ _)

/-- A space of complex vectors that separates the real vectors is at least half of all. -/
theorem le_two_mul_finrank {ι : Type*} [Fintype ι] (S : Submodule ℂ (ι → ℂ))
    (hS : ∀ a : ι → ℝ, (∀ x ∈ S, ∑ i, a i * x i = 0) → a = 0) :
    Fintype.card ι ≤ 2 * Module.finrank ℂ S := by
  let b := Module.finBasis ℂ S
  let T : (ι → ℝ) →ₗ[ℝ] Fin (Module.finrank ℂ S) → ℂ :=
    { toFun := fun a j => ∑ i, a i * (b j).1 i
      map_add' := fun a a' => funext fun j => by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => funext fun j => by
        simp [Finset.mul_sum, mul_assoc] }
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => hS a fun x hx => by
    have h1 : ∑ i, (a i : ℂ) • (LinearMap.proj i ∘ₗ S.subtype) = 0 := b.ext fun j => by
      have h2 : ∑ i, a i * (b j).1 i = 0 := congrFun ha j
      simpa using h2
    simpa using DFunLike.congr_fun h1 ⟨x, hx⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hT
  simpa [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm] using h1

/-- **Independent Laurent polynomials.**  Traceless matrix functions, `2 * D` in number, are
independent over the real numbers.  There are `D` Laurent polynomials whose residues against them
are independent over the complex numbers. -/
theorem exists_laurent_dual {D : ℕ} {θ : Fin (2 * D) → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hθ : ∀ i, AnalyticAt ℂ (θ i) 0) (htr : ∀ i, ∀ᶠ s in 𝓝 0, (θ i s).trace = 0)
    (hi : ∀ a : Fin (2 * D) → ℝ, (∀ᶠ s in 𝓝 0, ∑ i, (a i : ℂ) • θ i s = 0) → a = 0) :
    ∃ X : Fin D → ℤ →₀ sl (Fin N) ℂ, ∀ v : Fin D → ℂ, (∀ i, residue (fun s =>
      (θ i s * ∑ j, v j • laurentValue s (X j)).trace) 0 = 0) → v = 0 := by
  have hm : ∀ i X, MeromorphicAt (fun s => (θ i s * laurentValue s X).trace) 0 := fun i X =>
    meromorphicAt_trace_mul (hθ i) (meromorphicAt_laurentValue X)
  let Λ : (ℤ →₀ sl (Fin N) ℂ) →ₗ[ℂ] Fin (2 * D) → ℂ :=
    { toFun := fun X i => residue (fun s => (θ i s * laurentValue s X).trace) 0
      map_add' := fun X Y => funext fun i => by
        simp only [map_add, mul_add, Matrix.trace_add]
        exact TopologicalRecursion.residue_add (hm i X) (hm i Y)
      map_smul' := fun c X => funext fun i => by
        simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        exact TopologicalRecursion.residue_const_mul (hm i X) c }
  have h1 : D ≤ Module.finrank ℂ (LinearMap.range Λ) := by
    have h2 := le_two_mul_finrank (LinearMap.range Λ) fun a ha => hi a <|
      eventuallyEq_zero_of_residue (Finset.analyticAt_fun_sum _ fun i _ =>
        analyticAt_const.fun_smul (hθ i)) (by
          filter_upwards [eventually_all.2 htr] with s hs
          simp [Matrix.trace_sum, Matrix.trace_smul, hs]) fun X => by
      have h3 := ha _ ⟨X, rfl⟩
      simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      exact (TopologicalRecursion.residue_sum _ fun i _ =>
        (MeromorphicAt.const _ _).fun_mul (hm i X)).trans ((Finset.sum_congr rfl fun i _ =>
          TopologicalRecursion.residue_const_mul (hm i X) _).trans h3)
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h1
  choose X hX using fun j => (f j).2
  refine ⟨X, fun v hv => ?_⟩
  refine funext (Fintype.linearIndependent_iff.1 hf v (Subtype.ext (funext fun i => ?_)))
  have h2 : (∑ j, v j • f j : LinearMap.range Λ).1 = Λ (∑ j, v j • X j) := by
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hX]; rfl
  rw [h2]
  refine Eq.trans ?_ (hv i)
  simp only [← map_smul, ← map_sum]
  rfl

end LaszloHitchin

end
