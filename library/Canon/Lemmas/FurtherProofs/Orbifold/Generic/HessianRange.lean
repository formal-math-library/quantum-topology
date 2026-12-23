/-
One-forms in the range of the extended Hessian over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalForms

/-!
# One-forms in the range of the extended Hessian

The extended Hessian of a perturbed Chern-Simons function has a kernel of finite dimension, and its
range is the orthogonal complement of the kernel.  So its range contains infinitely many one-forms
which are independent modulo the covariant derivatives.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_hessian_eq_formPair`: **the forms**.
-/

open scoped Quaternion RealInnerProductSpace
open Module

namespace FurtherProofs.Orbifold.SliceTerm

/-- Combinations of vectors which are orthogonal to a subspace of finite dimension. -/
private theorem exists_linearIndependent_inner_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (K : Submodule ℝ V) [FiniteDimensional ℝ K] (m : ℕ)
    (f : Fin (m + finrank ℝ K) → V) : ∃ v : Fin m → Fin (m + finrank ℝ K) → ℝ,
      LinearIndependent ℝ v ∧ ∀ i, ∀ z ∈ K, ⟪∑ j, v i j • f j, z⟫ = 0 := by
  let Φ : (Fin (m + finrank ℝ K) → ℝ) →ₗ[ℝ] Dual ℝ K :=
    Fintype.linearCombination ℝ fun j => (innerₗ V (f j)).domRestrict K
  have h1 : m ≤ finrank ℝ (LinearMap.ker Φ) := by
    have h2 := Φ.finrank_range_add_finrank_ker
    have h3 := (LinearMap.range Φ).finrank_le
    rw [finrank_fin_fun] at h2
    rw [Subspace.dual_finrank_eq] at h3
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h1
  refine ⟨fun i => v i, hv.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun i z hz => ?_⟩
  have h4 := LinearMap.congr_fun (LinearMap.mem_ker.1 (v i).2) ⟨z, hz⟩
  rw [Fintype.linearCombination_apply, LinearMap.sum_apply] at h4
  exact (sum_inner _ _ _).trans
    ((Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _).trans h4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **One-forms in the range of the extended Hessian** which are independent modulo the covariant
derivatives of the test sections. -/
theorem exists_hessian_eq_formPair (S : SliceTerm F) (hA : F.IsConnection A) (m : ℕ) :
    ∃ (b : Fin m → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hb : ∀ i, F.IsConnection (b i))
      (u : Fin m → SmoothSection F.imaginaryPairs), (∀ i, S.hessian hA (u i) = formPair (hb i)) ∧
        ∀ (c : Fin m → ℝ) (ξ : N → ℍ[ℝ]), F.IsTest ξ → F.covForm A ξ = ∑ i, c i • b i →
          c = 0 := by
  have hS := solvableOperator_hessian (S := S) hA
  set K := LinearMap.ker (S.hessian hA - (0 : ℝ) • LinearMap.id)
  have : FiniteDimensional ℝ K := hS.toRegularOperator.finiteDimensional_ker_sub 0
  obtain ⟨b, hb, hb0⟩ := QuaternionBundle.exists_forall_covForm_eq_sum hA (m + finrank ℝ K)
  obtain ⟨v, hv, hvK⟩ :=
    exists_linearIndependent_inner_eq_zero K m fun j => formPair (F := F) (hb j)
  have hb' (i : Fin m) : F.IsConnection (∑ j, v i j • b j) :=
    Finset.sum_induction _ F.IsConnection (fun _ _ => .add) QuaternionBundle.isConnection_zero
      fun j _ => (hb j).const_smul _
  have h2 (i : Fin m) : formPair (hb' i) = ∑ j, v i j • formPair (hb j) := by
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact ((SmoothSection.fst_sum _ _ x).trans
        (Finset.sum_eq_zero fun j _ => smul_zero (v i j))).symm
    · exact (Finset.sum_apply x Finset.univ fun j => v i j • b j).trans
        (SmoothSection.snd_sum Finset.univ (fun j => v i j • formPair (hb j)) x).symm
  have h3 (i : Fin m) : ∃ u, S.hessian hA u = formPair (hb' i) := by
    obtain ⟨u, hu, -⟩ := hS.exists_apply_sub_eq 0 (f := formPair (hb' i)) fun z hz => by
      rw [h2]
      exact hvK i z (SpectralFlow.mem_ker_sub_smul_iff.2 hz)
    exact ⟨u, by simpa using hu⟩
  choose u hu using h3
  refine ⟨_, hb', u, hu, fun c ξ hξ h => ?_⟩
  have h4 := hb0 (fun j => ∑ i, c i * v i j) ξ hξ.isSmooth <| by
    rw [h]
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  refine funext (Fintype.linearIndependent_iff.1 hv c (funext fun j => ?_))
  simpa using congrFun h4 j

end FurtherProofs.Orbifold.SliceTerm
