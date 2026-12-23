/-
One-forms on closed manifolds in terms of functions.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.GrayStability.Field
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# One-forms in terms of functions

A smooth one-form `α` on a closed manifold is a finite sum `∑ g j • d (f j)`: embed the manifold in
a Euclidean space, take the coordinates for `f j` and the values of `α` on the projected coordinate
fields for `g j`.  For a path `c` this gives functions that depend on the time and have, at the
point `c t`, the value `α (c t)` on the velocity of `c` and a differential opposite to the
contraction of `dα` with it.

## Main results

* `ContactClass.exists_eq_sum_smul_differential`: the sum.
* `ContactClass.exists_path_functions`: the functions of a path.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Coordinates of a one-form**: on a closed manifold a smooth one-form is a finite sum of
products of a function and the differential of a function. -/
theorem exists_eq_sum_smul_differential [CompactSpace M] [T2Space M] [Nonempty M]
    (hα : Manifold.IsSmoothForm (𝓡 n) α) : ∃ (N : ℕ) (f g : Fin N → M → ℝ),
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) ∧ (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g j)) ∧
      α = ∑ j, fun x => g j x • Manifold.differential (𝓡 n) (f j) x := by
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := n) (M := M)
  let b : Fin N → EuclideanSpace ℝ (Fin N) := fun j => EuclideanSpace.single j 1
  let X : Fin N → (x : M) → TangentSpace (𝓡 n) x := fun j x =>
    (mfderiv (𝓡 N) (𝓡 n) r (ι x) (b j) : EuclideanSpace ℝ (Fin n))
  have hX : ∀ j, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M) := fun j => by
    have h1 := hr.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hU.uniqueMDiffOn
    have h2 : ContMDiff (𝓡 n) (𝓡 N).tangent ∞
        fun x => (⟨ι x, b j⟩ : TangentBundle (𝓡 N) (EuclideanSpace ℝ (Fin N))) :=
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).comp hι
    refine (h1.comp_contMDiff h2 hmem).congr fun x => ?_
    rw [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU (hmem x)]
    exact congrArg (fun y => (⟨y, X j x⟩ : TangentBundle (𝓡 n) M)) (hinv x).symm
  have hf : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ι x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp hι
  refine ⟨N, fun j x => ι x j, fun j x => α x ![X j x], hf,
    fun j => hα.contMDiff_apply_vectorField (hX j), funext fun x => ?_⟩
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i => by fin_cases i; rfl⟩
  let y : EuclideanSpace ℝ (Fin N) := mfderiv (𝓡 n) (𝓡 N) ι x w
  have hιx := (hι.mdifferentiable (by simp) x).hasMFDerivAt
  have hd : ∀ j, Manifold.differential (𝓡 n) (fun x => ι x j) x ![w] = y j := fun j =>
    (Manifold.differential_apply ((hf j).mdifferentiable (by simp) x) w).trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L w)
        (((EuclideanSpace.proj (𝕜 := ℝ) j).hasMFDerivAt.comp x hιx).mfderiv))
  have hw : mfderiv (𝓡 N) (𝓡 n) r (ι x) y = w := by
    have hrx := (hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
    have h3 := (hrx.hasMFDerivAt.comp x hιx).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (hinv z).symm : id =ᶠ[𝓝 x] r ∘ ι)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w)
      (hasMFDerivAt_unique h3 (hasMFDerivAt_id x))
  have hy : ∑ j, y j • b j = y := by
    simpa [b] using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y
  rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hd]
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    (GrayTrick.toLinear (E := EuclideanSpace ℝ (Fin n)) (α x)).comp (mfderiv (𝓡 N) (𝓡 n) r (ι x))
  have hL : ∀ z, L z = α x ![mfderiv (𝓡 N) (𝓡 n) r (ι x) z] := fun z =>
    GrayTrick.toLinear_apply (E := EuclideanSpace ℝ (Fin n)) (α x) _
  calc α x ![w] = L y := by rw [hL, hw]
    _ = L (∑ j, y j • b j) := by rw [hy]
    _ = ∑ j, α x ![X j x] * y j := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm, hL]

/-- The differential of a linear combination of smooth functions. -/
theorem differential_sum_mul {K : Type*} [Fintype K] {h : K → M → ℝ}
    (hh : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h k)) (a : K → ℝ) (x : M) (v : TangentSpace (𝓡 n) x) :
    Manifold.differential (𝓡 n) (fun x => ∑ k, a k * h k x) x ![v] =
      ∑ k, a k * Manifold.differential (𝓡 n) (h k) x ![v] := by
  have h1 : ∀ k, Manifold.differential (𝓡 n) (fun x => a k * h k x) =
      a k • Manifold.differential (𝓡 n) (h k) := fun k =>
    (congrArg (Manifold.extDeriv (𝓡 n)) (funext fun x => by ext; rfl)).trans
      (Manifold.extDeriv_smul (a k) (Manifold.functionForm (𝓡 n) (h k)))
  rw [CechDeRham.differential_sum (F := fun k x => a k * h k x) Finset.univ fun k _ =>
    contMDiff_const.mul (hh k), Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h1]; rfl

/-- **The contact functions of a path**: near each point of a path `c` the function
`∑ a t * h` has the value of the one-form on the velocity, and its differential is minus the
contraction of the exterior derivative with the velocity. -/
theorem exists_path_functions [CompactSpace M] [T2Space M]
    (hα : Manifold.IsSmoothForm (𝓡 n) α) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c) :
    ∃ (N : ℕ) (a : Fin N × Fin 3 → ℝ → ℝ) (h : Fin N × Fin 3 → M → ℝ),
      (∀ k, ContDiff ℝ ∞ (a k)) ∧ (∀ k, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h k)) ∧
      ∀ t, α (c t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t (1 : ℝ)] = ∑ k, a k t * h k (c t) ∧ ∀ v,
        Manifold.extDeriv (𝓡 n) α (c t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t (1 : ℝ), v] +
          Manifold.differential (𝓡 n) (fun x => ∑ k, a k t * h k x) (c t) ![v] = 0 := by
  have : Nonempty M := ⟨c 0⟩
  obtain ⟨N, f, g, hf, hg, rfl⟩ := exists_eq_sum_smul_differential hα
  have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → ∀ t,
      deriv (u ∘ c) t =
        Manifold.differential (𝓡 n) u (c t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t (1 : ℝ)] := fun hu t => by
    rw [Manifold.differential_apply (hu.mdifferentiable (by simp) _)]
    have := mfderiv_comp t (hu.mdifferentiable (by simp) (c t)) (hc.mdifferentiable (by simp) t)
    rw [mfderiv_eq_fderiv] at this
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) this
  have hs : ∀ {u : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → ContDiff ℝ ∞ (deriv (u ∘ c)) := fun hu =>
    (contDiff_infty_iff_deriv.1 (hu.comp hc).contDiff).2
  have hh : ∀ k : Fin N × Fin 3, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      ((![g k.1, f k.1, fun _ => 1] : Fin 3 → M → ℝ) k.2) := by
    rintro ⟨j, i⟩
    fin_cases i
    exacts [hg j, hf j, contMDiff_const]
  refine ⟨N, fun k => ![deriv (f k.1 ∘ c), fun t => -deriv (g k.1 ∘ c) t,
    fun t => deriv (g k.1 ∘ c) t * f k.1 (c t)] k.2, fun k => ![g k.1, f k.1, fun _ => 1] k.2,
    ?_, hh, fun t => ⟨?_, fun v => ?_⟩⟩
  · rintro ⟨j, i⟩
    fin_cases i
    · exact hs (hf j)
    · exact (hs (hg j)).neg
    · exact (hs (hg j)).mul ((hf j).comp hc).contDiff
  · rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hd (hf j)]
    ring
  · have hj : ∀ j, Manifold.extDeriv (𝓡 n) (fun x => g j x • Manifold.differential (𝓡 n) (f j) x) =
        Manifold.wedgeOne (𝓡 n) (ContinuousLinearMap.mul ℝ ℝ) (Manifold.differential (𝓡 n) (g j))
          (Manifold.differential (𝓡 n) (f j)) := fun j => by
      rw [Manifold.extDeriv_fun_smul (hg j) (Manifold.isSmoothForm_differential (hf j)),
        show Manifold.extDeriv (𝓡 n) (Manifold.differential (𝓡 n) (f j)) = 0 from
          Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm (hf j))]
      exact add_eq_left.2 (funext fun x => smul_zero _)
    rw [differential_sum_mul hh, CechDeRham.extDeriv_sum _ fun j _ =>
      (Manifold.isSmoothForm_differential (hf j)).fun_smul (hg j), Finset.sum_apply,
      ContinuousAlternatingMap.sum_apply, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : Manifold.differential (𝓡 n) (fun _ : M => (1 : ℝ)) (c t) ![v] = 0 := by
      rw [CechDeRham.differential_const]
      rfl
    rw [hj, Manifold.wedgeOne_apply_one]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hd (hf j), hd (hg j), h1, ContinuousLinearMap.mul_apply']
    ring

end ContactClass
