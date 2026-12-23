/-
Smooth frames of the joint kernels of smooth families of first order operators.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.Kernels
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric

/-!
# Overdetermined elliptic systems of first order with a parameter

Operators `D i` of first order on a closed manifold whose principal symbols have no common zero have
an elliptic sum of squares `∑ D i* D i`, whose kernel is the joint kernel of the `D i`.  So the
joint kernels of smooth families of such systems have smooth frames wherever their dimension does
not drop.

## Main results

* `FurtherTheory.Faithful.isEllipticOperator_sum_comp`: the sum of squares is elliptic.
* `FurtherTheory.Faithful.exists_jointKernelFrame`: frames of the joint kernels.
-/

open Bundle Set Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

universe u v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {𝕜 : Type u} [RCLike 𝕜]

section Symbol

variable {D D' : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
  {σ σ' : ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) →
    (Bundle.Trivial M 𝕜 x →ₗ[𝕜] Bundle.Trivial M 𝕜 x)}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The principal symbol of the composite of two operators of first order. -/
theorem isPrincipalSymbol_comp (hD : IsDifferentialOperator 1 D) (hD' : IsDifferentialOperator 1 D')
    (hσ : IsPrincipalSymbol 1 D σ) (hσ' : IsPrincipalSymbol 1 D' σ') :
    IsPrincipalSymbol 2 (D' ∘ₗ D) fun x ξ => σ' x ξ ∘ₗ σ x ξ := by
  intro x f hf s
  have h1 : ∀ u, (commutatorFun D f u).1 x = σ x (mvfderiv (𝓡 n) f x) (u.1 x) := fun u => by
    have h := iterate_commutatorFun_apply_of_eq_zero hf 1 D u
    rw [Function.iterate_one, hσ x f hf u] at h
    simpa using h
  have h2 : ∀ u, (commutatorFun D' f u).1 x = σ' x (mvfderiv (𝓡 n) f x) (u.1 x) := fun u => by
    have h := iterate_commutatorFun_apply_of_eq_zero hf 1 D' u
    rw [Function.iterate_one, hσ' x f hf u] at h
    simpa using h
  have h3 : commutatorFun (commutatorFun (D' ∘ₗ D) f) f =
      (2 : 𝕜) • (commutatorFun D' f ∘ₗ commutatorFun D f) := by
    have h4 : ∀ A B : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
        contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
        commutatorFun (A + B) f = commutatorFun A f + commutatorFun B f := fun A B => by
      simp only [commutatorFun, LinearMap.add_comp, LinearMap.comp_add]
      abel
    rw [commutatorFun_comp, h4, commutatorFun_comp, commutatorFun_comp, hD' f f, hD f f, two_smul]
    simp
  have h5 := iterate_commutatorFun_apply_of_eq_zero hf 2 (D' ∘ₗ D) s
  rw [← h5]
  show (commutatorFun (commutatorFun (D' ∘ₗ D) f) f s).1 x = _
  rw [h3]
  show (2 : 𝕜) • (commutatorFun D' f (commutatorFun D f s)).1 x = _
  rw [h2, h1]
  simp

end Symbol

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : Type*} [Fintype κ]

section Single

variable {D D' : κ → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
  {σ : κ → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) →
    (Bundle.Trivial M 𝕜 x →ₗ[𝕜] Bundle.Trivial M 𝕜 x)}

/-- The sum of the squares `D' i ∘ D i` of operators of first order without common
characteristics is elliptic. -/
theorem isEllipticOperator_sum_comp (hD : ∀ i, IsDifferentialOperator 1 (D i))
    (hadj : ∀ i, IsFormalAdjoint g (D i) (D' i)) (hσ : ∀ i, IsPrincipalSymbol 1 (D i) (σ i))
    (hell : ∀ x ξ, ξ ≠ 0 → ∃ i, σ i x ξ (1 : 𝕜) ≠ 0) :
    IsEllipticOperator 2 (∑ i, D' i ∘ₗ D i) := by
  have hfin : ∀ x, FiniteDimensional 𝕜 (Bundle.Trivial M 𝕜 x) := fun x =>
    inferInstanceAs (FiniteDimensional 𝕜 𝕜)
  have hD' : ∀ i, IsDifferentialOperator 1 (D' i) := fun i => (hadj i).isDifferentialOperator (hD i)
  refine ⟨.sum _ fun i _ => (hD' i).comp (hD i), fun x ξ => ∑ i, ((-1 : 𝕜) ^ 1 •
    LinearMap.adjoint (σ i x ξ)) ∘ₗ σ i x ξ, fun x f hf s => ?_, fun x ξ hξ => ?_⟩
  · have h := fun i => isPrincipalSymbol_comp (hD i) (hD' i) (hσ i)
      ((hadj i).isPrincipalSymbol_adjoint (hD i) (hσ i)) x f hf s
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h i
  · obtain ⟨i, hi⟩ := hell x ξ hξ
    set A : Bundle.Trivial M 𝕜 x →ₗ[𝕜] Bundle.Trivial M 𝕜 x :=
      ∑ i, ((-1 : 𝕜) ^ 1 • LinearMap.adjoint (σ i x ξ)) ∘ₗ σ i x ξ with hA
    have hinj : Function.Injective A :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        have h0 := congrArg (inner 𝕜 v) hv
        rw [hA, LinearMap.sum_apply, inner_sum, inner_zero_right] at h0
        have h1 : ∀ j, inner 𝕜 v ((((-1 : 𝕜) ^ 1 • LinearMap.adjoint (σ j x ξ)) ∘ₗ σ j x ξ) v) =
            ((-‖σ j x ξ v‖ ^ 2 : ℝ) : 𝕜) := fun j => by
          rw [LinearMap.comp_apply, LinearMap.smul_apply, inner_smul_right,
            LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          simp
        rw [Finset.sum_congr rfl fun j _ => h1 j, ← RCLike.ofReal_sum, RCLike.ofReal_eq_zero,
          Finset.sum_neg_distrib, neg_eq_zero,
          Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
        have h2 : σ i x ξ v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          (h0 i (Finset.mem_univ i)))
        have h3 : σ i x ξ v = (v : 𝕜) • σ i x ξ (1 : 𝕜) := by
          rw [← map_smul]
          exact congrArg _ (mul_one (v : 𝕜)).symm
        rw [h3] at h2
        exact (smul_eq_zero.1 h2).resolve_right hi
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- The product of a function with itself is the square of its norm. -/
theorem sectionInner_self (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    sectionInner g s s = ((‖smoothFunToL2 g s‖ ^ 2 : ℝ) : 𝕜) := by
  rw [norm_smoothFunToL2_sq, ← integral_ofReal]
  exact MeasureTheory.integral_congr_ae (.of_forall fun x => by simp)

/-- A sum of squares kills exactly the functions that all the operators kill. -/
theorem ker_sum_comp (hadj : ∀ i, IsFormalAdjoint g (D i) (D' i)) :
    LinearMap.ker (∑ i, D' i ∘ₗ D i) = ⨅ i, LinearMap.ker (D i) := by
  refine le_antisymm (fun s hs => (Submodule.mem_iInf _).2 fun i => ?_) fun s hs => ?_
  · have h0 : sectionInner g s ((∑ i, D' i ∘ₗ D i) s) = 0 := by
      rw [show (∑ i, D' i ∘ₗ D i) s = 0 from hs]
      simp [sectionInner]
    have h1 : ∀ j, sectionInner g s ((D' j ∘ₗ D j) s) =
        ((‖smoothFunToL2 g (D j s)‖ ^ 2 : ℝ) : 𝕜) := fun j =>
      ((hadj j s (D j s)).symm).trans (sectionInner_self _)
    rw [LinearMap.sum_apply, sectionInner_sum_right, Finset.sum_congr rfl fun j _ => h1 j,
      ← RCLike.ofReal_sum, RCLike.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
    refine eq_zero_of_sectionInner_self g _ ?_
    rw [sectionInner_self, h0 i (Finset.mem_univ i), RCLike.ofReal_zero]
  · refine LinearMap.mem_ker.2 ((LinearMap.sum_apply _ _ _).trans
      (Finset.sum_eq_zero fun i _ => ?_))
    rw [LinearMap.comp_apply, show D i s = 0 from (Submodule.mem_iInf _).1 hs i, map_zero]

/-- A sum of squares is its own formal adjoint. -/
theorem isFormalAdjoint_sum_comp (hadj : ∀ i, IsFormalAdjoint g (D i) (D' i)) :
    IsFormalAdjoint g (∑ i, D' i ∘ₗ D i) (∑ i, D' i ∘ₗ D i) := fun s t => by
  rw [← sectionInner_conj_symm, LinearMap.sum_apply, LinearMap.sum_apply, sectionInner_sum_right,
    sectionInner_sum_right, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hadj, ← hadj, sectionInner_conj_symm]

end Single

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {O : Set Y}
  {D : κ → Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
  {σ : κ → Y → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) →
    (Bundle.Trivial M 𝕜 x →ₗ[𝕜] Bundle.Trivial M 𝕜 x)}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Joint kernels of smooth families of first order systems.**  Where the dimension of the joint
kernel does not drop, the joint kernels have a smooth frame. -/
theorem exists_jointKernelFrame (hO : IsOpen O) (hD : ∀ i, IsSmoothOperatorFamily 1 O (D i))
    (hσ : ∀ i, ∀ y ∈ O, IsPrincipalSymbol 1 (D i y) (σ i y))
    (hell : ∀ y ∈ O, ∀ x ξ, ξ ≠ 0 → ∃ i, σ i y x ξ (1 : 𝕜) ≠ 0) {y₀ : Y} (hy₀ : y₀ ∈ O)
    (hdim : ∀ᶠ y in 𝓝 y₀, finrank 𝕜 ↥(⨅ i, LinearMap.ker (D i y₀)) ≤
      finrank 𝕜 ↥(⨅ i, LinearMap.ker (D i y))) :
    ∃ O' ⊆ O, IsOpen O' ∧ y₀ ∈ O' ∧
      ∃ (N : ℕ) (e : Fin N → Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)),
        (∀ i, IsSmoothFamily (M := M) (W := 𝕜) n O' fun y => (e i y).1) ∧
        ∀ y ∈ O', LinearIndependent 𝕜 (fun i => e i y) ∧
          Submodule.span 𝕜 (range fun i => e i y) = ⨅ i, LinearMap.ker (D i y) := by
  borelize M
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric (M := M) (E := EuclideanSpace ℝ (Fin n))
  choose! D' hD' hadj using fun i y (hy : y ∈ O) =>
    ((hD i).isDifferentialOperator y hy).exists_isFormalAdjoint (g := g)
  have hker : ∀ y ∈ O, LinearMap.ker (∑ i, D' i y ∘ₗ D i y) = ⨅ i, LinearMap.ker (D i y) :=
    fun y hy => ker_sum_comp fun i => hadj i y hy
  have hT : IsSmoothOperatorFamily 2 O fun y => ∑ i, D' i y ∘ₗ D i y :=
    ⟨fun y hy => .sum _ fun i _ => (hD' i y hy).comp ((hD i).isDifferentialOperator y hy),
      fun s => (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
        (((hD i).of_isFormalAdjoint hO (hadj i)).comp hO (hD i)).isSmoothFamily s).congr
          fun q _ => by simp⟩
  obtain ⟨O', hsub, hO', hy₀', ⟨e, he, hfr⟩, -⟩ := hT.exists_kernelFrame g hO one_le_two
    (fun y hy => isEllipticOperator_sum_comp (fun i => (hD i).isDifferentialOperator y hy)
      (fun i => hadj i y hy) (fun i => hσ i y hy) (hell y hy))
    (fun y hy => isFormalAdjoint_sum_comp fun i => hadj i y hy) hy₀ (by
      filter_upwards [hdim, hO.mem_nhds hy₀] with y hy hyO
      rwa [hker y₀ hy₀, hker y hyO])
  exact ⟨O', hsub, hO', hy₀', _, e, he, fun y hy => hker y (hsub hy) ▸ hfr y hy⟩

end FurtherTheory.Faithful

end
