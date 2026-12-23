/-
Functionals that are local over every compact set.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cutoff
import Canon.Lemmas.FurtherTheory.BV.LocalCutoff

/-!
# Functionals that are local over every compact set

The differential operator of a local functional has one order on the whole manifold.  If its order
is only bounded near each point, the functional is still local after multiplication by a smooth
function with compact support.  Such functionals, too, see an array only near the diagonal, and they
have smooth first derivatives that live at the point.

## Main definitions

* `BVTheory.IsLocalOnCompacts`: the products with functions of compact support are local.

## Main results

* `BVTheory.IsLocalOnCompacts.apply_eq_of_forall_diag`: only the diagonal matters.
* `BVTheory.IsLocalOnCompacts.exists_isFirstDerivative`: the derivative exists.
* `BVTheory.IsLocalOnCompacts.firstDerivative_mulFunctional`: it is that of a cut-off.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M} {k : ℕ}

/-- `F` is **local over every compact set**: its product with each smooth function of compact
support is a local functional.  The order of the differential operator may grow towards infinity:
these are the integrals over the diagonal of operators that have finite order near each point
(`BVTheory.isLocalOnCompacts_iff_exists_operator`). -/
def IsLocalOnCompacts (μ : Measure M) (F : Functional E k) : Prop :=
  ∀ φ : (Fin k → M) → ℝ, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ → IsCompact (tsupport φ) →
    IsLocalFunctional μ (mulFunctional φ F)

/-- A local functional is local over every compact set. -/
theorem IsLocalFunctional.isLocalOnCompacts {F : Functional E k} (h : IsLocalFunctional μ F) :
    IsLocalOnCompacts μ F :=
  fun _ hφ hφc => h.isLocalFunctional_mulFunctional hφ hφc

omit [MeasurableSpace M] in
/-- Two factors may be exchanged. -/
theorem mulFunctional_comm {φ ψ : (Fin k → M) → ℝ} (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ ψ) (F : Functional E k) :
    mulFunctional φ (mulFunctional ψ F) = mulFunctional ψ (mulFunctional φ F) := by
  funext s
  by_cases hs : IsSmoothKernel s
  · rw [mulFunctional_apply hs, mulFunctional_apply hs, mulFunctional_apply (hs.mul_fun hφ),
      mulFunctional_apply (hs.mul_fun hψ), smul_comm]
  · exact (if_neg hs).trans (if_neg hs).symm

namespace IsLocalOnCompacts

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **Such a functional sees test arrays only near the diagonal.** -/
theorem apply_eq_of_forall_diag {F : Functional E k} (h : IsLocalOnCompacts μ F) {s t : Kernel E k}
    (hs : IsTestKernel s) (ht : IsTestKernel t) (he : ∀ x : M, s =ᶠ[𝓝 fun _ => x] t) :
    F s = F t := by
  obtain ⟨φ, hφ, hφc, -, h1⟩ := exists_pow_cutoff (n := n) (hs.2.union ht.2) isOpen_univ
    (subset_univ _)
  have e : ∀ {r : Kernel E k}, IsTestKernel r → tsupport r ⊆ tsupport s ∪ tsupport t →
      mulFunctional φ F r = F r := fun {r} hr hrK => by
    rw [mulFunctional_apply hr.1]
    congr 1
    funext y
    by_cases hy : y ∈ tsupport r
    · simp [(h1 y (hrK hy)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [← e hs subset_union_left, ← e ht subset_union_right]
  exact (h φ hφ hφc).apply_eq_of_forall_diag hs ht he

variable [BorelSpace M] (hμ : IsSmoothPositiveDensity n μ) {F : Functional E (1 + k)}
  (hF : IsDistribution F) (h : IsLocalOnCompacts μ F) {φ ψ : (Fin (1 + k) → M) → ℝ}
include hμ hF h

/-- The derivatives of two cut-offs agree at the points near which both factors are one. -/
theorem firstDerivative_mulFunctional_eq (hφ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : IsCompact (tsupport φ)) (hψ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψc : IsCompact (tsupport ψ)) {x : M} (hφ1 : φ =ᶠ[𝓝 fun _ => x] 1)
    (hψ1 : ψ =ᶠ[𝓝 fun _ => x] 1) :
    firstDerivative μ (mulFunctional φ F) x = firstDerivative μ (mulFunctional ψ F) x := by
  rw [← (h φ hφ hφc).firstDerivative_mulFunctional hμ (hF.cutoff_spec hφ hφc).1 hψ hψc hψ1,
    mulFunctional_comm hψ hφ,
    (h ψ hψ hψc).firstDerivative_mulFunctional hμ (hF.cutoff_spec hψ hψc).1 hφ hφc hφ1]

/-- **Such a functional has a smooth first derivative**, which at each point is that of a cut-off
and lives there. -/
theorem exists_isFirstDerivative_forall : ∃ δ, IsFirstDerivative μ F δ ∧
    (∀ x c, distSupport (δ x c) ⊆ {fun _ => x}) ∧
    ∀ φ : (Fin (1 + k) → M) → ℝ, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ →
      IsCompact (tsupport φ) → ∀ x : M, φ =ᶠ[𝓝 fun _ => x] 1 →
        firstDerivative μ (mulFunctional φ F) x = δ x := by
  choose χ hχ hχc hχ1 using fun x : M => exists_cutoff (n := n) (isCompact_singleton (x := x))
  have hp := fun x => contMDiff_powerCutoff (n := n) (hχ x) (1 + k)
  have hpc := fun x => isCompact_tsupport_powerCutoff (hχc x) (1 + k)
  have hp1 := fun x => powerCutoff_eventuallyEq_one (k := 1 + k) (x := fun _ => x) fun _ =>
    hχ1 x x rfl
  have hd : ∀ {φ : (Fin (1 + k) → M) → ℝ}, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ →
      IsCompact (tsupport φ) → IsFirstDerivative μ (mulFunctional φ F)
        (firstDerivative μ (mulFunctional φ F)) := fun {φ} hφ hφc =>
    (h φ hφ hφc).isFirstDerivative_firstDerivative hμ (hF.cutoff_spec hφ hφc).1
  have he : ∀ φ : (Fin (1 + k) → M) → ℝ, ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ →
      IsCompact (tsupport φ) → ∀ x : M, φ =ᶠ[𝓝 fun _ => x] 1 →
        firstDerivative μ (mulFunctional φ F) x =
          firstDerivative μ (mulFunctional (powerCutoff (χ x) (1 + k)) F) x :=
    fun φ hφ hφc x h1 => firstDerivative_mulFunctional_eq hμ hF h hφ hφc (hp x) (hpc x) h1 (hp1 x)
  refine ⟨fun x => firstDerivative μ (mulFunctional (powerCutoff (χ x) (1 + k)) F) x,
    ⟨fun x => (hd (hp x) (hpc x)).isDistribution x, fun c w hw x₀ => ?_, fun s hs => ?_⟩,
    fun x => (h _ (hp x) (hpc x)).distSupport_firstDerivative_subset hμ
      (hF.cutoff_spec (hp x) (hpc x)).1 x, he⟩
  · refine ((hd (hp x₀) (hpc x₀)).contMDiff_apply c w hw x₀).congr_of_eventuallyEq ?_
    filter_upwards [(hχ1 x₀ x₀ rfl).eventually_nhds] with x hx
    rw [he _ (hp x₀) (hpc x₀) x (powerCutoff_eventuallyEq_one fun _ => hx)]
  · obtain ⟨φ, hφ, hφc, hφ1⟩ := exists_cutoff (n := n)
      (isCompact_iUnion fun i => hs.2.image (continuous_apply (A := fun _ : Fin (1 + k) => M) i))
    have h1 : ∀ y ∈ tsupport s, ∀ i, φ =ᶠ[𝓝 (y i)] 1 := fun y hy i =>
      hφ1 _ (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
    have hq := contMDiff_powerCutoff (n := n) hφ (1 + k)
    have hqc := isCompact_tsupport_powerCutoff hφc (1 + k)
    have e : powerCutoff φ (1 + k) • s = s := by
      funext y
      by_cases hy : y ∈ tsupport s
      · simp [(powerCutoff_eventuallyEq_one (h1 y hy)).self_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hF' : F s = mulFunctional (powerCutoff φ (1 + k)) F s := by
      rw [mulFunctional_apply hs.1, e]
    rw [hF', (hd hq hqc).apply_eq s hs]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
    by_cases hx : φ =ᶠ[𝓝 x] 1
    · rw [he _ hq hqc x (powerCutoff_eventuallyEq_one fun _ => hx)]
    · have hz : sliceFirst x c s = 0 := funext fun z => funext fun β => by
        by_contra hne
        refine hx ?_
        simpa using h1 (Fin.append ![x] z) (subset_tsupport _ fun h0 => hne (by
          simp [sliceFirst, h0])) (Fin.castAdd k 0)
      rw [hz, ((hd hq hqc).isDistribution x c).map_zero, ((hd (hp x) (hpc x)).isDistribution x
        c).map_zero]

/-- A smooth first derivative exists. -/
theorem exists_isFirstDerivative : ∃ δ, IsFirstDerivative μ F δ :=
  (exists_isFirstDerivative_forall hμ hF h).imp fun _ => And.left

/-- The chosen derivative is one. -/
theorem isFirstDerivative_firstDerivative : IsFirstDerivative μ F (firstDerivative μ F) :=
  Classical.epsilon_spec (exists_isFirstDerivative hμ hF h)

/-- **A factor that is one near a point of the diagonal keeps the derivative at the point.** -/
theorem firstDerivative_mulFunctional (hφ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : IsCompact (tsupport φ)) {x : M} (h1 : φ =ᶠ[𝓝 fun _ => x] 1) :
    firstDerivative μ (mulFunctional φ F) x = firstDerivative μ F x := by
  obtain ⟨δ, hδ, -, he⟩ := exists_isFirstDerivative_forall hμ hF h
  have hd := isFirstDerivative_firstDerivative hμ hF h
  rw [he φ hφ hφc x h1]
  exact funext fun c => (hδ.isDistribution x c).ext_of_testKernel (hd.isDistribution x c)
    fun w hw => hδ.apply_eq_apply hμ hd x c hw

/-- **The derivative lives at the point.** -/
theorem distSupport_firstDerivative_subset (x : M) (c : Fin E.size) :
    distSupport (firstDerivative μ F x c) ⊆ {fun _ => x} := by
  obtain ⟨δ, hδ, hs, -⟩ := exists_isFirstDerivative_forall hμ hF h
  rw [distSupport_congr fun w hw =>
    (isFirstDerivative_firstDerivative hμ hF h).apply_eq_apply hμ hδ x c hw]
  exact hs x c

end IsLocalOnCompacts

end BVTheory
