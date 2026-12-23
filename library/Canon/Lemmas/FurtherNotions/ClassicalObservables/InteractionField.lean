/-
The Hamiltonian field of the interaction of a classical theory.
-/
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential
import Canon.Lemmas.FurtherNotions.ClassicalObservables.DiagonalOperator

/-!
# The Hamiltonian field of the interaction

The interaction of a classical theory is local, so it has first derivatives at every point of the
manifold, and the inverse of the pairing makes operators of them.  Near a point they are those of
the interaction cut off by a function that is one there, and they have finite order along the
diagonal, so they are polydifferential.

## Main definitions

* `FurtherNotions.ClassicalObservables.interactionField`: the operators.

## Main statements

* `FurtherNotions.ClassicalObservables.isInsertion_interactionField`: they are insertions.
* `FurtherNotions.ClassicalObservables.isPolyDifferentialOperator_interactionField`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] (T : ClassicalTheory n M)
  {k : ℕ}

/-- The Hamiltonian field of the interaction with `k` arguments. -/
def interactionField (k : ℕ) : MultiOp T.bundle k :=
  T.linearTheory.hamiltonianField 0 T.interaction k

/-- The field is zero for fewer than two arguments. -/
theorem interactionField_of_lt (hk : k < 2) : interactionField T k = 0 := by
  funext s x c'
  have h : firstDerivative T.density (T.interaction (1 + k)) = 0 :=
    firstDerivative_eq_zero_of_eq_zero T.isSmoothPositiveDensity (T.isDistribution_interaction _)
      (T.interaction_eq_zero _ (by omega))
  show -∑ c, (-1 : ℝ) ^ (0 * T.bundle.degree c) * (T.coevaluation x c c' *
    firstDerivative T.density (T.interaction (1 + k)) x c s) = 0
  simp [h]

variable {T} {ψ : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)

include hψ hψc in
/-- **Where a cut-off is one the field is that of the cut-off interaction.** -/
theorem interactionField_apply {x : M} (hx : ψ =ᶠ[𝓝 x] 1) (s : Kernel T.bundle k) :
    interactionField T k s x =
      T.linearTheory.hamiltonianField 0 (cutJet ψ T.interaction) k s x := by
  funext c'
  have h := ClassicalTheory.firstDerivative_cutInteraction (T := T) hψ hψc hx k
  exact congrArg Neg.neg (Finset.sum_congr rfl fun c _ =>
    congrArg (fun δ => _ * (_ * δ)) (congrFun (congrFun h.symm c) s))

/-- Near a point the field is the Hamiltonian field of an observable, which is an insertion. -/
theorem exists_isInsertion_eq (x₀ : M) (k : ℕ) : ∃ (B : MultiOp T.bundle k) (O : Set M),
    IsInsertion 1 B ∧ IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O, ∀ s, interactionField T k s x = B s x := by
  obtain ⟨ψ, hψ, hψc, h1⟩ := exists_cutoff (n := n) (isCompact_singleton (x := x₀))
  refine ⟨T.linearTheory.hamiltonianField 0 (cutJet ψ T.interaction) k, interior {x | ψ x = 1},
    ?_, isOpen_interior, mem_interior_iff_mem_nhds.2 (h1 x₀ rfl), fun x hx s =>
      interactionField_apply hψ hψc (mem_interior_iff_mem_nhds.1 hx) s⟩
  simpa using LInfinityTheory.isInsertion_hamiltonianField (T := T.linearTheory)
    (ClassicalTheory.isClassicalObservable_cutInteraction hψ hψc (subset_univ _))
    (ClassicalTheory.hasSmoothFirstDerivative_cutInteraction hψ hψc) k

variable (T) in
/-- **The field of the interaction is an insertion of degree one.** -/
theorem isInsertion_interactionField (k : ℕ) : IsInsertion 1 (interactionField T k) := by
  choose B O hB hO hxO hBO using fun x₀ : M => exists_isInsertion_eq (T := T) x₀ k
  have hval : ∀ x s, interactionField T k s x = B x s x := fun x s => hBO x x (hxO x) s
  have heval : ∀ z c, evalFunctional (interactionField T k) z c = evalFunctional (B z) z c :=
    fun z c => onSmooth_congr fun v _ => congrFun (hval z v) c
  refine ⟨fun z c => heval z c ▸ (hB z).isDistribution z c,
    fun z c => heval z c ▸ (hB z).isCompact_distSupport z c,
    fun z c => heval z c ▸ (hB z).isOfDegree z c, fun s hs => funext fun x => ?_,
    fun π s hs => funext fun x => ?_, fun m j i Φ hΦ p => ?_⟩
  · rw [hval, ← congrFun ((hB x).projectField_apply s hs) x]
    exact congrArg (T.bundle.proj x).mulVec (hval x s)
  · rw [hval, hval, (hB x).apply_reindex π s hs]
  · have hi : Continuous fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => p.2 i :=
      (continuous_apply i).comp continuous_snd
    refine ((hB (p.2 i)).contMDiff_apply m j i Φ hΦ p).congr_of_eventuallyEq ?_
    filter_upwards [hi.continuousAt.eventually ((hO (p.2 i)).eventually_mem (hxO _))] with q hq
    exact hBO _ _ hq _

variable (T) in
/-- **The field of the interaction has finite order along the diagonal.** -/
theorem exists_order_interactionField (k : ℕ) : ∃ r : ℕ, ∀ fs : List ((Fin k → M) → ℝ),
    fs.length = r + 1 → (∀ f ∈ fs, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ f) → ∀ x : M,
      (∀ f ∈ fs, f (fun _ => x) = 0) → ∀ s : Kernel T.bundle k, IsSmoothKernel s →
        interactionField T k (fs.prod • s) x = 0 := by
  have hμ := T.isSmoothPositiveDensity
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := T.isLocalFunctional_interaction (1 + k)
  have hF := T.isDistribution_interaction (1 + k)
  refine ⟨r, fun fs hlen hf x hx s hs => ?_⟩
  have hfs : IsSmoothKernel (fs.prod • s) := hs.mul_fun (contMDiff_list_prod hf)
  have h0 : ∀ c, firstDerivative T.density (T.interaction (1 + k)) x c (fs.prod • s) = 0 :=
    fun c => by
    rw [firstDerivative_eq_diagDerivative hμ hD hF hFD, diagDerivative, onSmooth_apply _ hfs]
    have e : firstTensor (fun _ : M => (1 : ℝ)) c (fs.prod • s) =
        (fs.map fun f (y : Fin (1 + k) → M) => f (y ∘ Fin.natAdd 1)).prod •
          firstTensor (fun _ => 1) c s := by
      funext y α
      simp [firstTensor, Pi.list_prod_apply, Function.comp_def]
    rw [e]
    refine diagTranspose_prod_smul_eq_zero hμ hD (isSmoothKernel_firstTensor contMDiff_const c hs)
      (by rwa [List.length_map]) (fun g hg => ?_) fun g hg => ?_
    all_goals obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
    · exact (hf f hf').comp (contMDiff_pow_comp _)
    · exact hx f hf'
  funext c'
  show -∑ c, (-1 : ℝ) ^ (0 * T.bundle.degree c) * (T.coevaluation x c c' *
    firstDerivative T.density (T.interaction (1 + k)) x c (fs.prod • s)) = 0
  simp [h0]

variable (T) in
/-- **The field of the interaction is polydifferential.** -/
theorem isPolyDifferentialOperator_interactionField [SigmaCompactSpace M] (i₀ : Fin k) :
    IsPolyDifferentialOperator (interactionField T k) := by
  obtain ⟨r, hr⟩ := exists_order_interactionField T k
  exact (hasFiniteOrder_of_isInsertion (isInsertion_interactionField T k) hr
    i₀).isPolyDifferentialOperator

end FurtherNotions.ClassicalObservables
