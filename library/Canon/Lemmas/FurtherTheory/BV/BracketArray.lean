/-
The arrays that the antibracket puts into its second factor.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Family
import Canon.Lemmas.FieldTheory.BV.PolyOperator
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing

/-!
# The arrays of the antibracket

Each term of the antibracket is the value of the second functional at an array that the inverse
pairing makes of the first derivative of the first one.  The array is smooth when the derivatives
form a smooth family.  When they live at their point it depends near a tuple only on the argument
near that tuple with the first point repeated, and a test array gives a test array.

## Main definitions

* `BVTheory.bracketArray`: the array.

## Main results

* `BVTheory.crossId_eq_sum_bracketArray`: the terms of the antibracket.
* `BVTheory.isSmoothKernel_bracketArray`: smoothness.
* `BVTheory.bracketArray_eventuallyEq`: locality.
* `BVTheory.isTestKernel_bracketArray`: test arrays.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M}
  {coev : M → Matrix (Fin E.size) (Fin E.size) ℝ} {k l : ℕ}

/-- The array at which the term of the antibracket for `π` takes the second functional. -/
def bracketArray (μ : Measure M) (coev : M → Matrix (Fin E.size) (Fin E.size) ℝ)
    (F : Functional E (1 + k)) (π : Equiv.Perm (Fin (k + l))) (w : Kernel E (k + l)) :
    Kernel E (1 + l) :=
  fun y γ => ∑ c, coev (y (Fin.castAdd l 0)) c (γ (Fin.castAdd l 0)) *
    firstDerivative μ F (y (Fin.castAdd l 0)) c fun x α =>
      (-1 : ℝ) ^ (1 + E.degree (γ (Fin.castAdd l 0)) + E.degree (γ (Fin.castAdd l 0)) *
          E.wordDegree (γ ∘ Fin.natAdd 1) + E.wordDegree α * E.wordDegree (γ ∘ Fin.natAdd 1)) *
        reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α (γ ∘ Fin.natAdd 1))

/-- **The terms of the antibracket.** -/
theorem crossId_eq_sum_bracketArray (F : Functional E (1 + k)) (G : Functional E (1 + l))
    (w : Kernel E (k + l)) :
    crossId μ coev F G w = ∑ π ∈ shuffles k l, G (bracketArray μ coev F π w) := rfl

/-- The array at a tuple depends on the derivative at its first point only. -/
theorem bracketArray_congr {F F' : Functional E (1 + k)} {π : Equiv.Perm (Fin (k + l))}
    {w : Kernel E (k + l)} {y : Fin (1 + l) → M}
    (h : firstDerivative μ F (y (Fin.castAdd l 0)) = firstDerivative μ F' (y (Fin.castAdd l 0))) :
    bracketArray μ coev F π w y = bracketArray μ coev F' π w y := by
  funext γ
  simp only [bracketArray, h]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {F : Functional E (1 + k)}
  {π : Equiv.Perm (Fin (k + l))} {w w' : Kernel E (k + l)}

/-- **The array is smooth** when the derivatives form a smooth family. -/
theorem isSmoothKernel_bracketArray
    (hcoev : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => coev x a b) {C : Set M} (hC : IsCompact C)
    (hδ : IsSmoothFamily C (firstDerivative μ F)) (hw : IsSmoothKernel w) :
    IsSmoothKernel (bracketArray μ coev F π w) := by
  refine contMDiff_pi_space.2 fun γ => contMDiff_finsetSum fun c _ =>
    ((hcoev c _).comp (contMDiff_pow_apply _)).mul ?_
  exact (hδ.contMDiff_apply_family hC c (m := 0) (Fin.castAdd l 0)
    (fun _ y x α => (-1 : ℝ) ^ (1 + E.degree (γ (Fin.castAdd l 0)) +
        E.degree (γ (Fin.castAdd l 0)) * E.wordDegree (γ ∘ Fin.natAdd 1) +
        E.wordDegree α * E.wordDegree (γ ∘ Fin.natAdd 1)) *
      reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α (γ ∘ Fin.natAdd 1)))
    (contMDiff_pi_space.2 fun α => contMDiff_const.mul
      ((contMDiff_pi_space.1 (IsSmoothKernel.reindex hw π) _).comp (contMDiff_append.comp
        (contMDiff_snd.prodMk ((contMDiff_pow_comp (Fin.natAdd 1)).comp
          (contMDiff_snd.comp contMDiff_fst))))))).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

variable (hd : ∀ z c, IsDistribution (firstDerivative μ F z c))
  (hpt : ∀ z c, distSupport (firstDerivative μ F z c) ⊆ {fun _ => z})
include hd hpt

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **Locality**: derivatives at their point see the argument only near the tuples with the first
point repeated. -/
theorem bracketArray_eventuallyEq (hw : IsSmoothKernel w) (hw' : IsSmoothKernel w')
    {y : Fin (1 + l) → M} (he : reindex π w =ᶠ[𝓝 (diagFirst k y)] reindex π w') :
    bracketArray μ coev F π w =ᶠ[𝓝 y] bracketArray μ coev F π w' := by
  filter_upwards [(continuous_diagFirst (M := M)).continuousAt.eventually he.eventuallyEq_nhds]
    with z hz
  funext γ
  refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
  have hsl : ∀ {v : Kernel E (k + l)}, IsSmoothKernel v → IsSmoothKernel
      (fun x α => (-1 : ℝ) ^ (1 + E.degree (γ (Fin.castAdd l 0)) + E.degree (γ (Fin.castAdd l 0)) *
          E.wordDegree (γ ∘ Fin.natAdd 1) + E.wordDegree α * E.wordDegree (γ ∘ Fin.natAdd 1)) *
        reindex π v (Fin.append x (z ∘ Fin.natAdd 1)) (Fin.append α (γ ∘ Fin.natAdd 1)) :
          Kernel E k) := fun hv =>
    contMDiff_pi_space.2 fun α => contMDiff_const.mul
      ((contMDiff_pi_space.1 (IsSmoothKernel.reindex hv π) _).comp
        (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const)))
  refine (hd _ c).apply_congr (isCompact_singleton.of_isClosed_subset (isClosed_distSupport _)
    (hpt _ c)) (hsl hw) (hsl hw') fun x hx => ?_
  obtain rfl : x = fun _ => z (Fin.castAdd l 0) := hpt _ c hx
  have hc : Continuous fun x : Fin k → M => Fin.append x (z ∘ Fin.natAdd 1) :=
    (contMDiff_append (n := n)).continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [(hc.tendsto _).eventually
    (p := fun v => reindex π w v = reindex π w' v) hz] with x hx
  funext α
  rw [congrFun hx]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] hpt in
/-- The array of the zero array is zero. -/
theorem bracketArray_zero : bracketArray μ coev F π (0 : Kernel E (k + l)) = 0 := by
  funext y γ
  refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ ?_
  refine (congrArg (firstDerivative μ F _ c) (funext fun x => funext fun α => ?_)).trans
    (hd _ c).map_zero
  simp [reindex]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Where the argument vanishes near the tuple with the first point repeated, so does the array. -/
theorem bracketArray_eventuallyEq_zero (hw : IsSmoothKernel w) {y : Fin (1 + l) → M}
    (he : reindex π w =ᶠ[𝓝 (diagFirst k y)] 0) : bracketArray μ coev F π w =ᶠ[𝓝 y] 0 := by
  rw [← bracketArray_zero (coev := coev) (π := π) hd]
  exact bracketArray_eventuallyEq hd hpt hw isSmoothKernel_zero (he.mono fun z hz => hz.trans
    (funext fun α => by simp [reindex]))

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **A test array gives a test array**, when the derivatives have at least one argument. -/
theorem isTestKernel_bracketArray (hk : k ≠ 0) (hw : IsTestKernel w)
    (hsm : IsSmoothKernel (bracketArray μ coev F π w)) :
    IsTestKernel (bracketArray μ coev F π w) := by
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  let p : (Fin (k + l) → M) → Fin (1 + l) → M :=
    fun z => Fin.append ![z (Fin.castAdd l i₀)] (z ∘ Fin.natAdd k)
  have hp : Continuous p := continuous_pi fun i => Fin.addCases
    (fun j => by
      simpa [p, Subsingleton.elim j 0] using
        continuous_apply (A := fun _ : Fin (k + l) => M) (Fin.castAdd l i₀))
    (fun j => by simpa [p] using continuous_apply (A := fun _ : Fin (k + l) => M) (Fin.natAdd k j))
    i
  have hπ : IsCompact (tsupport (reindex π w)) :=
    (hw.2.image (f := fun y : Fin (k + l) → M => y ∘ (π⁻¹ : Equiv.Perm _))
      (continuous_pi fun i => continuous_apply _)).of_isClosed_subset (isClosed_tsupport _)
      fun x hx => ⟨x ∘ π, tsupport_reindex_subset π w hx, funext fun i => by simp⟩
  refine ⟨hsm, (hπ.image hp).of_isClosed_subset (isClosed_tsupport _) fun y hy => ?_⟩
  by_contra hn
  refine notMem_tsupport_iff_eventuallyEq.2 (bracketArray_eventuallyEq_zero hd hpt hw.1
    (notMem_tsupport_iff_eventuallyEq.1 fun h => hn ⟨_, h, ?_⟩)) hy
  refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [p, diagFirst, Subsingleton.elim j 0]
  · simp [p, diagFirst]

end BVTheory
