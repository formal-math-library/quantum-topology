import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.PrismCochain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.PlaneFamily.DeterminantClass

/-!
# The primitive of the first Chern cocycle over independent pairs

Scaling deforms the zero section of the pairs of a family of planes to the identity.  A cocycle
`φ` of the pairs relative to the independent ones so gives a cochain `θ` with
`δθ = (zero ∘ base)* φ - φ`; a section by independent pairs pulls `θ` back to a primitive of the
pull-back of `zero* φ`, naturally in the section.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.pairPrimitive`: the cochain `θ`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.singularCoboundary_pairPrimitive`: its
  coboundary.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.singularCoboundary_pairPrimitive_section`:
  the primitive of a section by independent pairs. -/

open CategoryTheory Simplicial Opposite AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology Set FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

section Prism

variable {X X' Z Z' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-- The prism operator of a homotopy followed by a map pushes the prism chains along the map. -/
theorem prismOperator_comp_left (g : C(Z, Z')) (H : C(unitInterval × X, Z)) (n : ℕ)
    (c : singularChain X n) :
    prismOperator (g.comp H) n c = singularChainPush (n + 1) g (prismOperator H n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    simp only [prismOperator_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainPush_single]
    congr 2

/-- The prism operator on a pushed chain is that of the homotopy composed with the map. -/
theorem prismOperator_chainPush (H : C(unitInterval × X', Z)) (k : C(X, X')) (n : ℕ)
    (c : singularChain X n) :
    prismOperator H n (singularChainPush n k c) =
      prismOperator (H.comp ((ContinuousMap.id unitInterval).prodMap k)) n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [singularChainPush_single, prismOperator_single, prismOperator_single]
    congr 1

end Prism

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {N : ℕ} (T : PlaneFamily B N)

/-- The base point of a pair. -/
def pairBase : C(T.Pairs, B) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Scaling of the pairs towards the zero section. -/
def scalePairs : C(unitInterval × T.Pairs, T.Pairs) :=
  ⟨fun q => ⟨(q.2.1.1, ((q.1 : ℝ) : ℂ) • q.2.1.2.1, ((q.1 : ℝ) : ℂ) • q.2.1.2.2),
    T.smul_mem_plane q.2.2.1 _, T.smul_mem_plane q.2.2.2 _⟩, by fun_prop⟩

/-- The scaling ends at the identity. -/
theorem homotopySlice_scalePairs_one :
    homotopySlice (scalePairs T) 1 = ContinuousMap.id T.Pairs :=
  ContinuousMap.ext fun p => Subtype.ext <| by simp [homotopySlice, scalePairs]

/-- The scaling starts at the zero section. -/
theorem homotopySlice_scalePairs_zero :
    homotopySlice (scalePairs T) 0 = T.zeroPairs.comp (pairBase T) :=
  ContinuousMap.ext fun p => Subtype.ext <| by
    simp [homotopySlice, scalePairs, PlaneFamily.zeroPairs, pairBase]

/-- The cochain `θ` of a cochain `φ` of the pairs: minus the value of `φ` on the prism of the
scaling. -/
def pairPrimitive : singularCochain T.Pairs ℤ 2 →ₗ[ℤ] singularCochain T.Pairs ℤ 1 :=
  -prismCochain (scalePairs T) 1

/-- The value of `θ` on a simplex. -/
theorem pairPrimitive_apply (φ : singularCochain T.Pairs ℤ 2)
    (σ : (TopCat.toSSet.obj (TopCat.of T.Pairs)) _⦋1⦌) :
    pairPrimitive T φ σ =
      -Finsupp.linearCombination ℤ φ (prismOperator (scalePairs T) 1 (Finsupp.single σ 1)) := by
  rw [linearCombination_prismOperator, Finsupp.linearCombination_single, one_smul]
  rfl

/-- **The coboundary of `θ`.** -/
theorem singularCoboundary_pairPrimitive {φ : singularCochain T.Pairs ℤ 2}
    (hφ : singularCoboundary ℤ T.Pairs ℤ 2 φ = 0) :
    singularCoboundary ℤ T.Pairs ℤ 1 (pairPrimitive T φ) =
      singularCochainMap ℤ ℤ 2 (T.zeroPairs.comp (pairBase T)) φ - φ := by
  funext σ
  have h := linearCombination_singularCoboundary 2 φ
    (prismOperator (scalePairs T) 2 (Finsupp.single σ 1))
  rw [hφ] at h
  rw [singularChainBoundary_prismOperator_succ, homotopySlice_scalePairs_one,
    homotopySlice_scalePairs_zero] at h
  simp only [map_sub, singularChainPush_single, Finsupp.linearCombination_single, one_smul,
    Finsupp.linearCombination_zero, LinearMap.zero_apply] at h
  have e : singularCoboundary ℤ T.Pairs ℤ 1 (pairPrimitive T φ) σ =
      -Finsupp.linearCombination ℤ φ (prismOperator (scalePairs T) 1
        (singularChainBoundary T.Pairs (1 + 1) (Finsupp.single σ 1))) := by
    have hl := linearCombination_singularCoboundary 1 (pairPrimitive T φ) (Finsupp.single σ 1)
    rw [Finsupp.linearCombination_single, one_smul] at hl
    rw [hl, linearCombination_prismOperator,
      show pairPrimitive T φ = -prismCochain (scalePairs T) 1 φ from rfl, ← cochainEval_apply ℤ,
      map_neg, cochainEval_apply]
  have hid : singularSimplexMap 2 (ContinuousMap.id T.Pairs) σ = σ :=
    SingularSimplex.ext_toMap fun _ => rfl
  rw [hid] at h
  rw [e, Pi.sub_apply, singularCochainMap_apply]
  change _ = φ (singularSimplexMap 2 (T.zeroPairs.comp (pairBase T)) σ) - φ σ
  linarith

/-- A section by independent pairs kills relative cochains. -/
theorem singularCochainMap_eq_zero_of_independent {n : ℕ} {φ : singularCochain T.Pairs ℤ n}
    (hφ : φ ∈ relativeCochains ℤ T.Pairs ℤ T.independent n) (s : C(A, T.Pairs))
    (hs : ∀ a, s a ∈ T.independent) : singularCochainMap ℤ ℤ n s φ = 0 := by
  funext σ
  rw [singularCochainMap_apply]
  exact mem_relativeCochains_iff_forall.1 hφ _ fun w => hs _

/-- **A section by independent pairs gives a primitive of the pull-back of the zero section.** -/
theorem singularCoboundary_pairPrimitive_section
    (φ : relativeCocycles ℤ T.Pairs ℤ T.independent 2) (s : C(A, T.Pairs))
    (hs : ∀ a, s a ∈ T.independent) :
    singularCoboundary ℤ A ℤ 1 (singularCochainMap ℤ ℤ 1 s (pairPrimitive T φ.1)) =
      singularCochainMap ℤ ℤ 2 ((pairBase T).comp s)
        (singularCochainMap ℤ ℤ 2 T.zeroPairs φ.1) := by
  rw [← singularCochainMap_singularCoboundary,
    singularCoboundary_pairPrimitive T (mem_singularCocycles_iff.1 φ.2.2), map_sub,
    singularCochainMap_eq_zero_of_independent T φ.2.1 s hs, sub_zero,
    ← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
    ← singularCochainMap_comp]
  rfl

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
