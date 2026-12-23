import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Maps.Proper.Basic
import Canon.Lemmas.Goldman.Representation.RealLine

/-!
# The representations of `ℤ` in the discrete group of permutations of three points

They form a finite discrete space, on which the conjugations act effectively and not freely, and
in which a single transposition is open and not invariant.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.PermThree

open Goldman.RealLine

/-- The permutations of three points. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The trivial model space. -/
abbrev E₀ : Type := EuclideanSpace ℝ (Fin 0)

/-- The permutations with the discrete topology. -/
abbrev discreteTop : TopologicalSpace S₃ := ⊥

/-- The discrete group as a manifold of dimension `0`. -/
abbrev pointCharts : @ChartedSpace E₀ _ S₃ discreteTop :=
  letI := discreteTop
  haveI : DiscreteTopology S₃ := ⟨rfl⟩
  letI : Unique E₀ := uniqueOfSubsingleton 0
  ChartedSpace.ofDiscreteTopology

/-- The discrete group is a Lie group of dimension `0`. -/
theorem lieGroup_point :
    @LieGroup ℝ _ E₀ _ E₀ _ _ 𝓘(ℝ, E₀) ∞ S₃ _ discreteTop pointCharts := by
  let _ := discreteTop
  let _ := pointCharts
  have : DiscreteTopology S₃ := ⟨rfl⟩
  let : Unique E₀ := uniqueOfSubsingleton 0
  exact
    { toIsManifold := IsManifold.of_discreteTopology ∞
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }

/-- The representation by one transposition. -/
abbrev transposition : Multiplicative ℤ →* S₃ := ofGen (Equiv.swap 0 1)

/-- A transposition is not central. -/
theorem swap_notMem_center : Equiv.swap (0 : Fin 3) 1 ∉ Subgroup.center S₃ := fun h =>
  absurd (Subgroup.mem_center_iff.1 h (Equiv.swap 1 2)) (by decide)

/-- The space of representations is discrete. -/
theorem discreteTopology_reps :
    @DiscreteTopology (Multiplicative ℤ →* S₃)
      (@pointwise (Multiplicative ℤ) S₃ _ _ discreteTop) := by
  let _ := discreteTop
  have : DiscreteTopology S₃ := ⟨rfl⟩
  let _ := pointwise (Multiplicative ℤ) S₃
  refine discreteTopology_iff_isOpen_singleton.2 fun φ => ?_
  have h : ({φ} : Set (Multiplicative ℤ →* S₃)) =
      (fun χ : Multiplicative ℤ →* S₃ => (χ : Multiplicative ℤ → S₃)) ⁻¹'
        {f | f gen = φ gen} := by
    ext χ
    exact ⟨fun e => congrArg (fun ρ : Multiplicative ℤ →* S₃ => ρ gen) e, fun e =>
      (ofGen_apply_gen χ).symm.trans ((congrArg ofGen e).trans (ofGen_apply_gen φ))⟩
  rw [h]
  exact ((isOpen_discrete {φ gen}).preimage
    (continuous_apply (A := fun _ : Multiplicative ℤ => S₃) gen)).preimage continuous_induced_dom

/-- There are finitely many representations. -/
theorem finite_reps : Finite (Multiplicative ℤ →* S₃) :=
  Finite.of_injective (fun φ : Multiplicative ℤ →* S₃ => φ gen) fun φ φ' h =>
    (ofGen_apply_gen φ).symm.trans ((congrArg ofGen h).trans (ofGen_apply_gen φ'))

/-- Every map from the product of the quotient by the centre and a set of representations to pairs
of representations of the set is proper. -/
theorem isProperMap_pairs (U : Set (Multiplicative ℤ →* S₃))
    (f : (S₃ ⧸ Subgroup.center S₃) × U → U × U) :
    letI := discreteTop
    letI := pointwise (Multiplicative ℤ) S₃
    IsProperMap f := by
  let _ := discreteTop
  have : DiscreteTopology S₃ := ⟨rfl⟩
  let _ := pointwise (Multiplicative ℤ) S₃
  have := discreteTopology_reps
  have := finite_reps
  have : DiscreteTopology (S₃ ⧸ Subgroup.center S₃) :=
    discreteTopology_iff_isOpen_singleton.2 fun q => isOpen_coinduced.2 (isOpen_discrete _)
  exact continuous_of_discreteTopology.isProperMap

/-- No single representation of the free group on `ℕ` is open: it is the limit of those that differ
from it at one far generator. -/
theorem not_isOpen_singleton_free (φ : FreeGroup ℕ →* S₃) :
    ¬ @IsOpen (FreeGroup ℕ →* S₃) (@pointwise (FreeGroup ℕ) S₃ _ _ discreteTop) {φ} := by
  let _ := discreteTop
  let _ := pointwise (FreeGroup ℕ) S₃
  intro ho
  classical
  let g : ℕ → FreeGroup ℕ →* S₃ := fun k => FreeGroup.lift
    (Function.update (fun i => φ (FreeGroup.of i)) k (Equiv.swap 0 1 * φ (FreeGroup.of k)))
  have hne : ∀ k, g k ≠ φ := fun k h => by
    have h1 := DFunLike.congr_fun h (FreeGroup.of k)
    simp [g] at h1
  have hlim : Filter.Tendsto g Filter.atTop (𝓝 φ) := by
    rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro γ
    refine tendsto_nhds_of_eventually_eq ?_
    show ∀ᶠ k in Filter.atTop, g k γ = φ γ
    induction γ using FreeGroup.induction_on with
    | C1 => exact Filter.Eventually.of_forall fun k => by simp
    | of i =>
      filter_upwards [Filter.eventually_gt_atTop i] with k hk
      simp [g, Function.update_of_ne hk.ne]
    | inv_of i hi =>
      filter_upwards [hi] with k hk
      rw [map_inv, map_inv, hk]
    | mul a b ha hb =>
      filter_upwards [ha, hb] with k hk hk'
      rw [map_mul, map_mul, hk, hk']
  obtain ⟨k, hk⟩ := (hlim.eventually (ho.mem_nhds rfl)).exists
  exact hne k hk

end Goldman.PermThree

end
