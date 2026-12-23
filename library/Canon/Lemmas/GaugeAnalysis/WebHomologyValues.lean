/-
Values of the differential and of the homology of a marked bifold from counts of trajectories.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Values of the differential and of the homology of a marked bifold

The instanton complex of a marked bifold has one generator for each class of critical points, and
the entry of the differential from one class to another is the parity of the number of
trajectories of index one up to translation.  So one class without such trajectories has the
homology `ZMod 2`, and two classes with a single trajectory have none.

## Main results

* `GaugeAnalysis.differential_single`: the entries of the differential.
* `GaugeAnalysis.differential_eq_zero`: without trajectories of index one the differential vanishes.
* `GaugeAnalysis.nonempty_homology_equiv_of_unique`: one class without trajectories gives `ZMod 2`.
* `GaugeAnalysis.differential_single_of_one_trajectory`,
  `GaugeAnalysis.subsingleton_homology_of_one_trajectory`: two classes joined by one trajectory.
* `GaugeAnalysis.finrank_homology_add`: the dimension of the homology.
* `GaugeAnalysis.criticalClass_eq_of_isIso`: isomorphic critical connections give one generator.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} (a : InstantonWeb.FloerData I S U w)

/-- The entry of the differential from `x` to `y` is the parity of the number of trajectories of
index one up to translation. -/
theorem differential_single [Finite a.CriticalClass] (x y : a.CriticalClass) :
    a.differential (Finsupp.single x 1) y =
      ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) := by
  classical
  have := Fintype.ofFinite a.CriticalClass
  simp [FloerData.differential, Finsupp.linearCombination_single, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Without trajectories of index one the differential vanishes. -/
theorem differential_eq_zero (h : ∀ x y, IsEmpty (a.Trajectory x y)) : a.differential = 0 := by
  have : ∀ x y, IsEmpty (a.UnparametrisedTrajectory x y) := fun x y =>
    ⟨fun q => Quot.inductionOn q (h x y).false⟩
  refine Finsupp.lhom_ext fun x c => ?_
  simp [FloerData.differential]

/-- Without trajectories of index one the homology is the chain group. -/
theorem nonempty_homology_equiv_chain (h : ∀ x y, IsEmpty (a.Trajectory x y)) :
    Nonempty (a.homology ≃ₗ[ZMod 2] a.Chain) := by
  have hb : a.boundaries = ⊥ := by
    rw [FloerData.boundaries, differential_eq_zero a h, LinearMap.range_zero]
    exact (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext (by simpa using hx)
  have hc : a.cycles = ⊤ := by rw [FloerData.cycles, differential_eq_zero a h, LinearMap.ker_zero]
  exact ⟨(Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ hc).trans Submodule.topEquiv)⟩

/-- One class of critical points without trajectories of index one has the homology `ZMod 2`. -/
theorem nonempty_homology_equiv_of_unique [Unique a.CriticalClass]
    (h : ∀ x y, IsEmpty (a.Trajectory x y)) : Nonempty (a.homology ≃ₗ[ZMod 2] ZMod 2) :=
  (nonempty_homology_equiv_chain a h).map fun f =>
    f.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) (default : a.CriticalClass))

/-- If the square of the differential is zero, the dimension of the homology is the number of
generators less twice the rank of the differential. -/
theorem finrank_homology_add [Finite a.CriticalClass]
    (h : a.differential ∘ₗ a.differential = 0) :
    Module.finrank (ZMod 2) a.homology +
      2 * Module.finrank (ZMod 2) (LinearMap.range a.differential) = Nat.card a.CriticalClass := by
  have := Fintype.ofFinite a.CriticalClass
  have h1 : LinearMap.range a.differential ≤ a.cycles := LinearMap.range_le_ker_iff.2 h
  have h2 := (Submodule.comapSubtypeEquivOfLe h1).finrank_eq
  have h3 := Submodule.finrank_quotient_add_finrank a.boundaries
  have h4 := a.differential.finrank_range_add_finrank_ker
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card] at h4
  change Module.finrank (ZMod 2) (a.cycles ⧸ a.boundaries) + _ = _
  have h5 : Module.finrank (ZMod 2) a.boundaries = _ := h2
  change _ + Module.finrank (ZMod 2) a.cycles = _ at h4
  omega

/-- If `x` and `y` are all the classes and one trajectory of index one, the only one, runs from
`x` to `y`, the differential sends `x` to `y` and `y` to zero. -/
theorem differential_single_of_one_trajectory {x y : a.CriticalClass} (hxy : x ≠ y)
    (hall : ∀ z, z = x ∨ z = y) (h1 : Nat.card (a.UnparametrisedTrajectory x y) = 1)
    (h0 : ∀ p q, (p, q) ≠ (x, y) → IsEmpty (a.Trajectory p q)) :
    a.differential (Finsupp.single x 1) = Finsupp.single y 1 ∧
      a.differential (Finsupp.single y 1) = 0 := by
  classical
  have : Finite a.CriticalClass := Finite.of_surjective (fun b : Bool => if b then x else y)
    fun z => (hall z).elim (fun e => ⟨true, e.symm⟩) fun e => ⟨false, e.symm⟩
  have he : ∀ p q, (p, q) ≠ (x, y) → Nat.card (a.UnparametrisedTrajectory p q) = 0 :=
    fun p q hpq =>
      have : IsEmpty (a.UnparametrisedTrajectory p q) :=
        ⟨fun t => Quot.inductionOn t (h0 p q hpq).false⟩
      Nat.card_of_isEmpty
  constructor
  · ext z
    rw [differential_single]
    rcases hall z with e | e
    · subst e
      rw [he z z fun h => hxy (Prod.ext_iff.1 h).2, Finsupp.single_eq_of_ne hxy, Nat.cast_zero]
    · subst e
      rw [h1, Finsupp.single_eq_same, Nat.cast_one]
  · ext z
    rw [differential_single, he y z fun h => hxy (Prod.ext_iff.1 h).1.symm, Nat.cast_zero]
    rfl

/-- If `x` and `y` are all the classes and one trajectory of index one, the only one, runs from
`x` to `y`, the homology is zero. -/
theorem subsingleton_homology_of_one_trajectory {x y : a.CriticalClass} (hxy : x ≠ y)
    (hall : ∀ z, z = x ∨ z = y) (h1 : Nat.card (a.UnparametrisedTrajectory x y) = 1)
    (h0 : ∀ p q, (p, q) ≠ (x, y) → IsEmpty (a.Trajectory p q)) : Subsingleton a.homology := by
  classical
  obtain ⟨hx, hy⟩ := differential_single_of_one_trajectory a hxy hall h1 h0
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun c _ => ?_)
  have hd : c.1 = Finsupp.single x (c.1 x) + Finsupp.single y (c.1 y) := by
    ext z
    rcases hall z with e | e <;> subst e
    · simp [Finsupp.single_eq_of_ne hxy]
    · simp [Finsupp.single_eq_of_ne hxy.symm]
  have hcx : c.1 x = 0 := by
    have hk : a.differential c.1 = 0 := LinearMap.mem_ker.1 c.2
    rw [hd, map_add, ← mul_one (c.1 x), ← mul_one (c.1 y), ← Finsupp.smul_single',
      ← Finsupp.smul_single', map_smul, map_smul, hx, hy, smul_zero, add_zero] at hk
    simpa using congrArg (fun f : a.Chain => f y) hk
  rw [FloerData.boundaries, Submodule.mem_comap, Submodule.subtype_apply, hd, hcx,
    Finsupp.single_zero, zero_add]
  exact ⟨Finsupp.single x (c.1 y), by
    rw [← mul_one (c.1 y), ← Finsupp.smul_single', map_smul, hx, Finsupp.smul_single']⟩

/-- Isomorphic critical connections give one generator of the complex. -/
theorem criticalClass_eq_of_isIso (c c' : a.CriticalPoint) {τ : FrameZeroForm a.atlas}
    (h : c.1.IsIso c'.1 τ) : (Quot.mk _ c : a.CriticalClass) = Quot.mk _ c' :=
  Quot.sound ⟨τ, h⟩

end GaugeAnalysis

end
