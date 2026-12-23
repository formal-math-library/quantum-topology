/-
Finite covolume forces a full limit set and a trivial centraliser.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FullLimitSet
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Groups of finite covolume have trivial centraliser

Let `Γ` be a countable group of isometries of a space `X` that moves a neighbourhood of each point
off itself, and `ν` a `Γ`-invariant measure.  The covolume is bounded below by `ν B` for every
measurable `B` that is disjoint from its translates.

* `Hyperbolic.exists_measure_le_card_mul`: a measurable set that meets only finitely many of its
  translates has, up to that number as a factor, at most the measure of such a set.
* `Hyperbolic.HyperboloidCoord.apply_eq_of_commute_of_finite_covolume`: in hyperbolic space of
  dimension at least two, an isometry commuting with a discrete group of finite covolume is the
  identity.

The model of hyperbolic space is given by hyperboloid coordinates, as in
`Canon.Lemmas.Hyperbolic.Rigidity.Centraliser`.
-/

open MeasureTheory Metric Set Filter Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Hyperbolic

section Cover

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- A measurable set that meets only the translates by the finite set `F` contains a measurable
set, disjoint from all its non-trivial translates, with at least the measure of the whole set
divided by the number of elements of `F`. -/
theorem exists_measure_le_card_mul (Γ : Subgroup (X ≃ᵢ X)) [Countable Γ] (ν : Measure X)
    (hν : ∀ g ∈ Γ, ∀ A : Set X, MeasurableSet A → ν (g '' A) = ν A)
    (hsep : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' W) W)
    {U : Set X} (hU : MeasurableSet U) (F : Finset (X ≃ᵢ X))
    (hF : ∀ g ∈ Γ, ¬ Disjoint (g '' U) U → g ∈ F) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' D) D) ∧
      ν U ≤ F.card * ν D := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, MeasurableSet.empty, fun _ _ _ => by simp, by simp [Set.eq_empty_of_isEmpty U]⟩
  choose W hWo hxW hW using hsep
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have ht' : ∀ x, ∃ i ∈ t, x ∈ W i := fun x => by
    have : x ∈ ⋃ i ∈ t, W i := ht ▸ mem_iUnion.2 ⟨x, hxW x⟩
    simpa using this
  obtain ⟨x₀⟩ := hX
  obtain ⟨e, he⟩ := htc.exists_eq_range ⟨_, (ht' x₀).choose_spec.1⟩
  set A : ℕ → Set X := fun i => W (e i) ∩ U with hA
  set D : Set X := ⋃ i, A i \ ⋃ j < i, ⋃ g : Γ, (g : X ≃ᵢ X) '' A j with hD
  have hAm : ∀ i, MeasurableSet (A i) := fun i => (hWo _).measurableSet.inter hU
  have himg : ∀ (g : X ≃ᵢ X) (s : Set X), MeasurableSet s → MeasurableSet (g '' s) :=
    fun g s hs => g.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hs
  have hDm : MeasurableSet D := MeasurableSet.iUnion fun i => (hAm i).diff
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun g =>
      himg _ _ (hAm j))
  have hDU : D ⊆ U := iUnion_subset fun i => (sdiff_subset).trans inter_subset_right
  refine ⟨D, hDm, fun g hg hg1 => ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hgx
    obtain ⟨i, hxi, hxi'⟩ := mem_iUnion.1 hx
    obtain ⟨j, hxj, hxj'⟩ := mem_iUnion.1 hgx
    rcases lt_trichotomy i j with h | rfl | h
    · exact hxj' (mem_iUnion₂.2 ⟨i, h, mem_iUnion.2 ⟨⟨g, hg⟩, x, hxi, rfl⟩⟩)
    · exact Set.disjoint_left.1 (hW (e i) g hg hg1) ⟨x, hxi.1, rfl⟩ hxj.1
    · exact hxi' (mem_iUnion₂.2
        ⟨j, h, mem_iUnion.2 ⟨⟨g⁻¹, inv_mem hg⟩, g x, hxj, g.symm_apply_apply x⟩⟩)
  · have hcov : U ⊆ ⋃ g ∈ F.filter (· ∈ Γ), g '' D := fun x hx => by
      have hex : ∃ i, ∃ g : Γ, x ∈ (g : X ≃ᵢ X) '' A i := by
        obtain ⟨i, hit, hxi⟩ := ht' x
        rw [he] at hit
        obtain ⟨k, rfl⟩ := hit
        exact ⟨k, 1, x, ⟨hxi, hx⟩, rfl⟩
      obtain ⟨g, y, hy, rfl⟩ := Nat.find_spec hex
      have hyD : y ∈ D := mem_iUnion.2 ⟨Nat.find hex, hy, fun hmem => by
        obtain ⟨j, hj, hmem'⟩ := mem_iUnion₂.1 hmem
        obtain ⟨g', z, hz, hzy⟩ := mem_iUnion.1 hmem'
        exact Nat.find_min hex hj ⟨g * g', z, hz, congrArg (g : X ≃ᵢ X) hzy⟩⟩
      refine mem_biUnion (Finset.mem_filter.2 ⟨hF g g.2 ?_, g.2⟩) ⟨y, hyD, rfl⟩
      exact Set.not_disjoint_iff.2 ⟨_, ⟨y, hDU hyD, rfl⟩, hx⟩
    calc ν U ≤ ν (⋃ g ∈ F.filter (· ∈ Γ), g '' D) := measure_mono hcov
      _ ≤ ∑ g ∈ F.filter (· ∈ Γ), ν (g '' D) := measure_biUnion_finset_le _ _
      _ = ∑ _g ∈ F.filter (· ∈ Γ), ν D :=
          Finset.sum_congr rfl fun g hg => hν g (Finset.mem_filter.1 hg).2 D hDm
      _ ≤ F.card * ν D := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact Finset.filter_subset _ _

end Cover

namespace HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {c : X → E} (hc : ∀ x y, cosh (dist x y) = time (c x) * time (c y) - ⟪c x, c y⟫)

include hc

/-- The orbit of the origin under a discrete group of finite covolume accumulates at every
boundary point. -/
theorem exists_klein_near_of_finite_covolume {o : X} (ho : c o = 0) (hcs : Function.Surjective c)
    (Γ : Subgroup (X ≃ᵢ X)) [Countable Γ] (ν : Measure X)
    (hν : ∀ g ∈ Γ, ∀ A : Set X, MeasurableSet A → ν (g '' A) = ν A)
    (hsep : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' W) W)
    (hprop : ∀ r : ℝ, {g : X ≃ᵢ X | g ∈ Γ ∧ dist o (g o) ≤ r}.Finite)
    {v : ℝ≥0∞} (hv : v ≠ 0) (hball : ∀ x, v ≤ ν (ball x 1))
    {V : ℝ≥0∞} (hV : V ≠ ∞) (hfin : ∀ B : Set X, MeasurableSet B →
      (∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B) → ν B ≤ V)
    {ξ : E} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Γ, ‖klein (c (g o)) - ξ‖ < ε := by
  by_contra! hne
  obtain ⟨x, C, hdist, hC⟩ := exists_balls_of_forall_le hc ho hcs (Γ : Set (X ≃ᵢ X))
    (fun g hg => inv_mem (s := Γ) hg) hξ hε hne
  have hU : MeasurableSet (⋃ k, ball (x k) 1) :=
    MeasurableSet.iUnion fun _ => measurableSet_ball
  obtain ⟨D, hDm, hD, hle⟩ := exists_measure_le_card_mul Γ ν hν hsep hU (hprop C).toFinset
    fun g hg hmeet => (hprop C).mem_toFinset.2 ⟨hg, by
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := Set.not_disjoint_iff.1 hmeet
      obtain ⟨a, ha⟩ := mem_iUnion.1 hz
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz'
      refine hC g hg a b ?_
      rw [mem_ball] at ha hb
      linarith [dist_triangle (g (x a)) (g z) (x b), g.dist_eq (x a) z, dist_comm (x a) z]⟩
  have hsum : ∑' _ : ℕ, v ≤ ν (⋃ k, ball (x k) 1) := by
    rw [measure_iUnion (fun a b hab => ball_disjoint_ball (by linarith [hdist a b hab]))
      fun _ => measurableSet_ball]
    exact ENNReal.tsum_le_tsum fun k => hball (x k)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hv] at hsum
  exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hV)
    (top_le_iff.1 ((hsum.trans hle).trans (mul_le_mul' le_rfl (hfin D hDm hD))))

/-- In hyperbolic space of dimension at least two the centraliser, in the group of isometries, of
a torsion-free discrete group of finite covolume is trivial. -/
theorem apply_eq_of_commute_of_finite_covolume
    (hdim : ∀ ξ : E, ∃ η : E, ‖η‖ = 1 ∧ ⟪η, ξ⟫ = 0) (hcs : Function.Surjective c)
    (Γ : Subgroup (X ≃ᵢ X)) [Countable Γ] (ν : Measure X)
    (hν : ∀ g ∈ Γ, ∀ A : Set X, MeasurableSet A → ν (g '' A) = ν A)
    (hsep : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' W) W)
    (hprop : ∀ (o : X) (r : ℝ), {g : X ≃ᵢ X | g ∈ Γ ∧ dist o (g o) ≤ r}.Finite)
    {v : ℝ≥0∞} (hv : v ≠ 0) (hball : ∀ x, v ≤ ν (ball x 1))
    {V : ℝ≥0∞} (hV : V ≠ ∞) (hfin : ∀ B : Set X, MeasurableSet B →
      (∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' B) B) → ν B ≤ V)
    (h : X → X) (hh : Isometry h) (hcomm : ∀ g ∈ Γ, ∀ x, h (g x) = g (h x)) (z : X) :
    dist (h z) z = 0 := by
  obtain ⟨o, ho⟩ := hcs 0
  refine apply_eq_of_commute hc hdim hcs ((fun g : X ≃ᵢ X => (g : X → X)) '' (Γ : Set (X ≃ᵢ X)))
    (fun _ ⟨g, _, hg⟩ => hg ▸ g.isometry) h hh
    (fun _ ⟨g, hgΓ, hg⟩ w => hg ▸ hcomm g hgΓ w) ho (fun ξ hξ ε hε => ?_) z
  obtain ⟨g, hg, hg'⟩ := exists_klein_near_of_finite_covolume hc ho hcs Γ ν hν hsep (hprop o)
    hv hball hV hfin hξ hε
  exact ⟨g, ⟨g, hg, rfl⟩, hg'⟩

end HyperboloidCoord

end Hyperbolic

end
