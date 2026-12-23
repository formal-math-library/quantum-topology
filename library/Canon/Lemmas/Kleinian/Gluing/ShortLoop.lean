/-
Short loops through every point of a surface of bounded area.
-/
import Canon.Lemmas.Kleinian.Gluing.TypicalPoints
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Short loops on surfaces of bounded area

The hyperbolic plane has infinite area, so large balls have large area.  A ball of area more than
that of a fundamental domain of a group cannot miss all its translates, so every point is moved a
bounded distance by some nontrivial element, the bound depending only on the area.

## Main results

* `MeasureTheory.IsFundamentalDomain.exists_ne_one_not_disjoint`: Blichfeldt's principle.
* `Kleinian.Gluing.exists_lt_volume_ball`: large balls have large area.
* `Kleinian.Gluing.exists_short_loop`: short loops through every point.
-/

open MeasureTheory Set UpperHalfPlane Filter Topology
open scoped Pointwise ENNReal MatrixGroups

/-- **Blichfeldt's principle**: a set larger than a fundamental domain meets one of its
translates by a nontrivial element. -/
theorem MeasureTheory.IsFundamentalDomain.exists_ne_one_not_disjoint {G α : Type*} [Group G]
    [Countable G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}
    [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] {F s : Set α}
    (hF : IsFundamentalDomain G F μ) (hs : NullMeasurableSet s μ) (h : μ F < μ s) :
    ∃ g : G, g ≠ 1 ∧ ¬Disjoint (g • s) s := by
  contrapose! h
  have hdisj : Pairwise (Function.onFun Disjoint fun g : G => g • s) := fun a b hab => by
    have h1 := h (b⁻¹ * a) fun h0 => hab (inv_mul_eq_one.1 h0).symm
    rw [Function.onFun, Set.disjoint_smul_set_right, ← mul_smul]
    exact h1
  exact ((hF.measure_eq_tsum s).trans (measure_iUnion₀
    (hdisj.mono fun i j hij => (hij.mono inf_le_left inf_le_left).aedisjoint)
      fun g => (hs.smul g).inter hF.nullMeasurableSet).symm).trans_le
      (measure_mono <| Set.iUnion_subset fun _ => Set.inter_subset_right)

namespace Kleinian.Gluing

/-- The hyperbolic plane has infinite area. -/
theorem volume_univ_upperHalfPlane : volume (univ : Set ℍ) = ∞ := by
  set S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioc (0 : ℝ) 1)
  have hS : volume S = ∞ := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ioc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod]
    simp
  have hsub : S ⊆ UpperHalfPlane.coe '' univ := fun z hz =>
    ⟨⟨z, (mem_Ioc.1 hz.2).1⟩, mem_univ _, rfl⟩
  have hSm : MeasurableSet S :=
    Complex.measurableEquivRealProd.measurable (MeasurableSet.univ.prod measurableSet_Ioc)
  rw [← top_le_iff, volume_eq_lintegral, ← hS]
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine le_trans ?_ (setLIntegral_mono' hSm fun z hz => (?_ : (1 : ℝ≥0∞) ≤ _))
  · simp
  · obtain ⟨h0, h1⟩ := mem_Ioc.1 hz.2
    rw [ENNReal.one_le_coe_iff, ← NNReal.coe_le_coe]
    have h0' : 0 < z.im := h0
    have h1' : z.im ≤ 1 := h1
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos h0']
    exact one_le_pow₀ ((le_div_iff₀ h0').2 (by linarith))

/-- Large balls of the hyperbolic plane have large area. -/
theorem exists_lt_volume_ball {A : ℝ≥0∞} (hA : A ≠ ∞) :
    ∃ R : ℝ, ∀ z : ℍ, A < volume (Metric.ball z R) := by
  have hmono : Monotone fun n : ℕ => Metric.ball UpperHalfPlane.I (n : ℝ) :=
    fun a b hab => Metric.ball_subset_ball (Nat.cast_le.2 hab)
  have hlim := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℍ)) hmono
  rw [Metric.iUnion_ball_nat, volume_univ_upperHalfPlane] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hA.lt_top)).exists
  exact ⟨n, fun z => by rw [volume_ball_eq z]; exact hn⟩

/-- **Short loops**: for each bound on the area there is a bound `L` such that every point is
moved at most `L` by a nontrivial element of every group of isometries with a fundamental domain
of area within the bound. -/
theorem exists_short_loop {A : ℝ≥0∞} (hA : A ≠ ∞) :
    ∃ L : ℝ, ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ] [IsIsometricSMul G ℍ]
      [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] (F : Set ℍ),
      IsFundamentalDomain G F (volume : Measure ℍ) → volume F ≤ A →
      ∀ z : ℍ, ∃ g : G, g ≠ 1 ∧ dist z (g • z) ≤ L := by
  obtain ⟨R, hR⟩ := exists_lt_volume_ball hA
  refine ⟨R + R, fun G _ _ _ _ _ F hF hFA z => ?_⟩
  obtain ⟨g, hg, hd⟩ := hF.exists_ne_one_not_disjoint
    measurableSet_ball.nullMeasurableSet (hFA.trans_lt (hR z))
  rw [Metric.smul_ball] at hd
  obtain ⟨p, hp1, hp2⟩ := Set.not_disjoint_iff.1 hd
  refine ⟨g, hg, (dist_triangle z p _).trans (add_le_add ?_ (Metric.mem_ball.1 hp1).le)⟩
  rw [dist_comm]
  exact (Metric.mem_ball.1 hp2).le

end Kleinian.Gluing
