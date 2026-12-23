/-
Balls in the fibres of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Topology
import Mathlib.Analysis.Convex.PathConnected

/-!
# Balls in the fibres

In the chart of an orbibundle at a point `b` the vectors over `b` of norm at most `R` form a
compact set, whose preimage in the chart is connected.

## Main definitions

* `GromovWitten.Orbibundle.fibreBall`.

## Main results

* `GromovWitten.Orbibundle.isPreconnected_preimage_fibreBall`: the preimage is connected.
* `GromovWitten.Orbibundle.exists_scale_mem_fibreBall`: large balls contain the segments to finitely
  many vectors.
-/

open Set Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w) (b : B)

/-- The vectors of norm at most `R` over the centre of a chart. -/
def fibreBall (R : ℝ) : Set E.Total :=
  (fun y => (E.chartAt b).toFun (0, y)) '' Metric.closedBall 0 R

variable {b} {R : ℝ}

/-- The ball is compact. -/
theorem isCompact_fibreBall : IsCompact (E.fibreBall b R) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((E.chartAt b).continuousOn.comp
    (by fun_prop) fun _ _ => ⟨(E.chartAt b).zero_mem, mem_univ _⟩)

/-- The ball lies over the point. -/
theorem proj_of_mem_fibreBall {x : E.Total} (hx : x ∈ E.fibreBall b R) : E.proj x = b := by
  obtain ⟨y, -, rfl⟩ := hx
  exact ((E.chartAt b).proj_apply 0 (E.chartAt b).zero_mem y).trans (E.apply_zero b)

/-- The ball contains the zero vector. -/
theorem zero_mem_fibreBall (hR : 0 ≤ R) : E.zero b ∈ E.fibreBall b R :=
  ⟨0, Metric.mem_closedBall_self hR,
    (E.zero_apply b 0 (E.chartAt b).zero_mem).symm.trans (congrArg E.zero (E.apply_zero b))⟩

/-- The ball lies in the chart. -/
theorem fibreBall_subset_target : E.fibreBall b R ⊆ (E.chartAt b).total.target := by
  rintro _ ⟨y, -, rfl⟩
  have h := (splitCoord v D).apply_symm_apply (y, 0)
  exact ⟨(splitCoord v D).symm (y, 0), ⟨mem_univ _, by rw [h]; exact (E.chartAt b).zero_mem⟩,
    congrArg (fun q : (Fin v → ℂ) × (Fin D → ℂ) => (E.chartAt b).toFun (q.2, q.1)) h⟩

/-- The points of the chart over the centre. -/
theorem snd_eq_zero {q : (E.chartAt b).total.source} (hq : E.proj ((E.chartAt b).total.map q) = b) :
    (splitCoord v D (q : Fin (v + D) → ℂ)).2 = 0 := by
  have h := ((E.chartAt b).proj_apply _ q.2.2 _).symm.trans (hq.trans (E.apply_zero b).symm)
  obtain ⟨γ, hγ⟩ := ((chart b).eq_iff _ ((E.chartAt b).source_subset q.2.2) 0
    (chart b).zero_mem).1 h
  exact ((chart b).act γ).map_eq_zero_iff.1 hγ

/-- A point of the chart over the centre. -/
theorem toFun_eq_of_proj {q : (E.chartAt b).total.source}
    (hq : E.proj ((E.chartAt b).total.map q) = b) :
    (E.chartAt b).total.map q = (E.chartAt b).toFun (0, (splitCoord v D (q : Fin (v + D) → ℂ)).1) :=
  congrArg (fun u => (E.chartAt b).toFun (u, (splitCoord v D (q : Fin (v + D) → ℂ)).1))
    (E.snd_eq_zero hq)

/-- The preimage of the ball in the chart is connected. -/
theorem isPreconnected_preimage_fibreBall :
    IsPreconnected ((E.chartAt b).total.map ⁻¹' E.fibreBall b R) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  set S : Set (Fin (v + D) → ℂ) := Subtype.val '' ((E.chartAt b).total.map ⁻¹' E.fibreBall b R)
  have hS : StarConvex ℝ 0 S := by
    refine starConvex_zero_iff.2 ?_
    rintro _ ⟨q, hq, rfl⟩ r hr0 hr1
    have hq0 := E.snd_eq_zero (E.proj_of_mem_fibreBall hq)
    rw [mem_preimage, E.toFun_eq_of_proj (E.proj_of_mem_fibreBall hq)] at hq
    obtain ⟨y, hy, hyq⟩ := hq
    obtain ⟨γ, -, hγ⟩ := ((E.chartAt b).eq_iff 0 (E.chartAt b).zero_mem 0
      (E.chartAt b).zero_mem _ _).1 hyq
    have hr2 : (splitCoord v D (r • (q : Fin (v + D) → ℂ))).2 = 0 :=
      (congrArg (r • ·) hq0).trans (smul_zero r)
    have hrs : r • (q : Fin (v + D) → ℂ) ∈ (E.chartAt b).total.source :=
      ⟨mem_univ _, by rw [hr2]; exact (E.chartAt b).zero_mem⟩
    refine ⟨⟨_, hrs⟩, ⟨r • y, ?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans (mem_closedBall_zero_iff.1 hy)
    · refine Eq.trans ?_ (congrArg (fun u => (E.chartAt b).toFun
        (u, (splitCoord v D (r • (q : Fin (v + D) → ℂ))).1)) hr2).symm
      exact ((E.chartAt b).eq_iff 0 (E.chartAt b).zero_mem 0 (E.chartAt b).zero_mem _ _).2
        ⟨γ, map_zero _, (map_real_smul _ (map_continuous _) r y).trans (congrArg (r • ·) hγ)⟩
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact isPreconnected_empty
  · refine (hS.isPathConnected ?_).isConnected.isPreconnected
    simpa using starConvex_zero_iff.1 hS hx le_rfl zero_le_one

variable {E}

/-- **Large balls** contain the segments from the zero section to finitely many vectors. -/
theorem exists_scale_mem_fibreBall (Z : Finset E.Total) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ Z, ∀ s : unitInterval,
      E.scale ((s : ℝ) : ℂ) z ∈ E.fibreBall (E.proj z) R := by
  choose y hy using E.exists_eq
  refine ⟨∑ z ∈ Z, ‖y z‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z hz s =>
    ⟨weightScale w (s : ℝ) (y z), ?_, ?_⟩⟩
  · refine mem_closedBall_zero_iff.2 (le_trans ?_ (Finset.single_le_sum
      (f := fun z => ‖y z‖) (fun _ _ => norm_nonneg _) hz))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [weightScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.2.1 s.2.2)).trans
      (norm_le_pi_norm _ i)
  · conv_rhs => rw [← hy z]
    exact (E.scale_apply _ 0 (E.chartAt _).zero_mem _ _).symm

end GromovWitten.Orbibundle
