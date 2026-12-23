/-
An arc that is a coordinate axis in a chart of a four-manifold with boundary meets the boundary
only at its end points.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# Arcs that are coordinate axes meet the boundary at their end points

Let `a : [0, 1] → W` be a continuous injective arc in a four-manifold with boundary, and let a
coordinate system around the point `a t` carry the points of the arc into the first coordinate
axis.  If `a t` were a boundary point, it would go to the origin of the half-space; the first
coordinate along the arc is then a continuous function that vanishes at the time `t` and is
positive before and after it, so it takes some value twice, and the arc passes twice through a
point.  Hence the arc meets the boundary only at the times `0` and `1`.

* `InstantonFloer.not_isBoundaryPoint_of_chart`: the statement.
-/

open scoped Manifold Topology
open Set

namespace InstantonFloer

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- A continuous injective arc in a four-manifold with boundary does not meet the boundary at a
time `t` strictly between `0` and `1` around which some coordinate system carries the points of
the arc into the first coordinate axis. -/
theorem not_isBoundaryPoint_of_chart {a : unitInterval → W} (ha : Continuous a)
    (hinj : Function.Injective a) {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))} (ht : a t ∈ φ.source)
    (hφ : ∀ y ∈ φ.source, y ∈ range a → (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) :
    ¬ (𝓡∂ (3 + 1)).IsBoundaryPoint (a t) := by
  intro hb
  have hzero : (φ (a t)).1 0 = 0 := (Brouwer.isBoundaryPoint_halfSpace_iff φ ht).1 hb
  -- the arc as a function of a real variable
  have hc : Continuous fun r : ℝ => a (projIcc (0 : ℝ) 1 zero_le_one r) :=
    ha.comp continuous_projIcc
  have hopen : IsOpen ((fun r : ℝ => a (projIcc (0 : ℝ) 1 zero_le_one r)) ⁻¹' φ.source) :=
    φ.open_source.preimage hc
  have hmem : (t : ℝ) ∈ (fun r : ℝ => a (projIcc (0 : ℝ) 1 zero_le_one r)) ⁻¹' φ.source := by
    change a (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)) ∈ φ.source
    rwa [projIcc_val]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  set δ : ℝ := min (ε / 2) (min (t : ℝ) (1 - t)) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (lt_min h0 (sub_pos.2 h1))
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδt : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 - t := (min_le_right _ _).trans (min_le_right _ _)
  -- the first coordinate along the arc
  set g : ℝ → ℝ := fun r => (φ (a (projIcc (0 : ℝ) 1 zero_le_one r))).1 0 with hg
  have hsrc : ∀ r ∈ Icc ((t : ℝ) - δ) (t + δ), a (projIcc (0 : ℝ) 1 zero_le_one r) ∈ φ.source :=
    fun r hr => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2])
  have hgc : ContinuousOn g (Icc ((t : ℝ) - δ) (t + δ)) := by
    have h2 : ContinuousOn (fun r : ℝ => φ (a (projIcc (0 : ℝ) 1 zero_le_one r)))
        (Icc ((t : ℝ) - δ) (t + δ)) :=
      φ.continuousOn.comp hc.continuousOn hsrc
    have h3 : Continuous fun p : EuclideanHalfSpace (3 + 1) => p.1 0 :=
      (EuclideanSpace.proj (0 : Fin (3 + 1))).continuous.comp continuous_subtype_val
    exact h3.comp_continuousOn h2
  have hgt : g t = 0 := by
    change (φ (a (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)))).1 0 = 0
    rwa [projIcc_val]
  -- two times with the same first coordinate are equal
  have hkey : ∀ r ∈ Icc ((t : ℝ) - δ) (t + δ), ∀ s ∈ Icc ((t : ℝ) - δ) (t + δ),
      g r = g s → r = s := by
    intro r hr s hs hrs
    have hr' := hφ _ (hsrc r hr) (mem_range_self _)
    have hs' := hφ _ (hsrc s hs) (mem_range_self _)
    have heq : φ (a (projIcc (0 : ℝ) 1 zero_le_one r)) =
        φ (a (projIcc (0 : ℝ) 1 zero_le_one s)) := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · exact hrs
      · exact hr'.1.trans hs'.1.symm
      · exact hr'.2.1.trans hs'.2.1.symm
      · exact hr'.2.2.trans hs'.2.2.symm
    have h4 := congrArg Subtype.val (hinj (φ.injOn (hsrc r hr) (hsrc s hs) heq))
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [projIcc_of_mem zero_le_one hr01, projIcc_of_mem zero_le_one hs01] at h4
  have hl : (t : ℝ) - δ ∈ Icc ((t : ℝ) - δ) (t + δ) := ⟨le_rfl, by linarith⟩
  have hm : (t : ℝ) ∈ Icc ((t : ℝ) - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hu : (t : ℝ) + δ ∈ Icc ((t : ℝ) - δ) (t + δ) := ⟨by linarith, le_rfl⟩
  have hpos : ∀ r ∈ Icc ((t : ℝ) - δ) (t + δ), r ≠ t → 0 < g r := fun r hr hne =>
    lt_of_le_of_ne (φ (a (projIcc (0 : ℝ) 1 zero_le_one r))).2 fun h =>
      hne (hkey r hr t hm (h.symm.trans hgt.symm))
  have hgl : 0 < g ((t : ℝ) - δ) := hpos _ hl (by linarith)
  have hgu : 0 < g ((t : ℝ) + δ) := hpos _ hu (by linarith)
  -- a value taken before and after the time `t`
  set m : ℝ := min (g ((t : ℝ) - δ)) (g ((t : ℝ) + δ)) / 2 with hmdef
  have hm0 : 0 < m := half_pos (lt_min hgl hgu)
  have hml : m ≤ g ((t : ℝ) - δ) := (half_le_self (lt_min hgl hgu).le).trans (min_le_left _ _)
  have hmu : m ≤ g ((t : ℝ) + δ) := (half_le_self (lt_min hgl hgu).le).trans (min_le_right _ _)
  obtain ⟨r, hr, hrm⟩ := intermediate_value_Icc' (show (t : ℝ) - δ ≤ t by linarith)
    (hgc.mono (Icc_subset_Icc_right (by linarith))) (show m ∈ Icc (g t) (g ((t : ℝ) - δ)) from
      ⟨hgt ▸ hm0.le, hml⟩)
  obtain ⟨s, hs, hsm⟩ := intermediate_value_Icc (show (t : ℝ) ≤ t + δ by linarith)
    (hgc.mono (Icc_subset_Icc_left (by linarith))) (show m ∈ Icc (g t) (g ((t : ℝ) + δ)) from
      ⟨hgt ▸ hm0.le, hmu⟩)
  have hrt : r ≠ t := fun h => by rw [h, hgt] at hrm; exact hm0.ne hrm
  have hst : s ≠ t := fun h => by rw [h, hgt] at hsm; exact hm0.ne hsm
  have hrs : r = s := hkey r ⟨hr.1, hr.2.trans (by linarith)⟩ s ⟨by linarith [hs.1], hs.2⟩
    (hrm.trans hsm.symm)
  have hr2 : r < t := lt_of_le_of_ne hr.2 hrt
  have hs2 : (t : ℝ) < s := lt_of_le_of_ne hs.1 (Ne.symm hst)
  linarith

end InstantonFloer
