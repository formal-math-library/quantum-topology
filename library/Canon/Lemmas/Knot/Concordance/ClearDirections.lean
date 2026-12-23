/-
Directions of projection which are clear near a critical point of the height of a concordance.
-/
import Canon.Lemmas.Knot.Concordance.SlabMap
import Canon.Lemmas.Knot.Concordance.LevelOrbit
import Canon.Lemmas.Knot.RegularProjection

/-!
# Clear directions at a critical level

Let `c` be a point of the parameter plane of a concordance `F` in `ℝ³`, or more generally of a
slab map (`Knot.IsSlabMap`) over a set of heights containing the height of `c`, such that all
critical points of the height on the level of `c` are deck translates of `c`.  Away from `c` the
level is a curve, so the lines through the point `(F c).1` of space which meet the level
elsewhere have directions in a null set.  By compactness the lines with directions close to a
direction outside this null set stay away from the part of the surface near the level and away
from `c`, also when they start at points of a small flat piece through `(F c).1`.

## Main results

* `Knot.IsSlabMap.volume_levelCone`: the directions of the lines through `(F c).1` which meet
  the level of `c` elsewhere form a null set.
* `Knot.IsSlabMap.exists_clear_directions`: a ball of clear directions.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ}

/-- The directions of the lines through the point `(F c).1` of space which meet the level of `c`
of a slab map away from the deck translates of `c` form a null set, if the height of `c` lies in
the set of heights of the slab map and all critical points of the height on this level are deck
translates of `c`: the rest of the level is covered by countably many orbits of the Hamiltonian
flow, and the cone over a curve is a null set. -/
theorem IsSlabMap.volume_levelCone (hF : IsSlabMap F S) {c : ℝ × ℝ} (hcS : (F c).2 ∈ S)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 = (F c).2 →
      ∃ k : ℤ, p = c + deck k) :
    MeasureTheory.volume {v : EuclideanSpace ℝ (Fin 3) | ∃ p : ℝ × ℝ, (F p).2 = (F c).2 ∧
      (∀ k : ℤ, p ≠ c + deck k) ∧
      ∃ τ : ℝ, (F p).1 - (F c).1 = τ • v} = 0 := by
  have hgA : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  obtain ⟨φ, hφ⟩ := hgA.exists_isHamiltonianFlow
  set L : Set (ℝ × ℝ) := {p | (F p).2 = (F c).2 ∧ ∀ k : ℤ, p ≠ c + deck k} with hL
  have hreg : ∀ p ∈ L, fderiv ℝ (fun p => (F p).2) p ≠ 0 := fun p hp h0 => by
    obtain ⟨k, hk⟩ := huniq p h0 hp.1
    exact hp.2 k hk
  obtain ⟨t, htL, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun p => {q | (F q).2 = (F p).2 → ∃ s, |s| < 1 ∧ q = φ s p}) (s := L)
    (fun p hp => mem_nhdsWithin_of_mem_nhds
      (hφ.eventually_exists_eq hgA.contDiff (hreg p hp) one_pos))
  refine MeasureTheory.measure_mono_null
    (t := ⋃ p ∈ t, range (RegularProjection.tangentCone fun s => (F (φ s p)).1 - (F c).1)) ?_ ?_
  · rintro v ⟨q, hq, hqk, τ, hτ⟩
    obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (hcover (show q ∈ L from ⟨hq, hqk⟩))
    obtain ⟨s, -, rfl⟩ := hqp (by rw [hq, (htL hpt).1])
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_eq_zero] at hτ
      obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (by rw [hq]; exact hcS) (Prod.ext hτ hq)
      exact hqk k hk
    refine mem_iUnion₂.2 ⟨p, hpt, !₂[s, τ⁻¹, 0], ?_⟩
    simp [RegularProjection.tangentCone, hτ, smul_smul, inv_mul_cancel₀ hτ0]
  · refine (MeasureTheory.measure_biUnion_null_iff htc).2 fun p _ =>
      RegularProjection.volume_range_tangentCone ?_
    have h1 : ContDiff ℝ 1 fun s => F (φ s p) :=
      (hF.contDiff.comp (hφ.contDiff_orbit p)).of_le (by simp)
    exact (contDiff_fst.comp h1).sub contDiff_const

/-- The range of a linear map of the plane to 3-space is a null set. -/
theorem volume_range_plane (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.volume (range A) = 0 := by
  have h : LinearMap.range A.toLinearMap ≠ ⊤ := by
    intro htop
    have h1 := LinearMap.finrank_range_le A.toLinearMap
    rw [htop, finrank_top] at h1
    simp at h1
  have h2 := MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ h
  rwa [LinearMap.coe_range] at h2

/-- The horizontal vectors of 3-space form a null set. -/
theorem volume_horizontal :
    MeasureTheory.volume {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0} = 0 := by
  have h : LinearMap.ker (RegularProjection.coord 2).toLinearMap ≠ ⊤ := by
    intro htop
    have h1 : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ∈ LinearMap.ker
        (RegularProjection.coord 2).toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    simp at h1
  have h2 := MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ h
  have h3 : ((LinearMap.ker (RegularProjection.coord 2).toLinearMap :
      Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0} := by
    ext v
    simp
  rwa [h3] at h2

/-- **Clear directions.**  Let `c` be a point of the plane whose height lies in the set
of heights of the slab map `F` and such that the critical points of the height on the level of
`c` are deck translates of `c`.  There is an open ball of directions `v` in space, none of them
horizontal or in the range of the given linear map `A`, such that no line of direction `v`
through a point `(F c).1 + A w` with `w` small meets the space coordinate of a point of the
surface which is outside the squares of radius `ρ` about the deck translates of `c` and whose
height is close to that of `c`. -/
theorem IsSlabMap.exists_clear_directions (hF : IsSlabMap F S) {c : ℝ × ℝ} (hcS : (F c).2 ∈ S)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 = (F c).2 →
      ∃ k : ℤ, p = c + deck k) :
    ∃ (v₀ : EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), ‖v - v₀‖ < δ → v 2 ≠ 0 ∧ v ∉ range A ∧
      ∀ p : ℝ × ℝ, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → |(F p).2 - (F c).2| ≤ δ →
        ∀ (w : ℝ × ℝ) (τ : ℝ), ‖w‖ ≤ δ → (F p).1 ≠ (F c).1 + A w + τ • v := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hgA : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  have hFc : Continuous F := hF.contDiff.continuous
  -- (a) a direction outside a null set
  have hnull : MeasureTheory.volume
      (({v : EuclideanSpace ℝ (Fin 3) | ∃ p : ℝ × ℝ, (F p).2 = (F c).2 ∧
          (∀ k : ℤ, p ≠ c + deck k) ∧ ∃ τ : ℝ, (F p).1 - (F c).1 = τ • v} ∪ range A) ∪
        {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0}) = 0 :=
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null (hF.volume_levelCone hcS huniq) (volume_range_plane A))
      volume_horizontal
  obtain ⟨v₀, hv₀⟩ := (interior_eq_empty_iff_dense_compl.1
    (MeasureTheory.Measure.interior_eq_empty_of_null hnull)).nonempty
  simp only [mem_compl_iff, mem_union, not_or] at hv₀
  obtain ⟨⟨hvcone, hvA⟩, hv2⟩ := hv₀
  have hv0 : 0 < ‖v₀‖ := by
    rw [norm_pos_iff]
    rintro rfl
    exact hv2 rfl
  have hv2' : 0 < |v₀ 2| := abs_pos.2 hv2
  -- (b) compactness
  set Kc : Set (ℝ × ℝ) := (Icc (c.1 - Real.pi) (c.1 + Real.pi) ×ˢ
    Icc (min ((F c).2 - 1) 0) (max ((F c).2 + 1) 1)) ∩ ⋂ k : ℤ, {p | ρ ≤ ‖p - (c + deck k)‖}
    with hKc
  have hKcomp : IsCompact Kc :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop))
  obtain ⟨C₀, hC₀⟩ := hKcomp.exists_bound_of_continuousOn
    (f := fun p => (F p).1 - (F c).1) (by fun_prop : Continuous _).continuousOn
  set B : ℝ := max C₀ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  set T : ℝ := 2 * (B + 1) / ‖v₀‖ with hT
  have hT0 : 0 ≤ T := by positivity
  have hpos : ∀ x ∈ Kc ×ˢ Icc (-T) T,
      0 < max |(F x.1).2 - (F c).2| ‖(F x.1).1 - (F c).1 - x.2 • v₀‖ := by
    rintro ⟨p, τ⟩ ⟨hp, -⟩
    by_contra hle
    have h0 := le_antisymm (not_lt.1 hle) (le_max_of_le_left (abs_nonneg _))
    have h1 : |(F p).2 - (F c).2| = 0 :=
      le_antisymm ((le_max_left _ _).trans h0.le) (abs_nonneg _)
    have h2 : ‖(F p).1 - (F c).1 - τ • v₀‖ = 0 :=
      le_antisymm ((le_max_right _ _).trans h0.le) (norm_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h1
    rw [norm_eq_zero, sub_eq_zero] at h2
    refine hvcone ⟨p, h1, fun k hk => ?_, τ, h2⟩
    have h3 : ρ ≤ ‖p - (c + deck k)‖ := mem_iInter.1 hp.2 k
    rw [hk, sub_self, norm_zero] at h3
    linarith
  obtain ⟨m, hm, hmle⟩ := (hKcomp.prod isCompact_Icc).exists_forall_le'
    (f := fun x : (ℝ × ℝ) × ℝ => max |(F x.1).2 - (F c).2| ‖(F x.1).1 - (F c).1 - x.2 • v₀‖)
    (by fun_prop : Continuous _).continuousOn (a := 0) hpos
  have hAclosed : IsClosed (range A) := by
    have h := (LinearMap.range A.toLinearMap).closed_of_finiteDimensional
    rwa [LinearMap.coe_range] at h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hAclosed.isOpen_compl v₀ hvA
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  obtain ⟨δ, hδ0, hδ1, hδm, hδm', hδv, hδA, hδε, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ m / 2 ∧
      δ ≤ m / (2 * (‖A‖ + T + 1)) ∧ δ ≤ ‖v₀‖ / 2 ∧ δ ≤ 1 / (‖A‖ + 1) ∧ δ ≤ ε ∧ δ ≤ |v₀ 2| := by
    refine ⟨min 1 (min (m / 2) (min (m / (2 * (‖A‖ + T + 1))) (min (‖v₀‖ / 2)
      (min (1 / (‖A‖ + 1)) (min ε |v₀ 2|))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨one_pos, by positivity, by positivity, by positivity, by positivity, hε, hv2'⟩
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨v₀, δ, hδ0, fun v hv => ⟨fun hv20 => ?_, fun hvr => ?_, fun p hp hpc w τ hw heq => ?_⟩⟩
  · -- the direction is not horizontal
    have h1 : |(v - v₀) 2| ≤ ‖v - v₀‖ := RegularProjection.abs_coord_le_norm _ 2
    have h2 : (v - v₀) 2 = -v₀ 2 := by
      simp [hv20]
    rw [h2, abs_neg] at h1
    linarith
  · -- the direction is not in the range of `A`
    exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hv hδε) hvr
  · -- the lines of direction `v` miss the surface
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, k₀ = -toIcoDiv hpi (c.1 - Real.pi) p.1 := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p' : ℝ × ℝ, p' = p + deck k₀ := ⟨_, rfl⟩
    have hFp' : F p' = F p := by
      rw [hp']
      exact hF.apply_add_deck p k₀
    have hmem : p' ∈ Kc := by
      refine ⟨⟨?_, ?_⟩, mem_iInter.2 fun k => ?_⟩
      · have h1 := sub_toIcoDiv_zsmul_mem_Ico hpi (c.1 - Real.pi) p.1
        have h2 : p'.1 = p.1 - toIcoDiv hpi (c.1 - Real.pi) p.1 • (2 * Real.pi) := by
          rw [hp', hk₀]
          simp only [Prod.fst_add, deck_fst, Int.cast_neg, zsmul_eq_mul]
          ring
        rw [← h2] at h1
        exact ⟨h1.1, by linarith [h1.2]⟩
      · have h1 := hgA.snd_mem_Icc p
        have h2 := abs_le.1 (hpc.trans hδ1)
        have h3 : p'.2 = p.2 := by
          rw [hp']
          simp [deck_snd]
        rw [h3]
        refine ⟨le_trans (min_le_min (by linarith [h2.1]) le_rfl) h1.1,
          le_trans h1.2 (max_le_max (by linarith [h2.2]) le_rfl)⟩
      · have h1 := hp (k - k₀)
        have h2 : p' - (c + deck k) = p - (c + deck (k - k₀)) := by
          rw [hp', sub_eq_add_neg k k₀, deck_add, deck_neg]
          abel
        show ρ ≤ ‖p' - (c + deck k)‖
        rw [h2]
        exact h1
    have hBp : ‖(F p).1 - (F c).1‖ ≤ B := by
      have h1 := hC₀ p' hmem
      rw [hFp'] at h1
      exact h1.trans (le_max_left _ _)
    have hAw : ‖A w‖ ≤ ‖A‖ * δ :=
      (A.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw hA0)
    have hAw1 : ‖A‖ * δ ≤ 1 := by
      have h1 : ‖A‖ * δ ≤ ‖A‖ * (1 / (‖A‖ + 1)) := mul_le_mul_of_nonneg_left hδA hA0
      have h2 : ‖A‖ * (1 / (‖A‖ + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      exact h1.trans h2
    have hvn : ‖v₀‖ / 2 ≤ ‖v‖ := by
      have h1 : ‖v₀‖ ≤ ‖v‖ + ‖v - v₀‖ := by
        have := norm_sub_le v (v - v₀)
        simpa using this
      linarith
    have hτv : τ • v = (F p).1 - (F c).1 - A w := by
      rw [heq]
      abel_nf
    have hτ1 : |τ| * ‖v‖ ≤ B + 1 := by
      have h1 : ‖τ • v‖ = |τ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      rw [← h1, hτv]
      exact (norm_sub_le _ _).trans (by linarith)
    have hτT : |τ| ≤ T := by
      rw [hT, le_div_iff₀ hv0]
      have h1 : |τ| * (‖v₀‖ / 2) ≤ |τ| * ‖v‖ := mul_le_mul_of_nonneg_left hvn (abs_nonneg _)
      linarith
    have hmax := hmle (p', τ) ⟨hmem, abs_le.1 hτT⟩
    have hd : (F p).1 - (F c).1 - τ • v₀ = A w + τ • (v - v₀) := by
      rw [heq, smul_sub]
      abel
    have hK1 : (‖A‖ + T) * δ ≤ m / 2 := by
      have h1 : (‖A‖ + T) * δ ≤ (‖A‖ + T) * (m / (2 * (‖A‖ + T + 1))) :=
        mul_le_mul_of_nonneg_left hδm' (by positivity)
      have h2 : (‖A‖ + T) * (m / (2 * (‖A‖ + T + 1))) ≤ m / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans h2
    have hn : ‖(F p).1 - (F c).1 - τ • v₀‖ ≤ m / 2 := by
      rw [hd]
      have h1 : ‖τ • (v - v₀)‖ ≤ T * δ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hτT hv.le (norm_nonneg _) hT0
      have h2 := norm_add_le (A w) (τ • (v - v₀))
      nlinarith
    have hfinal : max |(F p').2 - (F c).2| ‖(F p').1 - (F c).1 - τ • v₀‖ ≤ m / 2 := by
      rw [hFp']
      exact max_le (hpc.trans hδm) hn
    linarith

end Knot
