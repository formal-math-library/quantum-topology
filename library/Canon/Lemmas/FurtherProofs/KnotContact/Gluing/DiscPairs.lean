/-
The equations of a marked disc, and the disc as a pair near itself.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs

/-!
# Marked discs and the pairs near them

A disc solves the equation of pairs near it exactly, and the added equations read values at finitely
many points, where the charts along the disc have smooth inverses.

## Main results

* `KnotContact.Gluing.MarkedDisc.eLpNorm_defect`: a disc has no defect.
* `KnotContact.Gluing.isNearby_zero`: a holomorphic map is near itself.
* `KnotContact.Gluing.MarkedDisc.IsSpread.exists_points`: the points of the equations.
* `KnotContact.Gluing.exists_inverse_nearby`: the inverses of the charts.
-/

open Set Filter Topology UpperHalfPlane Metric MeasureTheory
open scoped ContDiff

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsFamily IsLagrangianCone IsEndDisc IsCurve)
open ScaledHalfPlane (area jet)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {k n : ℕ} {D : MarkedDisc k n}

/-- The equations of a marked disc read values at finitely many points, which the motions fix. -/
theorem MarkedDisc.IsSpread.exists_points (hD : D.IsSpread) : ∃ (p : ℕ) (z : Fin p → ℍ),
    (∀ i q, D.closedPiece.motion.map q (z i) = z i) ∧ ∀ (v : ℂ → Vec) (j : Fin n),
      ((D.form j).sum fun z ℓ => ℓ (v z)) = ∑ i, D.form j (z i) (v (z i)) := by
  set F : Finset ℂ := Finset.univ.biUnion fun j => (D.form j).support
  have hF (z : F) : ∃ j, (z : ℂ) ∈ (D.form j).support := by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 z.2
    exact ⟨j, hj⟩
  choose j hj using hF
  refine ⟨F.card, fun i => ⟨F.equivFin.symm i, (hD.form_mem _ _ (hj _)).1⟩, fun i q => ?_,
    fun v j => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hD.form_mem _ _ (hj (F.equivFin.symm i))
    exact closedPiece_map_of_mem hD q h1.le fun i => (h2 i).le
  · rw [Finsupp.sum_of_support_subset (s := F) _ (Finset.subset_biUnion_of_mem
      (fun j => (D.form j).support) (Finset.mem_univ j)) _ fun _ _ => rfl,
      ← Finset.sum_coe_sort F, ← F.equivFin.symm.sum_comp]

/-- The charts along a map have smooth inverses. -/
theorem exists_inverse_nearby (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    {T : Target} (hT : T ∈ 𝒯) {x : Phase} (hx : x.2 ≠ 0) : ∃ l : Phase → Vec, ContDiffAt ℝ ∞ l x ∧
      ∃ r > 0, ∀ v, ‖v‖ ≤ r → l (nearby N T.acs x v) = v := by
  obtain ⟨ρ, hρ, _, _, hc⟩ := hN.exists_chart h𝒯 hL ‖x.1‖
  obtain ⟨h1, -, hi⟩ := (hc T hT x hx le_rfl).1 0 (by simpa using hρ.le)
  have h2 : ContDiffAt ℝ ∞ (nearby N T.acs x) 0 :=
    ContDiffAt.comp (g := fun a : Phase × Vec => nearby N T.acs a.1 a.2) (f := fun v => (x, v)) 0
      (contDiffAt_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT) hx h1)
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨A, hA⟩ := hi
  have h3 : HasFDerivAt (nearby N T.acs x) (A : Vec →L[ℝ] Phase) 0 :=
    hA ▸ (h2.differentiableAt (by simp)).hasFDerivAt
  have h5 := h2.to_localInverse h3 (by simp)
  rw [nearby_zero] at h5
  refine ⟨h2.localInverse h3 (by simp), h5, ?_⟩
  obtain ⟨r, hr, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h2.hasStrictFDerivAt' h3 (by simp)).eventually_left_inverse
  exact ⟨r, hr, fun v hv => h4 (mem_closedBall_zero_iff.2 hv)⟩

/-- The number `i` acts by the almost complex structure. -/
theorem turn_I (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : turn J x Complex.I = J x :=
  ContinuousLinearMap.ext fun v => by simp [turn]

/-- Holomorphic maps have no defect. -/
theorem defect_eq_zero (hN : IsRetraction L N) {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ}
    {S : Set ℂ} {u : ℂ → Phase} (hu : IsCurve J L upperHalf S u) {z : ℂ} (hz : z ∈ S ∩ upperHalf) :
    defect N J X u z = 0 := by
  rw [defect, lowTerm_zero hN.contDiffOn (hu.mapsTo hz), turn_I, map_smul, ← smul_add,
    hu.holomorphic z hz, smul_zero, map_zero]

/-- **A disc has no defect.** -/
theorem MarkedDisc.eLpNorm_defect (hN : IsRetraction L N) {T : Target} {ι : Type*} {R : ℝ}
    {V : Cylinders ι} {c : ι} {e : Fin k → ι} (hdisc : IsEndDisc T L R V D.point c e D.map)
    (δ δ' : ℝ) : eLpNorm (defect N T.acs D.marks D.map) 4
      (area D.marks (endWeight D.marks δ δ')) = 0 := by
  obtain ⟨A, hA⟩ := isWeight_endWeight (isMarking (D := D)) δ δ'
  refine (eLpNorm_congr_ae (g := 0) ?_).trans eLpNorm_zero
  refine (ScaledHalfPlane.ae_area_iff isMarking hA).2 ?_
  rw [← ScaledHalfPlane.restrict_upperHalf_diff D.marks]
  filter_upwards [ae_restrict_mem
    (ScaledHalfPlane.measurableSet_upperHalf.diff D.marks.finite_toSet.measurableSet)] with z hz
  exact defect_eq_zero hN hdisc.isBoundedCurve.toIsCurve
    ⟨fun i hi => hz.2 (hi ▸ D.point_mem_marks i), hz.1⟩

/-- A holomorphic map is near itself. -/
theorem isNearby_zero {U : Type*} {m : Motion U} {Z : Finset ℝ} (hm : m.IsMotion Z)
    {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {w : ℂ → ℝ} {S : Set ℂ} {u : ℂ → Phase}
    (hu : IsCurve J L upperHalf S u) (hX : upperHalf \ X ⊆ S) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsNearby N J X w u m ρ 0 0 where
  contDiffOn := contDiffOn_const
  boundary s _ := zero_mem _
  memLp := by
    have h1 : jet X (0 : ℂ → Vec) = 0 := funext fun z => by simp [jet]
    rw [h1]
    exact MemLp.zero
  norm_le z _ := by simpa using hρ
  norm_part_le z := by simpa using hρ
  equation z hz := by
    have h1 : slope (m.map 0) z = Complex.I := by
      rw [show m.map 0 = id from funext hm.map_zero, slope, fderivWithin_id
        (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz.1)]
      simp
    simp only [Pi.zero_apply, nearby_zero, h1, turn_I, hu.holomorphic z ⟨hX hz, hz.1⟩]

/-- Parameters of half the size have small parameters near them. -/
theorem mem_interior_isSmall {U : Type*} [Fintype U] {m : Motion U} {C : ℝ}
    (hC : ∀ z, ‖m.part z‖ ≤ C) {q : U → ℝ} (hq : ∀ z, ‖m.part z q‖ ≤ 1 / 8) :
    q ∈ interior {p | m.IsSmall p} := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds q
    (ε := 1 / (8 * (C + 1))) (by positivity)) fun p hp z => ?_)
  have h1 := (m.part z).le_of_opNorm_le (hC z) (p - q)
  have h2 : C * ‖p - q‖ ≤ 1 / 8 := by
    calc C * ‖p - q‖ ≤ (C + 1) * (1 / (8 * (C + 1))) := by
          gcongr
          · linarith
          · exact (mem_ball_iff_norm.1 hp).le
      _ = 1 / 8 := by field_simp
  rw [map_sub] at h1
  linarith [norm_le_norm_add_norm_sub' (m.part z p) (m.part z q), hq z]

end KnotContact.Gluing
