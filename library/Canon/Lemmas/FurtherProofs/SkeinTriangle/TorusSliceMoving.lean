/-
The half turn of the three-torus on the fibres of the bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Twisted
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSlice

/-!
# The half turn on the fibres

## Main result

* `FurtherProofs.SkeinTriangle.isMoving_torusSlice`: at each point the half turn moves a section.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot Orbifold OrbifoldSpace

private theorem turn_torusSlice (k : (cubeTorus 3).Index) (b : ℤˣ) {y : FlatTorus 3}
    (hy : torusTurn y = y) (p : ℍ[ℝ]) : letI := torusInvolution.mulAction
    torusSlice.bundle.cover.turn (k, b) y p =
      isHolonomy_torusHolonomy.bundle.turn k y
        (signTurn (b⁻¹ * isFiniteQuotient_torusFold.base y) 1 p) := by
  let _ := torusInvolution.mulAction
  have h1 : isFiniteQuotient_torusFold.move b⁻¹ y = y := by
    obtain h | h := Int.units_eq_one_or b⁻¹
    · rw [h]
      exact one_smul ℤˣ y
    · rw [h]
      exact hy
  exact congrArg (fun z => isHolonomy_torusHolonomy.bundle.turn k z
    (signTurn (b⁻¹ * isFiniteQuotient_torusFold.base y) 1 p)) h1

/-- **The half turn moves sections**, also over its fixed points. -/
theorem isMoving_torusSlice {m : Move (𝓡 3) torusSlice.Slice}
    (hm : ∀ y : FlatTorus 3, (move m : FlatTorus 3 → FlatTorus 3) y = torusTurn y) :
    torusSlice.bundle.IsMoving m := by
  classical
  let _ := torusInvolution.mulAction
  let m' : ℤˣ := m
  have hm1 : m' = -1 := by
    refine (Int.units_eq_one_or m').resolve_left fun h => ?_
    obtain ⟨y, hy⟩ := torusInvolution.dense.nonempty
    refine hy ((hm y).symm.trans ?_)
    show isFiniteQuotient_torusFold.move m' y = y
    rw [h]
    exact one_smul ℤˣ y
  intro y
  by_contra! h
  let F := torusSlice.bundle.onCover
  let k := torusSlice.frame.cover.index y
  have hk := torusSlice.frame.cover.mem_source_index y
  let w (v : ℍ[ℝ]) (z : Cover (𝓡 3) torusSlice.Slice) : ℍ[ℝ] := (F.turn k z).symm (F.turn k y v)
  have hwy (v : ℍ[ℝ]) : w v y = v := (F.turn k y).symm_apply_apply v
  have hw (v : ℍ[ℝ]) (z : Cover (𝓡 3) torusSlice.Slice)
      (hz : z ∈ torusSlice.frame.cover.source k) : F.IsSmoothAt (w v) z := by
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff hz).2 ?_
    refine (contMDiffAt_const (c := F.turn k y v)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => (F.turn k _).apply_symm_apply _)
  have h1 (c) (hc : F.IsSmooth c) : F.turn (torusSlice.frame.carry m k) (move m y) (c (move m y)) =
      F.turn k y (c y) := (F.turn k y).symm_apply_eq.1 (h c hc)
  by_cases hy : move m y = y
  · let v : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    obtain ⟨c, hc, hcy⟩ := InstantonKnot.MetricBundle.exists_isSmooth_eventuallyEq
      (isClosed_singleton (x := y)) (torusSlice.frame.cover.isOpen_source _)
      (singleton_subset_iff.2 hk) (hw v)
    have h2 := h1 c hc
    rw [hy, (hcy y rfl).eq_of_nhds, hwy] at h2
    have h3 := (turn_torusSlice _ _ ((hm y).symm.trans hy) _).symm.trans (h2.trans
      (turn_torusSlice _ _ ((hm y).symm.trans hy) _))
    have h4 : ((((m' * k.2)⁻¹ * isFiniteQuotient_torusFold.base y : ℤˣ) : ℤ) : ℝ) * 1 =
        ((k.2⁻¹ * isFiniteQuotient_torusFold.base y : ℤˣ) : ℤ) * 1 :=
      congrArg (fun p : ℍ[ℝ] => p.imJ) ((isHolonomy_torusHolonomy.bundle.turn k.1 y).injective h3)
    rw [hm1, mul_one, mul_one, Int.cast_inj, Units.val_inj, mul_left_inj, inv_inj,
      mul_eq_right] at h4
    exact absurd h4 (by decide)
  · obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := t2_separation hy
    obtain ⟨c, hc, hcy⟩ := InstantonKnot.MetricBundle.exists_isSmooth_eventuallyEq
      (F := F.toMetricBundle) (C := {y, move m y}) (O := A ∪ B ∩ torusSlice.frame.cover.source k)
      (w := fun z => if z ∈ A then 0 else w 1 z) (by simp)
      (hA.union (hB.inter (torusSlice.frame.cover.isOpen_source k)))
      (by rintro _ (rfl | rfl) <;> [exact .inr ⟨hyB, hk⟩; exact .inl hyA]) (by
        rintro z (hz | ⟨hz, hzk⟩)
        · refine (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt z).congr_of_eventuallyEq ?_
          filter_upwards [hA.mem_nhds hz] with u hu using if_pos hu
        · refine (hw 1 z hzk).congr_of_eventuallyEq ?_
          filter_upwards [hB.mem_nhds hz] with u hu using if_neg (disjoint_right.1 hAB hu))
    have h2 := h1 c hc
    rw [(hcy _ (mem_insert _ _)).eq_of_nhds, (hcy _ (mem_insert_of_mem _ rfl)).eq_of_nhds,
      if_pos hyA, if_neg (disjoint_right.1 hAB hyB), hwy, map_zero] at h2
    exact one_ne_zero ((F.turn k y).map_eq_zero_iff.1 h2.symm)

end FurtherProofs.SkeinTriangle
