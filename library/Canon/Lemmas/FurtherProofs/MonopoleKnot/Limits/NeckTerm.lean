/-
Limits of the terms of the equation on necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckSections

/-!
# Limits of the terms of the equation on necks

If pairs on a four-manifold with a neck converge with all derivatives, then so do their slices, and
the perturbation of the slices converges at each point.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.tendsto_fieldNorm_slice`: the slices converge.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.tendsto_term`: the terms converge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Neck

open InstantonKnot

variable {α : Type*} {l : Filter α} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck) {v : M → PairSpace}

/-- The slices of pairs which converge along a slice converge in all Sobolev norms. -/
theorem tendsto_fieldNorm_slice {t : ℝ} (ht : t ∈ N.times) {u : α → M → PairSpace}
    (hu : ∀ a, S.pairs.IsSmooth (u a)) (hv : S.pairs.IsSmooth v)
    (h : ∀ y, S.pairs.TendstoSmoothlyAt l u v (N.map (t, y))) (k : ℕ) :
    Tendsto (fun a => fieldNorm N.datum.frame k (N.slice (u a) t - N.slice v t)) l (𝓝 0) := by
  have hs {w : M → PairSpace} (hw : S.pairs.IsSmooth w) : IsSmoothField (N.slice w t) :=
    isSmoothField_slice hw ht
  obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm N.datum.isLocalFrameOn k
  have h1 := isSupClose_of_tendstoNearM N.datum.isLocalFrameOn isCompact_univ (fun y _ =>
    (TendstoNearM.comp_right (I' := 𝓡 3) isOpen_univ (mem_univ y)
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        ((N.tendstoSmoothlyAt_iff ht y).1 (h y))).comp isOpen_univ pairToField.contDiff.contDiffOn
          (mem_univ _)) k
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_zero_of_le_mul
    ENNReal.coe_ne_top h1 (Eventually.of_forall fun a => (hC (N.slice (u a) t - N.slice v t)
      ⟨(hs (hu a)).1.sub (hs hv).1, (hs (hu a)).2.sub (hs hv).2⟩).2))).congr fun a => ?_
  exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

/-- **The terms of the equation on a neck** converge at each point. -/
theorem tendsto_term {u : ℕ → M → PairSpace} (hu : ∀ n, S.pairs.IsSmooth (u n))
    (hv : S.pairs.IsSmooth v) (h : S.pairs.ConvergesSmoothly univ u v) (x : M) :
    Tendsto (fun n => N.term 1 (u n) x) atTop (𝓝 (N.term 1 v x)) := by
  by_cases hx : x ∈ N.map.target
  swap
  · simp [term, hx]
  set p := N.map.symm x
  have ht : p.1 ∈ N.times := (N.source_map ▸ N.map.map_target hx).1
  set q := N.datum.perturbation
  have hs {w : M → PairSpace} (hw : S.pairs.IsSmooth w) : IsSmoothField (N.slice w p.1) :=
    isSmoothField_slice hw ht
  have hqs {w : M → PairSpace} (hw : S.pairs.IsSmooth w) : IsSmoothField (q (N.slice w p.1)) :=
    isSmoothField_apply N.datum.isTame.smooth (hs hw)
  -- the perturbation converges in `L²_2`, hence uniformly
  have h1 := N.tendsto_fieldNorm_slice ht hu hv (fun y => (MetricBundle.convergesSmoothly_iff
    isOpen_univ (fun n y _ => (hu n).isSmoothAt y) fun y _ => hv.isSmoothAt y).1 h _ trivial) 2
  have h2 : Tendsto (fun n => fieldNorm N.datum.frame 2 (q (N.slice (u n) p.1) -
      q (N.slice v p.1))) atTop (𝓝 0) := by
    refine tendsto_fieldNorm_zero fun ε hε => ?_
    obtain ⟨δ, hδ, h2⟩ := exists_near_of_extendsContinuously N.datum.isLocalFrameOn
      (N.datum.isTame.smooth_sobolev 2 le_rfl 0) (hs hv) hε
    filter_upwards [h1.eventually_le_const hδ] with n hn
    have h3 := h2 _ (hs (hu n)) hn Fin.elim0 fun i => i.elim0
    rwa [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pathNormNat_const] at h3
  obtain ⟨C, -, hC⟩ := exists_norm_le_fieldNorm N.datum.isLocalFrameOn
  have h3 := h2.const_mul C
  rw [mul_zero] at h3
  have h4 (n : ℕ) := hC (q (N.slice (u n) p.1) - q (N.slice v p.1))
    ⟨(hqs (hu n)).1.sub (hqs hv).1, (hqs (hu n)).2.sub (hqs hv).2⟩ p.2
  have h5 := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h4 n).1) h3)
  have h6 := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h4 n).2) h3)
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq N.datum.isLocalFrameOn N.datum.contMDiff_field
    N.datum.field_ne_zero p.2
  have h7 (w : M → PairSpace) : N.term 1 w x = WithLp.toLp 2 (WithLp.toLp 2
      (Fin.cons 0 fun i => (q (N.slice w p.1)).1 p.2 i / 2), (q (N.slice w p.1)).2 p.2 * r) := by
    rw [term, if_pos hx, ← hr]
    exact one_smul ℝ _
  simp only [h7]
  have h8 : Tendsto (fun n i => (q (N.slice (u n) p.1)).1 p.2 i / 2) atTop
      (𝓝 fun i => (q (N.slice v p.1)).1 p.2 i / 2) :=
    tendsto_pi_nhds.2 fun i => (tendsto_pi_nhds.1 h5 i).div_const 2
  exact (fieldToPair.continuous.tendsto (_, _)).comp (h8.prodMk_nhds (h6.mul_const (r : ℍ[ℝ])))

end FurtherProofs.MonopoleKnot.SpincBundle.Neck
