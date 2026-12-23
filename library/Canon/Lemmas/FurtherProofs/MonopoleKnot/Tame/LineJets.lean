/-
The Sobolev norms of paths on the whole line and of sections of the bundles on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineSize

/-!
# Paths of pairs as sections of Sobolev classes

A smooth pair with compact support on the cylinder over a closed three-manifold is a path of pairs
on the slices.  The norms of the path on the line are bounded by the derivatives of the pair.  In
the other direction a path is a section of class `L²_1` of the bundle of the values of the
equations.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.pathLinear`: pairs on the cylinder as paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.slicePaths`: the slices of a pair with compact support.
* `FurtherProofs.MonopoleKnot.SliceDatum.pathJet`: paths as sections of class `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_pathNormNat_slices_le`,
  `FurtherProofs.MonopoleKnot.SliceDatum.exists_lineNorm_slicePaths_le`: the norms of the slices.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_pathJet_le`: the norms of the sections.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot.MetricBundle

variable (D : SliceDatum)

/-- Pairs on the cylinder are paths, linearly. -/
def pathLinear : ((ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)) ≃ₗ[ℝ]
    (ℝ × D.Slice → PairSpace) :=
  { D.pathEquiv with
    map_add' := fun w w' => funext fun p =>
      toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero w.1 w'.1 w.2 w'.2 p
    map_smul' := fun c w => funext fun p =>
      toPath_smul D.isLocalFrameOn D.contMDiff_field D.field_ne_zero w.1 w.2 p fun _ => c }

variable {D} in
/-- The slices of a smooth pair are a smooth path. -/
theorem isSmoothFamily_slices {v : ℝ × D.Slice → PairSpace} (hv : D.spinc.pairs.IsSmooth v) :
    IsSmoothFamily (D.pathEquiv.symm v).2 := by
  have h := isSmooth_pathEquiv.1 ((D.pathEquiv.apply_symm_apply v).symm ▸ hv)
  exact ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff h,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff h⟩

/-- The derivatives of the slices of a smooth pair. -/
theorem exists_supSize_slices_le (k : ℕ) : ∃ C : ℝ≥0, ∀ v, D.spinc.pairs.IsSmooth v → ∀ p,
    supSize (cylinderFrame D.frame) {p} k (cylinderField (D.pathEquiv.symm v).2) ≤
      C * D.spinc.pairs.orderSize k v p := by
  obtain ⟨C, hC⟩ := D.exists_supSize_le_orderSize k
  refine ⟨‖ContinuousLinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])‖₊ * C, fun v hv p => ?_⟩
  have h := isSmooth_pathEquiv.1 ((D.pathEquiv.apply_symm_apply v).symm ▸ hv)
  have h1 := hC _ h p
  rw [D.pathEquiv.apply_symm_apply] at h1
  rw [ENNReal.coe_mul, mul_assoc]
  exact (supSize_clm_le (isLocalFrameOn_cylinderFrame D.isLocalFrameOn)
    (ContinuousLinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])) h).trans (mul_le_mul' le_rfl h1)

/-- **The norms of the slices** of a smooth pair over an interval of length one. -/
theorem exists_pathNormNat_slices_le (k : ℕ) : ∃ C : ℝ≥0, ∀ v, D.spinc.pairs.IsSmooth v →
    ∀ s : ℝ, ENNReal.ofReal (pathNormNat D.frame k fun t => (D.pathEquiv.symm v).2 (t + s)) ≤
      C * eLpNorm (D.spinc.pairs.orderSize k v) 2
        (D.metric.cylinder.volume.restrict (Icc s (s + 1) ×ˢ univ)) := by
  obtain ⟨C, hC⟩ := exists_pathNormNat_le_eLpNorm D.isLocalFrameOn k
  obtain ⟨C', hC'⟩ := D.exists_supSize_slices_le k
  refine ⟨C * C', fun v hv s => ((hC _ (isSmoothFamily_slices hv) s).1).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun p => hC' v hv p) 2

variable {D} in
/-- The slice of a pair at a time is determined by the values at this time. -/
theorem slices_congr {v v' : ℝ × D.Slice → PairSpace} {t t' : ℝ}
    (h : ∀ y, v (t, y) = v' (t', y)) :
    (D.pathEquiv.symm v).2 t = (D.pathEquiv.symm v').2 t' := by
  have h1 (v : ℝ × D.Slice → PairSpace) (t : ℝ) : D.pathEquiv (fun _ => (D.pathEquiv.symm v).1 t,
      fun _ => (D.pathEquiv.symm v).2 t) = fun p => v (t, p.2) :=
    funext fun p => congrFun (D.pathEquiv.apply_symm_apply v) (t, p.2)
  have h2 := D.pathEquiv.injective
    ((h1 v t).trans ((funext fun p : ℝ × D.Slice => h p.2).trans (h1 v' t').symm))
  exact congrFun (congrArg Prod.snd h2) 0

/-- The slices of smooth pairs with compact support. -/
def slicePaths : D.spinc.pairs.testSections →ₗ[ℝ] linePaths D.Slice :=
  LinearMap.codRestrict _ (.snd ℝ _ _ ∘ₗ D.pathLinear.symm.toLinearMap ∘ₗ Submodule.subtype _)
    fun v => ⟨isSmoothFamily_slices v.2.1, by
      obtain ⟨R, hR⟩ := (v.2.2.image continuous_fst).isBounded.exists_norm_le
      refine ⟨⌈R⌉₊ + 1, fun t ht => ?_⟩
      refine (slices_congr fun y => image_eq_zero_of_notMem_tsupport fun h => ?_).trans
        (congrFun (congrArg Prod.snd (map_zero D.pathLinear.symm)) t)
      have h1 := hR t ⟨(t, y), h, rfl⟩
      push_cast at ht
      linarith [Nat.le_ceil R, (Real.norm_eq_abs t).symm.le]⟩

/-- **The norms of the slices** of a smooth pair with compact support. -/
theorem exists_lineNorm_slicePaths_le (k : ℕ) : ∃ C : ℝ≥0, ∀ v : D.spinc.pairs.testSections,
    ENNReal.ofReal (lineNorm D.frame k (D.slicePaths v).1) ≤
      C * eLpNorm (D.spinc.pairs.orderSize k v.1) 2 D.metric.cylinder.volume := by
  obtain ⟨C, hC⟩ := exists_lineNorm_le_eLpNorm D.isLocalFrameOn k
  obtain ⟨C', hC'⟩ := D.exists_supSize_slices_le k
  refine ⟨C * C', fun v => ((hC (D.slicePaths v)).1).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun p => hC' v.1 v.2.1 p) 2)

/-- Paths of pairs with compact support in the time as smooth values of the equations. -/
def pathSections : linePaths D.Slice →ₗ[ℝ] D.spinc.targets.testSections :=
  LinearMap.codRestrict _ (D.pathLinear.toLinearMap ∘ₗ .inr ℝ _ _ ∘ₗ Submodule.subtype _)
    fun z => ⟨isSmooth_targets.2 (isSmooth_pathEquiv.2
      (contMDiff_const.prodMk_space (z.2.1.1.prodMk_space z.2.1.2))), by
      obtain ⟨N, hN⟩ := z.2.2
      refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) N).prod isCompact_univ)
        fun p hp => ?_
      have h : D.pathLinear (0, fun _ => z.1 p.1) p = 0 := by
        rw [hN _ (by by_contra h; exact hp ⟨by simpa using (not_le.1 h).le, mem_univ _⟩)]
        exact congrFun (map_zero D.pathLinear) p
      exact h⟩

/-- **Paths of pairs** with compact support in the time as sections of class `L²_1` of the values of
the equations. -/
def pathJet : linePaths D.Slice →ₗ[ℝ] D.spinc.targets.jets :=
  D.spinc.targets.toJet.toLinearMap ∘ₗ D.spinc.targets.testJet ∘ₗ D.pathSections

theorem isJet_pathJet (z : linePaths D.Slice) :
    D.spinc.targets.IsJet (D.pathJet z).1 (D.pathEquiv (0, z.1)) :=
  (InstantonKnot.MetricBundle.isSecondJet_testJet (D.pathSections z)).fst

/-- The derivatives of the pair of a path. -/
theorem exists_eLpNorm_pathEquiv_le (k : ℕ) : ∃ C : ℝ≥0, ∀ z : linePaths D.Slice,
    eLpNorm (D.spinc.targets.orderSize k (D.pathEquiv (0, z.1))) 2 D.metric.cylinder.volume ≤
      C * ENNReal.ofReal (lineNorm D.frame k z.1) := by
  obtain ⟨C, hC⟩ := exists_lineNorm_le_eLpNorm D.isLocalFrameOn k
  obtain ⟨C', hC'⟩ := D.exists_orderSize_targets_le k
  have he := isLocalFrameOn_cylinderFrame D.isLocalFrameOn
  refine ⟨C' * ‖ContinuousLinearMap.inr ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])‖₊ * C, fun z => ?_⟩
  have hz := contMDiff_cylinderField z.2.1
  rw [ENNReal.coe_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl (hC z).2)
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun p => ?_) 2
  refine (hC' (0, z.1) (contMDiff_const.prodMk_space hz) p).trans ?_
  rw [enorm_eq_self, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl
    (supSize_clm_le he (ContinuousLinearMap.inr ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])) hz)

/-- **The norms of sections of class `L²_2`** bound those of their slices. -/
theorem exists_lineNorm_le_norm_testJet : ∃ C : ℝ, ∀ v : D.spinc.pairs.testSections,
    lineNorm D.frame 2 (D.slicePaths v).1 ≤ C * ‖D.spinc.pairs.testJet v‖ := by
  obtain ⟨C, hC⟩ := D.exists_lineNorm_slicePaths_le 2
  exact ⟨C * 3, fun v => le_norm_of_le_eLpNorm_orderSize (isSecondJet_testJet v) (hC v)⟩

/-- **The norms of the sections of paths** are bounded by those of the paths. -/
theorem exists_norm_pathJet_le {k : ℕ} (hk : 1 ≤ k) : ∃ C : ℝ, ∀ z : linePaths D.Slice,
    ‖D.pathJet z‖ ≤ C * lineNorm D.frame k z.1 := by
  obtain ⟨C, hC⟩ := D.exists_eLpNorm_pathEquiv_le k
  refine ⟨2 * C, fun z => norm_le_of_eLpNorm_orderSize_le (D.isJet_pathJet z) (Real.sqrt_nonneg _)
    (le_trans (eLpNorm_mono_enorm fun p => ?_) (hC z))⟩
  exact orderSize_le_orderSize hk

/-- The norms in square mean of the sections of paths are bounded by those of the paths. -/
theorem exists_norm_jetValue_pathJet_le : ∃ C : ℝ, ∀ z : linePaths D.Slice,
    ‖D.spinc.targets.jetValue (D.pathJet z)‖ ≤ C * lineNorm D.frame 0 z.1 := by
  obtain ⟨C, hC⟩ := D.exists_eLpNorm_pathEquiv_le 0
  exact ⟨C, fun z => norm_jetValue_le_of_eLpNorm_orderSize_le (D.isJet_pathJet z)
    (Real.sqrt_nonneg _) (hC z)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
