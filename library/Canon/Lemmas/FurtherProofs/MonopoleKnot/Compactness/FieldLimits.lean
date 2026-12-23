/-
Pairs that converge smoothly are those that converge in all Sobolev norms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms

/-!
# Smooth limits of pairs

On a closed three-manifold pairs converge uniformly with all derivatives if and only if they
converge in all Sobolev norms.

## Main results

* `FurtherProofs.MonopoleKnot.tendsSmoothly_iff_isSupClose`: smooth limits of functions.
* `FurtherProofs.MonopoleKnot.tendsToField_iff`: smooth limits of pairs.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold Filter MonopoleFloer
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l : Filter ℝ}
include he

/-- **Smooth convergence** is uniform convergence of all orders. -/
theorem tendsSmoothly_iff_isSupClose {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Y → V} {g : Y → V} (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f t))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) :
    TendsSmoothly e l f g ↔ ∀ k, IsSupClose e univ k l f fun _ => g := by
  constructor
  · intro h k
    induction k generalizing f g with
    | zero =>
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      rcases eq_or_ne ε ⊤ with rfl | hε'
      · exact Eventually.of_forall fun _ => le_top
      filter_upwards [h [] ε.toReal (ENNReal.toReal_pos hε.ne' hε')] with t ht
      refine iSup₂_le fun y _ => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_of_le_toReal (ht y).le
    | succ k ih =>
      have h1 (i : Fin 3) : Tendsto (fun t => supSize e univ k (frameDeriv e i (f t - g))) l
          (𝓝 0) := by
        have h2 := contMDiff_totalSpace_of_isLocalFrameOn he i
        refine (ih (fun t => contMDiff_frameDeriv h2 (hf t)) (contMDiff_frameDeriv h2 hg)
          fun w => ?_).congr fun t => ?_
        · simpa [iteratedFrameDeriv] using h (w ++ [i])
        · exact congrArg _ (foldr_frameDeriv_sub he (hf t) hg [i]).symm
      have h3 := Tendsto.add (ih hf hg h) (tendsto_finsetSum Finset.univ fun i _ => h1 i)
      simpa [IsSupClose, supSize_succ] using h3
  · intro h w ε hε
    filter_upwards [(h w.length).eventually_lt_const (ENNReal.ofReal_pos.2 hε)] with t ht y
    have h1 := (enorm_le_supSize (e := e) (k := 0) (mem_univ y)).trans
      (supSize_foldr_le (K := univ) 0 w (f t - g))
    rw [foldr_frameDeriv_sub he (hf t) hg, zero_add, ← ofReal_norm] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (h1.trans_lt ht)

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The uniform norms of a pair and its Sobolev norms bound each other. -/
theorem exists_supSize_le_fieldNorm (k : ℕ) : ∃ C : ℝ≥0, ∀ x : MonopoleFloer.Field Y,
    IsSmoothField x →
      supSize e univ k (fun y => (x.1 y, x.2 y)) ≤ C * ENNReal.ofReal (fieldNorm e (k + 4) x) ∧
      ENNReal.ofReal (fieldNorm e k x) ≤ C * supSize e univ k (fun y => (x.1 y, x.2 y)) := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hi : ({1 / 2} : Set ℝ) ×ˢ (univ : Set Y) ⊆ interior (Icc 0 1 ×ˢ univ) := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩) subset_rfl
  obtain ⟨A, hA⟩ := exists_pathNormNat_le he (k + 4)
  obtain ⟨B, hB⟩ := exists_supSize_le hc (isCompact_singleton.prod isCompact_univ) hi k
    ((Fin 3 → ℝ) × ℍ[ℝ])
  obtain ⟨A', hA'⟩ := exists_pathNormNat_le he k
  obtain ⟨B', hB'⟩ := exists_sobolevSize_le hc hI k ((Fin 3 → ℝ) × ℍ[ℝ])
  have hr : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  rw [hr] at hB
  refine ⟨B * A + A' * B', fun x hx => ?_⟩
  have hz : IsSmoothFamily fun _ : ℝ => x := isSmoothFamily_const hx
  have hs := contMDiff_cylinderField hz
  have h1 := (hA _ hz).2
  have h2 := (hA' _ hz).1
  rw [pathNormNat_const] at h1 h2
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
  constructor
  · refine (supSize_slice_le he hs (1 / 2) k).trans ((hB _ hs).trans ?_)
    refine (mul_le_mul_right h1 (B : ℝ≥0∞)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · refine h2.trans ((mul_le_mul_right ((hB' _ hs).trans (mul_le_mul_right (supSize_comp_snd_le he
      (hx.1.prodMk_space hx.2) (Icc 0 1 ×ˢ univ) k) (B' : ℝ≥0∞))) (A' : ℝ≥0∞)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left le_add_self _

/-- **Pairs converge smoothly** if and only if they converge in all Sobolev norms. -/
theorem tendsToField_iff {z : ℝ → MonopoleFloer.Field Y} {x : MonopoleFloer.Field Y}
    (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x) : TendsToField e l z x ↔
      ∀ k, Tendsto (fun t => fieldNorm e k (z t - x)) l (𝓝 0) := by
  have hs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun y => ((z t).1 y, (z t).2 y) :=
    (hz t).1.prodMk_space (hz t).2
  have hx' : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun y => (x.1 y, x.2 y) :=
    hx.1.prodMk_space hx.2
  have h1 : TendsToField e l z x ↔
      ∀ k, IsSupClose e univ k l (fun t y => ((z t).1 y, (z t).2 y)) fun _ y => (x.1 y, x.2 y) := by
    rw [TendsToField, tendsSmoothly_iff_isSupClose he (fun t => (hz t).1) hx.1,
      tendsSmoothly_iff_isSupClose he (fun t => (hz t).2) hx.2, ← forall_and]
    exact forall_congr' fun k => ⟨fun h => h.1.prodMk he (fun t => (hz t).1) (fun _ => hx.1)
      (fun t => (hz t).2) (fun _ => hx.2) h.2, fun h =>
        ⟨h.clm he hs (fun _ => hx') (.fst ℝ _ _), h.clm he hs (fun _ => hx') (.snd ℝ _ _)⟩⟩
  have hd (t : ℝ) : IsSmoothField (z t - x) := ⟨(hz t).1.sub hx.1, (hz t).2.sub hx.2⟩
  rw [h1]
  refine ⟨fun h k => ?_, fun h k => ?_⟩ <;> obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he k
  · have h2 := tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C)) (h k)
      (Eventually.of_forall fun t => (hC _ (hd t)).2)
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).congr fun t => ?_
    exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  · have h2 := ENNReal.tendsto_ofReal (h (k + 4))
    rw [ENNReal.ofReal_zero] at h2
    exact tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C)) h2
      (Eventually.of_forall fun t => (hC _ (hd t)).1)

omit he [T2Space Y] [CompactSpace Y] in
/-- Norms that are eventually small tend to zero. -/
theorem tendsto_fieldNorm_zero {α : Type*} {l : Filter α} {k : ℕ} {y : α → MonopoleFloer.Field Y}
    (h : ∀ ε > 0, ∀ᶠ a in l, fieldNorm e k (y a) ≤ ε) :
    Tendsto (fun a => fieldNorm e k (y a)) l (𝓝 0) :=
  tendsto_order.2 ⟨fun _ ha => .of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _), fun ε hε =>
    (h (ε / 2) (half_pos hε)).mono fun _ ha => ha.trans_lt (half_lt_self hε)⟩

/-- Pairs that are near a pair in all norms tend to it. -/
theorem tendsToField_of_eventually_le {w : ℝ → MonopoleFloer.Field Y}
    (hw : ∀ s, IsSmoothField (w s)) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : ∀ k, ∀ ε > 0, ∀ᶠ s in l, fieldNorm e k (w s - x) ≤ ε) : TendsToField e l w x :=
  (tendsToField_iff he hw hx).2 fun k => tendsto_fieldNorm_zero (h k)

/-- Pairs that converge in all Sobolev norms converge as paths which do not depend on the time. -/
theorem tendsToPath_const {y : ℕ → MonopoleFloer.Field Y} (hy : ∀ n, IsSmoothField (y n))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : ∀ k, Tendsto (fun n => fieldNorm e k (y n - x)) atTop (𝓝 0)) (J : Set ℝ) :
    TendsToPath e J (fun n _ => y n) fun _ => x := by
  refine tendsToPath_of_isSupClose he (fun n => isSmoothFamily_const (hy n))
    (isSmoothFamily_const hx) fun a _ b _ k => ?_
  obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he k
  have h1 := ENNReal.tendsto_ofReal (h (k + 4))
  rw [ENNReal.ofReal_zero] at h1
  refine tendsto_zero_of_le_mul (ENNReal.coe_ne_top (r := C)) h1 (.of_forall fun n => ?_)
  have hd : IsSmoothField (y n - x) := ⟨(hy n).1.sub hx.1, (hy n).2.sub hx.2⟩
  exact (supSize_comp_snd_le he (hd.1.prodMk_space hd.2) _ k).trans (hC _ hd).1

end FurtherProofs.MonopoleKnot
