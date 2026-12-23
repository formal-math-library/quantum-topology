/-
The terms of tame perturbations along trajectories in any gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CovariantNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevProduct
import Canon.Lemmas.SeibergWitten.Direction

/-!
# The terms of tame perturbations

Let the paths of fields `w n`, with time components `c n`, be bounded in the Sobolev norm of order
one over `[a, b] × Y`.  Then so are the values of tame perturbations, over compact sets inside; and
if the paths converge in an order from one on, so do the values.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_sobolevSize_le`: the values are bounded.
* `FurtherProofs.MonopoleKnot.IsTameFamily.tendsto_sobolevSize`: the values converge.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory MonopoleFloer Filter SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Every time lies in a piece of length one. -/
private theorem exists_piece {a b t : ℝ} (hab : a + 1 < b) (h : t ∈ Ioo a b) :
    ∃ s, a < s ∧ s < t ∧ t < s + 1 ∧ s + 1 < b := by
  obtain ⟨s, hs, hs'⟩ : ∃ s, max a (t - 1) < s ∧ s < min t (b - 1) :=
    exists_between (max_lt (lt_min h.1 (by linarith)) (lt_min (by linarith) (by linarith [h.2])))
  rw [max_lt_iff] at hs
  rw [lt_min_iff] at hs'
  exact ⟨s, hs.1, hs'.1, by linarith, by linarith⟩

/-- A path after a shift of the time. -/
theorem slabField_comp_add {Y : Type*} (s : ℝ) (c : ℝ → Y → ℝ) (w : ℝ → MonopoleFloer.Field Y) :
    (fun p : ℝ × Y => slabField c w (p.1 + s, p.2)) =
      slabField (fun t => c (t + s)) fun t => w (t + s) := rfl

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

include he in
/-- The norms of differences over pieces of length one. -/
theorem exists_pathNormNat_sub_le (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (s : ℝ) (w w' : ℝ → MonopoleFloer.Field Y), IsSmoothFamily w → IsSmoothFamily w' →
      ENNReal.ofReal (pathNormNat e k ((fun t => w (t + s)) - fun t => w' (t + s))) ≤ C *
        sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) k (slabField 0 w - slabField 0 w') ∧
      sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) k (slabField 0 w - slabField 0 w') ≤
        C * ENNReal.ofReal (pathNormNat e k ((fun t => w (t + s)) - fun t => w' (t + s))) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hT := isLocalFrameOn_cylinderFrame he
  obtain ⟨C, hC⟩ := exists_pathNormNat_le he k
  obtain ⟨D, hD⟩ := exists_sobolevSize_apply_le hT hK (contMDiff_const (c := fieldToPair)) k
  obtain ⟨D', hD'⟩ := exists_sobolevSize_apply_le hT hK (contMDiff_const (c := pairToField)) k
  refine ⟨C * D + C * D', fun s w w' hw hw' => ?_⟩
  set z : ℝ → MonopoleFloer.Field Y := (fun t => w (t + s)) - fun t => w' (t + s)
  have hz : IsSmoothFamily z :=
    ⟨(contMDiff_comp_add s hw.1).sub (contMDiff_comp_add s hw'.1),
      (contMDiff_comp_add s hw.2).sub (contMDiff_comp_add s hw'.2)⟩
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun _ : ℝ × Y => (0 : ℝ) := contMDiff_const
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (slabField 0 w - slabField 0 w') :=
    (contMDiff_slabField h0 hw).sub (contMDiff_slabField h0 hw')
  have h1 := sobolevSize_comp_add he s (K := Icc s (s + 1) ×ˢ univ)
    (measurableSet_Icc.prod MeasurableSet.univ) k hd
  have h2 : (fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' (Icc s (s + 1) ×ˢ univ) = Icc 0 1 ×ˢ univ := by
    ext p
    simp [add_comm]
  have h3 : (fun p : ℝ × Y => (slabField 0 w - slabField 0 w') (p.1 + s, p.2)) =
      fun p => fieldToPair (cylinderField z p) := funext fun p =>
    (map_sub fieldToPair (cylinderField (fun t => w (t + s)) p)
      (cylinderField (fun t => w' (t + s)) p)).symm
  rw [h2, h3] at h1
  have h4 := hD (cylinderField z) (contMDiff_cylinderField hz)
  have h5 : sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField z) ≤ D' *
      sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k fun p => fieldToPair (cylinderField z p) :=
    hD' _ (fieldToPair.contDiff.contMDiff.comp (contMDiff_cylinderField hz))
  rw [← h1]
  push_cast
  constructor
  · calc ENNReal.ofReal (pathNormNat e k z)
        ≤ C * (D' * sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k
          fun p => fieldToPair (cylinderField z p)) := (hC z hz).1.trans (by gcongr)
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact le_add_self
  · refine h4.trans ((mul_le_mul_right (hC z hz).2 _).trans ?_)
    rw [← mul_assoc, mul_comm (D : ℝ≥0∞)]
    gcongr
    exact le_self_add

variable {m : ℕ∞} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The terms of the perturbation converge with the paths, over long slabs. -/
private theorem IsTameFamily.tendsto_sobolevSize_of_long (hp : IsTameFamily he u m p) {a b : ℝ}
    (hab : a + 1 < b) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hw : ∀ n, IsSmoothFamily (w n)) (h : ∀ K ⊆ Ioo a b ×ˢ univ, IsCompact K →
      Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
        (slabField 0 (w m.1) - slabField 0 (w m.2))) atTop (𝓝 0))
    {K : Set (ℝ × Y)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ) :
    Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
      ((slabField 0 fun t => p (l m.1) t (w m.1 t)) - slabField 0 fun t => p (l m.2) t (w m.2 t)))
        atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_pathNormNat_sub_le he k
  refine tendsto_sobolevSize_of_nhds hK fun x hx => ?_
  obtain ⟨s, has, hsx, hxs, hsb⟩ := exists_piece hab (hKab hx).1
  refine ⟨Icc s (s + 1) ×ˢ univ, prod_mem_nhds (Icc_mem_nhds hsx hxs) univ_mem, ?_⟩
  have h1 := ENNReal.Tendsto.const_mul (a := C) (h (Icc s (s + 1) ×ˢ univ)
    (prod_mono (Icc_subset_Ioo has hsb) subset_rfl) (isCompact_Icc.prod isCompact_univ))
      (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun m => (hC s (w m.1) (w m.2) (hw _) (hw _)).1)
  have h3 := ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_ofReal
    (hp.cauchy k s l (fun n t => w n (t + s)) hk hkm hl
      (fun n => ⟨contMDiff_comp_add s (hw n).1, contMDiff_comp_add s (hw n).2⟩)
      (h2.congr fun m => ENNReal.toReal_ofReal (Real.sqrt_nonneg _)))) (Or.inr ENNReal.coe_ne_top)
  rw [ENNReal.ofReal_zero, mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun m => (hC s _ _ (hp.smooth _ _ (hw m.1)) (hp.smooth _ _ (hw m.2))).2

/-- The terms of the perturbation are bounded with the paths, over long slabs. -/
private theorem IsTameFamily.exists_sobolevSize_le_of_long (hp : IsTameFamily he u m p)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {a b : ℝ} (hab : a + 1 < b) {c : ℕ → ℝ → Y → ℝ} {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    (hw : ∀ n, IsSmoothFamily (w n)) {D : ℝ≥0}
    (hD : ∀ n, sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 1 (slabField (c n) (w n)) ≤ D)
    {K : Set (ℝ × Y)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ) :
    ∃ C : ℝ≥0, ∀ n, sobolevSize (cylinderFrame e) K 1 (slabField 0 fun t => p n t (w n t)) ≤ C := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hdir := contMDiff_direction he u hu hu0
  refine exists_sobolevSize_le_of_nhds hK fun x hx => ?_
  obtain ⟨s, has, hsx, hxs, hsb⟩ := exists_piece hab (hKab hx).1
  obtain ⟨δ, hδ, hδx⟩ := exists_between (show 0 < x.1 - s by linarith)
  obtain ⟨δ', hδx', hδ'⟩ := exists_between (show x.1 - s < 1 by linarith)
  refine ⟨Icc (δ + s) (δ' + s) ×ˢ univ,
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem, ?_⟩
  obtain ⟨R, hR⟩ := exists_covariantNormSq_add_le (he := he) hdir D
  obtain ⟨C₀, hC₀⟩ := hp.covariant_bound R
  obtain ⟨C, hC⟩ := exists_sobolevSize_le_of_covariantNormSq_le hdir
    (fun x => direction_sq_add_sq_add_sq he u (hu0 x)) (K := Icc δ δ' ×ˢ univ)
    (isCompact_Icc.prod isCompact_univ) (prod_mono (Icc_subset_Ioo hδ hδ') subset_rfl) D
    (|C₀| + 1).toNNReal
  have hr : C₀ ≤ ((|C₀| + 1).toNNReal : ℝ) ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    nlinarith [le_abs_self C₀, abs_nonneg C₀]
  have hpre (r r' : ℝ) : (fun p : ℝ × Y => (p.1 + s, p.2)) ⁻¹' (Icc (r + s) (r' + s) ×ˢ univ) =
      Icc r r' ×ˢ univ := by
    ext p
    simp
  refine ⟨C, fun n => ?_⟩
  have hc' := contMDiff_comp_add s (hc n)
  have hw' : IsSmoothFamily fun t => w n (t + s) :=
    ⟨contMDiff_comp_add s (hw n).1, contMDiff_comp_add s (hw n).2⟩
  have hv := hp.smooth n (w n) (hw n)
  have h1 := sobolevSize_comp_add he s (K := Icc (0 + s) (1 + s) ×ˢ univ)
    (measurableSet_Icc.prod MeasurableSet.univ) 1 (contMDiff_slabField (hc n) (hw n))
  have h2 := sobolevSize_comp_add he s (K := Icc (δ + s) (δ' + s) ×ˢ univ)
    (measurableSet_Icc.prod MeasurableSet.univ) 1
    (contMDiff_slabField (c := 0) contMDiff_const hv)
  rw [hpre, slabField_comp_add] at h1 h2
  have h3 : sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) 1
      (slabField (fun t => c n (t + s)) fun t => w n (t + s)) ≤ D :=
    h1.trans_le ((sobolevSize_mono (prod_mono (Icc_subset_Icc (by linarith) (by linarith))
      subset_rfl)).trans (hD n))
  have h4 := (hC₀ n s _ _ hc' hw' (hR _ _ hc' hw' h3)).trans hr
  have h5 := hC _ _ (fun t => p n (t + s) (w n (t + s))) hc' hw'
    ⟨contMDiff_comp_add s hv.1, contMDiff_comp_add s hv.2⟩ h3 h4
  exact h2.symm.trans_le h5

/-! ### Short slabs -/

/-- A compact part of an open slab has a cut-off that depends on the time. -/
private theorem exists_timeCutoff {Y : Type*} [TopologicalSpace Y] {a b : ℝ} {K : Set (ℝ × Y)}
    (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ) : ∃ (χ : ℝ → ℝ) (U L : Set ℝ),
      ContDiff ℝ ∞ χ ∧ IsOpen U ∧ K ⊆ U ×ˢ univ ∧ (∀ t ∈ U, χ t = 1) ∧ IsCompact L ∧
        L ⊆ Ioo a b ∧ tsupport χ ⊆ L := by
  have h0 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  obtain ⟨L, hL, hKL, hLab⟩ := exists_compact_between h0 isOpen_Ioo
    (image_subset_iff.2 fun x hx => (hKab hx).1)
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ)
    h0.isClosed hKL
  obtain ⟨U, hU, hKU, hU1⟩ := (eventually_nhdsSet_iff_exists).1 h1
  exact ⟨χ, U, L, χ.contMDiff.contDiff, hU, fun x hx => ⟨hKU (mem_image_of_mem _ hx), trivial⟩, hU1,
    hL, hLab, closure_minimal (fun t ht => by_contra fun h => ht (h2 t h)) hL.isClosed⟩

/-- Paths cut off in the time are smooth. -/
private theorem isSmoothFamily_cutoff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) : IsSmoothFamily fun t => χ t • w t :=
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 :=
    hχ.contMDiff.comp contMDiff_fst
  ⟨h.smul hw.1, h.smul hw.2⟩

/-- The support of a function of the time. -/
private theorem tsupport_time {Y : Type*} [TopologicalSpace Y] {χ : ℝ → ℝ} {L : Set ℝ}
    (hL : IsCompact L) (h : tsupport χ ⊆ L) : tsupport (fun p : ℝ × Y => χ p.1) ⊆ L ×ˢ univ :=
  closure_minimal (fun _ hp => ⟨h (subset_tsupport _ hp), trivial⟩) (hL.isClosed.prod isClosed_univ)

/-- Slabs cut off in the time. -/
private theorem slabField_cutoff {Y : Type*} (χ : ℝ → ℝ) (c : ℝ → Y → ℝ)
    (w : ℝ → MonopoleFloer.Field Y) (x : ℝ × Y) :
    slabField (fun t y => χ t * c t y) (fun t => χ t • w t) x = χ x.1 • slabField c w x := by
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  refine Fin.cases rfl (fun i => rfl) i

set_option maxSynthPendingDepth 3 in
/-- **The terms of the perturbation converge** with the paths. -/
theorem IsTameFamily.tendsto_sobolevSize (hp : IsTameFamily he u m p) {a b : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hw : ∀ n, IsSmoothFamily (w n)) (h : ∀ K ⊆ Ioo a b ×ˢ univ, IsCompact K →
      Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
        (slabField 0 (w m.1) - slabField 0 (w m.2))) atTop (𝓝 0))
    {K : Set (ℝ × Y)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ) :
    Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
      ((slabField 0 fun t => p (l m.1) t (w m.1 t)) - slabField 0 fun t => p (l m.2) t (w m.2 t)))
        atTop (𝓝 0) := by
  obtain ⟨χ, U, L, hχ, hU, hKU, hU1, hL, hLab, hχL⟩ := exists_timeCutoff hK hKab
  obtain ⟨C, hC⟩ := exists_sobolevSize_smul_le (isLocalFrameOn_cylinderFrame he)
    (hL.prod isCompact_univ) (hχ.contMDiff.comp contMDiff_fst) (tsupport_time hL hχL) k PairSpace
  have hab : min a b - 1 + 1 < max a b + 1 := by linarith [min_le_max (a := a) (b := b)]
  have hsub : Ioo a b ⊆ Ioo (min a b - 1) (max a b + 1) :=
    Ioo_subset_Ioo (by linarith [min_le_left a b]) (by linarith [le_max_right a b])
  have h1 := hp.tendsto_sobolevSize_of_long he hab hk hkm hl (w := fun n t => χ t • w n t)
    (fun n => isSmoothFamily_cutoff hχ (hw n)) (fun K' _ _ => ?_) hK
      (hKab.trans (prod_mono hsub le_rfl))
  · refine h1.congr fun m => sobolevSize_congr_of_subset hK.measurableSet (hU.prod isOpen_univ) hKU
      (fun x hx => ?_) k
    simp [slabField, hU1 x.1 hx.1]
  · have h2 := ENNReal.Tendsto.const_mul (a := C) (h _ (prod_mono hLab le_rfl)
      (hL.prod isCompact_univ)) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun m => (sobolevSize_mono (subset_univ _)).trans ((le_of_eq ?_).trans (hC _
        ((contMDiff_slabField contMDiff_const (hw m.1)).sub
          (contMDiff_slabField contMDiff_const (hw m.2)))))
    refine congrArg _ (funext fun x => ?_)
    have h3 (n : ℕ) := slabField_cutoff χ 0 (w n) x
    simp only [Pi.zero_apply, mul_zero] at h3
    exact (congrArg₂ (· - ·) (h3 m.1) (h3 m.2)).trans (smul_sub _ _ _).symm

set_option maxSynthPendingDepth 3 in
/-- **The terms of the perturbation are bounded** with the paths. -/
theorem IsTameFamily.exists_sobolevSize_le (hp : IsTameFamily he u m p)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {a b : ℝ} {c : ℕ → ℝ → Y → ℝ} {w : ℕ → ℝ → MonopoleFloer.Field Y}
    (hc : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c n p.1 p.2)
    (hw : ∀ n, IsSmoothFamily (w n)) {D : ℝ≥0}
    (hD : ∀ n, sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) 1 (slabField (c n) (w n)) ≤ D)
    {K : Set (ℝ × Y)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ) :
    ∃ C : ℝ≥0, ∀ n, sobolevSize (cylinderFrame e) K 1 (slabField 0 fun t => p n t (w n t)) ≤ C := by
  obtain ⟨χ, U, L, hχ, hU, hKU, hU1, hL, hLab, hχL⟩ := exists_timeCutoff hK hKab
  have hχ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 :=
    hχ.contMDiff.comp contMDiff_fst
  obtain ⟨C, hC⟩ := exists_sobolevSize_smul_le (isLocalFrameOn_cylinderFrame he)
    (hL.prod isCompact_univ) hχ' (tsupport_time hL hχL) 1 PairSpace
  have hab : min a b - 1 + 1 < max a b + 1 := by linarith [min_le_max (a := a) (b := b)]
  have hsub : Ioo a b ⊆ Ioo (min a b - 1) (max a b + 1) :=
    Ioo_subset_Ioo (by linarith [min_le_left a b]) (by linarith [le_max_right a b])
  have hD' (n : ℕ) : sobolevSize (cylinderFrame e) (Icc (min a b - 1) (max a b + 1) ×ˢ univ) 1
      (slabField (fun t y => χ t * c n t y) fun t => χ t • w n t) ≤ (C * D : ℝ≥0) := by
    rw [funext (slabField_cutoff χ (c n) (w n)), ENNReal.coe_mul]
    refine (sobolevSize_mono (subset_univ _)).trans
      ((hC _ (contMDiff_slabField (hc n) (hw n))).trans (mul_le_mul_right ?_ _))
    exact (sobolevSize_mono (prod_mono (hLab.trans Ioo_subset_Icc_self) le_rfl)).trans (hD n)
  obtain ⟨C', hC'⟩ := hp.exists_sobolevSize_le_of_long he hu hu0 hab (fun n => hχ'.mul (hc n))
    (fun n => isSmoothFamily_cutoff hχ (hw n)) hD' hK (hKab.trans (prod_mono hsub le_rfl))
  refine ⟨C', fun n => (sobolevSize_congr_of_subset hK.measurableSet (hU.prod isOpen_univ) hKU
    (fun x hx => ?_) 1).trans_le (hC' n)⟩
  simp [slabField, hU1 x.1 hx.1]

end FurtherProofs.MonopoleKnot
