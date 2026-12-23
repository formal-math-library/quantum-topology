/-
The covariant derivatives of a field along loops.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Spread
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series

/-!
# Covariant derivatives of fields along loops

The products of smooth sections with functions of smooth coordinates have covariant derivatives
bounded by the derivatives of the functions.  A one-form with given values along the loops is a sum
of such products.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_comp_smul_le`: products.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_orderSize_push_le`: fields along loops.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {s : M → V}

/-- The product of the derivative of a smooth function with a smooth section is smooth. -/
theorem isSmooth_tensorDeriv {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hs : F.IsSmooth s) :
    F.forms.IsSmooth fun x => T.tensorDeriv V φ x (s x) := by
  have h : (fun x => T.tensorDeriv V φ x (s x)) =
      fun x => F.gradient (fun y => φ y • s y) x - φ x • F.gradient s x := funext fun x => by
    rw [gradient_smul (hφ.mdifferentiableAt (by simp)) (hs.isDiffAt x), add_sub_cancel_left]
  rw [h]
  exact (isSmooth_gradient (hs.smul hφ)).sub ((isSmooth_gradient hs).smul hφ)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Multiples of a smooth section are bounded on compact sets. -/
private theorem exists_enorm_smul_le {L : Set M} (hL : IsCompact L) (hs : F.IsSmooth s) :
    ∃ C : ℝ≥0, ∀ x ∈ L, ∀ c : ℝ, ‖c • s x‖ₑ ≤ C * ‖c‖ₑ := by
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hs.continuous_norm.continuousOn
  refine ⟨C.toNNReal, fun x hx c => ?_⟩
  rw [enorm_smul, mul_comm, ← ofReal_norm (s x)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))) _

/-- **Products of a section with functions** of smooth coordinates: their covariant derivatives are
bounded by the derivatives of the functions, on compact sets. -/
theorem exists_orderSize_comp_smul_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {θ : M → P} (hθ : ContMDiff I 𝓘(ℝ, P) ∞ θ) {L : Set M}
    (hL : IsCompact L) (m : ℕ) (hs : F.IsSmooth s) : ∃ C : ℝ≥0, ∀ w : P → ℝ, ContDiff ℝ ∞ w →
      ∀ x ∈ L, F.orderSize m (fun y => w (θ y) • s y) x ≤
        C * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i w (θ x)‖ₑ := by
  have hz (w : P → ℝ) (p : P) : ‖w p‖ₑ = ‖iteratedFDeriv ℝ 0 w p‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]
  induction m generalizing V with
  | zero =>
    obtain ⟨C, hC⟩ := exists_enorm_smul_le hL hs
    refine ⟨C, fun w _ x hx => (hC x hx _).trans_eq ?_⟩
    rw [hz, zero_add, Finset.sum_range_one]
  | succ m ih =>
    obtain ⟨C, hC⟩ := exists_enorm_smul_le hL hs
    set b := finBasis ℝ P
    set φ : Fin (finrank ℝ P) → M → ℝ := fun a x => b.coord a (θ x)
    have hφ (a : Fin (finrank ℝ P)) : ContMDiff I 𝓘(ℝ) ∞ (φ a) :=
      (LinearMap.toContinuousLinearMap (b.coord a)).contMDiff.comp hθ
    obtain ⟨C₁, hC₁⟩ := ih (isSmooth_gradient hs)
    choose D hD using fun a => ih (isSmooth_tensorDeriv (hφ a) hs)
    refine ⟨C + (C₁ + ∑ a, D a * ‖b a‖₊), fun w hw x hx => ?_⟩
    have hwa (a : Fin (finrank ℝ P)) : ContDiff ℝ ∞ fun p => fderiv ℝ w p (b a) :=
      (hw.fderiv_right (by simp)).clm_apply contDiff_const
    have hwθ {v : P → ℝ} (hv : ContDiff ℝ ∞ v) : ContMDiff I 𝓘(ℝ) ∞ fun y => v (θ y) :=
      hv.contMDiff.comp hθ
    have h1 : F.gradient (fun y => w (θ y) • s y) = fun y => w (θ y) • F.gradient s y +
        ∑ a, fderiv ℝ w (θ y) (b a) • T.tensorDeriv V (φ a) y (s y) := funext fun y => by
      rw [gradient_smul ((hwθ hw).mdifferentiableAt (by simp)) (hs.isDiffAt y)]
      refine congrArg _ (PiLp.ext fun i => ?_)
      have hθy := hθ.mdifferentiableAt (x := y) (by simp)
      set v : P := mfderiv I 𝓘(ℝ, P) θ y (T.frame i y)
      have h3 {u : P → ℝ} (hu : ContDiff ℝ ∞ u) :
          frameDeriv T.frame i (fun y => u (θ y)) y = fderiv ℝ u (θ y) v := by
        show mfderiv I 𝓘(ℝ) (u ∘ θ) y (T.frame i y) = _
        rw [mfderiv_comp y ((hu.differentiable (by simp) (θ y)).mdifferentiableAt) hθy,
          mfderiv_eq_fderiv]
        rfl
      have h4 (a : Fin (finrank ℝ P)) : frameDeriv T.frame i (φ a) y = b.coord a v :=
        (h3 (LinearMap.toContinuousLinearMap (b.coord a)).contDiff).trans (by
          rw [ContinuousLinearMap.fderiv]
          rfl)
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, T.tensorDeriv_apply, h3 hw, h4,
        smul_smul, ← Finset.sum_smul]
      congr 1
      conv_lhs => rw [← b.sum_repr v, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm, b.coord_apply]
    rw [orderSize_succ, h1]
    have h2 (a : Fin (finrank ℝ P)) : ∑ i ∈ Finset.range (m + 1),
        ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ w p (b a)) (θ x)‖ₑ ≤
          ‖b a‖₊ * ∑ i ∈ Finset.range (m + 2), ‖iteratedFDeriv ℝ i w (θ x)‖ₑ := by
      rw [Finset.sum_range_succ' _ (m + 1), mul_add, Finset.mul_sum]
      refine le_add_right (Finset.sum_le_sum fun i _ => ?_)
      rw [show (fun p => fderiv ℝ w p (b a)) = ContinuousLinearMap.apply ℝ ℝ (b a) ∘ fderiv ℝ w
        from rfl, ContinuousLinearMap.iteratedFDeriv_comp_left _ (hw.fderiv_right
          (m := ∞) (by simp)).contDiffAt (mod_cast le_top)]
      refine enorm_le_coe.2 ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T =>
          (T.le_opNorm (b a)).trans_eq (mul_comm _ _)) ?_ (norm_nonneg _) (norm_nonneg _)))
      exact norm_iteratedFDeriv_fderiv.le
    refine (add_le_add (hC x hx _) ((orderSize_add_le m ((isSmooth_gradient hs).smul (hwθ hw))
      (isSmooth_sum _ fun a => (isSmooth_tensorDeriv (hφ a) hs).smul (hwθ (hwa a))) x).trans
        (add_le_add (hC₁ w hw x hx) ((orderSize_sum_le m _ (fun a => (isSmooth_tensorDeriv
          (hφ a) hs).smul (hwθ (hwa a))) x).trans (Finset.sum_le_sum fun a _ =>
            (hD a _ (hwa a) x hx).trans (mul_le_mul_right (h2 a) _)))))).trans ?_
    have h5 : ‖w (θ x)‖ₑ ≤ ∑ i ∈ Finset.range (m + 2), ‖iteratedFDeriv ℝ i w (θ x)‖ₑ :=
      (hz w (θ x)).trans_le (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i w (θ x)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos _)))
    have h6 : ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i w (θ x)‖ₑ ≤
        ∑ i ∈ Finset.range (m + 2), ‖iteratedFDeriv ℝ i w (θ x)‖ₑ :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _))
    push_cast
    rw [add_mul, add_mul, Finset.sum_mul]
    refine add_le_add (mul_le_mul_right h5 _) (add_le_add (mul_le_mul_right h6 _)
      (Finset.sum_le_sum fun a _ => (mul_assoc _ _ _).ge))

end MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] {n : ℕ}
  {T : MetricFrame I N n}

omit [CompleteSpace E] in
/-- The parameters of a box, cut off. -/
theorem Box.exists_contMDiff_eq_invFun {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] {q : P → N} (b : Box T q) (hq : Continuous q)
    {K : Set P} (hK : IsCompact K) (hKb : K ⊆ b.map.source) :
    ∃ θ : N → P, ContMDiff I 𝓘(ℝ, P) ∞ θ ∧ ∀ p ∈ K, θ (q p) = p := by
  classical
  obtain ⟨χ, hχ, -, h1, L, hL, hLb, h0⟩ := exists_contDiff_eq_one_near hK b.map.open_source hKb
  refine ⟨fun x => if x ∈ b.map.target then χ (b.map.invFun x) • b.map.invFun x else 0,
    fun x => ?_, fun p hp => ?_⟩
  · by_cases hx : x ∈ q '' L
    · obtain ⟨p, hp, rfl⟩ := hx
      have ht := b.map.open_target.mem_nhds (b.mem_target (hLb hp))
      have h2 : ContMDiffAt I 𝓘(ℝ, P) ∞ b.map.invFun (q p) :=
        b.map.contMDiffOn_invFun.contMDiffAt ht
      refine ((hχ.contMDiff.contMDiffAt.comp (q p) h2).smul h2).congr_of_eventuallyEq ?_
      filter_upwards [ht] with y hy
      exact if_pos hy
    · refine (contMDiffAt_const (c := (0 : P))).congr_of_eventuallyEq ?_
      filter_upwards [(hL.image hq).isClosed.isOpen_compl.mem_nhds hx] with y hy
      split_ifs with h
      · rw [h0 _ fun h' => hy ⟨_, h', b.map_invFun h⟩, zero_smul]
      · rfl
  · refine (if_pos (b.mem_target (hKb hp))).trans ?_
    rw [b.invFun_map (hKb hp), h1.self_of_nhdsSet p hp, one_smul]

namespace LoopSystem

variable {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι)

/-- **The covariant derivatives of a field along a loop** are bounded by the derivatives of its
values. -/
theorem exists_orderSize_push_le (j : ι) (b : Box T (S.loop j)) {K : Set (ℝ × Plane)}
    (hK : IsCompact K) (hKb : K ⊆ b.map.source) (hKS : K ⊆ S.domain) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ w : ℝ × (ℝ × Plane) → ℍ[ℝ], ContDiff ℝ ∞ w → (∀ t, ∀ p ∉ K, w (t, p) = 0) →
      ∀ t, ∀ p ∈ K, F.forms.cylinder.orderSize m
        (fun q => b.push (fun p => (S.gauge j).dual p (w (q.1, p))) q.2) (t, S.loop j p) ≤
          C * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i w (t, p)‖ₑ := by
  obtain ⟨χ, hχ, -, h1, L, hL, hLO, h0⟩ := exists_contDiff_eq_one_near hK
    (b.map.open_source.inter S.isOpen_domain) (subset_inter hKb hKS)
  obtain ⟨θ, hθ, hθL⟩ := b.exists_contMDiff_eq_invFun (S.contMDiff_loop j).continuous hL
    (hLO.trans inter_subset_left)
  have hKL : K ⊆ L := fun p hp => by
    by_contra h
    exact one_ne_zero ((h1.self_of_nhdsSet p hp).symm.trans (h0 p h))
  set e := finBasis ℝ ℍ[ℝ]
  have hs (a : Fin (finrank ℝ ℍ[ℝ])) :
      F.forms.cylinder.IsSmooth fun q : ℝ × N => S.spread b (fun p => χ p • e a) q.2 := fun k =>
    (S.isSmoothFamily_spread b hL (hLO.trans inter_subset_left) (hLO.trans inter_subset_right)
      (w := fun (_ : ℝ) p => χ p • e a) ((hχ.comp contDiff_snd).smul contDiff_const)
        (fun _ p hp => by rw [h0 p hp, zero_smul]) k).mono fun z hz => ⟨mem_univ _, hz⟩
  have hθ' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × (ℝ × Plane)) ∞ fun q : ℝ × N => (q.1, θ q.2) :=
    contMDiff_fst.prodMk_space (hθ.comp contMDiff_snd)
  choose C hC using fun a => MetricBundle.exists_orderSize_comp_smul_le hθ'
    (isCompact_singleton.prod (hK.image (S.contMDiff_loop j).continuous) (s := {(0 : ℝ)})) m (hs a)
  have key (w : ℝ × (ℝ × Plane) → ℍ[ℝ]) (h : ∀ t, ∀ p ∉ K, w (t, p) = 0) :
      (fun q : ℝ × N => b.push (fun p => (S.gauge j).dual p (w (q.1, p))) q.2) =
        fun q => ∑ a, e.coord a (w (q.1, θ q.2)) • S.spread b (fun p => χ p • e a) q.2 := by
    refine funext fun q => ?_
    by_cases hq : q.2 ∈ b.map.target
    · have hp : b.map.invFun q.2 ∈ b.map.source := b.map.map_target hq
      rw [← b.map_invFun hq]
      set p := b.map.invFun q.2
      have h2 : w (q.1, p) = χ p • w (q.1, θ (S.loop j p)) := by
        by_cases hp : p ∈ L
        · rw [hθL p hp]
          by_cases hp : p ∈ K
          · rw [h1.self_of_nhdsSet p hp, one_smul]
          · rw [h _ p hp, smul_zero]
        · rw [h _ p fun h' => hp (hKL h'), h0 p hp, zero_smul]
      simp only [spread, b.push_apply hp, map_smul, h2, smul_comm (e.coord _ _), ← Finset.smul_sum]
      simp only [← map_smul, ← map_sum, e.coord_apply, e.sum_repr]
    · simp only [spread, Box.push, if_neg hq, smul_zero, Finset.sum_const_zero]
  refine ⟨∑ a, C a * ‖LinearMap.toContinuousLinearMap (e.coord a)‖₊, fun w hw h t p hp => ?_⟩
  set f : ℝ × N → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    fun q => b.push (fun p => (S.gauge j).dual p (w (q.1, p))) q.2
  set v : ℝ × (ℝ × Plane) → ℍ[ℝ] := fun z => w (z + (t, 0))
  have hv : ContDiff ℝ ∞ v := hw.comp (contDiff_id.add contDiff_const)
  have hsum {w : ℝ × (ℝ × Plane) → ℍ[ℝ]} (hw : ContDiff ℝ ∞ w) (a : Fin (finrank ℝ ℍ[ℝ])) :=
    (hs a).smul (((LinearMap.toContinuousLinearMap
      (e.coord a)).contDiff.comp hw).contMDiff.comp hθ')
  have hf : F.forms.cylinder.IsSmooth f := by
    rw [show f = _ from key w h]
    exact MetricBundle.isSmooth_sum Finset.univ (hsum hw)
  have h2 : f ∘ translate N t = fun q => ∑ a, e.coord a (v (q.1, θ q.2)) •
      S.spread b (fun p => χ p • e a) q.2 := by
    refine Eq.trans ?_ (key v fun s p hp => ?_)
    · funext q
      simp [f, v, translate]
    · simpa [v] using h (s + t) p hp
  have h3 := (F.forms.isIdentification_translate t).orderSize_comp m (f := f)
    (x := (0, S.loop j p)) (mem_univ _) (hf.isSmoothAt _)
  have h4 : translate N t (0, S.loop j p) = (t, S.loop j p) := by simp [translate]
  rw [h4, h2] at h3
  rw [← h3]
  refine (MetricBundle.orderSize_sum_le m Finset.univ (hsum hv) _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h5 := hC a _ ((LinearMap.toContinuousLinearMap (e.coord a)).contDiff.comp hv)
    (0, S.loop j p) ⟨rfl, mem_image_of_mem _ hp⟩
  refine (h5.trans (mul_le_mul_right ?_ _)).trans_eq (mul_assoc _ _ _).symm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hθL p (hKL hp), ContinuousLinearMap.iteratedFDeriv_comp_left _ hv.contDiffAt
    (mod_cast le_top)]
  refine enorm_le_coe.2 ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _)))
  rw [iteratedFDeriv_comp_add_right]
  simp

end LoopSystem

end FurtherProofs.InstantonKnot
