/-
Cut-offs on the necks where monopole equations are perturbed.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.HessianBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Mathlib.Order.Filter.EventuallyConst

/-!
# Cut-offs on necks

The weight of a perturbation on a neck does not change far out.  So there is a cut-off on the neck,
a function of the time, which is one where the perturbation acts and which does not change far out
either.  It carries sections over the manifold to the cylinder, and back.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.IsConstantFarOut.exists_cutoff`: the cut-off.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_isSharedCutoff_of_eventuallyConst`: it lives
  on the cylinder and on the manifold.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open InstantonKnot.MetricBundle

/-- The support of a function which is constant on the part of `J` in the connected open set `A`. -/
private theorem subset_tsupport_or_disjoint {w : ℝ → ℝ} {J A : Set ℝ} (hJ : IsOpen J)
    (hw : tsupport w ⊆ J) (hA : IsOpen A) (hA' : IsPreconnected A)
    (h : ∀ s ∈ J ∩ A, ∀ t ∈ J ∩ A, w s = w t) : A ⊆ tsupport w ∨ Disjoint A (tsupport w) := by
  by_cases h0 : (A ∩ tsupport w).Nonempty
  · left
    obtain ⟨x, hxA, hx⟩ := h0
    obtain ⟨y, hy, hyw⟩ := mem_closure_iff.1 hx (J ∩ A) (hJ.inter hA) ⟨hw hx, hxA⟩
    have h1 : J ∩ A ⊆ tsupport w := fun t ht =>
      subset_tsupport w fun h2 => hyw ((h y hy t ht).trans h2)
    have h2 := isPreconnected_iff_subset_of_disjoint.1 hA' J (tsupport w)ᶜ hJ
      (isClosed_tsupport w).isOpen_compl (fun t _ => by
        by_cases ht : t ∈ tsupport w
        · exact .inl (hw ht)
        · exact .inr ht) (eq_empty_of_forall_notMem fun t ht => ht.2.2 (h1 ⟨ht.2.1, ht.1⟩))
    exact h2.elim (fun h2 t ht => h1 ⟨h2 ht, ht⟩) fun h2 => absurd hx (h2 hxA)
  · exact .inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h0))

/-- The derivatives of a function which does not change far out are bounded. -/
theorem exists_iteratedDeriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h₁ : EventuallyConst φ atTop)
    (h₂ : EventuallyConst φ atBot) (k : ℕ) : ∃ C, ∀ t, |iteratedDeriv k φ t| ≤ C := by
  obtain ⟨a, ha⟩ := h₁.eventuallyEq_const
  obtain ⟨b, hb⟩ := h₂.eventuallyEq_const
  obtain ⟨R, hR⟩ := eventually_atTop.1 ha
  obtain ⟨R', hR'⟩ := eventually_atBot.1 hb
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R') (b := R)).exists_bound_of_continuousOn
    (hφ.continuous_iteratedDeriv k (by exact_mod_cast le_top)).continuousOn
  have h0 {t c : ℝ} (h : φ =ᶠ[𝓝 t] fun _ => c) : |iteratedDeriv k φ t| ≤ |c| := by
    rw [h.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp
  refine ⟨max C (max |a| |b|), fun t => ?_⟩
  rcases lt_or_ge R t with h | h
  · refine (h0 (c := a) ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
    filter_upwards [Ioi_mem_nhds h] with s hs using hR s (le_of_lt hs)
  rcases lt_or_ge t R' with h' | h'
  · refine (h0 (c := b) ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    filter_upwards [Iio_mem_nhds h'] with s hs using hR' s (le_of_lt hs)
  · exact (hC t ⟨h', h⟩).trans (le_max_left _ _)

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y] {n : ℕ} {φ : ℝ → ℝ}

/-- The first two derivatives of a function of the time are bounded, if it does not change far
out. -/
private theorem exists_hasHessianBound (T : MetricFrame I Y n) (hφ : ContDiff ℝ ∞ φ)
    (h₁ : EventuallyConst φ atTop) (h₂ : EventuallyConst φ atBot) : ∃ c, 0 ≤ c ∧
      (∀ p, ∑ i, frameDeriv T.cylinder.frame i (fun q : ℝ × Y => φ q.1) p ^ 2 ≤ c ^ 2) ∧
        T.cylinder.HasHessianBound (fun q : ℝ × Y => φ q.1) c := by
  obtain ⟨C, hC⟩ := T.exists_orderSize_smul_le 2 hφ (exists_iteratedDeriv_le hφ h₁ h₂)
  set F := trivial T.cylinder ℝ
  have h0 : F.gradient (fun _ => 1) = 0 := by
    funext p
    ext i
    exact (deriv_trivial i _ p).trans (frameDeriv_fun_const _ _ _ _)
  have h1 (p : ℝ × Y) : F.orderSize 2 (fun q => φ q.1) p ≤ C := by
    have h2 := hC ℝ F (fun _ => 1) (isSmooth_trivial.2 contMDiff_const) p
    simp only [smul_eq_mul, mul_one] at h2
    rwa [F.orderSize_succ 1 fun _ => 1, h0, orderSize_eq_zero_of_notMem_tsupport 1 (by
      simp [tsupport]), add_zero, enorm_one, mul_one] at h2
  have h3 {W : Type} [NormedAddCommGroup W] {w : W} (h : ‖w‖ₑ ≤ C) : ‖w‖ ≤ C := by
    rwa [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] at h
  refine ⟨C, C.2, fun p => ?_, C.2, fun p => h3 ?_⟩
  · have h4 : ‖F.gradient (fun q => φ q.1) p‖ ≤ C := h3 ((enorm_le_orderSize _ 1 _ p).trans
      (le_add_self.trans_eq (F.orderSize_succ 1 _ p).symm |>.trans (h1 p)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h4 2)
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_apply, deriv_trivial, Real.norm_eq_abs, sq_abs]
  · refine le_trans ?_ (h1 p)
    rw [orderSize_succ, orderSize_succ, orderSize_zero]
    exact le_add_self.trans le_add_self

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **Functions of the time on a neck** are cut-offs on the cylinder and on the manifold, if they do
not change far out. -/
theorem SpincBundle.Neck.exists_isSharedCutoff_of_eventuallyConst (N : S.Neck) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h1 : ∀ t, |φ t| ≤ 1) (hs : tsupport φ ⊆ N.times)
    (hK : IsClosed (N.map '' (tsupport φ ×ˢ univ))) (h₁ : EventuallyConst φ atTop)
    (h₂ : EventuallyConst φ atBot) :
    ∃ c χ', N.datum.metric.cylinder.IsSharedCutoff T N.map c
      (fun p : ℝ × N.datum.Slice => φ p.1) χ' ∧
        N.datum.metric.cylinder.HasHessianBound (fun p : ℝ × N.datum.Slice => φ p.1) c := by
  obtain ⟨c, h0, h2, h3⟩ := exists_hasHessianBound N.datum.metric hφ h₁ h₂
  have h4 : tsupport (fun p : ℝ × N.datum.Slice => φ p.1) = tsupport φ ×ˢ univ := by
    have h5 : Function.support (fun p : ℝ × N.datum.Slice => φ p.1) = Function.support φ ×ˢ univ :=
      ext fun p => (and_iff_left (mem_univ p.2)).symm
    rw [tsupport, h5, closure_prod_eq, closure_univ]
    rfl
  obtain ⟨χ', h⟩ := N.isIdentification_plus.toIsIdentification.exists_isSharedCutoff_of_isClosed
    (χ := fun p : ℝ × N.datum.Slice => φ p.1) (hφ.contMDiff.comp contMDiff_fst)
    (h4 ▸ N.source_map ▸ prod_mono hs subset_rfl) (h4 ▸ hK) (fun p => h1 p.1) h0 h2
  exact ⟨c, χ', h, h3⟩

namespace SpincBundle.NeckTerm

variable {N : S.NeckTerm} {v : M → PairSpace}

/-- Times `B` far out on one side of the neck. -/
private theorem far_out {A B : Set ℝ} (hA : IsOpen A) (hA' : IsPreconnected A) (hB : IsClosed B)
    (hBA : B ⊆ A) (h : ∀ s ∈ N.times ∩ A, ∀ t ∈ N.times ∩ A,
      N.weight s = N.weight t ∧ N.slice v s = N.slice v t) :
    IsClosed (B \ tsupport N.weight) ∧ ∀ χ : ℝ → ℝ, (∀ t ∈ B \ tsupport N.weight, χ t = 0) →
      (∀ t ∈ tsupport N.weight, χ t = 1) → ∀ s ∈ B, ∀ t ∈ B,
        N.weight s = N.weight t ∧ χ s = χ t ∧ χ s • N.slice v s = χ t • N.slice v t := by
  rcases subset_tsupport_or_disjoint N.isOpen_times N.tsupport_weight_subset hA hA'
    fun s hs t ht => (h s hs t ht).1 with h1 | h1
  · refine ⟨?_, fun χ h0 h2 s hs t ht => ?_⟩
    · rw [sdiff_eq_empty.2 (hBA.trans h1)]
      exact isClosed_empty
    · have h3 := h s ⟨N.tsupport_weight_subset (h1 (hBA hs)), hBA hs⟩ t
        ⟨N.tsupport_weight_subset (h1 (hBA ht)), hBA ht⟩
      rw [h2 s (h1 (hBA hs)), h2 t (h1 (hBA ht)), h3.2]
      exact ⟨h3.1, rfl, rfl⟩
  · have h3 : Disjoint B (tsupport N.weight) := h1.mono_left hBA
    refine ⟨h3.sdiff_eq_left.symm ▸ hB, fun χ h0 h2 s hs t ht => ?_⟩
    have h4 {t : ℝ} (ht : t ∈ B) : t ∉ tsupport N.weight := disjoint_left.1 h3 ht
    rw [h0 s ⟨hs, h4 hs⟩, h0 t ⟨ht, h4 ht⟩, zero_smul, zero_smul,
      image_eq_zero_of_notMem_tsupport (h4 hs), image_eq_zero_of_notMem_tsupport (h4 ht)]
    exact ⟨rfl, rfl, rfl⟩

/-- **A cut-off on the neck**: a function of the time which is one where the perturbation acts, and
which does not change far out. -/
theorem IsConstantFarOut.exists_cutoff [T2Space M] (h : N.IsConstantFarOut v) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, |χ t| ≤ 1) ∧ (∀ t ∈ tsupport N.weight, χ t = 1) ∧
      tsupport χ ⊆ N.times ∧ IsClosed (N.map '' (tsupport χ ×ˢ univ)) ∧
        ∀ l ∈ ({atTop, atBot} : Set (Filter ℝ)), EventuallyConst N.weight l ∧ EventuallyConst χ l ∧
          EventuallyConst (fun t => χ t • N.slice v t) l := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨h1, h1'⟩ := far_out (N := N) (v := v) (A := Ioi R) (B := Ici (R + 1)) isOpen_Ioi
    isPreconnected_Ioi isClosed_Ici (fun t ht => (lt_add_one R).trans_le ht)
    fun s hs t ht => hR s hs.1 t ht.1 (.inl ⟨hs.2, ht.2⟩)
  obtain ⟨h2, h2'⟩ := far_out (N := N) (v := v) (A := Iio (-R)) (B := Iic (-R - 1)) isOpen_Iio
    isPreconnected_Iio isClosed_Iic (fun t ht => (show t ≤ _ from ht).trans_lt (sub_one_lt _))
    fun s hs t ht => hR s hs.1 t ht.1 (.inr ⟨hs.2, ht.2⟩)
  obtain ⟨χ, h3, h4, h5⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := ⊤)
    (N.isOpen_times.isClosed_compl.union (h1.union h2)) (isClosed_tsupport N.weight) (by
      rw [disjoint_union_left, disjoint_union_left]
      exact ⟨disjoint_compl_left_iff_subset.2 N.tsupport_weight_subset, disjoint_sdiff_left,
        disjoint_sdiff_left⟩)
  have h6 : ∀ t ∈ tsupport N.weight, χ t = 1 := h4.self_of_nhdsSet
  have h0 {t : ℝ} (ht : t ∈ tsupport χ) : t ∉ N.timesᶜ ∪ (Ici (R + 1) \ tsupport N.weight ∪
      Iic (-R - 1) \ tsupport N.weight) := fun h8 =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h3 t h8) ht
  have h7 {t : ℝ} (ht : t ∈ tsupport χ) : t ∈ N.times ∧ (t ∈ Icc (-R - 1) (R + 1) ∨
      t ∈ tsupport N.weight) := by
    have h8 := h0 ht
    simp only [mem_union, mem_compl_iff, Set.mem_sdiff, mem_Ici, mem_Iic, not_or, not_and, not_not]
      at h8
    refine ⟨h8.1, ?_⟩
    rcases le_or_gt (R + 1) t with h9 | h9
    · exact .inr (h8.2.1 h9)
    rcases le_or_gt t (-R - 1) with h10 | h10
    · exact .inr (h8.2.2 h10)
    · exact .inl ⟨h10.le, h9.le⟩
  have hK : IsCompact (N.map '' ((tsupport χ ∩ Icc (-R - 1) (R + 1)) ×ˢ univ)) := by
    refine ((isCompact_Icc.inter_left (isClosed_tsupport χ)).prod
      isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono fun p hp => ?_)
    rw [N.source_map]
    exact ⟨(h7 hp.1.1).1, trivial⟩
  have h8 : N.map '' (tsupport N.weight ×ˢ univ) ⊆ N.map.target := by
    rintro _ ⟨p, hp, rfl⟩
    refine N.map.map_source ?_
    rw [N.source_map]
    exact ⟨N.tsupport_weight_subset hp.1, trivial⟩
  refine ⟨χ, χ.contMDiff.contDiff, fun t => ?_, h6, fun t ht => (h7 ht).1, ?_, ?_⟩
  · rw [abs_of_nonneg (h5 t).1]
    exact (h5 t).2
  · have h9 : tsupport N.weight ⊆ tsupport χ := fun t ht => subset_tsupport χ <| by
      rw [Function.mem_support, h6 t ht]
      exact one_ne_zero
    convert hK.isClosed.union N.isClosed_image using 1
    rw [← image_union, ← union_prod]
    congr 2
    ext t
    exact ⟨fun ht => (h7 ht).2.imp (fun h10 => ⟨ht, h10⟩) id,
      fun ht => ht.elim And.left fun h10 => h9 h10⟩
  · have h9 (t : ℝ) (ht : t ∈ Ici (R + 1) \ tsupport N.weight ∪ Iic (-R - 1) \ tsupport N.weight) :
        χ t = 0 := h3.self_of_nhdsSet t (.inr ht)
    have h11 {X : Type} {g : ℝ → X} {l : Filter ℝ} {B : Set ℝ} {r : ℝ} (hr : r ∈ B) (hB : B ∈ l)
        (hg : ∀ t ∈ B, g t = g r) : EventuallyConst g l := by
      have : Nonempty X := ⟨g r⟩
      exact eventuallyConst_iff_exists_eventuallyEq.2 ⟨g r, by filter_upwards [hB] using hg⟩
    rintro l (rfl | rfl)
    · have h10 := fun t ht => h1' χ (fun t ht => h9 t (.inl ht)) h6 t ht (R + 1) self_mem_Ici
      exact ⟨h11 self_mem_Ici (Ici_mem_atTop _) fun t ht => (h10 t ht).1,
        h11 self_mem_Ici (Ici_mem_atTop _) fun t ht => (h10 t ht).2.1,
        h11 self_mem_Ici (Ici_mem_atTop _) fun t ht => (h10 t ht).2.2⟩
    · have h10 := fun t ht => h2' χ (fun t ht => h9 t (.inr ht)) h6 t ht (-R - 1) self_mem_Iic
      exact ⟨h11 self_mem_Iic (Iic_mem_atBot _) fun t ht => (h10 t ht).1,
        h11 self_mem_Iic (Iic_mem_atBot _) fun t ht => (h10 t ht).2.1,
        h11 self_mem_Iic (Iic_mem_atBot _) fun t ht => (h10 t ht).2.2⟩

end SpincBundle.NeckTerm

end FurtherProofs.MonopoleKnot
