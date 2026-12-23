/-
Limits of monopole trajectories are monopole trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.DiracSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace

/-!
# Limits of monopole trajectories

If trajectories of tame perturbations converge with all derivatives, and the perturbations converge
at each time and each field, the limit is a trajectory of the limit of the perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.isSupCauchy_velocity`: the part of the flow equation without
  perturbation.
* `FurtherProofs.MonopoleKnot.IsTameFamily.tendsto_fieldNorm`: the perturbations.
* `FurtherProofs.MonopoleKnot.IsTameFamily.isFlowOn_of_tendsToPath`: the limit is a trajectory.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

set_option maxSynthPendingDepth 3 in
include hu hu0 in
/-- The flow equation without perturbation for paths that converge. -/
theorem isSupCauchy_velocity {K : Set (ℝ × Y)} (hK : IsCompact K)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (h : ∀ k, IsSupCauchy (cylinderFrame e) K k fun n ↦ cylinderField (z n)) (k : ℕ) :
    IsSupCauchy (cylinderFrame e) K k fun n ↦
      cylinderField fun t ↦ timeDeriv 1 (z n) t + gradient he u (fun _ ↦ 0) (z n t) := by
  have hc := isLocalFrameOn_cylinderFrame he
  obtain ⟨γ, Z, q, s, -, hZ, hq, hs, hsys⟩ := exists_diracSystem he u hu hu0
  have hv (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (slabField 0 (z n)) :=
    contMDiff_slabField contMDiff_const (hz n)
  have h1 (k : ℕ) : IsSupCauchy (cylinderFrame e) K k fun n ↦ slabField 0 (z n) :=
    (h k).clm hc (fun n ↦ contMDiff_cylinderField (hz n)) fieldToPair
  have hd (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 4 → PairSpace) ∞ fun p i ↦
      frameDeriv (cylinderFrame e) i (slabField 0 (z n)) p := contMDiff_pi_space.2 fun i ↦
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hc i) (hv n)
  have h2 := (isSupCauchy_pi hc hd fun i ↦ (h1 (k + 1)).frameDeriv hc hv i).clm hc hd
    (∑ i, γ i ∘L ContinuousLinearMap.proj i)
  have h3 := IsSupCauchy.bilin hc (fun _ ↦ hZ) hK (.id ℝ (PairSpace →L[ℝ] PairSpace)) hv
    (isSupClose_refl atTop fun _ ↦ _) (h1 k)
  have hqv (n : ℕ) := contMDiff_bilin (.id ℝ (PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace)) hq (hv n)
  have h4 := (IsSupCauchy.bilin hc (fun _ ↦ hq) hK
    (.id ℝ (PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace)) hv (isSupClose_refl atTop fun _ ↦ _)
      (h1 k)).bilin hc hqv hK (.id ℝ (PairSpace →L[ℝ] PairSpace)) hv (h1 k)
  have hs2 (n : ℕ) := (∑ i, γ i ∘L ContinuousLinearMap.proj (R := ℝ) i).contMDiff.comp (hd n)
  have hs3 (n : ℕ) := contMDiff_bilin (.id ℝ (PairSpace →L[ℝ] PairSpace)) hZ (hv n)
  have hs4 (n : ℕ) := contMDiff_bilin (.id ℝ (PairSpace →L[ℝ] PairSpace)) (hqv n) (hv n)
  have h5 := ((h2.add hc hs2 hs3 h3).add hc (fun n ↦ (hs2 n).add (hs3 n)) hs4 h4).add hc
    (fun n ↦ ((hs2 n).add (hs3 n)).add (hs4 n)) (fun _ ↦ hs) (isSupClose_refl atTop fun _ ↦ _)
  have h6 := h5.clm hc (fun n ↦ (((hs2 n).add (hs3 n)).add (hs4 n)).add hs) pairToField
  refine Eq.mp (congrArg _ (funext fun n ↦ funext fun p ↦ ?_)) h6
  have h7 : gaugeVelocity he u 0 (z n) = timeDeriv 1 (z n) := funext fun t ↦ by
    refine add_eq_left.2 (Prod.ext (funext fun y ↦ funext fun i ↦ ?_) (funext fun y ↦ ?_)) <;>
      simp [orbitDirection, frameDeriv_fun_const]
  have h8 := congrArg pairToField (hsys 0 (z n) contMDiff_const (hz n) p)
  rw [h7] at h8
  refine Eq.trans (congrArg (fun v ↦ pairToField (v + Z p _ + q p _ _ + s p)) ?_) h8
  exact _root_.sum_apply _ _ _

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

variable (he) in
include he in
/-- The slices of paths which form a Cauchy sequence. -/
theorem tendsto_fieldNorm_slice {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    {t : ℝ} {k : ℕ} (h : IsSupCauchy (cylinderFrame e) ({t} ×ˢ univ) k fun n ↦
      cylinderField (z n)) :
    Tendsto (fun m : ℕ × ℕ ↦ fieldNorm e k (z m.1 t - z m.2 t)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he k
  have h1 := IsSupClose.slice (α := ℕ × ℕ) (f := fun m ↦ cylinderField (z m.1))
    (f' := fun m ↦ cylinderField (z m.2)) he (fun m ↦ contMDiff_cylinderField (hz m.1))
    (fun m ↦ contMDiff_cylinderField (hz m.2)) h
  have hs (n : ℕ) := isSmoothField_slice (hz n) t
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp <| tendsto_zero_of_le_mul
    ENNReal.coe_ne_top h1 (Eventually.of_forall fun m ↦ (hC (z m.1 t - z m.2 t)
      ⟨(hs m.1).1.sub (hs m.2).1, (hs m.1).2.sub (hs m.2).2⟩).2)
  exact h2.congr fun m ↦ ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

variable {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u ⊤ p)

include hp

/-- **Tame perturbations send Cauchy sequences to Cauchy sequences**, also if the perturbation
changes. -/
theorem IsTameFamily.tendsto_fieldNorm {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {x : ℕ → MonopoleFloer.Field Y} (hx : ∀ m, IsSmoothField (x m))
    (h : Tendsto (fun m : ℕ × ℕ ↦ fieldNorm e 1 (x m.1 - x m.2)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun m : ℕ × ℕ ↦ fieldNorm e 0 (p (l m.1) t (x m.1) - p (l m.2) t (x m.2))) atTop
      (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_fieldNorm_le_pathNormNat he 0
  have h1 := (hp.cauchy 1 t l (fun m _ ↦ x m) le_rfl le_top hl (fun m ↦ isSmoothFamily_const (hx m))
    (h.congr fun m ↦ (pathNormNat_const 1 (x m.1 - x m.2)).symm)).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero (fun m ↦ Real.sqrt_nonneg _) (fun m ↦ ?_) h1
  have h2 (n : ℕ) := hp.isSmoothFamily_shift (l n) t (isSmoothFamily_const (P := ℝ) (hx n))
  have h3 := hC ((fun r ↦ p (l m.1) (r + t) (x m.1)) - fun r ↦ p (l m.2) (r + t) (x m.2))
    ⟨(h2 m.1).1.sub (h2 m.2).1, (h2 m.1).2.sub (h2 m.2).2⟩ 0 (left_mem_Icc.2 zero_le_one)
  simpa only [Pi.sub_apply, zero_add] using h3

include hu hu0

/-- The limit of trajectories satisfies the flow equation inside. -/
theorem IsTameFamily.timeDeriv_add_eq_zero {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (h : TendsToPath e J z w) {a b t : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Ioo a b)
    (hflow : ∀ᶠ n in atTop, timeDeriv 1 (z n) t = -gradient he u (p (l n) t) (z n t))
    {v : MonopoleFloer.Field Y} (hv : IsSmoothField v)
    (hlim : Tendsto (fun n ↦ fieldNorm e 0 (p n t (w t) - v)) atTop (𝓝 0)) :
    timeDeriv 1 w t + gradient he u (fun _ ↦ 0) (w t) + v = 0 := by
  have hK : IsCompact ({t} ×ˢ (univ : Set Y)) := isCompact_singleton.prod isCompact_univ
  have hc := isLocalFrameOn_cylinderFrame he
  -- the limit is inserted into the sequence
  have hhalf : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  set V : ℕ → ℝ → MonopoleFloer.Field Y := fun m ↦ if Even m then z (m / 2) else w
  have hV (m : ℕ) : IsSmoothFamily (V m) := by
    by_cases hm : Even m <;> simp [V, hm, hz, hw]
  have h1 (k : ℕ) : IsSupCauchy (cylinderFrame e) ({t} ×ˢ univ) k fun m ↦ cylinderField (V m) := by
    have h2 := (h.isSupClose he hz hw ha hb hK (prod_mono_left (singleton_subset_iff.2 ht))
      k).comp hhalf
    refine IsSupClose.isSupCauchy hc (fun m ↦ contMDiff_cylinderField (hV m))
      (contMDiff_cylinderField hw) (tendsto_zero_of_le_mul ENNReal.one_ne_top h2 <|
        Eventually.of_forall fun m ↦ ?_)
    by_cases hm : Even m <;> simp [V, hm, supSize_zero]
  set S : (ℝ → MonopoleFloer.Field Y) → ℝ → MonopoleFloer.Field Y := fun x t ↦
    timeDeriv 1 x t + gradient he u (fun _ ↦ 0) (x t)
  have hS {x : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x) : IsSmoothFamily (S x) :=
    isSmoothFamily_add (MonopoleFloer.isSmoothFamily_timeDeriv hx 1)
      (isSmoothFamily_gradient he (contMDiff_direction he u hu hu0) hx)
  have h2 := (tendsto_fieldNorm_slice he (fun m ↦ hS (hV m))
    (isSupCauchy_velocity hu hu0 hK hV h1 0)).add (hp.tendsto_fieldNorm (hl.comp hhalf)
      (fun m ↦ isSmoothField_slice (hV m) t) (tendsto_fieldNorm_slice he hV (h1 1)) t)
  rw [add_zero] at h2
  -- compare the limit with the members of the sequence
  have hsub {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y) :
      IsSmoothField (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
  have hSt {x : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x) := isSmoothField_slice (hS hx) t
  have hpt {x : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x) (n : ℕ) :=
    hp.isSmoothField n t (isSmoothField_slice hx t)
  have hseq : Tendsto (fun n : ℕ ↦ (2 * n + 1, 2 * n)) atTop (atTop : Filter (ℕ × ℕ)) := by
    have h5 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
    rw [← prod_atTop_atTop_eq]
    exact ((tendsto_add_atTop_nat 1).comp h5).prodMk h5
  have h3 : Tendsto (fun n ↦ fieldNorm e 0 (S w t + p (l n) t (w t))) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ Real.sqrt_nonneg _) ?_ (h2.comp hseq)
    filter_upwards [hflow] with n hn
    have hv1 : V (2 * n + 1) = w := by simp [V]
    have hv2 : V (2 * n) = z n := by simp [V]
    have hd1 : (2 * n + 1) / 2 = n := by lia
    have hd2 : 2 * n / 2 = n := by lia
    simp only [Function.comp_apply, hv1, hv2, hd1, hd2]
    refine le_of_eq_of_le (congrArg _ ?_) (fieldNorm_add_le he 0 (hsub (hSt hw) (hSt (hz n)))
      (hsub (hpt hw (l n)) (hpt (hz n) (l n))))
    have h4 : S (z n) t = -p (l n) t (z n t) := by
      simp only [S]
      rw [hn, gradient_eq_add]
      abel
    rw [h4]
    abel
  have h4 := h3.add (hlim.comp hl)
  rw [add_zero] at h4
  have hneg {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothField (-x) :=
    ⟨hx.1.neg, hx.2.neg⟩
  refine eq_neg_iff_add_eq_zero.1 (eq_of_fieldNorm_sub_le_zero he (hSt hw) (hneg hv) (k := 0)
    (ge_of_tendsto' h4 fun n ↦ ?_))
  have h5 := fieldNorm_sub_le he (hSt hw) (hneg (hpt hw (l n))) (hneg hv) 0
  rwa [neg_sub_neg, fieldNorm_sub_comm he hv (hpt hw (l n)),
    sub_neg_eq_add _ (p (l n) t (w t))] at h5

variable (he) in
/-- **Limits of monopole trajectories are monopole trajectories.** -/
theorem IsTameFamily.isFlowOn_of_tendsToPath {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {p₀ : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp₀ : ∀ z, IsSmoothFamily z → IsSmoothFamily fun t => p₀ t (z t))
    (hlim : ∀ t x, IsSmoothField x →
      Tendsto (fun n => fieldNorm e 0 (p n t x - p₀ t x)) atTop (𝓝 0))
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    (h : TendsToPath e J z w)
    (hflow : ∀ t ∈ J, ∀ᶠ n in atTop, timeDeriv 1 (z n) t = -gradient he u (p (l n) t) (z n t)) :
    IsFlowOn he u p₀ J w := by
  set G : ℝ → MonopoleFloer.Field Y := fun t ↦
    timeDeriv 1 w t + gradient he u (fun _ ↦ 0) (w t) + p₀ t (w t)
  have hG : IsSmoothFamily G := isSmoothFamily_add (isSmoothFamily_add
    (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) (isSmoothFamily_gradient he
      (contMDiff_direction he u hu hu0) hw)) (hp₀ w hw)
  have h0 {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) {t : ℝ} (ht : t ∈ Ioo a b) : G t = 0 :=
    hp.timeDeriv_add_eq_zero hu hu0 hl hz hw h ha hb ht
      (hflow t (hJ.out ha hb (Ioo_subset_Icc_self ht))) (isSmoothField_slice (hp₀ w hw) t)
        (hlim t _ (isSmoothField_slice hw t))
  refine ⟨hw, fun t ht ↦ ?_⟩
  suffices h1 : G t = 0 by
    rw [gradient_eq_add]
    exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h1)
  have h1 {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) : EqOn G 0 (Icc a b) :=
    eqOn_Icc_of_eqOn_Ioo hG ⟨contMDiff_const, contMDiff_const⟩ hab fun s hs ↦ h0 ha hb hs
  obtain ⟨t', ht', hne⟩ := hJ'.exists_ne t
  rcases hne.lt_or_gt with hlt | hlt
  · exact h1 ht' ht hlt (right_mem_Icc.2 hlt.le)
  · exact h1 ht ht' hlt (left_mem_Icc.2 hlt.le)

end FurtherProofs.MonopoleKnot
