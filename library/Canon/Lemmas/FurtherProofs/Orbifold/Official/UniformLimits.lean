/-
Paths of connections on a marked bundle which tend to a non-degenerate critical point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.UniformLimits

/-!
# Paths which tend to a non-degenerate critical point

Let a path of connections on a marked bundle over a closed bifold run against the gradient of the
perturbed Chern-Simons function at late times, and let it tend to a non-degenerate critical point,
uniformly on the compact parts of the charts.  Then it approaches this point exponentially, with all
its derivatives.

## Main results

* `FurtherProofs.Orbifold.Official.eventually_norm_toForm_le`: one-forms which tend to zero.
* `FurtherProofs.Orbifold.Official.isExpSmall_sub`: the exponential convergence.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open InstantonWeb.FlatModel
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Forms

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [CompactSpace M] [T2Space M] {A : BifoldAtlas n I M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A}

include ho in
/-- **One-forms which tend to zero** in the charts tend to zero uniformly. -/
theorem eventually_norm_toForm_le (hB : P.IsConnection B) {ι : Type*} {l : Filter ι}
    {b : ι → FrameOneForm A} (hb : ∀ t, P.IsOneForm (b t))
    (h : ∀ i μ, TendstoLocallyUniformlyOn (fun t x => b t i x μ) 0 l (A.domain i)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ t in l, ∀ p, ‖toForm g hA (b t) p‖ ≤ η := by
  suffices h1 : ∀ᶠ t in l, ∀ p ∈ (univ : Set (Bifold A)), ‖toForm g hA (b t) p‖ ≤ η from
    h1.mono fun t ht p => ht p (mem_univ p)
  refine isCompact_univ.induction_on (.of_forall fun t p hp => hp.elim)
    (fun s s' hs h1 => h1.mono fun t ht p hp => ht p (hs hp))
    (fun s s' h1 h2 => (h1.and h2).mono fun t ht p hp => hp.elim (ht.1 p) (ht.2 p)) fun p _ => ?_
  set y : Over A := lift p
  obtain ⟨W, L, hW, hyW, -, hL, hread⟩ := exists_read_toForm g ho hA hB (P := P)
    ((metricFrame g ho hA).cover.mem_source_index y)
  have hm := Over.contMDiffOn_mk y.index
  have hO := hm.continuousOn.isOpen_inter_preimage (A.isOpen_domain _) hW
  obtain ⟨C, hC, hyC, hCO⟩ := exists_compact_subset hO
    ⟨y.coord_mem, mem_preimage.2 (y.mk_coord.symm ▸ hyW)⟩
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn
    (E := (Fin n → End3) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ])
    ((hL.comp (hm.mono inter_subset_left) fun x hx => hx.2).contDiffOn.continuousOn.mono hCO)
  refine ⟨proj '' (Over.mk y.index '' C), mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · have h1 : Over.mk y.index '' C ∈ 𝓝 y := by
      rw [Over.nhds_eq]
      exact image_mem_map (mem_interior_iff_mem_nhds.1 hyC)
    exact (proj_lift (I := 𝓘(ℝ, Coord n)) p) ▸
      (isOpenMap_proj (I := 𝓘(ℝ, Coord n)) (X := Bifold A)).image_mem_nhds h1
  · have h1 (μ : Fin n) := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact (A.isOpen_domain _)).1 (h y.index μ) C
        (fun x hx => (hCO hx).1) hC) (η / (|D| + 1)) (by positivity)
    filter_upwards [eventually_all.2 h1] with t ht
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h2 := hread (b t) (hb t) _ (hCO hx).2
    rw [Over.index_mk, Over.coord_mk (hCO hx).1] at h2
    refine (LinearIsometryEquiv.norm_map _ _).symm.trans_le ((congrArg norm h2).trans_le ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul ((hD x hx).trans (le_abs_self D)) ((pi_norm_le_iff_of_nonneg
      (by positivity)).2 fun μ => ?_) (norm_nonneg _) (abs_nonneg D)).trans
        (?_ : |D| * (η / (|D| + 1)) ≤ η)
    · have h3 := (ht μ x hx).le
      simpa using h3
    · rw [mul_div_left_comm]
      exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))

end Forms

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] {K : Set M} {A : BifoldAtlas 3 I M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {U v : Set M} {π : InstantonWeb.Perturbation A U v} {L : SpinLift P (U \ (K ∪ v))}
  {β : FrameOneForm A} {ε : ℝ}

include ho hA

/-- The convergence for a path of connections which begins at its limit. -/
private theorem isExpSmall_of_eq_zero {b : ℝ → FrameOneForm A} {r : ℝ} (hε : ε * ε = 1)
    (hβ : β ∈ criticalForms g π L) (hβ' : IsNondegenerate g π L β) (hb : ∀ t, P.IsOneForm (b t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => b q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (h0 : ∀ t, ε * t < 1 → b t = 0)
    (hd : ∀ t, r < ε * t → ∀ i μ, ∀ x ∈ A.domain i,
      deriv (fun s => b s i x μ) t + vectorField g π L (β + b t) i x μ = 0)
    (hl : ∀ i μ, TendstoLocallyUniformlyOn (fun t x => b (ε * t) i x μ) 0 atTop (A.domain i)) :
    IsExpSmall {t | 0 ≤ ε * t} fun t => ((0 : FrameZeroForm A), b t) := by
  borelize M
  have hε1 : |ε| = 1 := by rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
  have hεε (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm g ho hA π L hβ.1
  have hC (t : ℝ) : P.IsConnection (β + b t) := isConnection_add hβ.1 (hb t)
  have ha : (quaternionBundle g ho hA hβ.1).IsConnectionPath fun t => toForm g hA (b t) :=
    ⟨isSmooth_cylinder_toForm g ho hA hβ.1 hb hs, fun _ _ _ => spin_re _⟩
  have hf : S.IsFlowLine {t | r < ε * t} fun t => toForm g hA (b t) := by
    refine ⟨ha, fun t ht p => ?_⟩
    have h1 : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun s => b s i x μ)
        (((-1 : ℝ) • vectorField g π L (β + b t)) i x μ) t := fun i x hx μ => by
      have h2 : DifferentiableAt ℝ (fun s => b s i x μ) t :=
        (((hs i μ).contDiffAt (prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h3 := h2.hasDerivAt
      rw [eq_neg_of_add_eq_zero_left (hd t ht i μ x hx)] at h3
      exact h3.congr_deriv (neg_one_smul ℝ (vectorField g π L (β + b t) i x μ)).symm
    have h4 := hasDerivAt_toForm g hA h1 p
    rw [toForm_smul, toForm_vectorField_eq g ho hA hβ.1 hS (hC t), neg_one_smul,
      add_sub_cancel_left] at h4
    exact h4
  have hX : toForm g hA (β - β) = 0 := by rw [toForm_sub, sub_self]
  have h1 : ∀ η > 0, ∃ R, ∀ t, R ≤ ε * t →
      ∀ p, ‖toForm g hA (b t) p - toForm g hA (β - β) p‖ ≤ η := fun η hη => by
    obtain ⟨R, hR⟩ := eventually_atTop.1
      (eventually_norm_toForm_le g ho hA hβ.1 (fun s => hb (ε * s)) hl hη)
    refine ⟨R, fun t ht p => ?_⟩
    have h2 := hR (ε * t) ht p
    rw [hεε] at h2
    rwa [hX, Pi.zero_apply, sub_zero]
  obtain ⟨δ, hδ, h2⟩ := hf.expDecays_sub finrank_euclideanSpace_fin hε
    (isConnection_toForm g ho hA hβ.1 (isOneForm_sub hβ.1 hβ.1))
    (fun u hu => (isNondegenerate_iff g ho hA hβ.1 hS hβ.1).1 hβ' u fun p =>
      congrArg Subtype.val (DFunLike.congr_fun hu p)) h1
  simp only [hX, Pi.zero_apply, sub_zero] at h2
  have h3 := isExpSmall_ofForm g ho hA hβ.1 (S := {t | 0 ≤ ε * t})
    (w := fun t => Real.exp (-δ * |t|)) hδ ha (fun t => (Real.exp_pos _).le) (fun t _ => rfl)
    fun m => by
      obtain ⟨C, hC⟩ := ha.isSmooth.exists_orderSize_le_of_expDecays hε1 (h2 m)
      refine ⟨C, fun p => ?_⟩
      rcases le_or_gt 0 (ε * p.1) with hp | hp
      · refine (hC p hp).trans_eq ?_
        rw [← abs_of_nonneg hp, abs_mul, hε1, one_mul]
      · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m ?_).trans_le zero_le
        have h3 : ∀ᶠ q : ℝ × Bifold A in 𝓝 p, ε * q.1 < 1 :=
          (continuous_const.mul continuous_fst).continuousAt.eventually_lt_const
            (hp.trans one_pos)
        exact notMem_tsupport_iff_eventuallyEq.2 (h3.mono fun q hq => by
          show toForm g hA (b q.1) q.2 = 0
          rw [h0 q.1 hq, ← sub_self β, hX]
          rfl)
  simpa only [ofForm_toForm g hA (hb _)] using h3

/-- **Paths of connections which run against the gradient and tend to a non-degenerate critical
point** approach it exponentially, with all their derivatives.  The path is given at the times `t`
with `r < ε * t`, so `ε = 1` is the end at `∞` and `ε = -1` that at `-∞`. -/
theorem isExpSmall_sub (hε : ε * ε = 1) (hβ : β ∈ criticalForms g π L)
    (hβ' : IsNondegenerate g π L β) {C : ℝ → FrameOneForm A} {r r' R : ℝ} (hr : r < r')
    (hC : ∀ t, r < ε * t → P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ)
      ({t | r < ε * t} ×ˢ A.domain i))
    (hd : ∀ t, R < ε * t → ∀ i μ, ∀ x ∈ A.domain i,
      deriv (fun s => C s i x μ) t + vectorField g π L (C t) i x μ = 0)
    (hl : ∀ i μ, TendstoLocallyUniformlyOn (fun s x => C (ε * s) i x μ) (fun x => β i x μ) atTop
      (A.domain i)) : IsExpSmall {t | r' ≤ ε * t} fun t => ((0 : FrameZeroForm A), C t - β) := by
  have hεε (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  set m := max (max r R) 0 + 1
  have hm0 : 1 ≤ m := by linarith [le_max_right (max r R) 0]
  have hmr : r < m := by linarith [le_max_left r R, le_max_left (max r R) 0]
  have hmR : R < m := by linarith [le_max_right r R, le_max_left (max r R) 0]
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (ε * t - m)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ0 {t : ℝ} (ht : ε * t ≤ m) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 {t : ℝ} (ht : m + 1 ≤ ε * t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hopen (c : ℝ) : IsOpen {t : ℝ | c < ε * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  set b : ℝ → FrameOneForm A := fun t => χ t • (C t - β)
  have hb0 {t : ℝ} (ht : ε * t ≤ m) : b t = 0 :=
    (congrArg (· • (C t - β)) (hχ0 ht)).trans (zero_smul ℝ (C t - β))
  have hb1 {t : ℝ} (ht : m + 1 ≤ ε * t) : b t = C t - β :=
    (congrArg (· • (C t - β)) (hχ1 ht)).trans (one_smul ℝ (C t - β))
  have hb (t : ℝ) : P.IsOneForm (b t) := by
    rcases lt_or_ge r (ε * t) with ht | ht
    · exact isOneForm_smul _ (isOneForm_sub (hC t ht) hβ.1)
    · rw [hb0 (ht.trans hmr.le)]
      exact isOneForm_zero
  have hCβ (i : A.Index) (μ : Fin 3) : ContDiffOn ℝ ∞
      (fun q : ℝ × Coord 3 => (C q.1 - β) i q.2 μ) ({t | r < ε * t} ×ˢ A.domain i) :=
    (hs i μ).sub ((hβ.1.1 i μ).comp contDiffOn_snd fun _ hq => hq.2)
  have hbs (i : A.Index) (μ : Fin 3) : ContDiffOn ℝ ∞
      (fun q : ℝ × Coord 3 => b q.1 i q.2 μ) (univ ×ˢ A.domain i) := fun q hq => by
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge r (ε * q.1) with ht | ht
    · exact (hχ.comp contDiff_fst).contDiffAt.smul ((hCβ i μ).contDiffAt
        (prod_mem_nhds ((hopen r).mem_nhds ht) ((A.isOpen_domain i).mem_nhds hq.2)))
    · have h1 : ∀ᶠ p : ℝ × Coord 3 in 𝓝 q, ε * p.1 < m :=
        (continuous_const.mul continuous_fst).continuousAt.eventually_lt_const (ht.trans_lt hmr)
      exact contDiffAt_const.congr_of_eventuallyEq (h1.mono fun p hp => by
        show b p.1 i p.2 μ = 0
        rw [hb0 hp.le]
        rfl)
  have hbd (t : ℝ) (ht : m + 1 < ε * t) (i : A.Index) (μ : Fin 3) (x : Coord 3)
      (hx : x ∈ A.domain i) :
      deriv (fun s => b s i x μ) t + vectorField g π L (β + b t) i x μ = 0 := by
    have h1 : (fun s => b s i x μ) =ᶠ[𝓝 t] fun s => C s i x μ - β i x μ :=
      ((hopen (m + 1)).eventually_mem ht).mono fun s hs =>
        congrArg (fun c : FrameOneForm A => c i x μ) (hb1 (le_of_lt hs))
    rw [h1.deriv_eq, deriv_sub_const, hb1 ht.le, add_sub_cancel]
    exact hd t (by linarith) i μ x hx
  have hbl (i : A.Index) (μ : Fin 3) :
      TendstoLocallyUniformlyOn (fun t x => b (ε * t) i x μ) 0 atTop (A.domain i) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη x hx
    obtain ⟨V, hV, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (hl i μ) η hη x hx
    refine ⟨V, hV, (h1.and (eventually_ge_atTop (m + 1))).mono fun t ht y hy => ?_⟩
    have h2 : b (ε * t) i y μ = C (ε * t) i y μ - β i y μ :=
      congrArg (fun c : FrameOneForm A => c i y μ) (hb1 (ht.2.trans_eq (hεε t).symm))
    rw [h2, Pi.zero_apply, dist_zero_left, ← dist_eq_norm, dist_comm]
    exact ht.1 y hy
  obtain ⟨δ, hδ, h1⟩ := isExpSmall_of_eq_zero g ho hA (r := m + 1) hε hβ hβ' hb hbs
    (fun t ht => hb0 (ht.le.trans hm0)) hbd hbl
  have hε1 : |ε| = 1 := by rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
  refine ⟨δ, hδ, fun i Z hZ hZi k => ?_⟩
  obtain ⟨c, hc⟩ := h1 i Z hZ hZi k
  have hO : IsOpen ({t | r < ε * t} ×ˢ A.domain i) := (hopen r).prod (A.isOpen_domain i)
  have h2 (μ : Fin 3) := ((isCompact_Icc (a := r') (b := m + 1)).image
    (continuous_const_mul ε)).prod hZ |>.exists_bound_of_continuousOn
      (((hCβ i μ).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hO.uniqueDiffOn).mono (by
          rintro ⟨t, x⟩ ⟨⟨s, hs, rfl⟩, hx⟩
          exact ⟨show r < ε * (ε * s) by rw [hεε]; linarith [hs.1], hZi hx⟩))
  choose D hD using h2
  have hK0 : 0 ≤ (∑ μ, |D μ|) * Real.exp (δ * (|r'| + (m + 1))) :=
    mul_nonneg (Finset.sum_nonneg fun μ _ => abs_nonneg _) (Real.exp_pos _).le
  refine ⟨|c| + (∑ μ, |D μ|) * Real.exp (δ * (|r'| + (m + 1))), fun t ht x hx => ⟨?_, fun μ => ?_⟩⟩
  · rw [show iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (0 : FrameZeroForm A) i p.2) (t, x) = 0 from
      congrFun iteratedFDeriv_fun_zero (t, x), norm_zero]
    exact mul_nonneg (add_nonneg (abs_nonneg c) hK0) (Real.exp_pos _).le
  have ht' : |ε * t| = |t| := by rw [abs_mul, hε1, one_mul]
  rw [add_mul]
  rcases lt_or_ge (m + 1) (ε * t) with h | h
  · have h3 : ∀ᶠ p : ℝ × Coord 3 in 𝓝 (t, x), m + 1 < ε * p.1 :=
      (continuous_const.mul continuous_fst).continuousAt.eventually_const_lt h
    have h4 : (fun p : ℝ × Coord 3 => (C p.1 - β) i p.2 μ) =ᶠ[𝓝 (t, x)] fun p => b p.1 i p.2 μ :=
      h3.mono fun p hp => (congrArg (fun c : FrameOneForm A => c i p.2 μ) (hb1 (le_of_lt hp))).symm
    refine (congrArg norm (EventuallyEq.iteratedFDeriv ℝ h4 k).eq_of_nhds).trans_le ?_
    refine ((hc t (show 0 ≤ ε * t by linarith) x hx).2 μ).trans (le_add_of_le_of_nonneg ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le
    · exact mul_nonneg hK0 (Real.exp_pos _).le
  · refine le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg c) (Real.exp_pos _).le) ?_
    have h3 := hD μ (t, x) ⟨⟨ε * t, ⟨ht, h⟩, hεε t⟩, hx⟩
    rw [iteratedFDerivWithin_of_isOpen k hO (show (t, x) ∈ _ from ⟨hr.trans_le ht, hZi hx⟩)] at h3
    have h4 : |t| ≤ |r'| + (m + 1) := by
      rw [← ht']
      exact abs_le.2 ⟨by linarith [neg_abs_le r', show r' ≤ ε * t from ht],
        by linarith [abs_nonneg r']⟩
    refine h3.trans (((le_abs_self _).trans (Finset.single_le_sum (f := fun μ => |D μ|)
      (fun μ _ => abs_nonneg _) (Finset.mem_univ μ))).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (Finset.sum_nonneg fun μ _ => abs_nonneg _)
      (Real.one_le_exp ?_)
    nlinarith

end FurtherProofs.Orbifold.Official
