/-
Trajectories between non-degenerate critical points of the perturbed Chern-Simons function.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.ConvexJoint
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.FlowLines
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UniformLimits

/-!
# Trajectories between non-degenerate critical points

A trajectory of the perturbed Chern-Simons function on a marked bundle over a closed bifold
approaches its ends exponentially by definition.  At non-degenerate ends this is automatic: every
downward gradient line which tends to them, uniformly on the compact parts of the charts, is a
trajectory.

## Main results

* `InstantonWeb.tendstoLocallyUniformlyOn_of_part`: limits over some charts which cover are limits
  over all charts.
* `InstantonWeb.isFlowLine_iff_tendsto`: trajectories as gradient lines with given limits.
-/

open scoped ContDiff Topology
open Set Filter GaugeAnalysis GaugeAnalysis.WebProductCylinder FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (tendsto_mul_exp)

noncomputable section

namespace InstantonWeb

/-- Locally uniform limits on an open set, as limits of differences at all points. -/
private theorem tendstoLocallyUniformlyOn_iff_sub {F : ℝ → Coord 3 → End3} {f : Coord 3 → End3}
    {l : Filter ℝ} {s : Set (Coord 3)} (hs : IsOpen s) : TendstoLocallyUniformlyOn F f l s ↔
      ∀ x ∈ s, Tendsto (fun p : ℝ × Coord 3 => F p.1 p.2 - f p.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx => ?_
  rw [hs.nhdsWithin_eq hx, tendsto_uniformity_iff_dist_tendsto_zero,
    tendsto_zero_iff_norm_tendsto_zero (f := fun p : ℝ × Coord 3 => F p.1 p.2 - f p.2)]
  simp only [dist_eq_norm, norm_sub_rev]

/-- Linear combinations with converging coefficients of terms that tend to zero. -/
private theorem tendsto_sum_smul_zero {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter X} {c : Fin 3 → X → ℝ} {d : Fin 3 → ℝ} {u : Fin 3 → X → F}
    (hc : ∀ ν, Tendsto (c ν) l (𝓝 (d ν))) (hu : ∀ ν, Tendsto (u ν) l (𝓝 0)) :
    Tendsto (fun p => ∑ ν, c ν p • u ν p) l (𝓝 0) := by
  simpa only [smul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun ν _ => (hc ν).smul (hu ν)

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {β : FrameOneForm A} {B : ℝ → FrameOneForm A}

/-- **Limits over some charts.** Connections which tend to a connection locally uniformly over some
charts which cover do so over all charts. -/
theorem tendstoLocallyUniformlyOn_of_part {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ)
    {Q : BifoldBundle A} (hB : ∀ t, Q.IsConnection (B t)) (hβ : Q.IsConnection β) {l : Filter ℝ}
    (h : ∀ j μ, TendstoLocallyUniformlyOn (fun t x => B t (κ j) x μ) (fun x => β (κ j) x μ) l
      (A.domain (κ j))) (i : A.Index) (μ : Fin 3) :
    TendstoLocallyUniformlyOn (fun t x => B t i x μ) (fun x => β i x μ) l (A.domain i) := by
  refine (tendstoLocallyUniformlyOn_iff_sub (A.isOpen_domain i)).2 fun x hx => ?_
  obtain ⟨j, V, φ, k, hV, hk⟩ := exists_isFrameChange_part hκ Q hx
  have hφ : Tendsto (fun p : ℝ × Coord 3 => (p.1, φ p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (φ x)) :=
    tendsto_id.prodMap (hk.contDiffAt hV).continuousAt
  have h1 ν := ((tendstoLocallyUniformlyOn_iff_sub (A.isOpen_domain _)).1 (h j ν) _
    (hk.isLift.2.2.1 hV)).comp hφ
  have h2 ν : Tendsto (fun p : ℝ × Coord 3 => jacobian φ p.2 ν μ) (l ×ˢ 𝓝 x)
      (𝓝 (jacobian φ x ν μ)) :=
    (contDiffAt_jacobian (hk.contDiffAt hV) ν μ).continuousAt.tendsto.comp tendsto_snd
  have h3 : Tendsto (fun p : ℝ × Coord 3 => k p.2) (l ×ˢ 𝓝 x) (𝓝 (k x)) :=
    (hk.contDiffOn.continuousOn.continuousAt (hk.isLift.1.mem_nhds hV)).tendsto.comp tendsto_snd
  have h4 := ((BifoldConnection.contDiff_star.continuous.tendsto (k x)).comp h3).mul
    ((tendsto_sum_smul_zero h2 h1).mul h3)
  rw [zero_mul, mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [prod_mem_prod univ_mem (hk.isLift.1.mem_nhds hV)] with p hp
  have h5 := hk.mul_oneForm (isOneForm_sub (hB p.1) hβ) hp.2 μ
  simp only [Pi.sub_apply] at h5
  simp only [Function.comp_apply]
  rw [h5, ← mul_assoc, (hk.isRotation hp.2).1, one_mul]

end Limits

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- Exponentially small differences tend to zero. -/
theorem tendstoLocallyUniformlyOn_of_isExpSmall {β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    {J : Set ℝ} {l : Filter ℝ} (hJ : J ∈ l) (hl : Tendsto (fun t : ℝ => |t|) l atTop)
    (h : IsExpSmall J fun t => ((0 : FrameZeroForm A), B t - β)) (i : A.Index) (μ : Fin 3) :
    TendstoLocallyUniformlyOn (fun t x => B t i x μ) (fun x => β i x μ) l (A.domain i) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact (A.isOpen_domain i)).2 fun K hKi hK => ?_
  obtain ⟨c, hc⟩ := h i K hK hKi 0
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
  filter_upwards [hJ, ((tendsto_mul_exp hδ c).comp hl).eventually_lt_const hη] with t ht ht' x hx
  have h1 := (hc t ht x hx).2 μ
  rw [norm_iteratedFDeriv_zero] at h1
  rw [dist_comm, dist_eq_norm]
  exact h1.trans_lt ht'

/-- The path `B` is a smooth downward gradient line of connections which tends to `α` and `β`,
uniformly on the compact parts of the charts. -/
private def IsLimitLine (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) (α β : FrameOneForm A) (B : ℝ → FrameOneForm A) : Prop :=
  (∀ t, P.IsConnection (B t)) ∧
    (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) ∧
    (∀ t i μ, ∀ x ∈ A.domain i,
      deriv (fun s => B s i x μ) t + (starTwo g (curvature (B t)) + π.gradient g L (B t)) i x μ =
        0) ∧
    (∀ i μ, TendstoLocallyUniformlyOn (fun t x => B t i x μ) (fun x => α i x μ) atBot
      (A.domain i)) ∧
    ∀ i μ, TendstoLocallyUniformlyOn (fun t x => B t i x μ) (fun x => β i x μ) atTop
      (A.domain i)

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- Over charts with convex domains the gradient lines with non-degenerate limits are
trajectories. -/
private theorem isFlowLine_of_convex (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (π : Perturbation A U w) {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (hα : α ∈ criticalForms g π L) (hβ : β ∈ criticalForms g π L) (hα' : IsNondegenerate g π L α)
    (hβ' : IsNondegenerate g π L β) (h : IsLimitLine g π L α β B) : IsFlowLine g π L α β B := by
  obtain ⟨hB, hs, hd, hl, hr⟩ := h
  refine ⟨hB, hs, hd, ?_, ?_⟩
  · have h1 := isExpSmall_sub g ho hA (ε := -1) (r := -1) (r' := 0) (R := 0) (by norm_num) hα hα'
      (by norm_num) (fun t _ => hB t) (fun i μ => (hs i μ).mono fun q hq => ⟨mem_univ _, hq.2⟩)
      (fun t _ => hd t) fun i μ u hu x hx => (hl i μ u hu x hx).imp fun V hV =>
        ⟨hV.1, (tendsto_id.const_mul_atTop_of_neg neg_one_lt_zero).eventually hV.2⟩
    simp only [neg_one_mul, neg_nonneg] at h1
    exact h1
  · have h1 := isExpSmall_sub g ho hA (ε := 1) (r := -1) (r' := 0) (R := 0) (by norm_num) hβ hβ'
      (by norm_num) (fun t _ => hB t) (fun i μ => (hs i μ).mono fun q hq => ⟨mem_univ _, hq.2⟩)
      (fun t _ => hd t) fun i μ => by simpa only [one_mul] using hr i μ
    simp only [one_mul] at h1
    exact h1

/-- Gradient lines with non-degenerate limits over the charts `b` of an atlas are trajectories, if
the other charts have convex domains and the charts `a` too. -/
private theorem isFlowLine_of_part {ι κ : Type} {a : ι → A.Index} {b : κ → A.Index}
    (ha : A.Covers a) {hb : A.Covers b} (hia : a.Injective) (hib : b.Injective)
    (hA : ∀ i, Convex ℝ (A.domain (a i))) (hA' : ∀ i ∉ range b, Convex ℝ (A.domain i))
    (ho : A.IsOriented) (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle (A.part hb)}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm (A.part hb)}
    {B : ℝ → FrameOneForm (A.part hb)}
    (hα : α ∈ criticalForms (g.part hb) (π.onAtlas (A.part hb)) L)
    (hβ : β ∈ criticalForms (g.part hb) (π.onAtlas (A.part hb)) L)
    (hα' : IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L α)
    (hβ' : IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L β)
    (h : IsLimitLine (g.part hb) (π.onAtlas (A.part hb)) L α β B) :
    IsFlowLine (g.part hb) (π.onAtlas (A.part hb)) L α β B := by
  obtain ⟨hB, hs, hd, hl, hr⟩ := h
  obtain ⟨Q, rfl⟩ := exists_part_eq hb hib hA' P
  obtain ⟨α, h1, rfl⟩ := exists_isConnection_part hα.1
  obtain ⟨β, h2, rfl⟩ := exists_isConnection_part hβ.1
  choose C hC hC' using fun t => exists_isConnection_part (hB t)
  obtain rfl : (fun t => C t ∘ b) = B := funext hC'
  have hL : (L.ofPart hib).IsCompatible (L.ofPart hib) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  have hL' := (L.ofPart hib).part_isCompatible ha hia
  have hs' := (isSmoothPath_sub_iff h1).1 ((isExpSmall_partPath_iff (hκ := hb) (T := ∅)
    (u := fun t => ((0 : FrameZeroForm A), C t - α)) fun t =>
      ⟨(pairForms Q).zero_mem.1, isOneForm_sub (hC t) h1⟩).1
        ⟨(isSmoothPath_sub_iff (h1.part hb)).2 hs, 1, one_pos, fun _ _ _ _ _ => ⟨0, by simp⟩⟩).1
  have hd' t := deriv_add_vectorField_eq_zero π g ho hC hs' hb (t := t) (L := L.ofPart hib)
    fun j μ x hx => by
      have h3 := hd t j μ x hx
      rwa [← vectorField, vectorField_part (hC t) hL π g] at h3
  have hn {γ : FrameOneForm A} (h3 : Q.IsConnection γ) :=
    (isNondegenerate_part_iff h3 hL' π g ho).2 ∘ (isNondegenerate_part_iff h3 hL π g ho).1
  have hc {γ : FrameOneForm A} (h3 : Q.IsConnection γ) :=
    (mem_criticalSet_part_iff h3 hL' π g ho).2 ∘ (mem_criticalSet_part_iff h3 hL π g ho).1
  refine (isFlowLine_part_iff hL π g ho hC h1 h2).2 ((isFlowLine_part_iff hL' π g ho hC h1 h2).1
    (isFlowLine_of_convex (g.part ha) (fun i j => ho (a i) (a j)) hA _ (hc h1 hα) (hc h2 hβ)
      (hn h1 hα') (hn h2 hβ') ⟨fun t => (hC t).part ha, fun i => hs' (a i), fun t j μ x hx => ?_,
        fun i => tendstoLocallyUniformlyOn_of_part hb hC h1 hl (a i),
        fun i => tendstoLocallyUniformlyOn_of_part hb hC h2 hr (a i)⟩))
  rw [← vectorField, vectorField_part (hC t) hL' π g]
  exact hd' t (a j) μ x hx

/-- **The trajectories from `α` to `β`** are the smooth paths of connections with
`dB/dt + *F + V(B) = 0` that tend to `α` and `β`, if these critical points are non-degenerate: then
the exponential convergence in the definition is automatic. -/
theorem isFlowLine_iff_tendsto (g : BifoldMetric A) (ho : A.IsOriented) (π : Perturbation A U w)
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) {α β : FrameOneForm A}
    {B : ℝ → FrameOneForm A} (hα : α ∈ criticalForms g π L) (hβ : β ∈ criticalForms g π L)
    (hα' : IsNondegenerate g π L α) (hβ' : IsNondegenerate g π L β) :
    IsFlowLine g π L α β B ↔ (∀ t, P.IsConnection (B t)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) ∧
      (∀ t i μ, ∀ x ∈ A.domain i,
        deriv (fun s => B s i x μ) t + (starTwo g (curvature (B t)) + π.gradient g L (B t)) i x μ =
          0) ∧
      (∀ i μ, TendstoLocallyUniformlyOn (fun t x => B t i x μ) (fun x => α i x μ) atBot
        (A.domain i)) ∧
      ∀ i μ, TendstoLocallyUniformlyOn (fun t x => B t i x μ) (fun x => β i x μ) atTop
        (A.domain i) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, tendstoLocallyUniformlyOn_of_isExpSmall
    (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h.2.2.2.1, tendstoLocallyUniformlyOn_of_isExpSmall
      (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h.2.2.2.2⟩, fun h => ?_⟩
  obtain ⟨A', h', h'', g', hA', ho', hg⟩ := ho.exists_joint_convex g
  have hC : ∀ i ∉ range (Sum.inr : A.Index → A'.Index ⊕ A.Index),
      Convex ℝ ((Sum.elim A'.domain A.domain : _ → Set (Coord 3)) i) := by
    rintro (i | j) hj
    exacts [hA' i, absurd (mem_range_self j) hj]
  have h1 := isFlowLine_of_part (A := A'.joint A h' h'') (a := Sum.inl) (b := Sum.inr)
    A'.exists_chart (hb := A.exists_chart) Sum.inl_injective Sum.inr_injective hA' hC ho' hg.joint
      (π.onAtlas _) (P := P) (L := L) (α := α) (β := β) (B := B)
  rw [π.onAtlas_onAtlas] at h1
  rw [← π.onAtlas_self] at hα hβ hα' hβ' h ⊢
  exact h1 hα hβ hα' hβ' h

end InstantonWeb
