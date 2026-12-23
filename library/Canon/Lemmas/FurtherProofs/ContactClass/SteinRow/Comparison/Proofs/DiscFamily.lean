/-
A family of circles on the surface of a book that bound discs of the tunnels.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.CircleLine
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.SmoothFamily
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.StripCrossing
import Canon.Lemmas.FurtherProofs.BorderedSlides.CircleComplement

/-!
# A family of circles that bound discs of the tunnels

On the surface of a book there is a family of smooth circles that bound discs of the tube with
tunnels, one for every tunnel and one beside the meridian, and do not separate the surface.

## Main definitions

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily F V T h x`: the family `V` with strips `T` at
  the common points with the lower circles, which lie at the heights `h` and at the angles `x`.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_isDiscFamily`: the family exists.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Metric
open FarFloer.LensSpace Diag
open Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ}
  {V : Fin (B.number + 1) → Circle → B.Surface}

/-- The circles `V` bound discs of the tube with tunnels, do not separate the surface and are in
general position.  The last one is beside the meridian, the others cross the lower ones over the
tunnels. -/
structure IsDiscFamily (F : WindingFrame B.Surface (B.number + 1))
    (V : Fin (B.number + 1) → Circle → B.Surface) (T : Fin B.number → ℝ × ℝ → B.Surface)
    (h x : Fin B.number → ℝ) : Prop
    extends IsDoubledFamily F (fun j => V j.castSucc) T h x where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i)
  isPreconnected : IsPreconnected (circleSet V)ᶜ
  last_eq : V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64
  crosses_lower : ∀ (i : Fin B.number) j s t, V i.castSucc s = F.lower j t →
    (conj (velocity (V i.castSucc) s) * velocity (F.lower j) t).im ≠ 0
  crosses_core : ∀ (i : Fin B.number) j s t, V i.castSucc s = F.core j t →
    (conj (velocity (V i.castSucc) s) * velocity (F.core j) t).im ≠ 0

/-- A circle parallel to the meridian bounds a disc of the tube. -/
theorem IsFrame.boundsSingularDisc_parallel (hF : B.IsFrame F) {t : ℝ} (ht : |t| < 1) :
    Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
      (B.inclusion '' range (graphCircle (F.band F.μ) fun _ => t)) := by
  have := X.t2Space
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hc : Continuous fun w : ℂ => backTube B.tube 0 (B.place - δ * t, w) :=
    ((backTube B.tube).contMDiff 0).continuous.comp (by fun_prop)
  have he : IsEmbedding fun u : Circle => backTube B.tube 0 (B.place - δ * t, (u : ℂ)) := by
    have h1 : Continuous fun u : Circle => backTube B.tube 0 (B.place - δ * t, (u : ℂ)) :=
      hc.comp continuous_subtype_val
    exact (h1.isClosedEmbedding fun u v e =>
      Circle.ext ((backTube B.tube).injective e).2.1).isEmbedding
  have hexp : ∀ s, graphCircle (F.band F.μ) (fun _ => t) (Circle.exp s) = F.band F.μ (s, t) :=
    fun s => Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s
  refine Bridge.BoundsSingularDisc.of_disc he ?_ (F := fun z => backTube B.tube 0 (_, (z : ℂ)))
    (hc.comp continuous_subtype_val) (fun z => Or.inl (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, z.2⟩, rfl⟩))
    fun z u hz => by rw [hz]
  refine subset_antisymm (range_subset_iff.2 fun u => ?_) ?_
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h1 : Continuous fun s => σ (s, t) :=
      hT.contDiff_angle.continuous.comp (Continuous.prodMk_left t)
    obtain ⟨θ', hθ', e⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos θ (σ (0, t))
    have h2 := hT.angle_add_two_pi 0 t
    rw [zero_add] at h2
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc Real.two_pi_pos.le h1.continuousOn
      ⟨hθ'.1, hθ'.2.le.trans_eq h2.symm⟩
    refine ⟨_, ⟨Circle.exp s, rfl⟩, ?_⟩
    rw [hexp, hT.level_band _ ht, show σ (s, t) = θ' from hs, ← e]
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨Circle.exp (σ (s, t)), by rw [hexp, hT.level_band _ ht]⟩

/-- The circles are disjoint. -/
theorem IsDoubledFamily.disjoint_of_last (H : IsDoubledFamily F (fun j => V j.castSucc) T h x)
    (hlast : V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64) :
    Pairwise fun i j => Disjoint (range (V i)) (range (V j)) := by
  have h1 : ∀ i : Fin B.number, Disjoint (range (V i.castSucc)) (range (V (Fin.last _))) :=
    fun i => disjoint_right.2 fun p ⟨u, hu⟩ hp => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hlast, show graphCircle (F.band F.μ) (fun _ => 1 / 64) (Circle.exp s) =
        F.band F.μ (s, 1 / 64) from
          Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s] at hu
      exact H.band_notMem i s (1 / 64) (by norm_num) (hu ▸ hp)
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j => exact (h1 j).symm
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact h1 i
    | cast j => exact H.pairwise_disjoint fun e => hij (e ▸ rfl)

/-- **A way round a circle**: along the parallel to the upper half of the belt and back along the
last lower circle. -/
theorem IsDoubledFamily.exists_beltArc (hF : B.IsFrame F)
    (H : IsDoubledFamily F (fun j => V j.castSucc) T h x)
    (hlast : V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64) (j : Fin B.number) :
    ∃ P : Set B.Surface, IsPreconnected P ∧ Disjoint P (⋃ i, range (V i)) ∧
      ∀ᶠ u in 𝓝[≠] (0 : ℝ), T j (1 / 2, u) ∈ P := by
  have := X.t2Space
  have hp := Real.pi_gt_three
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hh := H.height_mem j
  have hh1 : |h j| < 1 := abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hh.1, hh.2.trans_le (by norm_num)⟩
  -- the parallel
  obtain ⟨m, hm, hmι⟩ : ∃ m : ℝ → B.Surface, Continuous m ∧
      ∀ s, B.inclusion (m s) = B.tunnel j (sidePoint (h j) (Circle.exp s)) := by
    obtain ⟨N, hN, hNι⟩ := exists_sideBand B.isCollar B.isTunnelCharts B.toLevel j
    refine ⟨fun s => N (s, 2 * h j), hN.contMDiff.continuous.comp (Continuous.prodMk_left _),
      fun s => ?_⟩
    have h1 := hNι (s, 2 * h j) (abs_lt.2
        ⟨neg_lt_iff_pos_add.2 (add_pos (mul_pos zero_lt_two hh.1) zero_lt_one), by linarith [hh.2]⟩)
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at h1
  have hmband : ∀ s (q : ℝ × ℝ), |q.2| < 1 → m s ≠ F.band F.μ q := fun s q hq e => by
    have h1 := hmι s
    rw [e, hT.level_band q hq, B.backTube_eq_rimPoint] at h1
    exact B.tunnel_notMem_torus j hh1 _ _ h1.symm
  -- the gap of the last lower circle
  obtain ⟨c, hc⟩ : ∃ c, c = F.lower (Fin.last B.number) := ⟨_, rfl⟩
  have hce : IsEmbedding c := hc ▸ (F.lower_isSmoothEmbedding _).isEmbedding
  obtain ⟨φ, hφ, hφc⟩ : ∃ φ : ℝ → Circle, ContinuousOn φ (Icc (-(1 / 2)) (1 / 32)) ∧
      ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 32), c (φ t) = F.band F.μ (0, t) := by
    have h1 : ∀ t : ℝ, ∃ u, t ∈ Icc (-(1 / 2) : ℝ) (1 / 32) → c u = F.band F.μ (0, t) :=
      fun t => by
        by_cases ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 32)
        · obtain ⟨u, hu⟩ := (hF.band_mem_last_iff (s := 0) (t := t)
            (abs_lt.2 ⟨by linarith [ht.1], ht.2.trans_lt (by norm_num)⟩)).2 Circle.exp_zero
          exact ⟨u, fun _ => by rw [hc, hu]⟩
        · exact ⟨1, fun h => absurd h ht⟩
    choose φ hφ using h1
    refine ⟨φ, hce.continuousOn_iff.2 ?_, hφ⟩
    exact ((F.isBand F.μ).contMDiff.continuous.comp
      (Continuous.prodMk_right 0)).continuousOn.congr hφ
  obtain ⟨G, hG⟩ : ∃ G, G = φ '' Icc (-(1 / 2)) (1 / 32) := ⟨_, rfl⟩
  have hΛ : IsPreconnected (c '' Gᶜ) := by
    rw [hG]
    exact (BorderedSlides.isPreconnected_compl_circle (isPreconnected_Icc.image _ hφ)).image _
      hce.continuous.continuousOn
  have hend : ∀ s, (Circle.exp s : ℂ).re = 0 → m s ∈ c '' Gᶜ := fun s hs => by
    obtain ⟨u, hu⟩ := (hF.mem_last_iff (m s)).2 (by
      rwa [hmι, B.angle_sidePoint_eq_neg_one_iff j hh1.le])
    refine ⟨u, fun hG' => ?_, by rw [hc, hu]⟩
    rw [hG] at hG'
    obtain ⟨t, ht, rfl⟩ := hG'
    rw [← hc, hφc t ht] at hu
    exact hmband s (0, t) (abs_lt.2
        ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt (by norm_num)⟩) hu.symm
  have hx := H.angle_mem j
  refine ⟨m '' Ico (-(π / 2)) (x j) ∪ (c '' Gᶜ ∪ m '' Ioc (x j) (π / 2)), ?_, ?_, ?_⟩
  · refine IsPreconnected.union' ⟨m (-(π / 2)), mem_image_of_mem _ ⟨le_rfl, hx.1⟩, Or.inl
      (hend _ ?_)⟩ (isPreconnected_Ico.image _ hm.continuousOn) (IsPreconnected.union'
        ⟨m (π / 2), hend _ ?_, mem_image_of_mem _ ⟨hx.2, le_rfl⟩⟩ hΛ
          (isPreconnected_Ioc.image _ hm.continuousOn)) <;>
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] <;> simp
  · have hl : ∀ u, ∃ s, V (Fin.last B.number) u = F.band F.μ (s, 1 / 64) := fun u => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨s, hlast ▸ Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s⟩
    have h1 : ∀ s ∈ Icc (-(π / 2)) (π / 2), s ≠ x j → m s ∉ ⋃ i, range (V i) := by
      intro s hs hne hm
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨u, hu⟩ := hi
        obtain ⟨s', e⟩ := hl u
        exact hmband s (s', 1 / 64) (by norm_num [abs_lt]) (hu.symm.trans e)
      | cast i => exact hne ((H.mem_iff i j _ s hs (hmι s)).1 hi).2
    refine disjoint_left.2 ?_
    rintro _ (⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩) hm
    · exact h1 s ⟨hs.1, hs.2.le.trans hx.2.le⟩ hs.2.ne hm
    · have h2 : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 32), c u ≠ F.band F.μ (0, t) := fun t ht e => by
        rw [← hφc t ht] at e
        exact hu (hce.injective e ▸ hG ▸ mem_image_of_mem φ ht)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨v, hv⟩ := hi
        obtain ⟨s, e⟩ := hl v
        have h3 : F.band F.μ (s, 1 / 64) ∈ range (F.lower (Fin.last B.number)) :=
          ⟨u, by rw [← e, hv, hc]⟩
        rw [hF.band_mem_last_iff (by norm_num [abs_lt]), ← Circle.exp_zero, Circle.exp_eq_exp] at h3
        obtain ⟨k, hk⟩ := h3
        refine h2 (1 / 64) (by norm_num) ?_
        rw [← hv, e, hk, ← (F.isBand F.μ).periodic_int k 0 (1 / 64)]
      | cast i =>
        obtain ⟨t, ht, e⟩ := H.inter_last_subset i ⟨hi, hc ▸ mem_range_self u⟩
        exact h2 t ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩ e.symm
    · exact h1 s ⟨hx.1.le.trans hs.1.le, hs.2⟩ hs.1.ne' hm
  · have h1 : Ioo (-(π / 2) - x j) (π / 2 - x j) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (sub_neg.2 hx.1) (sub_pos.2 hx.2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with u hu hu1
    rw [B.injective_inclusion ((H.strip_middle j u).trans (hmι (x j + u)).symm)]
    rcases lt_or_gt_of_ne (show u ≠ 0 from hu) with h | h
    · exact Or.inl (mem_image_of_mem _
        ⟨sub_le_iff_le_add'.1 hu1.1.le, add_lt_of_le_of_neg le_rfl h⟩)
    · exact Or.inr (Or.inr (mem_image_of_mem _
        ⟨lt_add_of_pos_right _ h, le_sub_iff_add_le'.1 hu1.2.le⟩))

/-- **The circles do not separate the surface.** -/
theorem IsDoubledFamily.isPreconnected_compl (hF : B.IsFrame F)
    (H : IsDoubledFamily F (fun j => V j.castSucc) T h x)
    (hV : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i))
    (hdis : Pairwise fun i j => Disjoint (range (V i)) (range (V j)))
    (hlast : V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64) :
    IsPreconnected (circleSet V)ᶜ := by
  have := X.t2Space
  have : CompactSpace B.Surface := B.toLevel.symm.toHomeomorph.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  refine isPreconnected_compl_of_strips hV hdis fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    have hexp : ∀ s, V (Fin.last B.number) (Circle.exp s) = F.band F.μ (s, 1 / 64) := fun s => by
      rw [hlast]
      exact Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s
    refine ⟨F.band F.μ, (F.s₀, 1 / 64), F.long '' {Circle.exp (1 / 64)}ᶜ,
      (F.isBand F.μ).isLocalDiffeomorphAt _ (by norm_num [abs_lt]), ?_,
      ⟨Circle.exp F.s₀, hexp F.s₀⟩, ?_, ?_, ?_⟩
    · have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (F.s₀, 1 / 64), p.2 ∈ Icc (-(1 / 32) : ℝ) (7 / 8) :=
        continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [h1] with p hp
      have h2 : |p.2| < 1 := abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hp.1, by linarith [hp.2]⟩
      refine ⟨fun hm => ?_, fun h0 => mem_iUnion.2 ⟨Fin.last _, Circle.exp p.1, ?_⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        induction i using Fin.lastCases with
        | last =>
          obtain ⟨u, hu⟩ := hi
          obtain ⟨s, rfl⟩ := Circle.exp_surjective u
          rw [hexp] at hu
          exact ((F.isBand F.μ).injective _ _ (by norm_num [abs_lt]) h2 hu).1.symm
        | cast i => exact absurd hi (H.band_notMem i p.1 p.2 hp)
      · rw [hexp, ← show p.2 = 1 / 64 from h0]
    · exact (BorderedSlides.isPreconnected_compl_circle isPreconnected_singleton).image _
        F.isRadius.isSmoothEmbedding.contMDiff.continuous.continuousOn
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ hm
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨v, hv⟩ := hi
        obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rw [hexp] at hv
        exact hu (F.eq_of_long_eq (by norm_num [abs_lt]) hv.symm).1
      | cast i => exact disjoint_left.1 (H.disjoint_long i) hi (mem_range_self u)
    · have h1 : Ioo (-1 : ℝ) 1 ∈ 𝓝 (1 / 64 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with u hu hu1
      refine ⟨Circle.exp u, fun e => hu ?_, F.isRadius.apply_exp u (abs_lt.2 hu1)⟩
      have hp := Real.pi_gt_three
      rw [mem_singleton_iff] at e
      rw [mem_singleton_iff, ← Circle.arg_exp (x := u)
          ((neg_le_neg (le_trans (by norm_num) hp.le)).trans_lt hu1.1)
          (hu1.2.le.trans (le_trans (by norm_num) hp.le)),
        e, Circle.arg_exp (neg_lt.2 (lt_of_le_of_lt (by norm_num) hp))
            (le_trans (by norm_num) hp.le)]
  | cast j =>
    obtain ⟨P, hP, hPV, hPT⟩ := H.exists_beltArc hF hlast j
    refine ⟨T j, (1 / 2, 0), P, H.isLocalDiffeomorphAt j, ?_, (H.strip_iff j).self_of_nhds.2 rfl,
      hP, hPV, hPT⟩
    have h1 : ∀ i, i ≠ j.castSucc → ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T j p ∉ range (V i) :=
      fun i hi => (H.isLocalDiffeomorphAt j).contMDiffAt.continuousAt
        ((isCompact_range (hV i).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
          (disjoint_right.1 (hdis hi) ((H.strip_iff j).self_of_nhds.2 rfl)))
    filter_upwards [H.strip_iff j, eventually_all.2 fun i => eventually_imp_distrib_left.2 (h1 i)]
      with p hp hp'
    rw [← hp, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => by_contra fun hj => hp' i (fun e => hj (e ▸ hi)) hi, fun h => ⟨_, h⟩⟩

/-- **Circles of discs of the tunnels with a parallel of the meridian** are such a family. -/
theorem IsDoubledFamily.isDiscFamily (hF : B.IsFrame F)
    (H : IsDoubledFamily F (fun j => V j.castSucc) T h x)
    (hV : ∀ j : Fin B.number, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V j.castSucc))
    (hlast : V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64)
    (hl : ∀ (i : Fin B.number) j s t, V i.castSucc s = F.lower j t →
      (conj (velocity (V i.castSucc) s) * velocity (F.lower j) t).im ≠ 0)
    (hc : ∀ (i : Fin B.number) j s t, V i.castSucc s = F.core j t →
      (conj (velocity (V i.castSucc) s) * velocity (F.core j) t).im ≠ 0) :
    IsDiscFamily F V T h x := by
  have hVs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i) := fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [hlast]
      exact (F.isBand F.μ).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by
        norm_num [abs_lt]
    | cast i => exact hV i
  exact ⟨H, hVs, H.isPreconnected_compl hF hVs (H.disjoint_of_last hlast) hlast, hlast, hl, hc⟩

/-- **The family exists.** -/
theorem IsFrame.exists_isDiscFamily (hF : B.IsFrame F) : ∃ V T h x, IsDiscFamily F V T h x := by
  obtain ⟨a, T, h, x, ha, H₀⟩ := hF.exists_isDoubledFamily
  obtain ⟨V, hV, H, hl, hc⟩ := H₀.exists_smooth hF ha
  obtain ⟨W, hW, hWl⟩ : ∃ W : Fin (B.number + 1) → Circle → B.Surface,
      (∀ j : Fin B.number, W j.castSucc = V j) ∧
        W (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64 :=
    ⟨Fin.snoc V _, fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  obtain rfl : (fun j => W j.castSucc) = V := funext hW
  exact ⟨W, T, h, x, H.isDiscFamily hF hV hWl hl hc⟩

/-- The circles are disjoint. -/
theorem IsDiscFamily.disjoint (H : IsDiscFamily F V T h x) :
    Pairwise fun i j => Disjoint (range (V i)) (range (V j)) :=
  H.toIsDoubledFamily.disjoint_of_last H.last_eq

/-- They bound discs. -/
theorem IsDiscFamily.boundsSingularDisc (H : IsDiscFamily F V T h x) (hF : B.IsFrame F)
    (i : Fin (B.number + 1)) :
    Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
      (B.inclusion '' range (V i)) := by
  induction i using Fin.lastCases with
  | last => exact H.last_eq ▸ hF.boundsSingularDisc_parallel (by norm_num [abs_lt])
  | cast i => exact H.disc i

end FurtherProofs.ContactClass.BookFrame

end
