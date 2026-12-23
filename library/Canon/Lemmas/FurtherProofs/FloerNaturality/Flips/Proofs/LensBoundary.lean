/-
The boundary of the complement of a lens in the coordinates of the collar.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Lens
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The boundary of a lens

A point of the collar of a surface is a point of the surface and a time. In these coordinates the
boundary of a lens over the surface is the set where the fold, moved by the height, vanishes. Smooth
maps into the boundary of a side are smooth maps to the surface.

## Main definitions and results

* `FurtherProofs.FloerNaturality.SideReading.exists_contMDiff_lift`: lifts of smooth maps;
* `FurtherProofs.FloerNaturality.SideReading.Lens.foot`: the foot of a point of the collar;
* `FurtherProofs.FloerNaturality.SideReading.Lens.range_incl_side`: the boundary of the lens.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

/-! ### Folds -/

namespace IsFold

variable {a : ℝ → ℝ} (ha : IsFold a)
include ha

/-- A fold increases up to `1`. -/
theorem strictMonoOn : StrictMonoOn a (Iic 1) :=
  strictMonoOn_of_deriv_pos (convex_Iic 1) ha.contDiff.continuous.continuousOn fun x hx =>
    ha.deriv_pos x (by simpa using hx)

/-- A fold decreases from `1` on. -/
theorem strictAntiOn : StrictAntiOn a (Ici 1) := fun x hx y hy hxy => by
  rw [← ha.apply_two_sub x, ← ha.apply_two_sub y]
  exact ha.strictMonoOn (by simp only [mem_Iic]; linarith [mem_Ici.1 hy])
    (by simp only [mem_Iic]; linarith [mem_Ici.1 hx]) (by linarith)

/-- A fold is above a small level between two times only. -/
theorem mem_Icc_of_le_apply {c s : ℝ} (hc : c ≤ 1 / 2) (h : c ≤ a s) : s ∈ Icc c (2 - c) := by
  have key : ∀ r, c ≤ a r → c ≤ r := fun r hr => by
    by_contra! hlt
    exact hr.not_gt ((ha.apply_of_le r (by linarith)).trans_lt hlt)
  exact ⟨key s h, by linarith [key (2 - s) (by rwa [ha.apply_two_sub])]⟩

end IsFold

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C}

/-- **Smooth maps into the boundary of a side** are smooth maps to the surface. -/
theorem SideReading.exists_contMDiff_lift (R : SideReading S T) (W : BasedSide X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {κ : N → X.carrier} (hκ : ContMDiff I (𝓡 3) ∞ κ)
    (h : ∀ x, κ x ∈ frontier W.carrier) :
    ∃ b : N → R.surface W, ContMDiff I (𝓡 2) ∞ b ∧ ∀ x, R.incl W (b x) = κ x := by
  obtain ⟨n, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := X.carrier)
  choose b hb using fun x => (R.range_incl W).ge (h x)
  have hi := R.isSmoothEmbedding W
  refine ⟨b, Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (he.comp hi.contMDiff)
    (hemb.injective.comp hi.isEmbedding.injective) (fun y => ?_) (he.comp hκ)
    fun x => congrArg e (hb x), hb⟩
  rw [mfderiv_comp y (he.mdifferentiable (by simp) _) (hi.contMDiff.mdifferentiable (by simp) _)]
  exact (hde _).comp (hi.isImmersion.injective_mfderiv (by simp) y)

namespace SideReading.Lens

variable {R : SideReading S T} {V : BasedSide X} (L : R.Lens V)

/-- The time is smooth. -/
theorem contMDiff_time : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L.time := L.isCollared.isOrdered.morse.1

/-- The time vanishes on the surface. -/
theorem time_incl (x : R.surface V) : L.time (R.incl V x) = 0 :=
  frontier_lt_subset_eq L.contMDiff_time.continuous continuous_const
    (L.carrier_eq ▸ (R.range_incl V).le (mem_range_self x))

/-- The time of a point of the collar. -/
theorem time_flow {t : ℝ} (ht : t ∈ Icc (-16 : ℝ) 16) (x : R.surface V) :
    L.time (L.flow t (R.incl V x)) = t :=
  L.isCollared.apply_flow _ (L.time_incl x) t ht

/-- Points at the time `0` are points of the surface. -/
theorem exists_incl_eq {y : X.carrier} (h : L.time y = 0) : ∃ x, R.incl V x = y := by
  have hc := L.contMDiff_time.continuous
  have hΦ := L.isCollared.isFlowOf
  refine (R.range_incl V).ge ?_
  rw [L.carrier_eq, (isOpen_lt hc continuous_const).frontier_eq]
  refine ⟨?_, fun hy => (h ▸ hy : (0 : ℝ) < 0).false⟩
  have hlim : Tendsto (fun t => L.flow t y) (𝓝[<] 0) (𝓝 y) := by
    have h0 : ContinuousAt (fun t => L.flow t y) 0 :=
      (hΦ.continuous.comp (.prodMk_left y)).continuousAt
    simpa only [ContinuousAt, hΦ.map_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-16 : ℝ) < 0 by norm_num)] with t ht
  exact (L.isCollared.apply_flow y h t ⟨ht.1.le, by linarith [ht.2]⟩).trans_lt ht.2

/-- The foot of a point of the collar. -/
theorem exists_flow_eq {y : X.carrier} (h : L.time y ∈ Icc (-16 : ℝ) 16) :
    ∃ x, L.flow (L.time y) (R.incl V x) = y := by
  obtain ⟨x, hx⟩ := L.exists_incl_eq (L.isCollared.apply_foot y h)
  exact ⟨x, by rw [hx, L.isCollared.isFlowOf.apply_neg]⟩

/-- The coordinates of the collar are unique. -/
theorem flow_eq_flow_iff {s t : ℝ} (hs : s ∈ Icc (-16 : ℝ) 16) (ht : t ∈ Icc (-16 : ℝ) 16)
    {x y : R.surface V} : L.flow s (R.incl V x) = L.flow t (R.incl V y) ↔ s = t ∧ x = y := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  obtain rfl : s = t := by rw [← L.time_flow hs x, h, L.time_flow ht]
  have h' := congrArg (L.flow (-s)) h
  rw [L.isCollared.isFlowOf.neg_apply, L.isCollared.isFlowOf.neg_apply] at h'
  exact ⟨rfl, (R.isSmoothEmbedding V).isEmbedding.injective h'⟩

/-- The foot on the surface of a point of the collar. -/
def foot (y : X.carrier) : R.surface V :=
  haveI : Nonempty (R.surface V) := ⟨(R.surface V).point⟩
  invFun (R.incl V) (L.flow (-L.time y) y)

/-- The foot is on the orbit of the point. -/
theorem incl_foot {y : X.carrier} (h : L.time y ∈ Icc (-16 : ℝ) 16) :
    R.incl V (L.foot y) = L.flow (-L.time y) y :=
  invFun_eq (L.exists_incl_eq (L.isCollared.apply_foot y h))

/-- A point of the collar in its coordinates. -/
theorem flow_foot {y : X.carrier} (h : L.time y ∈ Icc (-16 : ℝ) 16) :
    L.flow (L.time y) (R.incl V (L.foot y)) = y := by
  rw [L.incl_foot h, L.isCollared.isFlowOf.apply_neg]

/-- The foot in coordinates. -/
theorem foot_flow {t : ℝ} (ht : t ∈ Icc (-16 : ℝ) 16) (x : R.surface V) :
    L.foot (L.flow t (R.incl V x)) = x := by
  refine (R.isSmoothEmbedding V).isEmbedding.injective ?_
  rw [L.incl_foot (by rwa [L.time_flow ht]), L.time_flow ht, L.isCollared.isFlowOf.neg_apply]

/-- The foot is continuous on the collar. -/
theorem continuousOn_foot : ContinuousOn L.foot (L.time ⁻¹' Icc (-16) 16) := by
  rw [(R.isSmoothEmbedding V).isEmbedding.continuousOn_iff]
  exact (L.isCollared.isFlowOf.continuous.comp
    (L.contMDiff_time.continuous.neg.prodMk continuous_id)).continuousOn.congr
      fun y hy => L.incl_foot hy

/-- Points of the lens have small times. -/
theorem mem_Ioo_of_nonneg {t : ℝ} {x : R.surface V}
    (h : 0 ≤ L.fold (t - L.height x) + L.height x) : t ∈ Ioo (-4 : ℝ) 4 := by
  have hx := L.isLensHeight.mem_Icc x
  have ht := L.isFold.mem_Icc_of_le_apply (c := -1 / 4) (s := t - L.height x) (by norm_num)
    (by linarith [hx.2])
  constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]

/-- **The boundary of the lens** in the coordinates of the collar. -/
theorem range_incl_side : range (R.incl L.side) = {y | ∃ x, ∃ t ∈ Icc (-4 : ℝ) 4,
    L.fold (t - L.height x) + L.height x = 0 ∧ L.flow t (R.incl V x) = y} := by
  have hΦ := L.isCollared.isFlowOf
  have hIcc : Icc (-4 : ℝ) 4 ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨g, -, Z, k, hk, hkU⟩ := L.side.exists_isSplittingSet
  have ho : IsOpen L.side.carrier := hkU ▸ isOpen_lt hk.cut.contMDiff.continuous continuous_const
  rw [R.range_incl, ho.frontier_eq]
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨x, t, ht, h0, rfl⟩ := L.compl_side.le hy'
    refine ⟨x, t, ht, (h0.eq_of_not_lt fun hpos => ?_).symm, rfl⟩
    have ht' := L.mem_Ioo_of_nonneg h0
    have hO : L.time ⁻¹' Ioo (-4) 4 ∈ 𝓝 (L.flow t (R.incl V x)) :=
      L.contMDiff_time.continuous.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by rw [L.time_flow (hIcc ht)]; exact ht'.1)
          (by rw [L.time_flow (hIcc ht)]; exact ht'.2))
    have hf : ContinuousAt L.foot (L.flow t (R.incl V x)) :=
      L.continuousOn_foot.continuousAt (mem_of_superset hO
        (preimage_mono (Ioo_subset_Icc_self.trans hIcc)))
    have he := L.isLensHeight.isMorseFunction.1.continuous.continuousAt.comp hf
    have hG := ((L.isFold.contDiff.continuous.continuousAt.comp
      (L.contMDiff_time.continuous.continuousAt.sub he)).add he).eventually
        (lt_mem_nhds (a := 0) (by
          simpa only [Pi.add_apply, Pi.sub_apply, comp_apply, L.time_flow (hIcc ht),
            L.foot_flow (hIcc ht)] using hpos))
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hO hG)
    exact L.compl_side.ge ⟨L.foot z, L.time z, Ioo_subset_Icc_self hz1, hz2.le,
      L.flow_foot (hIcc (Ioo_subset_Icc_self hz1))⟩ hz3
  · rintro ⟨x, t, ht, h0, rfl⟩
    refine ⟨?_, L.compl_side.ge ⟨x, t, ht, h0.ge, rfl⟩⟩
    have ht' := L.mem_Ioo_of_nonneg h0.ge
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ ε : ℝ, 0 < ε →
        L.fold (t + σ * ε - L.height x) + L.height x < 0 := by
      rcases le_or_gt (t - L.height x) 1 with h1 | h1
      · refine ⟨-1, fun ε hε => ?_⟩
        rw [← h0, add_lt_add_iff_right]
        exact L.isFold.strictMonoOn (by simp only [mem_Iic]; linarith) h1 (by linarith)
      · refine ⟨1, fun ε hε => ?_⟩
        rw [← h0, add_lt_add_iff_right]
        exact L.isFold.strictAntiOn h1.le (by simp only [mem_Ici]; linarith) (by linarith)
    have hlim : Tendsto (fun ε : ℝ => t + σ * ε) (𝓝[>] 0) (𝓝 t) := by
      have : Continuous fun ε : ℝ => t + σ * ε := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ((hΦ.continuous.comp (.prodMk_left _)).continuousAt.tendsto.comp
      hlim) ?_
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (Ioo_mem_nhds ht'.1 ht'.2)] with ε hε h4
    by_contra hn
    obtain ⟨x', t', ht1, h1, h2⟩ := L.compl_side.le hn
    obtain ⟨rfl, rfl⟩ := (L.flow_eq_flow_iff (hIcc ht1) (hIcc (Ioo_subset_Icc_self h4))).1 h2
    exact h1.not_gt (hσ ε hε)

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
