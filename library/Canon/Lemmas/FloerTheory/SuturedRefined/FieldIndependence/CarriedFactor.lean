/-
A factor on the surface as the trace of a factor over the lower side.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.SideFlows
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Sutured.Slides.SideRetraction
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Extension
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Feet
import Mathlib.Analysis.Complex.Tietze

/-!
# Carrying a factor over the lower side

A function without zeros on the surface that is `1` outside the compact part and has a logarithm
off the lower circles is the trace of a function without zeros on the lower side that is `1` below
the low level and at the boundary.  Near the circles it is an exponential; what is left is `1`
there and is carried down by the flow, and on the low level its logarithm extends over the feet.

## Main results

* `FarFloer.Sutured.SideData.exists_log_bands`: the logarithm near the circles.
* `FarFloer.Sutured.SideData.exists_carried_factor`: the factor over the lower side.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- The cut-off: `1` up to one, `0` from three halves on. -/
private def cutoff (t : ℝ) : ℝ := max 0 (min 1 (3 - 2 * |t|))

namespace SideData

variable (P : SideData D D')

include P in
/-- **Near the circles** a function with a logarithm off them is an exponential, of a function
that vanishes outside the compact part. -/
theorem exists_log_bands {f : D.Surface → ℂ} (hf : Continuous f) (hf0 : ∀ z, f z ≠ 0)
    {l : D.Surface → ℂ} (hl : ContinuousOn l (Manifold3.circleSet D.lower)ᶜ)
    (hle : ∀ z ∉ Manifold3.circleSet D.lower, Complex.exp (l z) = f z) :
    ∃ μ : D.Surface → ℂ, Continuous μ ∧ (∀ z ∉ interior P.core, μ z = 0) ∧
      ∀ z, D.inclusion z ∈ P.nearCircles → Complex.exp (μ z) = f z := by
  classical
  have := D.isEmbedding.t2Space
  -- the band off its core is off the circles
  have hone : ∀ k (w : Circle), P.band k (w, 1) ∈ (Manifold3.circleSet D.lower)ᶜ :=
    fun k w hmem => by
    obtain ⟨i, w', hw'⟩ := mem_iUnion.1 hmem
    rw [← P.band_core] at hw'
    rcases eq_or_ne i k with rfl | hne
    · simpa using (P.band_isOpenEmbedding i).injective hw'
    · exact disjoint_right.1 (P.band_disjoint hne) (mem_range_self (w, (1 : ℝ))) ⟨_, hw'⟩
  have hlog : ∀ k, ContinuousLog.HasLogOn (fun p => f (P.band k p)) (univ ×ˢ Icc (-2 : ℝ) 2) :=
    fun k => by
      set H : (Circle × ℝ) × ℝ → ℂ := fun p => f (P.band k (p.1.1, 1 - p.2 + p.2 * p.1.2))
      refine (ContinuousLog.HasLogOn.of_homotopy (isCompact_univ.prod isCompact_Icc) H
        (hf.comp ((P.band_isOpenEmbedding k).continuous.comp (by fun_prop))).continuousOn
        (fun p _ => hf0 _) ⟨fun p => l (P.band k (p.1, 1)),
          hl.comp ((P.band_isOpenEmbedding k).continuous.comp (by fun_prop)).continuousOn
            (fun p _ => hone k p.1), fun p _ => ?_⟩).congr fun p _ => ?_
      · simp [H, hle _ (hone k p.1)]
      · simp [H]
  choose L hL hLe using hlog
  set m : Fin D.size → D.Surface → ℂ := fun k =>
    Function.extend (P.band k) (fun p => (cutoff p.2 : ℂ) * L k p) 0
  have hband : ∀ k p, m k (P.band k p) = (cutoff p.2 : ℂ) * L k p := fun k p =>
    (P.band_isOpenEmbedding k).injective.extend_apply _ _ p
  have hoff : ∀ k z, z ∉ P.band k '' univ ×ˢ Ioo (-(3 / 2) : ℝ) (3 / 2) → m k z = 0 :=
    fun k z hz => by
    by_cases h : ∃ p, P.band k p = z
    · obtain ⟨p, rfl⟩ := h
      have hp : 3 / 2 ≤ |p.2| := not_lt.1 fun h => hz ⟨p, ⟨mem_univ _, abs_lt.1 h⟩, rfl⟩
      rw [hband, cutoff, max_eq_left ((min_le_right _ _).trans (by linarith)), Complex.ofReal_zero,
        zero_mul]
    · exact extend_apply' _ _ _ h
  have hm : ∀ k, Continuous (m k) := fun k => by
    set U := P.band k '' univ ×ˢ Ioo (-(3 / 2) : ℝ) (3 / 2)
    set K := P.band k '' univ ×ˢ Icc (-2 : ℝ) 2
    have hUK : U ⊆ K := image_mono (Set.prod_mono_right fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hK : IsClosed K :=
      ((isCompact_univ.prod isCompact_Icc).image (P.band_isOpenEmbedding k).continuous).isClosed
    have hU : IsOpen U := (P.band_isOpenEmbedding k).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have h1 : ContinuousOn (m k) K := by
      rw [ContinuousOn]
      rintro _ ⟨p, hp, rfl⟩
      rw [ContinuousWithinAt, ← (P.band_isOpenEmbedding k).isEmbedding.map_nhdsWithin_eq,
        tendsto_map'_iff, hband]
      refine Tendsto.congr (fun q => (hband k q).symm) ?_
      exact ((Complex.continuous_ofReal.comp (by unfold cutoff; fun_prop)).continuousOn.mul
        (hL k)) p hp
    have h2 : ContinuousOn (m k) Uᶜ := continuousOn_const.congr fun z hz => hoff k z hz
    exact continuousOn_univ.1 (((h1.union_of_isClosed h2 hK hU.isClosed_compl)).mono fun z _ =>
      or_iff_not_imp_right.2 fun h => hUK (not_not.1 h))
  refine ⟨fun z => ∑ k, m k z, continuous_finsetSum _ fun k _ => hm k, fun z hz =>
    Finset.sum_eq_zero fun k _ => hoff k z fun hh => hz (interior_maximal
      ((image_mono (Set.prod_mono_right fun t (ht : t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) =>
        (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t ∈ Icc (-2 : ℝ) 2))).trans
        (P.band_subset k)) ((P.band_isOpenEmbedding k).isOpenMap _
        (isOpen_univ.prod isOpen_Ioo)) hh), fun z hz => ?_⟩
  obtain ⟨k, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 (P.preimage_nearCircles.subset hz)
  show Complex.exp (∑ i, m i (P.band k p)) = _
  rw [Finset.sum_eq_single k (fun i _ hi => hoff i _ fun hh => disjoint_left.1 (P.band_disjoint hi)
    (image_subset_range _ _ hh) (mem_range_self p)) (fun h => absurd (Finset.mem_univ k) h), hband,
    cutoff, min_eq_left, max_eq_right zero_le_one, Complex.ofReal_one, one_mul]
  · exact (hLe k p ⟨mem_univ _, by linarith [hp.1], by linarith [hp.2]⟩).symm
  · linarith [abs_lt.2 hp]

include P in
/-- A function on the surface that is constant outside the compact part, continued by that
constant, is continuous on the middle level where the function is. -/
theorem continuousWithinAt_extend {φ : D.Surface → ℂ} {c₀ : ℂ} {S : Set D.Surface}
    (hφ : ContinuousOn φ S) (h1 : ∀ z ∉ P.core, φ z = c₀) {q : M}
    (hqS : ∀ z, D.inclusion z = q → z ∈ S) :
    ContinuousWithinAt (Function.extend D.inclusion φ fun _ => c₀)
      ({p | D.height p = 0} \ D.inclusion '' Sᶜ) q := by
  by_cases hq : q ∈ D.inclusion '' P.core
  · obtain ⟨z, -, rfl⟩ := hq
    have hle : 𝓝[{p | D.height p = 0} \ D.inclusion '' Sᶜ] (D.inclusion z) ≤
        Filter.map D.inclusion (𝓝[S] z) := by
      rw [D.isEmbedding.map_nhdsWithin_eq]
      refine nhdsWithin_le_iff.2 ?_
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds
          (inclusion_mem D z).1)] with p hp hpi
      obtain ⟨w, rfl⟩ := D.range_inclusion.symm.subset ⟨hpi, hp.1⟩
      exact ⟨w, by_contra fun hw => hp.2 ⟨w, hw, rfl⟩, rfl⟩
    refine Tendsto.mono_left ?_ hle
    rw [tendsto_map'_iff, D.isEmbedding.injective.extend_apply]
    exact Tendsto.congr (fun w => (D.isEmbedding.injective.extend_apply _ _ w).symm)
      (hφ z (hqS z rfl))
  · have hconst : ∀ p ∉ D.inclusion '' P.core,
        Function.extend D.inclusion φ (fun _ => c₀) p = c₀ := fun p hp => by
      by_cases h : ∃ w, D.inclusion w = p
      · obtain ⟨w, rfl⟩ := h
        rw [D.isEmbedding.injective.extend_apply]
        exact h1 w fun hw => hp ⟨w, hw, rfl⟩
      · exact extend_apply' _ _ _ h
    exact (continuousAt_const.congr (((P.isCompact_core.image
      D.isEmbedding.continuous).isClosed.isOpen_compl.eventually_mem hq).mono fun p hp =>
        (hconst p hp).symm)).continuousWithinAt

include P in
/-- At the boundary between the level and the middle the orbits cross the middle at the
boundary. -/
theorem crossing_of_boundary {q : M} (hb : q ∈ (𝓡∂ 3).boundary M) (h1 : P.c ≤ D.height q)
    (h0 : D.height q ≤ 0) : (∃ τ, D.height (P.Θ τ q) = 0) ∧
      levelPoint D.height P.Θ 0 q ∉ range D.inclusion := by
  have h := P.side.flow
  have hb' : q ∉ (𝓡∂ 3).interior M := by rwa [← ModelWithCorners.compl_interior] at hb
  have hv : P.v q ≠ 0 := fun hv => by
    obtain ⟨i, rfl⟩ := P.side.mem_range q hv (P.neg_one_lt.trans_le h1) h0
    exact hb' (P.side.mem_interior i)
  refine ⟨(P.side.exists_time_zero_or hv (P.neg_one_lt.trans_le h1) h0).resolve_right
    fun ⟨i, hi⟩ => hb' (P.side.mem_interior_of_tendsto hi), fun ⟨z, hz⟩ => ?_⟩
  refine hb' ((h.mem_interior_iff (levelTime D.height P.Θ 0 q) q).1 ?_)
  rw [show P.Θ (levelTime D.height P.Θ 0 q) q = D.inclusion z from hz.symm]
  exact (inclusion_mem D z).1

include P in
/-- **The carried factor.**  A function without zeros on the surface that is `1` outside the
compact part, with a logarithm off the lower circles vanishing there, is the trace of a function
without zeros on the lower side that is `1` below the low level and at the boundary. -/
theorem exists_carried_factor {f : D.Surface → ℂ} (hf : Continuous f) (hf0 : ∀ z, f z ≠ 0)
    (hf1 : ∀ z ∉ interior P.core, f z = 1) {l : D.Surface → ℂ}
    (hl : ContinuousOn l (Manifold3.circleSet D.lower)ᶜ)
    (hle : ∀ z ∉ Manifold3.circleSet D.lower, Complex.exp (l z) = f z)
    (hl0 : ∀ z ∉ P.core, l z = 0) :
    ∃ A : M → ℂ, ContinuousOn A {q | D.height q ≤ 0} ∧ (∀ q, D.height q ≤ 0 → A q ≠ 0) ∧
      (∀ z, A (D.inclusion z) = f z) ∧
      ∀ q, D.height q ≤ 0 → (D.height q ≤ P.c ∨ q ∈ (𝓡∂ 3).boundary M) → A q = 1 := by
  classical
  obtain ⟨μ, hμ, hμ0, hμe⟩ := P.exists_log_bands hf hf0 hl hle
  have h := P.side.flow
  have hgc := h.contMDiff_height.continuous
  have hinj := D.isEmbedding.injective
  -- the function without the part near the circles, and its logarithm off them
  set g₀ : D.Surface → ℂ := fun z => f z * Complex.exp (-μ z)
  have hg₀0 : ∀ z, g₀ z ≠ 0 := fun z => mul_ne_zero (hf0 z) (Complex.exp_ne_zero _)
  have hg₀1 : ∀ z, D.inclusion z ∈ P.nearCircles → g₀ z = 1 := fun z hz => by
    simp only [g₀, ← hμe z hz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcr0 : ∀ z ∉ P.core, g₀ z = 1 ∧ μ z = 0 := fun z hz => by
    have hz' : z ∉ interior P.core := fun h => hz (interior_subset h)
    exact ⟨by simp [g₀, hf1 z hz', hμ0 z hz'], hμ0 z hz'⟩
  set G := Function.extend D.inclusion g₀ fun _ => 1
  set GM := Function.extend D.inclusion μ fun _ => 0
  set Gl := Function.extend D.inclusion (fun z => l z - μ z) fun _ => 0
  have hG0 : ∀ q, G q ≠ 0 := fun q => by
    by_cases hq : ∃ z, D.inclusion z = q
    · obtain ⟨z, rfl⟩ := hq
      simpa [G, hinj.extend_apply] using hg₀0 z
    · simp [G, extend_apply' _ _ _ hq]
  have hout : ∀ {q}, q ∉ range D.inclusion → G q = 1 ∧ GM q = 0 ∧ Gl q = 0 := fun {q} hq =>
    ⟨extend_apply' _ _ _ hq, extend_apply' _ _ _ hq, extend_apply' _ _ _ hq⟩
  -- the crossing
  let cr : M → Prop := fun q => ∃ τ, D.height (P.Θ τ q) = 0
  let lp : M → M := levelPoint D.height P.Θ 0
  have hlp : ∀ {q}, P.v q ≠ 0 → cr q → ContinuousAt lp q ∧ ∀ᶠ p in 𝓝 q, cr p := fun {q} hv hq =>
    ⟨h.continuousAt_flow_levelTime hv hq,
      (h.eventually_levelTime_mem hv hq zero_lt_one).mono fun p hp => hp.1⟩
  have hGW : ∀ p, D.height p = 0 →
      ContinuousWithinAt G {x | D.height x = 0} p ∧ ContinuousWithinAt GM {x | D.height x = 0} p :=
    fun p _ => by
      have h1 := P.continuousWithinAt_extend (S := univ)
        (hf.mul hμ.neg.cexp).continuousOn (fun z hz => (hcr0 z hz).1) (q := p) fun _ _ => trivial
      have h2 := P.continuousWithinAt_extend (S := univ)
        hμ.continuousOn (fun z hz => (hcr0 z hz).2) (q := p) fun _ _ => trivial
      simp only [compl_univ, image_empty, sdiff_empty] at h1 h2
      exact ⟨h1, h2⟩
  -- the band between the level and the surface
  set Y : Set M := {q | P.c ≤ D.height q ∧ D.height q ≤ 0}
  have hnocr : ∀ q ∈ Y, ¬cr q → q ∈ (𝓡∂ 3).interior M ∧
      ∀ᶠ p in 𝓝[Y] q, cr p → lp p ∈ P.nearCircles ∧ lp p ∈ range D.inclusion := fun q hq hno => by
    have hqi : q ∈ (𝓡∂ 3).interior M := by
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => hno (P.crossing_of_boundary hb hq.1 hq.2).1
    refine ⟨hqi, ?_⟩
    have h1 := P.side.eventually_levelPoint_mem hqi hno P.isOpen_nearCircles P.circle_subset
    rw [eventually_nhdsWithin_iff] at h1
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h1, (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hqi] with p hp hpi hpY hcp
    exact ⟨hp ⟨hpi, hpY.2⟩ hcp, D.range_inclusion.symm.subset
      ⟨h.levelPoint_mem_interior hpi, IsHeightFlow.height_levelPoint hcp⟩⟩
  have hvcr : ∀ q ∈ Y, cr q → P.v q ≠ 0 := fun q hq ⟨τ, hτ⟩ hv => by
    obtain ⟨i, rfl⟩ := P.side.mem_range q hv (P.neg_one_lt.trans_le hq.1) hq.2
    rw [h.flow_of_eq_zero hv] at hτ
    exact (P.side.height_neg i).ne hτ
  set Ac : M → ℂ := fun q => if cr q then G (lp q) else 1
  have hAc : ContinuousOn Ac Y := fun q hq => by
    by_cases hq' : cr q
    · obtain ⟨hc, hev⟩ := hlp (hvcr q hq hq') hq'
      have h0 := (hGW (lp q) (IsHeightFlow.height_levelPoint hq')).1
      refine ((h0.comp (t := {x | D.height x = 0}) (s := {p | cr p}) hc.continuousWithinAt
        fun p hp => IsHeightFlow.height_levelPoint hp).mono_of_mem_nhdsWithin
          (nhdsWithin_le_nhds hev)).congr_of_eventuallyEq ?_ (if_pos hq')
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun p hp => if_pos hp
    · refine (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq
        ((hnocr q hq hq').2.mono fun p hp => ?_) (if_neg hq')
      by_cases hp' : cr p
      · obtain ⟨hn, z, hz⟩ := hp hp'
        simp only [Ac, if_pos hp', G, ← hz, hinj.extend_apply]
        exact hg₀1 z (hz.symm ▸ hn)
      · exact if_neg hp'
  -- on the level
  set Lv : Set M := {q | D.height q = P.c}
  have hLY : Lv ⊆ Y := fun q (hq : D.height q = P.c) => ⟨hq.ge, hq.trans_le P.c_neg.le⟩
  have hval : ∀ q ∈ Lv, cr q → lp q ∉ D.inclusion '' Manifold3.circleSet D.lower ∧
      G (lp q) * Complex.exp (-Gl (lp q)) = 1 := fun q hq hq' => by
    by_cases hr : lp q ∈ range D.inclusion
    · obtain ⟨z, hz⟩ := hr
      have hqi : q ∈ (𝓡∂ 3).interior M := (h.mem_interior_iff (levelTime D.height P.Θ 0 q) q).1
        (by rw [show P.Θ (levelTime D.height P.Θ 0 q) q = D.inclusion z from hz.symm]
            exact (inclusion_mem D z).1)
      obtain ⟨w, hw, hw', -⟩ :=
        P.side.exists_crossing P.neg_one_lt P.c_neg.le P.c_lt hqi hq hq'
      have hwz : w = z := hinj (hw'.trans hz.symm)
      have hz' : z ∉ Manifold3.circleSet D.lower := by
        simpa [Manifold3.circleSet, hwz] using hw
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, hxe⟩
        exact hz' (hinj (hxe.trans hz.symm) ▸ hx)
      · simp only [G, Gl, ← hz, hinj.extend_apply, g₀, ← hle z hz', ← Complex.exp_add]
        rw [show l z + -μ z + -(l z - μ z) = 0 by ring, Complex.exp_zero]
    · obtain ⟨h1, -, h3⟩ := hout hr
      exact ⟨fun hm => hr (image_subset_range _ _ hm), by simp [h1, h3]⟩
  have hGl : ∀ q ∈ Lv, cr q → ContinuousWithinAt (Gl ∘ lp) Lv q := fun q hq hq' => by
    obtain ⟨hc, hev⟩ := hlp (hvcr q (hLY hq) hq') hq'
    have h0 := P.continuousWithinAt_extend (S := (Manifold3.circleSet D.lower)ᶜ)
      (c₀ := 0) (φ := fun z => l z - μ z) (hl.sub hμ.continuousOn)
      (fun z hz => by rw [hl0 z hz, (hcr0 z hz).2, sub_zero]) (q := lp q)
      fun z hz hh => (hval q hq hq').1 ⟨z, hh, hz⟩
    simp only [compl_compl] at h0
    refine (h0.comp (s := Lv ∩ {p | cr p}) hc.continuousWithinAt
      fun p hp => ⟨IsHeightFlow.height_levelPoint hp.2,
        (hval p hp.1 hp.2).1⟩).mono_of_mem_nhdsWithin
        (inter_mem eventually_mem_nhdsWithin (nhdsWithin_le_nhds hev))
  have hfoot : ∀ q, ∃ n : ℂ, Complex.exp n = 1 ∧
      (q ∈ Lv → ¬cr q → ∀ᶠ p in 𝓝[Lv] q, (cr p → Gl (lp p) = n) ∧ (¬cr p → p = q)) := fun q => by
    by_cases hq : q ∈ Lv ∧ ¬cr q
    swap
    · exact ⟨0, Complex.exp_zero, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
    obtain ⟨hqL, hno⟩ := hq
    obtain ⟨hqi, hev⟩ := hnocr q (hLY hqL) hno
    have hvc : ∀ x, D.height x = P.c → P.v x ≠ 0 := fun x hx =>
      P.side.field_ne_zero_of_exists_time P.neg_one_lt P.c_lt (hx.trans_le P.c_neg.le)
        ⟨0, by rw [h.map_zero, hx]⟩
    obtain ⟨_, _, -, -, -, -⟩ := exists_levelSurface (o := o) (c := P.c) h.contMDiff_height
      h.contMDiff_field fun x _ hx => h.mfderiv_pos x (hvc x hx)
    let Lev : Set M := {x | x ∈ (𝓡∂ 3).interior M ∧ D.height x = P.c}
    let q' : Lev := ⟨q, hqi, hqL⟩
    have hfin : ((Subtype.val : Lev → M) ⁻¹' {x | D.height x = P.c ∧ ¬cr x}).Finite :=
      (P.side.finite_feet P.neg_one_lt P.c_neg.le P.c_lt P.saddle).preimage
        Subtype.val_injective.injOn
    have hin : Tendsto (Subtype.val : Lev → M) (𝓝 q') (𝓝[Y] q) := tendsto_nhdsWithin_iff.2
      ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun x => hLY x.2.2⟩
    have hN : ∀ᶠ x : Lev in 𝓝 q', cr x → lp x ∈ P.nearCircles ∧ lp x ∈ range D.inclusion :=
      hin.eventually hev
    obtain ⟨B, hB, hBN, ⟨x₀, hx₀⟩, hBc⟩ := exists_nhds_isPreconnected_sdiff hfin q' hN
    have hcB : ∀ x ∈ B \ Subtype.val ⁻¹' {x | D.height x = P.c ∧ ¬cr x}, cr (x : M) :=
      fun x hx => by_contra fun hh => hx.2 ⟨x.2.2, hh⟩
    have hexp : ∀ x ∈ B \ Subtype.val ⁻¹' {x | D.height x = P.c ∧ ¬cr x},
        Complex.exp (Gl (lp x)) = Complex.exp 0 := fun x hx => by
      obtain ⟨hn, z, hz⟩ := hBN hx.1 (hcB x hx)
      have h1 := (hval x x.2.2 (hcB x hx)).2
      simp only [G, ← hz, hinj.extend_apply, hg₀1 z (hz.symm ▸ hn), one_mul,
        Complex.exp_neg, inv_eq_one] at h1
      rw [Complex.exp_zero, ← hz]
      exact h1
    obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hBc
      (φ := fun x : Lev => Gl (lp x)) (ψ := fun _ => 0)
      (fun x hx => ((hGl x x.2.2 (hcB x hx)).comp (s := univ)
        continuous_subtype_val.continuousWithinAt fun y _ => y.2.2).mono (subset_univ _))
      continuousOn_const hexp hx₀
    refine ⟨n * (2 * Real.pi * Complex.I), Complex.exp_int_mul_two_pi_mul_I n, fun _ _ => ?_⟩
    have hF : IsClosed ({x | D.height x = P.c ∧ ¬cr x} \ {q}) :=
      ((P.side.finite_feet P.neg_one_lt P.c_neg.le P.c_lt P.saddle).subset sdiff_subset).isClosed
    obtain ⟨W, hW, hWo, hWq⟩ := mem_nhds_iff.1 hB
    obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 hWo
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [hV.mem_nhds (show q ∈ V from hVW.symm.subset hWq),
      (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hqi,
      hF.isOpen_compl.mem_nhds (fun hh => hh.2 rfl)] with p hpV hpi hpF hpL
    refine ⟨fun hp => ?_, fun hp => by_contra fun hne => hpF ⟨⟨hpL, hp⟩, hne⟩⟩
    simpa using hn ⟨p, hpi, hpL⟩
      ⟨hW (hVW.subset (show (⟨p, hpi, hpL⟩ : Lev) ∈ Subtype.val ⁻¹' V from hpV)), fun hh => hh.2 hp⟩
  choose n hn1 hn using hfoot
  -- the logarithm on the closed set around the band
  set T : Set M := {q | D.height q = 0} ∪ Lv ∪ ((𝓡∂ 3).boundary M ∩ Y)
  set ET : M → ℂ := fun q =>
    if D.height q = 0 then GM q else if cr q then -Gl (lp q) else -n q
  have hETb : ∀ q ∈ (𝓡∂ 3).boundary M ∩ Y, ET q = 0 := fun q hq => by
    obtain ⟨h1, h2⟩ := P.crossing_of_boundary hq.1 hq.2.1 hq.2.2
    have hq' : q ∉ range D.inclusion := fun ⟨z, hz⟩ => by
      have hb := hq.1
      rw [← ModelWithCorners.compl_interior, ← hz] at hb
      exact hb (inclusion_mem D z).1
    simp only [ET, cr, h1, ↓reduceIte, lp, (hout h2).2.2, neg_zero, (hout hq').2.1, ite_self]
  have hLv : IsClosed Lv := isClosed_eq hgc continuous_const
  have hT0 : IsClosed {q | D.height q = 0} := isClosed_eq hgc continuous_const
  have hTb : IsClosed ((𝓡∂ 3).boundary M ∩ Y) :=
    (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).inter
      ((isClosed_le continuous_const hgc).inter (isClosed_le hgc continuous_const))
  have hET : ContinuousOn ET T := by
    refine ((ContinuousOn.union_of_isClosed (fun q hq => ?_) (fun q hq => ?_) hT0
      hLv).union_of_isClosed (continuousOn_const.congr hETb) (hT0.union hLv) hTb)
    · exact (hGW q hq).2.congr (fun p hp => if_pos hp) (if_pos hq)
    · have hne : ∀ p ∈ Lv, D.height p ≠ 0 := fun p (hp : D.height p = P.c) => hp ▸ P.c_neg.ne
      by_cases hq' : cr q
      · refine (hGl q hq hq').neg.congr_of_eventuallyEq ?_ (by simp [ET, hne q hq, hq'])
        filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (hlp (hvcr q (hLY hq) hq') hq').2] with p hp hp'
        simp [ET, hne p hp, hp']
      · refine (continuousWithinAt_const (b := -n q)).congr_of_eventuallyEq ?_
          (by simp [ET, hne q hq, hq'])
        filter_upwards [eventually_mem_nhdsWithin, hn q hq hq'] with p hp hp'
        by_cases hc : cr p
        · simp [ET, hne p hp, hc, hp'.1 hc]
        · rw [hp'.2 hc]
          simp [ET, hne q hq, hq']
  obtain ⟨E, hE⟩ := (ContinuousMap.mk (T.domRestrict ET) hET.domRestrict).exists_restrict_eq
    ((hT0.union hLv).union hTb)
  have hEe : ∀ q ∈ T, E q = ET q := fun q hq => DFunLike.congr_fun hE ⟨q, hq⟩
  set A : M → ℂ := fun q => if D.height q ≤ P.c then 1 else Ac q * Complex.exp (E q)
  have hAY : ∀ q ∈ Y, A q = Ac q * Complex.exp (E q) := fun q hq => by
    by_cases hle' : D.height q ≤ P.c
    · have hqL : q ∈ Lv := le_antisymm hle' hq.1
      simp only [A, hle', ↓reduceIte, hEe q (Or.inl (Or.inr hqL)), ET,
        show D.height q ≠ 0 from (hle'.trans_lt P.c_neg).ne, Ac]
      by_cases hc : cr q
      · simp only [hc, ↓reduceIte, (hval q hqL hc).2]
      · simp [hc, Complex.exp_neg, hn1 q]
    · exact if_neg hle'
  refine ⟨A, ?_, fun q _ => ?_, fun z => ?_, fun q hq0 hq => ?_⟩
  · refine ((ContinuousOn.union_of_isClosed
      ((continuousOn_const (c := (1 : ℂ))).congr (s := {q | D.height q ≤ P.c})
        fun q hq => if_pos hq)
      ((hAc.mul E.continuous.cexp.continuousOn).congr hAY)
      (isClosed_le hgc continuous_const)
      ((isClosed_le continuous_const hgc).inter (isClosed_le hgc continuous_const)))).mono
      fun q hq => (le_total (D.height q) P.c).imp id fun h' => ⟨h', hq⟩
  · simp only [A, Ac]
    split_ifs <;> simp [hG0, Complex.exp_ne_zero]
  · obtain ⟨hzi, hz0⟩ := inclusion_mem D z
    have hc : cr (D.inclusion z) := ⟨0, by rw [h.map_zero, hz0]⟩
    have hlz : lp (D.inclusion z) = D.inclusion z :=
      h.levelPoint_self (P.side.field_ne_zero_of_eq_zero hz0) hz0
    rw [hAY _ ⟨hz0.ge.trans' P.c_neg.le, hz0.le⟩, hEe _ (Or.inl (Or.inl hz0))]
    simp only [ET, Ac, hz0, hc, ↓reduceIte, hlz, G, GM, hinj.extend_apply, g₀, mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · by_cases hle' : D.height q ≤ P.c
    · exact if_pos hle'
    have hqb := hq.resolve_left hle'
    have hqY : q ∈ (𝓡∂ 3).boundary M ∩ Y := ⟨hqb, (not_le.1 hle').le, hq0⟩
    obtain ⟨h1, h2⟩ := P.crossing_of_boundary hqb hqY.2.1 hq0
    rw [hAY q hqY.2, hEe q (Or.inr hqY), hETb q hqY, Complex.exp_zero, mul_one]
    simp only [Ac, cr, h1, ↓reduceIte, lp, (hout h2).1]

end SideData

end FarFloer.Sutured

end
