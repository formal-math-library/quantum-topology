import Canon.Lemmas.Links2.ManifoldSpace.Jets
import Canon.Lemmas.Links2.ManifoldSpace.Uniform
import Canon.Lemmas.FurtherNotions.EmbeddedCut.FlowLines

/-!
# Small moves along the lines of a flow

Let `A` be a smooth flow on a compact manifold and `τ q` functions that vanish outside a closed set
of interior points and tend to zero with all derivatives. Then the maps that move each point `x`
along its line by the time `τ q x` are finally diffeomorphisms, and their inverses tend to the
identity with all derivatives.

## Main results

* `FurtherNotions.EmbeddedCut.exists_inverse_moves`: the inverses.
-/

open Set Function Topology Filter Manifold Published2.ManifoldSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} {l : Filter P} {A : ℝ → M → M} {τ : P → M → ℝ} {K : Set M}

/-- The functions `τ q` vanish outside the closed set `K` of interior points and tend to zero with
all derivatives. -/
structure IsVanishing (I : ModelWithCorners ℝ F H) (l : Filter P) (K : Set M) (τ : P → M → ℝ) :
    Prop where
  isClosed : IsClosed K
  isInteriorPoint : ∀ x ∈ K, I.IsInteriorPoint x
  eq_zero : ∀ q, ∀ x ∉ K, τ q x = 0
  contMDiff : ∀ q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (τ q)
  tendstoJets : ∀ (x : M) (y : F), (extChartAt I x).target ∈ 𝓝 y →
    TendstoJets ⊤ l (fun q => τ q ∘ (extChartAt I x).symm) 0 y

/-- At an interior point the target of the chart is a neighbourhood. -/
theorem target_mem_nhds {x : M} (hx : I.IsInteriorPoint x) :
    (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
  mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)

/-- A condition on the points of a chart near the image of `x` holds for the points near `x`. -/
theorem eventually_of_chart {x : M} {p : P × F → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 (extChartAt I x x), p z) :
    ∀ᶠ z : P × M in l ×ˢ 𝓝 x, z.2 ∈ (extChartAt I x).source ∧ p (z.1, extChartAt I x z.2) := by
  refine (tendsto_snd.eventually (extChartAt_source_mem_nhds x)).and ?_
  exact (tendsto_fst.prodMk ((continuousAt_extChartAt x).tendsto.comp tendsto_snd)).eventually h

/-- The functions are finally small everywhere. -/
theorem IsVanishing.eventually_abs_lt [CompactSpace M] (h : IsVanishing I l K τ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in l, ∀ x, |τ q x| < ε := by
  have h1 : ∀ᶠ q in l, ∀ x ∈ K, |τ q x| < ε := by
    refine eventually_forall_of_isCompact (p := fun z => |τ z.1 z.2| < ε) h.isClosed.isCompact
      fun x hx => ?_
    have h2 := (h.tendstoJets x _ (target_mem_nhds (h.isInteriorPoint x hx))).tendsto_apply.abs
    rw [Pi.zero_apply, abs_zero] at h2
    filter_upwards [eventually_of_chart (h2.eventually_lt_const hε)] with z hz
    have := hz.2
    rwa [Function.comp_apply, (extChartAt I x).left_inv hz.1] at this
  filter_upwards [h1] with q hq x
  by_cases hx : x ∈ K
  · exact hq x hx
  · rwa [h.eq_zero q x hx, abs_zero]

variable [IsManifold I ∞ M]

/-- A flow is smooth in a chart, near time zero and interior points. -/
theorem eventually_contDiffAt_flow
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => A p.1 p.2) (h0 : ∀ x, A 0 x = x) (x : M)
    {y : F} (hy : (extChartAt I x).target ∈ 𝓝 y) : ∀ᶠ w : ℝ × F in 𝓝 (0, y),
      A w.1 ((extChartAt I x).symm w.2) ∈ (extChartAt I x).source ∧
        ContDiffAt ℝ ∞ (fun w : ℝ × F => extChartAt I x (A w.1 ((extChartAt I x).symm w.2))) w := by
  set φ := extChartAt I x
  have hs {z : F} (hz : φ.target ∈ 𝓝 z) : ContMDiffAt 𝓘(ℝ, F) I ∞ φ.symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt hz
  have hm {w : ℝ × F} (hw : φ.target ∈ 𝓝 w.2) :
      ContMDiffAt 𝓘(ℝ, ℝ × F) I ∞ (fun w : ℝ × F => A w.1 (φ.symm w.2)) w := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (hA (w.1, φ.symm w.2)).comp w
      (contMDiffAt_fst.prodMk ((hs hw).comp w contMDiffAt_snd))
  have hyt : y ∈ φ.target := mem_of_mem_nhds hy
  have h1 : ∀ᶠ w : ℝ × F in 𝓝 (0, y), φ.target ∈ 𝓝 w.2 :=
    continuousAt_snd.eventually (eventually_mem_nhds_iff.2 hy)
  have h2 : ∀ᶠ w : ℝ × F in 𝓝 (0, y), A w.1 (φ.symm w.2) ∈ φ.source :=
    (hm (w := (0, y)) hy).continuousAt.eventually (by
      simp only [h0]
      exact (isOpen_extChartAt_source x).mem_nhds (φ.map_target hyt))
  filter_upwards [h1, h2] with w hw hw'
  refine ⟨hw', contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' ?_).comp w (hm hw))⟩
  rwa [← extChartAt_source I]

/-- The functions finally change slowly along the lines of the flow. -/
theorem IsVanishing.eventually_abs_sub_le [CompactSpace M] (h : IsVanishing I l K τ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => A p.1 p.2) (h0 : ∀ x, A 0 x = x)
    (hadd : ∀ s t x, A (s + t) x = A s (A t x)) :
    ∀ᶠ q in l, ∀ x s, |τ q (A s x) - τ q x| ≤ |s| / 2 := by
  have h1 : ∀ᶠ q in l, ∀ x ∈ K, ∃ d : ℝ, ‖d‖ ≤ 1 / 2 ∧
      HasDerivAt (fun s => τ q (A s x)) d 0 := by
    refine eventually_forall_of_isCompact (p := fun z => ∃ d : ℝ, ‖d‖ ≤ 1 / 2 ∧
      HasDerivAt (fun s => τ z.1 (A s z.2)) d 0) h.isClosed.isCompact fun x hx => ?_
    set φ := extChartAt I x
    let B : ℝ × F → F := fun w => φ (A w.1 (φ.symm w.2))
    have ht : φ.target ∈ 𝓝 (φ x) := target_mem_nhds (h.isInteriorPoint x hx)
    have hB := eventually_contDiffAt_flow hA h0 x ht
    have hτ := h.tendstoJets x _ ht
    have h0s : Tendsto (fun z : P × F => ((0 : ℝ), z.2)) (l ×ˢ 𝓝 (φ x)) (𝓝 (0, φ x)) :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.tendsto.comp tendsto_snd
    have hd : Tendsto (fun z : P × F =>
        fderiv ℝ (τ z.1 ∘ φ.symm) z.2 (fderiv ℝ B (0, z.2) (1, 0))) (l ×ˢ 𝓝 (φ x)) (𝓝 0) := by
      have h2 := (hτ.fderiv_right (m := 0) le_top).tendsto_apply
      have h3 : ContinuousAt (fderiv ℝ B) (0, φ x) :=
        (hB.self_of_nhds.2.fderiv_right (m := 0) (by simp)).continuousAt
      have h4 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := ℝ)).continuous.tendsto
        (fderiv ℝ 0 (φ x), fderiv ℝ B (0, φ x) (1, 0))
      rw [fderiv_zero, Pi.zero_apply, zero_apply] at h4
      refine h4.comp ((fderiv_zero (𝕜 := ℝ) (E := F) (F := ℝ) ▸ h2).prodMk_nhds ?_)
      exact ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : F))).continuous.tendsto _).comp
        (h3.tendsto.comp h0s)
    have hd' : ∀ᶠ z : P × F in l ×ˢ 𝓝 (φ x),
        ‖fderiv ℝ (τ z.1 ∘ φ.symm) z.2 (fderiv ℝ B (0, z.2) (1, 0))‖ ≤ 1 / 2 := by
      have := hd.norm
      rw [norm_zero] at this
      exact (this.eventually_lt_const one_half_pos).mono fun z hz => hz.le
    filter_upwards [eventually_of_chart (hd'.and (hτ.eventually_contDiffAt.and
      (h0s.eventually hB.eventually_nhds)))] with z ⟨hz, hz1, hz2, hz3⟩
    refine ⟨_, hz1, ?_⟩
    have hzB : B (0, φ z.2) = φ z.2 := by simp only [B, h0, φ.left_inv hz]
    have h5 : HasDerivAt (fun s : ℝ => B (s, φ z.2)) (fderiv ℝ B (0, φ z.2) (1, 0)) 0 :=
      (hz3.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ => (s, φ z.2)) 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (φ z.2)))
    have h6 : HasFDerivAt (τ z.1 ∘ φ.symm) (fderiv ℝ (τ z.1 ∘ φ.symm) (φ z.2)) (B (0, φ z.2)) :=
      hzB.symm ▸ (hz2.differentiableAt (by simp)).hasFDerivAt
    refine (h6.comp_hasDerivAt 0 h5).congr_of_eventuallyEq ?_
    have h7 : Tendsto (fun s : ℝ => (s, φ z.2)) (𝓝 0) (𝓝 (0, φ z.2)) :=
      (Continuous.prodMk_left (φ z.2)).continuousAt
    filter_upwards [h7.eventually hz3] with s hs
    have hs1 : A s (φ.symm (φ z.2)) ∈ φ.source := hs.1
    rw [φ.left_inv hz] at hs1
    simp only [Function.comp_apply, B, φ.left_inv hz, φ.left_inv hs1]
  filter_upwards [h1] with q hq x s
  have h2 (t : ℝ) : ∃ d : ℝ, ‖d‖ ≤ 1 / 2 ∧ HasDerivAt (fun s => τ q (A s x)) d t := by
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, ‖d‖ ≤ 1 / 2 ∧ HasDerivAt (fun s => τ q (A s (A t x))) d 0 := by
      by_cases hx : A t x ∈ K
      · exact hq _ hx
      · refine ⟨0, by simp, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_⟩
        have hc : ContinuousAt (fun s => A s (A t x)) 0 :=
          (hA.continuous.comp (Continuous.prodMk_left (A t x))).continuousAt
        filter_upwards [hc.eventually (h.isClosed.isOpen_compl.mem_nhds
          (show A 0 (A t x) ∈ Kᶜ by rwa [h0]))] with s hs
        exact h.eq_zero q _ hs
    refine ⟨d, hd, ?_⟩
    have h3 := HasDerivAt.comp t (h₂ := fun s => τ q (A s (A t x))) (h₂' := d)
      (by simpa using hd') ((hasDerivAt_id t).sub_const t)
    simpa [Function.comp_def, ← hadd] using h3
  choose d hd hd' using h2
  have h4 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => τ q (A s x))
    (f' := d) (fun t _ => (hd' t).hasDerivWithinAt) (fun t _ => hd t) (mem_univ 0) (mem_univ s)
  simpa [h0, div_eq_inv_mul] using h4

/-- A condition that holds near a point, far along the parameters, holds near all points nearby. -/
theorem eventually_eventually_nhds {X : Type*} [TopologicalSpace X] {x : X} {p : P × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, p (z.1, y) := by
  obtain ⟨pa, ha, pb, hb, hp⟩ := eventually_prod_iff.1 h
  exact (ha.prod_mk hb.eventually_nhds).mono fun z hz => hz.2.mono fun y hy => hp hz.1 hy

/-- **Small moves can be undone**: the maps `x ↦ A (τ q x) x` finally have smooth inverses `θ q`,
which are the identity outside `K` and tend to the identity with all derivatives. -/
theorem IsVanishing.exists_inverse_moves [FiniteDimensional ℝ F] [CompactSpace M]
    (h : IsVanishing I l K τ) (hA : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => A p.1 p.2)
    (h0 : ∀ x, A 0 x = x) (hadd : ∀ s t x, A (s + t) x = A s (A t x)) :
    ∃ θ : P → M → M, (∀ᶠ q in l, (∀ y, A (τ q (θ q y)) (θ q y) = y) ∧
        (∀ x, θ q (A (τ q x) x) = x) ∧ ContMDiff I I ∞ (θ q) ∧ ∀ y ∉ K, θ q y = y) ∧
      (∀ x, Tendsto (fun z : P × M => θ z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 x)) ∧
      ∀ (x : M) (y : F), (extChartAt I x).target ∈ 𝓝 y →
        TendstoJets ⊤ l (fun q => extChartAt I x ∘ θ q ∘ (extChartAt I x).symm) id y := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let θ : P → M → M := fun q => if hq : ∀ x s, |τ q (A s x) - τ q x| ≤ |s| / 2 then
    (exists_inverse_along_flow h0 hadd hq).choose else id
  have hθ : ∀ᶠ q in l, (∀ y, A (τ q (θ q y)) (θ q y) = y) ∧ ∀ x, θ q (A (τ q x) x) = x := by
    filter_upwards [h.eventually_abs_sub_le hA h0 hadd] with q hq
    simp only [θ, dif_pos hq]
    exact (exists_inverse_along_flow h0 hadd hq).choose_spec
  have hlim (x : M) : Tendsto (fun z : P × M => θ z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 x) := by
    have h1 : Tendsto (fun z : P × M => -τ z.1 (θ z.1 z.2)) (l ×ˢ 𝓝 x) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [tendsto_fst.eventually (h.eventually_abs_lt hε)] with z hz
      simpa using hz _
    have h2 := (hA.continuous.tendsto (0, x)).comp (h1.prodMk_nhds tendsto_snd)
    simp only [h0] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_fst.eventually hθ] with z hz
    have h3 := congrArg (A (-τ z.1 (θ z.1 z.2))) (hz.1 z.2)
    rw [← hadd, neg_add_cancel, h0] at h3
    exact h3.symm
  have hjets (x : M) (y : F) (hy : (extChartAt I x).target ∈ 𝓝 y) :
      TendstoJets ⊤ l (fun q => extChartAt I x ∘ θ q ∘ (extChartAt I x).symm) id y := by
    set φ := extChartAt I x
    let B : ℝ × F → F := fun w => φ (A w.1 (φ.symm w.2))
    have hB : TendstoJets ⊤ l (fun _ => B) B ((0 : ℝ), y) :=
      .of_eventually ((eventually_contDiffAt_flow hA h0 x hy).mono fun w hw => hw.2)
    have hψ : TendstoJets ⊤ l (fun q z => B (τ q (φ.symm z), z)) id y := by
      refine (TendstoJets.comp (g := fun z => ((0 : ℝ), z)) hB
        ((h.tendstoJets x y hy).prodMk (.const contDiff_id y))).congr (.of_forall fun _ => rfl) ?_
      filter_upwards [hy] with z hz
      simp only [B, Function.comp_apply, h0, φ.right_inv hz, id]
    obtain ⟨s, t, hs, -, ht, -, hsψ, -⟩ := hψ.exists_inverse le_top (by
      rw [fderiv_id]
      exact ⟨.refl ℝ F, rfl⟩)
    refine hs.congr ?_ ht
    have hsymm : Tendsto (fun z : P × F => (z.1, φ.symm z.2)) (l ×ˢ 𝓝 y) (l ×ˢ 𝓝 (φ.symm y)) :=
      tendsto_fst.prodMk (((continuousOn_extChartAt_symm x).continuousAt hy).tendsto.comp
        tendsto_snd)
    have hys : φ.symm y ∈ φ.source := φ.map_target (mem_of_mem_nhds hy)
    have h1 : Tendsto (fun z : P × F => θ z.1 (φ.symm z.2)) (l ×ˢ 𝓝 y) (𝓝 (φ.symm y)) :=
      (hlim _).comp hsymm
    have h2 : Tendsto (fun z : P × F => (z.1, φ (θ z.1 (φ.symm z.2)))) (l ×ˢ 𝓝 y) (l ×ˢ 𝓝 y) := by
      refine tendsto_fst.prodMk ?_
      have := (continuousAt_extChartAt' (I := I) (x := x) (x' := φ.symm y)
        hys).tendsto.comp h1
      rwa [φ.right_inv (mem_of_mem_nhds hy)] at this
    filter_upwards [tendsto_fst.eventually hθ, h2.eventually hsψ,
      h1.eventually ((isOpen_extChartAt_source x).mem_nhds hys), tendsto_snd.eventually hy]
      with z hz hz1 hz2 hz3
    simp only [B, φ.left_inv hz2, hz.1, φ.right_inv hz3] at hz1
    exact hz1
  refine ⟨θ, ?_, hlim, hjets⟩
  have hK : ∀ᶠ q in l, ∀ x ∈ K, ContMDiffAt I I ∞ (θ q) x := by
    refine eventually_forall_of_isCompact (p := fun z => ContMDiffAt I I ∞ (θ z.1) z.2)
      h.isClosed.isCompact fun x hx => ?_
    set φ := extChartAt I x
    have ht : φ.target ∈ 𝓝 (φ x) := target_mem_nhds (h.isInteriorPoint x hx)
    have h1 := (hlim x).eventually (extChartAt_source_mem_nhds (I := I) x)
    have h2 := (hlim x).eventually
      ((continuousAt_extChartAt x).eventually (eventually_mem_nhds_iff.2 ht))
    filter_upwards [eventually_eventually_nhds h1, h2,
      eventually_of_chart (hjets x _ ht).eventually_contDiffAt,
      eventually_eventually_nhds (tendsto_snd.eventually (extChartAt_source_mem_nhds (I := I) x))]
      with z hz1 hz2 hz3 hz4
    have hz : φ.symm (φ z.2) = z.2 := φ.left_inv hz3.1
    have h3 : ContMDiffAt 𝓘(ℝ, F) I ∞ φ.symm ((φ ∘ θ z.1 ∘ φ.symm) (φ z.2)) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt (by
        simp only [Function.comp_apply, hz]
        exact hz2)
    refine ((h3.comp (φ z.2) hz3.2.contMDiffAt).comp z.2 (contMDiffAt_extChartAt' (by
      rw [← extChartAt_source I]
      exact hz3.1))).congr_of_eventuallyEq ?_
    filter_upwards [hz1, hz4] with y hy1 hy2
    simp only [Function.comp_apply, φ.left_inv hy2, φ.left_inv hy1]
  filter_upwards [hθ, hK] with q hq hqK
  have hqK' (y : M) (hy : y ∉ K) : θ q y = y := by
    have := hq.2 y
    rwa [h.eq_zero q y hy, h0] at this
  refine ⟨hq.1, hq.2, fun x => ?_, hqK'⟩
  by_cases hx : x ∈ K
  · exact hqK x hx
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy using hqK' y hy

end FurtherNotions.EmbeddedCut
