/-
Compact curves in three-manifolds are finite unions of disjoint circles.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.PeriodicCover
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Circles

/-!
# Compact curves in three-manifolds

A compact set that is next to each of its points the zero set of a submersion to the plane is a
finite union of disjoint smooth circles, and conversely.

The submersions give slice charts, which make the set a closed 1-manifold; its components are
circles.  The submersions are smooth at the point alone, so the parametrisation of a slice is shown
to be smooth at each of its points by the submersion of that point.

## Main results

* `FurtherProofs.InstantonKnot.IsLocalCurve.nonempty_sliceAt`
* `FurtherProofs.InstantonKnot.exists_isCircles_iff`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

/-- The line. -/
private abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- Euclidean space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w : Set N}
  {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- A finite union of circles is compact. -/
theorem IsCircles.isCompact (hc : IsCircles w c) : IsCompact w := by
  rw [hc.eq_iUnion]
  exact isCompact_iUnion fun k => isCompact_range (c k).contMDiff.continuous

/-- The differentials of the circles are injective. -/
theorem IsCircles.injective_mfderiv (hc : IsCircles w c) (k : Fin n) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 3) (c k) z) := by
  rw [← Circle.exp_arg z]
  refine Manifold.injective_mfderiv_of_comp_circleExp ((c k).contMDiff.mdifferentiableAt (by simp))
    fun h => hc.mfderiv_ne_zero k (Complex.arg z) ?_
  exact DFunLike.congr_fun h (1 : ℝ)

/-- The differential of a pair of maps to vector spaces. -/
private theorem hasMFDerivAt_coordinates {π : N → Line} {f : N → ℝ × ℝ} {x : N}
    {A : Space →L[ℝ] Line} {B : Space →L[ℝ] ℝ × ℝ} (hπ : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Line) π x A)
    (hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f x B) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, Line × ℝ × ℝ) (fun y => (π y, f y)) x (A.prod B) :=
  ⟨hπ.1.prodMk hf.1, hπ.2.prodMk hf.2⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- If `π` and `f` together are coordinates next to `x`, then `π` is a coordinate of the zero set
of `f`. -/
private theorem exists_param {m : ℕ∞ω} (hm : m ≠ 0) (hm' : m ≤ ∞) {x : N} {f : N → ℝ × ℝ}
    {π : N → Line} (hf : ∀ᶠ y in 𝓝 x,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Line × ℝ × ℝ) m (fun y => (π y, f y)) y)
    (h : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, Line × ℝ × ℝ) (fun y => (π y, f y)) x)) (hx : f x = 0) :
    ∃ σ : Line → N, σ (π x) = x ∧ (∀ᶠ y in 𝓝 x, f y = 0 → σ (π y) = y) ∧
      ∀ᶠ v in 𝓝 (π x), ContMDiffAt 𝓘(ℝ, Line) (𝓡 3) m σ v ∧ π (σ v) = v ∧ f (σ v) = 0 := by
  have : IsManifold (𝓡 3) m N := .of_le hm'
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv hm
    BoundarylessManifold.isInteriorPoint hf h
  have h1 {y : N} (hy : y ∈ Φ.source) : Φ.toFun y = (π y, f y) := (hΦ hy).symm
  have h2 {y : N} (hy : y ∈ Φ.source) (h : f y = 0) : Φ.invFun (π y, 0) = y := by
    rw [← h, ← h1 hy]
    exact Φ.left_inv' hy
  refine ⟨fun v => Φ.invFun (v, 0), h2 hxΦ hx,
    eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => h2 hy, ?_⟩
  have h3 : ∀ᶠ v in 𝓝 (π x), (v, (0 : ℝ × ℝ)) ∈ Φ.target :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem
      (Φ.open_target.mem_nhds (by
        rw [id, ← hx, ← h1 hxΦ]
        exact Φ.map_source' hxΦ))
  filter_upwards [h3] with v hv
  have h4 := (h1 (Φ.map_target' hv)).symm.trans (Φ.right_inv' hv)
  exact ⟨(Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hv)).comp v
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt,
    congrArg Prod.fst h4, congrArg Prod.snd h4⟩

/-- A parametrisation of a curve by a smooth coordinate is smooth. -/
theorem IsLocalCurve.contMDiffAt (hw : IsLocalCurve w) {π : N → Line} {σ : Line → N} {v : Line}
    (hv : σ v ∈ w) (hπ : ContMDiffAt (𝓡 3) 𝓘(ℝ, Line) ∞ π (σ v))
    (hσ : ContMDiffAt 𝓘(ℝ, Line) (𝓡 3) 1 σ v) (h1 : ∀ᶠ u in 𝓝 v, σ u ∈ w ∧ π (σ u) = u)
    (h2 : ∀ᶠ y in 𝓝 (σ v), y ∈ w → σ (π y) = y) : ContMDiffAt 𝓘(ℝ, Line) (𝓡 3) ∞ σ v := by
  obtain ⟨f, hf, hs, hfw⟩ := hw _ hv
  let A : Space →L[ℝ] Line := mfderiv (𝓡 3) 𝓘(ℝ, Line) π (σ v)
  let B : Space →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (σ v)
  let S : Line →L[ℝ] Space := mfderiv 𝓘(ℝ, Line) (𝓡 3) σ v
  have hA : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Line) π (σ v) A :=
    (hπ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (σ v) B :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hS : HasMFDerivAt 𝓘(ℝ, Line) (𝓡 3) σ v S := (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hAS (a : Line) : A (S a) = a := by
    have h : π ∘ σ =ᶠ[𝓝 v] id := h1.mono fun u hu => hu.2
    exact DFunLike.congr_fun ((hA.comp v hS).mfderiv.symm.trans (h.mfderiv_eq.trans mfderiv_id)) a
  have hBS (a : Line) : B (S a) = 0 := by
    have h : f ∘ σ =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [h1, hσ.continuousAt.eventually hfw] with u hu hu' using hu'.1 hu.1
    exact DFunLike.congr_fun
      ((hB.comp v hS).mfderiv.symm.trans (h.mfderiv_eq.trans mfderiv_const)) a
  -- `π` and `f` are coordinates next to the point
  have hb : Bijective (A.prod B) := by
    have h : Surjective (A.prod B) := fun ⟨a, b⟩ => by
      obtain ⟨u, hu⟩ := (show Surjective B from hs) b
      refine ⟨u + S (a - A u), Prod.ext ?_ ?_⟩
      · show A (u + S (a - A u)) = a
        rw [map_add, hAS, add_sub_cancel]
      · show B (u + S (a - A u)) = b
        rw [map_add, hBS, add_zero, hu]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A.prod B).toLinearMap) (by simp)).2 h, h⟩
  refine contMDiffAt_infty.2 fun m => ?_
  have hm : ((m + 1 : ℕ) : ℕ∞ω) ≤ ∞ := mod_cast le_top
  have : IsManifold (𝓡 3) ((m + 1 : ℕ) : ℕ∞ω) N := .of_le hm
  obtain ⟨τ, hτ, -, hτ'⟩ := exists_param (Nat.cast_ne_zero.2 m.succ_ne_zero) hm
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hπ.prodMk_space hf).of_le hm))
    ((hasMFDerivAt_coordinates hA hB).mfderiv ▸ hb) (hfw.self_of_nhds.1 hv)
  rw [h1.self_of_nhds.2] at hτ hτ'
  refine (hτ'.self_of_nhds.1.of_le (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hτ', hτ'.self_of_nhds.1.continuousAt.eventually (hτ ▸ h2.and hfw)] with u hu hu'
  rw [← hu'.1 (hu'.2.2 hu.2.2), hu.2.1]

/-- A curve of the three-manifold has slices. -/
theorem IsLocalCurve.nonempty_sliceAt (hw : IsLocalCurve w) {x : N} (hx : x ∈ w) :
    Nonempty (Manifold.SliceAt (𝓡 3) Line w x) := by
  obtain ⟨f, hf, hs, hfw⟩ := hw x hx
  obtain ⟨e, he⟩ : ∃ e : Space ≃L[ℝ] Space, (e : Space →L[ℝ] Space) =
      mfderiv (𝓡 3) 𝓘(ℝ, Space) (extChartAt (𝓡 3) x) x :=
    isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)
  let D : Space →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f x
  have hD : Surjective D := hs
  -- a coordinate of the chart that completes `f`
  obtain ⟨P, T, hT⟩ := Manifold.exists_continuousLinearEquiv_prod_of_surjective (n := 1) (by simp)
    (G' := D.comp e.symm.toContinuousLinearMap) (hD.comp e.symm.surjective)
  let π : N → Line := P ∘ extChartAt (𝓡 3) x
  have hπ : ∀ y ∈ (chartAt Space x).source, ContMDiffAt (𝓡 3) 𝓘(ℝ, Line) ∞ π y := fun y hy =>
    P.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)
  have hπx : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Line) π x (P.comp e.toContinuousLinearMap) :=
    P.hasMFDerivAt.comp x (he ▸ (mdifferentiableAt_extChartAt (mem_chart_source _ x)).hasMFDerivAt)
  have hb : Bijective ((P.comp e.toContinuousLinearMap).prod D) := by
    have h : ⇑((P.comp e.toContinuousLinearMap).prod D) = T ∘ e := funext fun v =>
      Eq.trans (b := (P (e v), D (e.symm (e v)))) (by rw [e.symm_apply_apply]; rfl)
        (DFunLike.congr_fun hT (e v)).symm
    exact h ▸ T.bijective.comp e.bijective
  have h1 : (1 : ℕ∞ω) ≤ ∞ := mod_cast le_top
  have : IsManifold (𝓡 3) 1 N := .of_le h1
  obtain ⟨σ, -, hσ, hσ'⟩ := exists_param one_ne_zero h1
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (((hπ x (mem_chart_source _ x)).prodMk_space hf).of_le h1))
    ((hasMFDerivAt_coordinates hπx (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv ▸ hb)
    (hfw.self_of_nhds.1 hx)
  obtain ⟨U, hU, hUo, hxU⟩ :=
    eventually_nhds_iff.1 ((hσ.and hfw).and (chart_source_mem_nhds Space x))
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hσ'
  have hσw {v : Line} (hv : v ∈ V) (hv' : σ v ∈ U) : σ v ∈ w := (hU _ hv').1.2.2 (hV v hv).2.2
  have hπc : ContinuousOn π U := fun y hy => (hπ y (hU y hy).2).continuousAt.continuousWithinAt
  have hσc : ContinuousOn σ V := fun v hv => (hV v hv).1.continuousAt.continuousWithinAt
  have hVU := hσc.isOpen_inter_preimage hVo hUo
  exact ⟨{
    U := U ∩ π ⁻¹' V
    V := V ∩ σ ⁻¹' U
    proj := π
    param := σ
    isOpen_U := hπc.isOpen_inter_preimage hUo hVo
    isOpen_V := hVU
    mem_U := ⟨hxU, hxV⟩
    contMDiffOn_proj := fun y hy => (hπ y (hU y hy.1).2).contMDiffWithinAt
    contMDiffOn_param := fun v hv => (hw.contMDiffAt (hσw hv.1 hv.2) (hπ _ (hU _ hv.2).2)
      (hV v hv.1).1 (eventually_of_mem (hVU.mem_nhds hv) fun u hu =>
        ⟨hσw hu.1 hu.2, (hV u hu.1).2.1⟩) (eventually_of_mem (hUo.mem_nhds hv.2) fun y hy hyw =>
          (hU y hy).1.1 ((hU y hy).1.2.1 hyw))).contMDiffWithinAt
    proj_param := fun v hv => by
      have h : π (σ v) = v := (hV v hv.1).2.1
      exact ⟨⟨hσw hv.1 hv.2, hv.2, by rw [mem_preimage, h]; exact hv.1⟩, h⟩
    param_proj := fun z hz => by
      have h : σ (π z) = z := (hU z hz.2.1).1.1 ((hU z hz.2.1).1.2.1 hz.1)
      exact ⟨⟨hz.2.2, by rw [mem_preimage, h]; exact hz.2.1⟩, h⟩ }⟩

variable [T2Space N]

/-- A finite union of disjoint circles is next to each of its points the zero set of a submersion
to the plane. -/
theorem IsCircles.isLocalCurve (hc : IsCircles w c) : IsLocalCurve w := by
  intro x hx
  obtain ⟨k, z, rfl⟩ := mem_iUnion.1 (hc.eq_iUnion ▸ hx)
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have h : Manifold.IsImmersionAtOfComplement (ℝ × ℝ) (𝓡 1) (𝓡 3) ∞ (c k) z :=
    Manifold.isImmersionAtOfComplement_of_injective_mfderiv (by simp) _ (by simp) univ_mem
      (c k).contMDiff.contMDiffOn (hc.injective_mfderiv k z)
  have hφ {u} (hu : u ∈ h.domChart.source) :
      h.codChart (c k u) = h.equiv (h.domChart u, 0) := by
    have h1 : h.codChart (c k (h.domChart.symm (h.domChart u))) = h.equiv (h.domChart u, 0) :=
      h.writtenInCharts (by simpa using h.domChart.map_source hu)
    rwa [h.domChart.left_inv hu] at h1
  have hz := h.mem_domChart_source
  have hψ := h.codChart.open_source.mem_nhds h.mem_codChart_source
  have hd : h.codChart.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn
        (by simp)⟩
  -- the last two coordinates
  let A : Space →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ Line (ℝ × ℝ)).comp h.equiv.symm.toContinuousLinearMap
  refine ⟨A ∘ h.codChart, A.contMDiff.contMDiffAt.comp _
    ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt hψ), ?_, ?_⟩
  · rw [mfderiv_comp _ A.mdifferentiableAt (hd.mdifferentiableAt h.mem_codChart_source),
      A.mfderiv_eq]
    exact (Prod.snd_surjective.comp h.equiv.symm.surjective).comp
      (hd.mfderiv_surjective h.mem_codChart_source)
  · obtain ⟨W, hW, hWφ⟩ := (hc.isEmbedding k).isOpen_iff.1 h.domChart.open_source
    have h1 : ∀ᶠ y in 𝓝 (c k z), ∀ l, l ≠ k → y ∉ range (c l) := by
      refine eventually_all.2 fun l => ?_
      by_cases hl : l = k
      · exact .of_forall fun y hy => (hy hl).elim
      · exact mem_of_superset ((isCompact_range
          (c l).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds fun hy =>
            disjoint_left.1 (hc.pairwise_disjoint hl) hy ⟨z, rfl⟩) fun y hy _ => hy
    have h2 : ∀ᶠ y in 𝓝 (c k z), (h.equiv.symm (h.codChart y)).1 ∈ h.domChart.target := by
      refine ContinuousAt.eventually_mem (f := fun y => (h.equiv.symm (h.codChart y)).1)
        (continuous_fst.continuousAt.comp (h.equiv.symm.continuous.continuousAt.comp
          (h.codChart.continuousAt h.mem_codChart_source))) (h.domChart.open_target.mem_nhds ?_)
      rw [hφ hz, h.equiv.symm_apply_apply]
      exact h.domChart.map_source hz
    filter_upwards [h1, h2, hψ, hW.mem_nhds (hWφ.ge hz)] with y h1 h2 h3 h4
    constructor
    · intro hy
      rw [hc.eq_iUnion] at hy
      obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hy
      obtain rfl : l = k := by_contra fun hl => h1 l hl ⟨u, rfl⟩
      show (h.equiv.symm (h.codChart (c l u))).2 = 0
      rw [hφ (hWφ.le h4), h.equiv.symm_apply_apply]
    · intro hy
      have hs := h.domChart.map_target h2
      have h5 : h.codChart (c k (h.domChart.symm (h.equiv.symm (h.codChart y)).1)) =
          h.codChart y := by
        rw [hφ hs, h.domChart.right_inv h2, h.equiv.eq_symm_apply.symm]
        exact Prod.ext rfl (Eq.symm hy)
      rw [← h.codChart.injOn (h.source_subset_preimage_source hs) h3 h5, hc.eq_iUnion]
      exact mem_iUnion.2 ⟨k, _, rfl⟩

/-- A compact curve of the three-manifold is a finite union of disjoint circles. -/
theorem IsLocalCurve.exists_isCircles (hw : IsLocalCurve w) (hc : IsCompact w) :
    ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles w c := by
  have d (p : w) : Manifold.SliceAt (𝓡 3) Line w p := (hw.nonempty_sliceAt p.2).some
  let _ : ChartedSpace Line w := Manifold.sliceChartedSpace d
  have : IsManifold (𝓡 1) ∞ w := Manifold.isManifold_slice d
  have : CompactSpace w := isCompact_iff_compactSpace.1 hc
  have : LocallyConnectedSpace w := ChartedSpace.locallyConnectedSpace Line w
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents w)
  choose b hb using fun k => ConnectedComponents.surjective_coe (e.symm k)
  choose g hg hgr hgp using fun k => Skein.MarkedBridge.exists_periodicCover_component (b k)
  -- the curves of period `2π`
  let a : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have ha (t : ℝ) : a t = (2 * Real.pi)⁻¹ * t := rfl
  have hga (k : Fin n) (t : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (g k ∘ a) t :=
    (a.toDiffeomorph.isLocalDiffeomorph t).comp (𝓡 1) w (g := g k) (hg k _)
  let γ (k : Fin n) : ℝ → N := Subtype.val ∘ (g k ∘ a)
  have hγ (k : Fin n) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k) := fun t =>
    ((Manifold.contMDiff_slice_val d).contMDiffAt).comp t (hga k t).contMDiffAt
  have hγp (k : Fin n) : Periodic (γ k) (2 * Real.pi) := fun t =>
    congrArg Subtype.val ((hgp k _ _).2 ⟨-1, by
      rw [ha, ha, mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne']
      push_cast
      ring⟩)
  have hγi (k : Fin n) (s t : ℝ) (h : γ k s = γ k t) : ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
    obtain ⟨m, hm⟩ := (hgp k _ _).1 (Subtype.ext h)
    rw [ha, ha] at hm
    refine ⟨-m, ?_⟩
    field_simp at hm
    push_cast
    linarith
  have hγd (k : Fin n) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) t (1 : ℝ) ≠ 0 := fun h => by
    rw [mfderiv_comp t ((Manifold.contMDiff_slice_val d _).mdifferentiableAt (by simp))
      ((hga k t).mdifferentiableAt (by simp))] at h
    let A : Line →L[ℝ] Space := mfderiv (𝓡 1) (𝓡 3) (Subtype.val : w → N) ((g k ∘ a) t)
    let B : ℝ →L[ℝ] Line := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (g k ∘ a) t
    have hA : Injective A := Manifold.injective_mfderiv_slice_val d _
    have hB : Injective B := by
      show Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (g k ∘ a) t)
      rw [← (hga k t).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hga k t).mfderivToContinuousLinearEquiv (by simp)).injective
    exact one_ne_zero ((hA.comp hB) (a₁ := 1) (a₂ := 0)
      (Eq.trans h ((congrArg A B.map_zero).trans A.map_zero).symm))
  have hE (k : Fin n) : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (Manifold.circleDescent (γ k)) :=
    Manifold.isSmoothEmbedding_circleDescent (by simp) (hγ k) (hγp k)
      (fun t h => hγd k t (by rw [h]; rfl)) (hγi k)
  have hr (k : Fin n) : range (Manifold.circleDescent (γ k)) =
      Subtype.val '' connectedComponent (b k) := by
    rw [Manifold.range_circleDescent (hγp k), range_comp, range_comp (g k) a,
      a.surjective.range_eq, image_univ, hgr]
  refine ⟨n, fun k => ⟨_, Manifold.contMDiff_circleDescent (hγ k) (hγp k)⟩,
    fun k => (hE k).isEmbedding, fun k l hkl => ?_, ?_, fun k t => ?_⟩
  · show Disjoint (range (Manifold.circleDescent (γ k))) (range (Manifold.circleDescent (γ l)))
    rw [hr, hr, disjoint_image_iff Subtype.val_injective]
    refine connectedComponent_disjoint fun h => hkl (e.symm.injective ?_)
    rw [← hb, ← hb]
    exact ConnectedComponents.coe_eq_coe.2 h
  · have hu : ⋃ k, connectedComponent (b k) = univ := iUnion_eq_univ_iff.2 fun p => ⟨e p,
      ConnectedComponents.coe_eq_coe'.1 ((hb (e p)).trans (e.symm_apply_apply _)).symm⟩
    show w = ⋃ k, range (Manifold.circleDescent (γ k))
    simp_rw [hr]
    rw [← image_iUnion, hu, image_univ, Subtype.range_coe]
  · have h : (fun s : ℝ => Manifold.circleDescent (γ k) (Circle.exp s)) = γ k :=
      funext (Manifold.circleDescent_exp (hγp k))
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => Manifold.circleDescent (γ k) (Circle.exp s)) t
      (1 : ℝ) ≠ 0
    rw [h]
    exact hγd k t

/-- **The compact curves of a three-manifold are the finite unions of disjoint circles.** -/
theorem exists_isCircles_iff :
    (∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles w c) ↔
      IsCompact w ∧ IsLocalCurve w :=
  ⟨fun ⟨_, _, h⟩ => ⟨h.isCompact, h.isLocalCurve⟩, fun h => h.2.exists_isCircles h.1⟩

end FurtherProofs.InstantonKnot
