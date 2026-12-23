/-
Near each of its points the complement of a closed curve in a three-manifold is connected.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.TransverseBox
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The complement of a curve near a point of it

A regular closed curve is, in suitable coordinates round each of its points, a straight line.  So
each of its points has small connected punctured neighbourhoods, the curve taken out, which are
dense in the neighbourhoods.

## Main results

* `GaugeAnalysis.exists_chartGraph`: the curve in a chart is a graph over one coordinate.
* `GaugeAnalysis.exists_preconnected_diff`: small neighbourhoods with connected, dense complement of
  the curve.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {θ : M → ℂ} {w : Set M}

/-- **The curve in a chart.**  Near a point over the curve there are coordinates of the chart in
which the curve is the graph of a continuous function of the first one. -/
theorem exists_chartGraph (hw : IsTransverseCurve I θ w) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hxw : A.chart i x ∈ w) {W : Set (Coord 3)} (hW : W ∈ 𝓝 x) :
    ∃ (Φ : OpenPartialHomeomorph (Coord 3) (ℝ × ℂ)) (T : Set ℝ) (γ : ℝ → ℂ), x ∈ Φ.source ∧
      Φ.source ⊆ W ∩ A.domain i ∧ (Φ x).1 = 0 ∧ IsOpen T ∧ (0 : ℝ) ∈ T ∧ ContinuousOn γ T ∧
      ∀ y ∈ Φ.source, (Φ y).1 ∈ T ∧ (A.chart i y ∈ w ↔ (Φ y).2 = γ (Φ y).1) := by
  have hfree : IsFree (A.axes i) x := (isRegularPoint_of_mem hx).2
  obtain ⟨n, c, hemb, hdis, hweq, hder⟩ := hw
  obtain ⟨k, u₀, hu₀⟩ := by rw [hweq] at hxw; exact mem_iUnion.1 hxw
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u₀
  set e : ℝ → M := fun s => c k (Circle.exp s) with he
  have hed : ContMDiff 𝓘(ℝ, ℝ) I ∞ e := (c k).contMDiff.comp (contMDiff_circleExp (m := ∞))
  set m := e s₀ with hm
  have hxm : A.chart i x = m := hu₀.symm
  set v : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) I e s₀ (1 : ℝ)
  have hv : v ≠ 0 := (hder k s₀).1
  set g : M → ℝ := fun z => innerSL ℝ v (extChartAt I m z - extChartAt I m m) with hg
  have hgs : ∀ z ∈ (chartAt H m).source, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g z := fun z hz =>
    ((innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiffAt
      (contMDiffAt_extChartAt' hz)
  have hgm : g m = 0 := by simp [hg]
  have hgd : ∀ u : TangentSpace I m, mfderiv I 𝓘(ℝ, ℝ) g m u =
      innerSL ℝ v (show EuclideanSpace ℝ (Fin 3) from u) := fun u => by
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => innerSL ℝ v (p - extChartAt I m m))
        (innerSL ℝ v) (extChartAt I m m) :=
      ((innerSL ℝ v).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).congr_fderiv (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt I m) m :=
      (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source H m)).mdifferentiableAt (by simp)
    rw [show g = (fun p => innerSL ℝ v (p - extChartAt I m m)) ∘ extChartAt I m from rfl,
      mfderiv_comp m h1.differentiableAt.mdifferentiableAt h2, mfderiv_eq_fderiv, h1.fderiv,
      mfderiv_extChartAt_self]
    rfl
  -- the coordinates of the chart
  set D : Set (Coord 3) := A.domain i ∩ A.chart i ⁻¹' (chartAt H m).source with hD
  have hDo : IsOpen D := (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i)
    (chartAt H m).open_source
  have hxD : x ∈ D := ⟨hx, by rw [mem_preimage, hxm]; exact mem_chart_source H m⟩
  set f : Coord 3 → ℝ := fun y => g (A.chart i y) with hf
  have hfs : ContDiffOn ℝ ∞ f D := fun y hy => by
    have h := (hgs (A.chart i y) hy.2).comp y
      (A.contMDiffAt_chart i y hy.1 (isRegularPoint_of_mem hy.1).2)
    exact h.contDiffAt.contDiffWithinAt
  have hfat : ContDiffAt ℝ ∞ f x := hfs.contDiffAt (hDo.mem_nhds hxD)
  have hfd : ∀ u, fderiv ℝ f x u = innerSL ℝ v
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x u) := fun u => by
    rw [show f = g ∘ A.chart i from rfl, ← mfderiv_eq_fderiv, mfderiv_comp x
      ((hgs _ (hxm ▸ mem_chart_source H m)).mdifferentiableAt (by simp))
      ((A.contMDiffAt_chart i x hx hfree).mdifferentiableAt (by simp))]
    have := hgd (show TangentSpace I m from mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x u)
    rw [← hxm] at this
    exact this
  have hf0 : fderiv ℝ f x ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := (A.bijective_mfderiv i x hx hfree).2 (show TangentSpace I (A.chart i x) from v)
    have h1 := hfd u
    rw [h0, hu] at h1
    refine hv (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    exact h1.symm
  obtain ⟨L, hL⟩ := Manifold.exists_planeDet_pos coordBasis hf0
  obtain ⟨T₁, hT₁⟩ := Manifold.exists_equiv_of_planeDet_ne_zero coordBasis hL.ne'
  have hFat : ContDiffAt ℝ ∞ (fun y => (f y, L y)) x := hfat.prodMk L.contDiff.contDiffAt
  have hFd : HasFDerivAt (fun y => (f y, L y)) (T₁ : Coord 3 →L[ℝ] ℝ × ℂ) x := by
    rw [hT₁]
    exact (hfat.differentiableAt (by simp)).hasFDerivAt.prodMk L.hasFDerivAt
  set Φ₀ := hFat.toOpenPartialHomeomorph (fun y => (f y, L y)) hFd (by simp)
  obtain ⟨W', hW', hinj⟩ := Marking.exists_injOn_chart (A := A) ⟨hx, hfree⟩
  set V : Set (Coord 3) := Φ₀.source ∩ D ∩ interior (W ∩ W') with hV
  have hVo : IsOpen V := (Φ₀.open_source.inter hDo).inter isOpen_interior
  have hxV : x ∈ V := ⟨⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hFat hFd (by simp), hxD⟩,
    mem_interior_iff_mem_nhds.2 (inter_mem hW hW')⟩
  have hVinj : InjOn (A.chart i) V := hinj.mono
    (show V ⊆ W' ∩ A.domain i from fun y hy => ⟨(interior_subset hy.2).2, hy.1.2.1⟩)
  set ch := chartHomeo A i hVo (fun y hy => hy.1.2.1) hVinj
  -- the curve over the first coordinate
  set F : ℝ → ℝ := fun s => g (e s) with hF
  have hgat : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g (e s₀) := hgs _ (mem_chart_source H m)
  have hFat' : ContDiffAt ℝ ∞ F s₀ := (hgat.comp s₀ (hed _)).contDiffAt
  have hF0 : deriv F s₀ ≠ 0 := by
    have h1 : deriv F s₀ = innerSL ℝ v v := by
      rw [← fderiv_apply_one_eq_deriv, show F = g ∘ e from rfl, ← mfderiv_eq_fderiv,
        mfderiv_comp s₀ (hgat.mdifferentiableAt (by simp)) ((hed _).mdifferentiableAt (by simp))]
      exact hgd (mfderiv 𝓘(ℝ, ℝ) I e s₀ (1 : ℝ))
    rw [h1]
    simpa using hv
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ ≃L[ℝ] ℝ, (T₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ F s₀ :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hF0), by
      refine ContinuousLinearMap.ext_ring ?_
      show (1 : ℝ) * deriv F s₀ = fderiv ℝ F s₀ 1
      rw [one_mul, fderiv_apply_one_eq_deriv]⟩
  have hFd' : HasFDerivAt F (T₀ : ℝ →L[ℝ] ℝ) s₀ := by
    rw [hT₀]
    exact (hFat'.differentiableAt (by simp)).hasFDerivAt
  have hms : m ∈ ch.target := hxm ▸ ch.map_source hxV
  set J : Set ℝ := e ⁻¹' ch.target
  have hJ : IsOpen J := ch.open_target.preimage hed.continuous
  set τ := (hFat'.toOpenPartialHomeomorph F hFd' (by simp)).restrOpen J hJ
  have hs₀ : s₀ ∈ τ.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hFat' hFd' (by simp), hms⟩
  obtain ⟨O₁, hO₁, hO₁e⟩ := (hemb k).isInducing.isOpen_iff.1
    (isLocalHomeomorph_circleExp.isOpenMap τ.source τ.open_source)
  set O₂ : Set M := (⋃ l ∈ ({k}ᶜ : Set (Fin n)), range (c l))ᶜ
  have hO₂ : IsOpen O₂ := by
    refine (Set.Finite.isClosed_biUnion (Set.toFinite _) fun l _ => ?_).isOpen_compl
    exact (isCompact_range (c l).2.continuous).isClosed
  set B : Set (Coord 3) := (V ∩ A.chart i ⁻¹' (O₁ ∩ O₂)) ∩ (V ∩ f ⁻¹' τ.target) with hB
  have hBo : IsOpen B :=
    (((A.continuousOn_chart i).mono fun y hy => hy.1.2.1).isOpen_inter_preimage hVo
      (hO₁.inter hO₂)).inter
      ((hfs.continuousOn.mono fun y hy => hy.1.2).isOpen_inter_preimage hVo τ.open_target)
  have hx₁ : Circle.exp s₀ ∈ c k ⁻¹' O₁ := by
    rw [hO₁e]
    exact mem_image_of_mem _ hs₀
  have hf00 : f x = 0 := by rw [hf]; simp [hxm, hgm]
  have hτ0 : τ s₀ = 0 := hgm
  have hxB : x ∈ B := by
    refine ⟨⟨hxV, ?_, ?_⟩, hxV, ?_⟩
    · rw [hxm]; exact hx₁
    · intro h
      rw [hxm] at h
      obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hdis hl) ⟨u, hu⟩ (mem_range_self _)
    · rw [mem_preimage, hf00, ← hτ0]
      exact τ.map_source hs₀
  refine ⟨Φ₀.restrOpen B hBo, τ.target, fun t => L (ch.symm (e (τ.symm t))), ⟨hxV.1.1, hxB⟩,
    fun y hy => ⟨(interior_subset hy.2.1.1.2).1, hy.2.1.1.1.2.1⟩, hf00, τ.open_target, ?_, ?_,
    fun y hy => ?_⟩
  · rw [← hτ0]; exact τ.map_source hs₀
  · exact L.continuous.comp_continuousOn (ch.continuousOn_symm.comp
      (hed.continuous.comp_continuousOn τ.continuousOn_symm) fun t ht => (τ.map_target ht).2)
  · obtain ⟨hy0, ⟨⟨hyV, hy₁, hy₂⟩, -, hyt⟩⟩ := hy
    show f y ∈ τ.target ∧ (A.chart i y ∈ w ↔ L y = L (ch.symm (e (τ.symm (f y)))))
    refine ⟨hyt, fun hyw => ?_, fun hy2 => ?_⟩
    · rw [hweq] at hyw
      obtain ⟨l, u, hu⟩ := mem_iUnion.1 hyw
      have hlk : l = k := by
        by_contra hne
        exact hy₂ (mem_iUnion₂.2 ⟨l, hne, u, hu⟩)
      subst hlk
      have hu' : u ∈ Circle.exp '' τ.source := by
        rw [← hO₁e, mem_preimage, hu]; exact hy₁
      obtain ⟨s, hs, rfl⟩ := hu'
      have hfs' : f y = τ s := congrArg g hu.symm
      rw [hfs', τ.left_inv hs, show e s = A.chart i y from hu]
      exact (congrArg L (ch.left_inv hyV)).symm
    · have hs := τ.map_target hyt
      have hy' : ch.symm (e (τ.symm (f y))) ∈ V := ch.map_target hs.2
      have hch : A.chart i (ch.symm (e (τ.symm (f y)))) = e (τ.symm (f y)) := ch.right_inv hs.2
      have h1 : f (ch.symm (e (τ.symm (f y)))) = f y := by
        show g (A.chart i (ch.symm (e (τ.symm (f y))))) = f y
        rw [hch]
        exact τ.right_inv hyt
      have hinj' := Φ₀.injOn hy0 hy'.1.1 (Prod.ext h1.symm hy2)
      rw [hinj', hch, hweq]
      exact mem_iUnion.2 ⟨k, mem_range_self _⟩

/-- **Small neighbourhoods with connected complement of the curve.**  Inside any neighbourhood of a
point over the curve in a chart there is an open one whose part off the curve is connected and
dense in it. -/
theorem exists_preconnected_diff (hw : IsTransverseCurve I θ w) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hxw : A.chart i x ∈ w) {W : Set (Coord 3)} (hW : W ∈ 𝓝 x) :
    ∃ B : Set (Coord 3), IsOpen B ∧ x ∈ B ∧ B ⊆ W ∩ A.domain i ∧
      IsPreconnected (B \ A.chart i ⁻¹' w) ∧ B ⊆ closure (B \ A.chart i ⁻¹' w) := by
  obtain ⟨Φ, T, γ, hxΦ, hΦW, hΦ0, hT, h0T, hγ, hgraph⟩ := exists_chartGraph hw hx hxw hW
  set Ψ := Φ.trans (shearHomeo γ hT hγ) with hΨ
  have hxΨ : x ∈ Ψ.source := ⟨hxΦ, ⟨hΦ0 ▸ h0T, trivial⟩⟩
  have hval : Ψ x = (0, 0) := by
    show ((Φ x).1, (Φ x).2 - γ (Φ x).1) = _
    rw [((hgraph x hxΦ).2.1 hxw), hΦ0, sub_self]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Ψ.open_target.mem_nhds (hval ▸ Ψ.map_source hxΨ))
  have hbox : modelBox δ ⊆ Ψ.target := fun p hp => hball <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [abs_lt] using hp.1, by simpa using hp.2⟩
  have haxis : ∀ p ∈ modelBox δ, A.chart i (Ψ.symm p) ∈ w ↔ p.2 = 0 := fun p hp => by
    have hy := Ψ.map_target (hbox hp)
    have hr : ((Φ (Ψ.symm p)).1, (Φ (Ψ.symm p)).2 - γ (Φ (Ψ.symm p)).1) = p :=
      Ψ.right_inv (hbox hp)
    have h2 : (Φ (Ψ.symm p)).2 - γ (Φ (Ψ.symm p)).1 = p.2 := by
      conv_rhs => rw [← hr]
    rw [(hgraph _ hy.1).2, ← h2, sub_eq_zero]
  have hsplit : modelBox δ ∩ {p | p.2 ≠ 0} = slitBox δ 1 ∪ slitBox δ (-1) := by
    ext p
    refine ⟨fun hp => mem_slitBox_or hp.1 hp.2, ?_⟩
    rintro (hp | hp) <;> exact ⟨hp.1, snd_ne_zero_of_mem_slitBox hp⟩
  have hpre : IsPreconnected (modelBox δ ∩ {p | p.2 ≠ 0}) := by
    rw [hsplit]
    have hr : 0 < δ / 2 := half_pos hδ
    obtain ⟨h1, m1⟩ := starConvex_slitBox hr (half_lt_self hδ) (s := 1) (Or.inl rfl)
    obtain ⟨h2, m2⟩ := starConvex_slitBox hr (half_lt_self hδ) (s := -1) (Or.inr rfl)
    set q : ℝ × ℂ := (0, ((δ / 2 : ℝ) : ℂ) * Complex.I)
    have hq : q ∈ modelBox δ := by
      refine ⟨⟨by linarith, hδ⟩, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]
      exact half_lt_self hδ
    have hqi : q.2.im ≠ 0 := by simp [q, hδ.ne']
    exact (h1.isPathConnected m1).isConnected.isPreconnected.union q ⟨hq, Or.inl hqi⟩
      ⟨hq, Or.inl hqi⟩ (h2.isPathConnected m2).isConnected.isPreconnected
  have himg : Ψ.symm '' modelBox δ \ A.chart i ⁻¹' w =
      Ψ.symm '' (modelBox δ ∩ {p | p.2 ≠ 0}) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩
      exact ⟨p, ⟨hp, fun h => hn ((haxis p hp).2 h)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hp, fun h => hp0 ((haxis p hp).1 h)⟩
  refine ⟨Ψ.symm '' modelBox δ, Ψ.isOpen_image_symm_of_subset_target (isOpen_modelBox δ) hbox,
    ⟨(0, 0), ⟨⟨by linarith, hδ⟩, mem_ball_self hδ⟩, by rw [← hval, Ψ.left_inv hxΨ]⟩,
    fun y ⟨p, hp, he⟩ => hΦW (he ▸ (Ψ.map_target (hbox hp)).1), ?_, ?_⟩
  · rw [himg]
    exact hpre.image _ (Ψ.continuousOn_symm.mono fun p hp => hbox hp.1)
  · rw [himg]
    rintro _ ⟨p, hp, rfl⟩
    have hd : Dense {z : ℂ | z ≠ 0} := dense_compl_singleton (0 : ℂ)
    have hsub : modelBox δ ∩ (univ : Set ℝ) ×ˢ {z : ℂ | z ≠ 0} ⊆
        modelBox δ ∩ {q | q.2 ≠ 0} := fun q hq => ⟨hq.1, hq.2.2⟩
    have hcl : p ∈ closure (modelBox δ ∩ {q | q.2 ≠ 0}) :=
      closure_mono hsub ((dense_univ.prod hd).open_subset_closure_inter (isOpen_modelBox δ) hp)
    exact ((Ψ.continuousAt_symm (hbox hp)).continuousWithinAt).mem_closure_image hcl

end GaugeAnalysis
