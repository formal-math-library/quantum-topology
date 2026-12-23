import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.SeifertSurface
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.NormalTransport
import Canon.Lemmas.Knot.SeifertModelNormal
import Canon.Lemmas.Knot.SpanBoundaryOrientation
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Knot.UnitNormalEdge
import Canon.Lemmas.Links3.Proofs.Knot.SeifertSurface

/-!
# Seifert surfaces with and without a normal

`Knot.Link.IsSeifertSurface` asks for a subset of the ambient manifold that is a compact orientable
surface with boundary the link.  The proofs' `Canon.SeifertSurface` is a connected surface in `ℝ³`
together with a unit normal that induces the directions of the link.

## Main results

* `exists_seifertSurface_iff`: for a link in `ℝ³`, the carriers of the proofs' surfaces, over all
  choices of the directions of the components, are the connected Seifert surfaces of the link.
* `exists_seifertSurface_knot_iff`: for a knot the direction can be kept.
* `exists_isOrientedSurface_reorient`: a surface with boundary a link and a field of unit normals is
  an oriented surface of the link, for some choice of the directions of the components.
-/

noncomputable section

open Set Topology Filter Knot
open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace Published3.Links.SeifertSurface

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The chart `φ` carries the surface to a half-plane and the link to its edge. -/
private structure IsEdgeChart (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : Prop where
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  image_surface : φ '' (φ.source ∩ F) =
    φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}
  image_carrier : φ '' (φ.source ∩ L.carrier) =
    φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}

/-- The vector at a point of the link that is orthogonal to the link and tangent to the surface. -/
private def across (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cross (ν (L i t)) (deriv (L i) t)

private theorem inner_deriv (h : IsOrientedSpan L F ν) (i : Fin n) (t : ℝ) :
    ⟪ν (L i t), deriv (L i) t⟫ = 0 := by
  have h1 := h.inner_eq_zero (fun s => L i (t + s)) (deriv (L i) t)
    (fun s _ => h.carrier_subset (L.apply_mem_carrier i _))
    (HasDerivAt.comp_const_add t 0 (by
      rw [add_zero]
      exact ((L.contDiff i).differentiable (by simp) t).hasDerivAt)).hasDerivWithinAt
  rwa [add_zero] at h1

private theorem inner_across_self (h : IsOrientedSpan L F ν) (i : Fin n) (t : ℝ) :
    0 < ⟪across L ν i t, across L ν i t⟫ := by
  rw [across, inner_cross_cross, inner_deriv h, zero_pow two_ne_zero, sub_zero]
  refine mul_pos ?_ (real_inner_self_pos.2 (L.deriv_ne_zero i t))
  rw [real_inner_self_eq_norm_sq, h.norm_eq_one _ (h.carrier_subset (L.apply_mem_carrier i t))]
  norm_num

/-- In a chart that flattens the surface, the surface has an equation with the normal for its
gradient. -/
private theorem exists_equation (h : IsOrientedSpan L F ν)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {H : Set (EuclideanSpace ℝ (Fin 3))} (hF : φ '' (φ.source ∩ F) = φ.target ∩ H)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ φ.source) (hxF : x ∈ F)
    (hH : ∀ j : Fin 3, j ≠ 0 → ∀ s : ℝ, 0 ≤ s → φ x + s • EuclideanSpace.single j (1 : ℝ) ∈ H) :
    ∃ c ≠ 0, (∀ v, ⟪ν x, v⟫ = c * fderiv ℝ φ x v 0) ∧
      0 < fderiv ℝ (fun y => c * φ y 0) x (ν x) ∧
        ∀ v, ⟪ν x, v⟫ = 0 → fderiv ℝ (fun y => c * φ y 0) x v = 0 := by
  have hc := inner_eq_mul_of_surface_chart hφ hF hx (hH 1 (by decide)) (hH 2 (by decide))
    (a := ν x) fun γ w hγ h0 hw => h0 ▸ h.inner_eq_zero γ w hγ hw
  have hd : ∀ v, fderiv ℝ (fun y => _ * φ y 0) x v = ⟪ν x, v⟫ := fun v => by
    rw [((hasFDerivAt_chart_zero hφ hx).const_mul _).fderiv]
    exact (mul_comm _ _).trans (hc v).symm
  have h1 : ⟪ν x, ν x⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h.norm_eq_one x hxF]; simp
  exact ⟨_, fun h0 => zero_ne_one <| by rw [← h1, hc, h0, mul_zero],
    fun v => (hc v).trans (mul_comm _ _), (hd _).symm ▸ h1 ▸ one_pos, fun v hv => (hd v).trans hv⟩

/-- An edge chart takes a point of the link to the edge. -/
private theorem IsEdgeChart.apply {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))} (hφ : IsEdgeChart L F φ) {i : Fin n} {t : ℝ}
    (ht : L i t ∈ φ.source) : φ (L i t) 0 = 0 ∧ φ (L i t) 1 = 0 :=
  chart_mem_of_mem hφ.image_carrier ht (L.apply_mem_carrier i t)

/-- In an edge chart the vector across the link has first coordinate zero, and second coordinate
not zero. -/
private theorem IsEdgeChart.fderiv_across {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))} (hφ : IsEdgeChart L F φ) (h : IsOrientedSpan L F ν) {i : Fin n}
    {t : ℝ} (ht : L i t ∈ φ.source) :
    fderiv ℝ φ (L i t) (across L ν i t) 0 = 0 ∧ fderiv ℝ φ (L i t) (across L ν i t) 1 ≠ 0 := by
  have hF := h.carrier_subset (L.apply_mem_carrier i t)
  obtain ⟨c, hc, hν, -⟩ := exists_equation h hφ.mem_maximalAtlas hφ.image_surface ht hF
    fun j hj s hs => by fin_cases j <;> simp_all [hφ.apply ht]
  have h0 : fderiv ℝ φ (L i t) (across L ν i t) 0 = 0 := (mul_eq_zero.1 ((hν _).symm.trans
    ((real_inner_comm _ _).trans (inner_cross_left _ _)))).resolve_left hc
  refine ⟨h0, fun h1 => L.deriv_ne_zero i t ?_⟩
  obtain ⟨d0, d1⟩ := fderiv_chart_velocity_of_boundary hφ.mem_maximalAtlas hφ.image_carrier
    (L.apply_mem_carrier i) ((L.contDiff i).differentiable (by simp) t).hasDerivAt ht
  have hs := fderiv_chart_symm_comp hφ.mem_maximalAtlas ht
  have d2 : fderiv ℝ φ (L i t) (deriv (L i) t) 2 = 0 := by
    have h2 : fderiv ℝ φ (L i t) (deriv (L i) t) 2 • across L ν i t =
        fderiv ℝ φ (L i t) (across L ν i t) 2 • deriv (L i) t := by
      rw [← hs (_ • across L ν i t), ← hs (_ • deriv (L i) t)]
      congr 1
      ext j
      fin_cases j <;> simp [h0, h1, d0, d1, mul_comm]
    have h3 := congrArg (⟪across L ν i t, ·⟫) h2
    simp only [real_inner_smul_right] at h3
    rw [across, inner_cross_right, mul_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right (inner_across_self h i t).ne'
  rw [← hs (deriv (L i) t), show fderiv ℝ φ (L i t) (deriv (L i) t) = 0 by
    ext j; fin_cases j <;> simp [d0, d1, d2], map_zero]

/-- The sign of the second coordinate of the vector across the link is the same in all edge
charts. -/
private theorem IsEdgeChart.pos_of_pos {φ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))} (hφ : IsEdgeChart L F φ) (hψ : IsEdgeChart L F ψ)
    (h : IsOrientedSpan L F ν) {i : Fin n} {t : ℝ} (hs : L i t ∈ φ.source)
    (ht : L i t ∈ ψ.source) (hp : 0 < fderiv ℝ φ (L i t) (across L ν i t) 1) :
    0 < fderiv ℝ ψ (L i t) (across L ν i t) 1 := by
  obtain ⟨γ, δ, hδ, hγ, hγ0, hγd⟩ := exists_curve_of_chart hφ.mem_maximalAtlas hφ.image_surface hs
    (v := fderiv ℝ φ (L i t) (across L ν i t)) fun s hs' => by
      simpa [hφ.apply hs, (hφ.fderiv_across h hs).1] using mul_nonneg hs' hp.le
  have h1 := (fderiv_chart_velocity_of_edge hψ.mem_maximalAtlas hψ.image_surface hγ hγd
    (hγ0 ▸ ht) (hγ0 ▸ (hψ.apply ht).2)).2
  rw [fderiv_chart_symm_comp hφ.mem_maximalAtlas hs, hγ0, map_smul] at h1
  exact (nonneg_of_mul_nonneg_right h1 hδ).lt_of_ne' (hψ.fderiv_across h ht).2

/-- Along a component of the link the vector across it points into the surface everywhere, or out
of the surface everywhere. -/
private theorem exists_sign (h : IsOrientedSpan L F ν) (i : Fin n) :
    ∃ b : Bool, ∀ t, ∃ φ, IsEdgeChart L F φ ∧ L i t ∈ φ.source ∧
      0 < (bif b then -1 else 1) * fderiv ℝ φ (L i t) (across L ν i t) 1 := by
  have hex : ∀ t, ∃ φ, IsEdgeChart L F φ ∧ L i t ∈ φ.source := fun t => by
    obtain ⟨φ, h1, h2, h3, h4⟩ := h.isSurfaceWithEdgeAt _ (L.apply_mem_carrier i t)
    exact ⟨φ, ⟨h1, h3, h4⟩, h2⟩
  choose φ hφ hs using hex
  have hc : Continuous (L i) := (L.contDiff i).continuous
  have ha : Continuous (across L ν i) := (contDiff_cross (m := 0)
    (contDiff_fst (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)))
    contDiff_snd).continuous.comp
      ((h.continuousOn.comp_continuous hc fun t =>
        h.carrier_subset (L.apply_mem_carrier i t)).prodMk
        ((L.contDiff i).continuous_deriv (by simp)))
  have hl : IsLocallyConstant fun t => 0 < fderiv ℝ (φ t) (L i t) (across L ν i t) 1 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    have hd : ContinuousAt (fun t => fderiv ℝ (φ t₀) (L i t) (across L ν i t) 1) t₀ := by
      have h1 := ((contMDiffOn_of_mem_maximalAtlas
        (hφ t₀).mem_maximalAtlas).contDiffOn.continuousOn_fderiv_of_isOpen (φ t₀).open_source
        (by simp)).continuousAt ((φ t₀).open_source.mem_nhds (hs t₀))
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
        ((h1.comp_of_eq hc.continuousAt rfl).clm_apply ha.continuousAt)
    have hne := ((hφ t₀).fderiv_across h (hs t₀)).2
    have hsgn : ∀ᶠ t in 𝓝 t₀, 0 < fderiv ℝ (φ t₀) (L i t) (across L ν i t) 1 ↔
        0 < fderiv ℝ (φ t₀) (L i t₀) (across L ν i t₀) 1 := by
      rcases hne.lt_or_gt with hn | hn
      · filter_upwards [hd.eventually (gt_mem_nhds hn)] with t ht
        exact iff_of_false ht.not_gt hn.not_gt
      · filter_upwards [hd.eventually (lt_mem_nhds hn)] with t ht
        exact iff_of_true ht hn
    filter_upwards [hsgn, hc.continuousAt.eventually ((φ t₀).open_source.mem_nhds (hs t₀))]
      with t ht hst
    exact propext (Iff.trans ⟨(hφ t).pos_of_pos (hφ t₀) h (hs t) hst,
      (hφ t₀).pos_of_pos (hφ t) h hst (hs t)⟩ ht)
  obtain ⟨P, hP⟩ := hl.exists_eq_const
  by_cases hP' : P
  · exact ⟨false, fun t => ⟨_, hφ t, hs t, by simpa using (congrFun hP t).mpr hP'⟩⟩
  · refine ⟨true, fun t => ⟨_, hφ t, hs t, ?_⟩⟩
    have h2 := not_lt.1 fun h2 => hP' ((congrFun hP t).mp h2)
    simpa using h2.lt_of_ne ((hφ t).fderiv_across h (hs t)).2

/-- The points of the surface in a chart that flattens it. -/
private theorem inter_source {H : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) : F ∩ φ.source = {y ∈ φ.source | φ y ∈ H} := by
  ext y
  refine ⟨fun hy => ⟨hy.2, chart_mem_of_mem hF hy.2 hy.1⟩, fun hy => ⟨?_, hy.1⟩⟩
  obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hF.superset ⟨φ.map_source hy.1, hy.2⟩
  rwa [← φ.injOn hz hy.1 hzy]

/-- A normal for which the vector across the link points into the surface makes the surface a
Seifert surface in the proofs' sense, with this normal. -/
private theorem exists_seifertSurface (h : IsOrientedSpan L F ν) (hn : 0 < n)
    (hL : ∀ i t, ∃ φ, IsEdgeChart L F φ ∧ L i t ∈ φ.source ∧
      0 < fderiv ℝ φ (L i t) (across L ν i t) 1) :
    ∃ S : Canon.SeifertSurface L.toPeriodOne, S.carrier = F ∧ S.normal = ν := by
  have hj : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), ∀ j : Fin 3,
      ContDiffOn ℝ ∞ (fun y => φ y j) φ.source := fun φ hφ j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
      (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  refine ⟨{
    carrier := F
    normal := ν
    numComponents_pos := hn
    isCompact := h.isCompact
    isConnected := h.isConnected
    image_subset := L.image_toPeriodOne ▸ h.carrier_subset
    continuousOn_normal := h.continuousOn
    norm_normal := h.norm_eq_one
    exists_chart := fun x hx hxL => ?_
    exists_boundary_chart := fun i s => ?_ }, rfl, rfl⟩
  · rw [L.image_toPeriodOne] at hxL
    obtain ⟨φ, hφ, hxφ, hs⟩ := h.isSurfaceAt x ⟨hx, hxL⟩
    have h0 : φ x 0 = 0 := chart_mem_of_mem hs hxφ hx
    obtain ⟨c, hc, -, hd⟩ := exists_equation h hφ hs hxφ hx fun j hj t _ => by simp [h0, hj.symm]
    exact ⟨φ.source, φ.open_source, hxφ, fun y => c * φ y 0, contDiffOn_const.mul (hj φ hφ 0),
      by simp [inter_source hs, hc], hd⟩
  · obtain ⟨φ, hφ, ht, hpos⟩ := hL i (2 * Real.pi * s)
    obtain ⟨c, hc, -, hd⟩ := exists_equation h hφ.mem_maximalAtlas hφ.image_surface ht
      (h.carrier_subset (L.apply_mem_carrier i _)) fun j hj s hs => by
        fin_cases j <;> simp_all [hφ.apply ht]
    refine ⟨φ.source, φ.open_source, ht, fun y => c * φ y 0, fun y => φ y 1,
      contDiffOn_const.mul (hj φ hφ.mem_maximalAtlas 0), hj φ hφ.mem_maximalAtlas 1,
      by simp [inter_source hφ.image_surface, hc], (hφ.apply ht).2, hd.1, hd.2, ?_⟩
    have h1 : WithLp.toLp 2 ((ν (L i (2 * Real.pi * s))).ofLp ⨯₃
        (deriv (fun t => L i (2 * Real.pi * t)) s).ofLp) =
          (2 * Real.pi) • cross (ν (L i (2 * Real.pi * s))) (deriv (L i) (2 * Real.pi * s)) := by
      rw [Knot.Link.deriv_curve_comp_const_mul, cross_eq_crossProduct, WithLp.ofLp_smul,
        LinearMap.map_smul, WithLp.toLp_smul]
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp _
      (differentiableAt_chart hφ.mem_maximalAtlas ht).hasFDerivAt).fderiv
    refine (mul_pos Real.two_pi_pos hpos).trans_eq (Eq.trans ?_ (congrArg _ h1.symm))
    rw [map_smul]
    exact congrArg (2 * Real.pi * ·) (DFunLike.congr_fun h2.symm _)

/-- A connected Seifert surface of a link of space has a continuous field of unit normals. -/
theorem exists_isOrientedSpan (h : L.IsSeifertSurface F) (hc : IsConnected F) :
    ∃ ν, IsOrientedSpan L F ν := by
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨g, b, -, hF⟩ := h.2.2.2 p hp
  rw [hc.isPreconnected.connectedComponentIn hp] at hF
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hF
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    Function.extend Subtype.val (fun q : F => ((e q).1 : EuclideanSpace ℝ (Fin 3))) id
  have hf : ∀ q : F, f q = (e q).1 := fun q => Subtype.val_injective.extend_apply _ _ q
  obtain ⟨N, hN⟩ := exists_isUnitNormal_standard g
  obtain ⟨ν, hν⟩ := exists_isUnitNormal_of_injOn (S₁ := F \ L.carrier) (f := f)
    (fun q hq => (h.2.1 q hq).diff_of_isClosed L.isClosed_carrier hq.2)
    (fun q hq => by simpa using isSurfaceAt_standard_inter g isOpen_univ ⟨hq, mem_univ q⟩)
    (.mono (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (continuous_subtype_val.comp e.continuous)).congr fun q => (hf q).symm)) sdiff_subset)
    (fun q hq r hr hqr => congrArg Subtype.val (e.injective (Subtype.ext (Subtype.ext
      ((hf ⟨q, hq.1⟩).symm.trans (hqr.trans (hf ⟨r, hr.1⟩)))))))
    (fun q hq => (hf ⟨q, hq.1⟩).symm ▸ (e ⟨q, hq.1⟩).1.2) hN
  obtain ⟨μ, hμ⟩ := exists_isUnitNormal_of_diff h.2.1 h.2.2.1 hν
  exact ⟨μ, h.1, hc, h.2.1, h.2.2.1, hμ.continuousOn, hμ.norm_eq_one, hμ.inner_eq_zero⟩

private theorem isOrientedSpan_reorient (h : IsOrientedSpan L F ν) (ε : Fin n → Bool) :
    IsOrientedSpan (L.reorient ε) F ν := by
  refine { h with isSurfaceAt := ?_, isSurfaceWithEdgeAt := ?_ } <;>
    rw [Knot.Link.carrier_reorient]
  exacts [h.isSurfaceAt, h.isSurfaceWithEdgeAt]

private theorem across_reorient (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    across (L.reorient ε) ν i t =
      (bif ε i then -1 else 1 : ℝ) • across L ν i (Knot.Link.flip (ε i) t) := by
  change cross (ν (L i (Knot.Link.flip (ε i) t)))
    (deriv (fun t => L i (Knot.Link.flip (ε i) t)) t) = _
  cases ε i
  · simp [Knot.Link.flip, across]
  · simp only [Knot.Link.flip, cond_true, across, deriv_comp_neg]
    ext j
    fin_cases j <;> simp [cross] <;> ring

/-- A surface with boundary a link and a field of unit normals is a Seifert surface in the proofs'
sense with this normal, for some choice of the directions of the components of the link. -/
theorem exists_seifertSurface_reorient (h : IsOrientedSpan L F ν) (hn : 0 < n) :
    ∃ (ε : Fin n → Bool) (S : Canon.SeifertSurface (L.reorient ε).toPeriodOne),
      S.carrier = F ∧ S.normal = ν := by
  choose ε hε using exists_sign h
  refine ⟨ε, exists_seifertSurface (isOrientedSpan_reorient h ε) hn fun i t => ?_⟩
  obtain ⟨φ, hφ, hs, hpos⟩ := hε i (Knot.Link.flip (ε i) t)
  refine ⟨φ, ⟨hφ.1, hφ.2, by rw [Knot.Link.carrier_reorient]; exact hφ.3⟩, hs, ?_⟩
  rw [across_reorient, map_smul]
  exact hpos

/-- **Surfaces with a normal are oriented surfaces**: a surface with boundary a link and a field of
unit normals is an oriented surface of the link with this normal on it, for some choice of the
directions of the components of the link. -/
theorem exists_isOrientedSurface_reorient (h : IsOrientedSpan L F ν) :
    ∃ (ε : Fin n → Bool) (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface (L.reorient ε) F μ ∧ EqOn μ ν F := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨μ, hμ, hμF⟩ := exists_contDiff_normal_of_charts h.isClosed h.isSurfaceAt
      h.isSurfaceWithEdgeAt h.continuousOn h.norm_eq_one h.inner_eq_zero
    have h' := isOrientedSpan_reorient h fun _ => false
    exact ⟨_, μ, ⟨h.exists_isOfType_link, h'.isSurfaceAt, h'.isSurfaceWithEdgeAt, hμ,
      fun p hp => hμF p hp ▸ h.norm_eq_one p hp, fun γ w hγ hw =>
        ⟨hμF _ (hγ 0 le_rfl) ▸ h.inner_eq_zero γ w hγ hw, fun i => i.elim0⟩⟩, hμF⟩
  · obtain ⟨ε, S, rfl, rfl⟩ := exists_seifertSurface_reorient h hn
    exact ⟨ε, exists_isOrientedSurface_eqOn_normal S⟩

/-- **Seifert surfaces agree**: a subset of space carries a normal that makes it a Seifert surface
in the proofs' sense, for some choice of the directions of the components of the link, exactly when
it is a connected Seifert surface of the link. -/
theorem exists_seifertSurface_iff :
    (∃ (ε : Fin n → Bool) (S : Canon.SeifertSurface (L.reorient ε).toPeriodOne), S.carrier = F) ↔
      L.IsSeifertSurface F ∧ IsConnected F := by
  constructor
  · rintro ⟨ε, S, rfl⟩
    have h := isOrientedSpan_seifertSurface S
    obtain ⟨g, hg⟩ := h.exists_isOfType_link
    have h1 := h.isSurfaceAt
    have h2 := h.isSurfaceWithEdgeAt
    rw [Knot.Link.carrier_reorient] at h1 h2
    exact ⟨⟨h.isCompact, h1, h2, fun p hp => ⟨g, n, S.numComponents_pos,
      (h.isConnected.isPreconnected.connectedComponentIn hp).symm ▸ hg⟩⟩, h.isConnected⟩
  · rintro ⟨h, hc⟩
    obtain ⟨ν, hν⟩ := exists_isOrientedSpan h hc
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨g, b, hb, hF⟩ := h.2.2.2 p hp
    rw [hc.isPreconnected.connectedComponentIn hp] at hF
    obtain ⟨ε, S, hS, -⟩ := exists_seifertSurface_reorient hν (hν.eq_of_isOfType hF ▸ hb)
    exact ⟨ε, S, hS⟩

/-- **Seifert surfaces of knots agree**: for a knot the direction can be kept, since one of the two
normals of the surface induces it. -/
theorem exists_seifertSurface_knot_iff {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    (∃ S : Canon.SeifertSurface k.toPeriodOne, S.carrier = F) ↔
      k.IsSeifertSurface F ∧ IsConnected F := by
  refine ⟨fun h => exists_seifertSurface_iff.1 ⟨fun _ => false, h⟩, fun ⟨h, hc⟩ => ?_⟩
  obtain ⟨ν, hν⟩ := exists_isOrientedSpan h hc
  obtain ⟨b, hb⟩ := exists_sign hν 0
  cases b
  · refine (exists_seifertSurface hν one_pos fun i t => ?_).imp fun _ => And.left
    obtain ⟨φ, hφ, hs, hpos⟩ := hb t
    exact ⟨φ, hφ, by rwa [Subsingleton.elim i 0], by simpa [Subsingleton.elim i 0] using hpos⟩
  · refine (exists_seifertSurface hν.neg one_pos fun i t => ?_).imp fun _ => And.left
    obtain ⟨φ, hφ, hs, hpos⟩ := hb t
    refine ⟨φ, hφ, by rwa [Subsingleton.elim i 0], ?_⟩
    have h1 : across k (fun p => -ν p) 0 t = (-1 : ℝ) • across k ν 0 t := by
      ext j
      fin_cases j <;> simp [across, cross] <;> ring
    rw [Subsingleton.elim i 0, h1, map_smul]
    exact hpos

end Published3.Links.SeifertSurface
