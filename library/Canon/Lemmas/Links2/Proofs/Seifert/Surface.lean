import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface

/-!
# Seifert surfaces of links

A `Canon.SeifertSurface` of a link of period one is a compact connected surface given near each of
its points by regular equations, with a continuous unit normal field.  For a link of `ℝ³` with at
least one component it is the same as an oriented surface bounded by the link in the official sense
`Knot.IsSeifertMatrix.IsOrientedSurface`, which asks for charts of space and a normal field that is
smooth on all of `ℝ³`.

## Main results

* `Published2.Links.Seifert.exists_isOrientedSurface`: a `Canon.SeifertSurface` is an official
  oriented surface.
* `Published2.Links.Seifert.ofIsOrientedSurface`: the converse, with the same normal field.
* `Published2.Links.Seifert.exists_carrier_eq_iff`: the two notions have the same sets of points.
-/

open Set Knot Knot.Link
open scoped Manifold ContDiff RealInnerProductSpace Matrix

noncomputable section

namespace Published2.Links.Seifert

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The points of a `Canon.SeifertSurface` of a link form an oriented surface bounded by the link in
the official sense, with a smooth field that agrees on the surface with the given normals. -/
theorem exists_isOrientedSurface (S : Canon.SeifertSurface L.toPeriodOne) :
    ∃ ν, IsSeifertMatrix.IsOrientedSurface L S.carrier ν ∧ EqOn ν S.normal S.carrier := by
  have hs := isOrientedSpan_seifertSurface S
  obtain ⟨N, hN, hNF⟩ := exists_contDiff_normal_of_charts hs.isCompact.isClosed hs.isSurfaceAt
    hs.isSurfaceWithEdgeAt hs.continuousOn hs.norm_eq_one hs.inner_eq_zero
  refine ⟨N, ⟨hs.exists_isOfType_link, hs.isSurfaceAt, hs.isSurfaceWithEdgeAt, hN,
    fun p hp => by rw [hNF p hp]; exact hs.norm_eq_one p hp, fun γ w hγ hw => ?_⟩, hNF⟩
  rw [hNF _ (hγ 0 le_rfl)]
  exact ⟨hs.inner_eq_zero γ w hγ hw, fun i t hi => det_nonneg_seifertSurface S γ w hγ hw i t hi⟩

/-- An oriented surface bounded by a link has near a point of the link an equation and an inequality
with the signs that a `Canon.SeifertSurface` asks for. -/
theorem exists_edge_equations (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) (t : ℝ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ L i t ∈ U ∧
      ∃ f g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
        F ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ g y} ∧ g (L i t) = 0 ∧
        0 < fderiv ℝ f (L i t) (ν (L i t)) ∧
        (∀ v, ⟪ν (L i t), v⟫ = 0 → fderiv ℝ f (L i t) v = 0) ∧
        0 < fderiv ℝ g (L i t) (cross (ν (L i t)) (deriv (L i) t)) := by
  have hmem : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨-, -, hedge, -, hunit, ho⟩ := h
  obtain ⟨φ, hφ, hp, hF, hC⟩ := hedge _ hmem
  set p := L i t with hpdef
  set n := ν p
  set ℓ := deriv (L i) t
  set u := cross n ℓ
  have hn : ‖n‖ = 1 := hunit p ((hedge p hmem).mem hmem)
  have hy := chart_mem_of_mem hC hp hmem
  have hray : ∀ j : Fin 3, j ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      φ p + s • EuclideanSpace.single j (1 : ℝ) ∈
          {y : (EuclideanSpace ℝ (Fin 3)) | y 0 = 0 ∧ 0 ≤ y 1} := by
    intro j hj s hs
    refine ⟨by simp [hy.1, Ne.symm hj], ?_⟩
    fin_cases j <;> simp_all
  have hnc := inner_eq_mul_of_surface_chart (a := n) hφ hF hp (hray 1 (by decide))
    (hray 2 (by decide)) fun γ w hγ h0 hw => by
      have := (ho γ w hγ hw).1
      rwa [h0] at this
  obtain ⟨f, hf, hf0, hfd, hfn⟩ := exists_normal_equation hφ hp hn hnc
  have hu0 : fderiv ℝ φ p u 0 = 0 := by
    have h0 := hnc u
    rw [real_inner_comm, inner_cross_left] at h0
    refine (mul_eq_zero.1 h0.symm).resolve_right fun hc => ?_
    have := hnc n
    rw [hc, mul_zero, real_inner_self_eq_norm_sq, hn, one_pow] at this
    exact one_ne_zero this
  have hℓd : HasDerivAt (fun s => φ (L i s)) (fderiv ℝ φ p ℓ) t :=
    (differentiableAt_chart hφ hp).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hℓ : ∀ j : Fin 3, j ≠ 2 → fderiv ℝ φ p ℓ j = 0 := by
    intro j hj
    refine ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hℓd).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(L.contDiff i).continuous.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hp)] with s hs
    have := chart_mem_of_mem hC hs (mem_iUnion.2 ⟨i, s, rfl⟩)
    fin_cases j
    · exact this.1
    · exact this.2
    · exact absurd rfl hj
  have hℓe : fderiv ℝ φ p ℓ = fderiv ℝ φ p ℓ 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    conv_lhs => rw [eq_sum_single_three (fderiv ℝ φ p ℓ), hℓ 0 (by decide), hℓ 1 (by decide)]
    simp
  set a := fderiv ℝ φ p ℓ 2
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hℓe
    refine L.deriv_ne_zero i t ?_
    change ℓ = 0
    rw [← fderiv_chart_symm_comp hφ hp ℓ, hℓe, map_zero]
  set e1 := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  set e2 := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have he2 : ⟪u, e2⟫ = 0 := by
    have hz : a • e2 = ℓ := by rw [← map_smul, ← hℓe, fderiv_chart_symm_comp hφ hp ℓ]
    have := inner_cross_right n ℓ
    have h2 : ⟪u, ℓ⟫ = 0 := this
    rw [← hz, inner_smul_right] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha
  obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp (hray 1 (by decide))
  have he1 : 0 ≤ ⟪u, e1⟫ := by
    have h1 := (ho γ _ hγF hγ).2 i t hγ0
    rw [hγ0, ← neg_nonpos, ← inner_cross_eq_neg_det, inner_smul_right] at h1
    have hs : u = -cross ℓ n := by ext i; fin_cases i <;> simp [u, cross] <;> ring
    rw [hs, inner_neg_left]
    exact neg_nonneg.2 (nonpos_of_mul_nonpos_right h1 hδ)
  have hu : u = fderiv ℝ φ p u 1 • e1 + fderiv ℝ φ p u 2 • e2 := by
    conv_lhs => rw [← fderiv_chart_symm_comp hφ hp u, eq_sum_single_three (fderiv ℝ φ p u), hu0]
    simp [e1, e2]
  have huu : 0 < ⟪u, u⟫ := by
    have h0 : ⟪n, ℓ⟫ = 0 := by rw [hnc, hℓ 0 (by decide), zero_mul]
    rw [inner_cross_cross, h0, real_inner_self_eq_norm_sq n, hn]
    simpa using real_inner_self_pos.2 (L.deriv_ne_zero i t)
  have hpos : 0 < fderiv ℝ φ p u 1 := by
    have hexp : ⟪u, u⟫ = fderiv ℝ φ p u 1 * ⟪u, e1⟫ := by
      calc ⟪u, u⟫ = ⟪u, fderiv ℝ φ p u 1 • e1 + fderiv ℝ φ p u 2 • e2⟫ := by rw [← hu]
        _ = _ := by simp [inner_add_right, inner_smul_right, he2]
    rw [hexp] at huu
    exact pos_of_mul_pos_left huu he1
  refine ⟨φ.source, φ.open_source, hp, f, fun y => φ y 1, hf, ?_, ?_, hy.2, hfn,
    fun v hv => by rw [hfd, hv], ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
      (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  · ext y
    refine ⟨fun hy => ?_, fun ⟨hy, hy0, hy1⟩ => ⟨?_, hy⟩⟩
    · have := chart_mem_of_mem hF hy.2 hy.1
      exact ⟨hy.2, (hf0 y).2 this.1, this.2⟩
    · obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hF.superset ⟨φ.map_source hy, (hf0 y).1 hy0, hy1⟩
      rwa [← φ.injOn hz hy hzy]
  · have hd : HasFDerivAt (fun y => φ y 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ φ p)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p
        (differentiableAt_chart hφ hp).hasFDerivAt
    rwa [hd.fderiv]

/-- An oriented surface in the official sense, bounded by a link with at least one component, as a
`Canon.SeifertSurface` with the same points and the same normal field. -/
def ofIsOrientedSurface (hn : 0 < n) (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    Canon.SeifertSurface L.toPeriodOne where
  carrier := F
  normal := ν
  numComponents_pos := hn
  isCompact := let ⟨_, hg⟩ := h.1; isCompact_iff_compactSpace.2 hg.compactSpace
  isConnected := let ⟨_, hg⟩ := h.1; isConnected_iff_connectedSpace.2 hg.connectedSpace
  image_subset := by
    rw [image_toPeriodOne]
    exact fun p hp => (h.2.2.1 p hp).mem hp
  continuousOn_normal := h.2.2.2.1.continuous.continuousOn
  norm_normal := h.2.2.2.2.1
  exists_chart x hx hxL := by
    rw [image_toPeriodOne] at hxL
    obtain ⟨φ, hφ, hp, hs⟩ := h.2.1 x ⟨hx, hxL⟩
    have hy := chart_mem_of_mem hs hp hx
    have hnc := inner_eq_mul_of_surface_chart (a := ν x) hφ hs hp
      (fun s _ => by simpa using hy) (fun s _ => by simpa using hy) fun γ w hγ h0 hw => by
        have := (h.2.2.2.2.2 γ w hγ hw).1
        rwa [h0] at this
    obtain ⟨f, hf, hf0, hfd, hfn⟩ := exists_normal_equation hφ hp (h.2.2.2.2.1 x hx) hnc
    refine ⟨φ.source, φ.open_source, hp, f, hf, ?_, hfn, fun v hv => by rw [hfd, hv]⟩
    ext y
    refine ⟨fun hy => ⟨hy.2, (hf0 y).2 (chart_mem_of_mem hs hy.2 hy.1)⟩,
      fun ⟨hy, hy0⟩ => ⟨?_, hy⟩⟩
    obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hs.superset ⟨φ.map_source hy, (hf0 y).1 hy0⟩
    rwa [← φ.injOn hz hy hzy]
  exists_boundary_chart i s := by
    obtain ⟨U, hU, hp, f, g, hf, hg, hFU, hg0, hn, hker, hd⟩ :=
      exists_edge_equations h i (2 * Real.pi * s)
    refine ⟨U, hU, hp, f, g, hf, hg, hFU, hg0, hn, hker, ?_⟩
    have hdd : deriv (L.toPeriodOne.curve i) s =
        (2 * Real.pi) • deriv (L i) (2 * Real.pi * s) := deriv_curve_comp_const_mul _ _ _
    have hcr : WithLp.toLp 2 (WithLp.ofLp (ν (L i (2 * Real.pi * s))) ⨯₃
        WithLp.ofLp (deriv (L.toPeriodOne.curve i) s)) =
        (2 * Real.pi) • cross (ν (L i (2 * Real.pi * s))) (deriv (L i) (2 * Real.pi * s)) := by
      rw [hdd, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul, cross_eq_crossProduct]
    change 0 < fderiv ℝ g (L i (2 * Real.pi * s)) _
    exact (smul_pos Real.two_pi_pos hd).trans_eq
      ((map_smul (fderiv ℝ g (L i (2 * Real.pi * s))) _ _).symm.trans
        (congrArg (fderiv ℝ g (L i (2 * Real.pi * s))) hcr.symm))

/-- **Seifert surfaces agree**: a set of points of `ℝ³` carries a `Canon.SeifertSurface` of the link
`L`, read in period one, exactly when `L` has a component and bounds the set as an oriented surface
in the official sense. -/
theorem exists_carrier_eq_iff :
    (∃ S : Canon.SeifertSurface L.toPeriodOne, S.carrier = F) ↔
      0 < n ∧ ∃ ν, IsSeifertMatrix.IsOrientedSurface L F ν := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨ν, h, -⟩ := exists_isOrientedSurface S
    exact ⟨S.numComponents_pos, ν, h⟩
  · rintro ⟨hn, ν, h⟩
    exact ⟨ofIsOrientedSurface hn h, rfl⟩

end Published2.Links.Seifert
