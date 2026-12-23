import Canon.Bridge.Proofs.Knot.SeifertCircleSurface
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.FramedTwist

/-!
# Oriented Seifert surfaces of period one and of period `2π`

A `Canon.SeifertSurface` of a link with period one consists of the same surfaces and the same
positive unit normals as an oriented surface of the link in the sense of Seifert matrices
(`Knot.IsSeifertMatrix.IsOrientedSurface`), where the link has period `2π`.

## Main results

* `Published3.Links.exists_isOrientedSurface_eqOn_normal`
* `Published3.Links.exists_seifertSurface_of_isOrientedSurface`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace Published3.Links

variable {n : ℕ} {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A Seifert surface of the period-one form of a link is an oriented surface of the link, with a
smooth normal field that agrees on the surface with the given one. -/
theorem exists_isOrientedSurface_eqOn_normal (S : Canon.SeifertSurface k.toPeriodOne) :
    ∃ ν, Knot.IsSeifertMatrix.IsOrientedSurface k S.carrier ν ∧ EqOn ν S.normal S.carrier := by
  have hs := Knot.isOrientedSpan_seifertSurface S
  obtain ⟨ν, hν, hνS⟩ := Knot.exists_contDiff_normal_of_charts hs.isCompact.isClosed hs.isSurfaceAt
    hs.isSurfaceWithEdgeAt hs.continuousOn hs.norm_eq_one hs.inner_eq_zero
  refine ⟨ν, ⟨hs.exists_isOfType_link, hs.isSurfaceAt, hs.isSurfaceWithEdgeAt, hν,
    fun p hp => by rw [hνS p hp]; exact hs.norm_eq_one p hp, fun γ w hγ hw => ?_⟩, hνS⟩
  rw [hνS _ (hγ 0 le_rfl)]
  exact ⟨hs.inner_eq_zero γ w hγ hw,
    fun i t hi => Knot.det_nonneg_seifertSurface S γ w hγ hw i t hi⟩

/-- Where a chart flattens an oriented surface, the surface has an equation whose gradient at a
point is the normal. -/
private theorem exists_equation {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Knot.IsSeifertMatrix.IsOrientedSurface k F ν)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {H : Set (EuclideanSpace ℝ (Fin 3))} (hF : φ '' (φ.source ∩ F) = φ.target ∩ H)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ φ.source) (hxF : x ∈ F)
    (hH : ∀ j : Fin 3, j ≠ 0 → ∀ s : ℝ, 0 ≤ s → φ x + s • EuclideanSpace.single j (1 : ℝ) ∈ H) :
    ∃ c ≠ 0, (∀ y ∈ φ.source, y ∈ F ↔ φ y ∈ H) ∧ (∀ v, ⟪ν x, v⟫ = c * fderiv ℝ φ x v 0) ∧
      ContDiffOn ℝ ∞ (fun y => c * φ y 0) φ.source ∧
      ∀ v, fderiv ℝ (fun y => c * φ y 0) x v = ⟪ν x, v⟫ := by
  have hc := Knot.inner_eq_mul_of_surface_chart hφ hF hx (hH 1 (by decide)) (hH 2 (by decide))
    (a := ν x) fun γ w hγ h0 hw => h0 ▸ (h.2.2.2.2.2 γ w hγ hw).1
  refine ⟨_, fun h0 => ?_, fun y hy => ⟨Knot.chart_mem_of_mem hF hy, fun hyH => ?_⟩,
    fun v => (hc v).trans (mul_comm _ _), contDiffOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
        (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn), fun v => ?_⟩
  · have h1 := hc (ν x)
    rw [h0, mul_zero, real_inner_self_eq_norm_sq, h.2.2.2.2.1 x hxF] at h1
    norm_num at h1
  · obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hF.superset ⟨φ.map_source hy, hyH⟩
    rwa [← φ.injOn hz hy hzy]
  · rw [((Knot.hasFDerivAt_chart_zero hφ hx).const_mul _).fderiv]
    exact (mul_comm _ _).trans (hc v).symm

/-- An oriented surface of a link has, near a point of the link, an equation and an inequality with
the signs that a Seifert surface of period one asks for. -/
private theorem exists_edge_equations {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Knot.IsSeifertMatrix.IsOrientedSurface k F ν) (i : Fin n) (t : ℝ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ k i t ∈ U ∧
      ∃ f g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
        F ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ g y} ∧ g (k i t) = 0 ∧
        0 < fderiv ℝ f (k i t) (ν (k i t)) ∧
        (∀ v, ⟪ν (k i t), v⟫ = 0 → fderiv ℝ f (k i t) v = 0) ∧
        0 < fderiv ℝ g (k i t) (Knot.cross (ν (k i t)) (deriv (k i) t)) := by
  obtain ⟨-, -, hedge, -, hν1, ho⟩ := id h
  have hxk : k i t ∈ k.carrier := k.apply_mem_carrier i t
  have hkF : ∀ s, k i s ∈ F := fun s => (hedge _ (k.apply_mem_carrier i s)).mem
    (k.apply_mem_carrier i s)
  obtain ⟨φ, hφ, hxφ, hs, hsk⟩ := hedge _ hxk
  have h0 : φ (k i t) 0 = 0 ∧ φ (k i t) 1 = 0 := Knot.chart_mem_of_mem hsk hxφ hxk
  obtain ⟨c, hc, hm, hν, hf, hd⟩ := exists_equation h hφ hs hxφ (hkF t) fun j hj s hs => by
    fin_cases j <;> simp_all
  have hνν : ⟪ν (k i t), ν (k i t)⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hν1 _ (hkF t), one_pow]
  refine ⟨φ.source, φ.open_source, hxφ, fun y => c * φ y 0, fun y => φ y 1, hf,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
      (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn, ?_, h0.2, ?_,
    fun v hv => (hd v).trans hv, ?_⟩
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mul_eq_zero, hc, false_or]
    exact ⟨fun hy => ⟨hy.2, (hm y hy.2).1 hy.1⟩, fun hy => ⟨(hm y hy.1).2 hy.2, hy.1⟩⟩
  · rw [hd, hνν]
    exact one_pos
  -- the inward direction
  set u := Knot.cross (ν (k i t)) (deriv (k i) t) with hu
  have hk := ((k.contDiff i).differentiable (by simp) t).hasDerivAt
  have hνk : ⟪ν (k i t), deriv (k i) t⟫ = 0 := by
    have h1 := (ho (fun s => k i (t + s)) (deriv (k i) t) (fun s _ => hkF _)
      (HasDerivAt.comp_const_add t 0 (by rwa [add_zero])).hasDerivWithinAt).1
    rwa [add_zero] at h1
  have huu : 0 < ⟪u, u⟫ := by
    rw [Knot.inner_cross_cross, hνk, hνν, zero_pow two_ne_zero, sub_zero, one_mul]
    exact real_inner_self_pos.2 (k.deriv_ne_zero i t)
  have hu0 : fderiv ℝ φ (k i t) u 0 = 0 := (mul_eq_zero.1 ((hν u).symm.trans
    ((real_inner_comm _ _).trans (Knot.inner_cross_left _ _)))).resolve_left hc
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp (k i t)
      (Knot.differentiableAt_chart hφ hxφ).hasFDerivAt).fderiv u).symm
  by_contra hle
  obtain ⟨γ, δ, hδ, hγ, hγ0, hγd⟩ := Knot.exists_curve_of_chart hφ hs hxφ
    (v := fderiv ℝ φ (k i t) (-u)) fun s hs => by
      have := mul_nonpos_of_nonneg_of_nonpos hs (not_lt.1 hle)
      simpa [h0, hu0] using this
  have h1 := (ho γ _ hγ hγd).2 i t hγ0
  have hdet : ∀ a b c : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det = ⟪a, Knot.cross b c⟫ := fun a b c => by
    rw [Knot.inner_eq_three, Matrix.det_fin_three]
    simp [Knot.cross]
    ring
  rw [Knot.fderiv_chart_symm_comp hφ hxφ, hγ0, hdet, ← hu, real_inner_smul_left,
    inner_neg_left] at h1
  nlinarith

/-- An oriented surface of a link with at least one component is a Seifert surface of the
period-one form of the link, with the same normal field. -/
theorem exists_seifertSurface_of_isOrientedSurface (hn : 0 < n)
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Knot.IsSeifertMatrix.IsOrientedSurface k F ν) :
    ∃ S : Canon.SeifertSurface k.toPeriodOne, S.carrier = F ∧ S.normal = ν := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hν1, -⟩ := id h
  have := hg.compactSpace
  have := hg.connectedSpace
  refine ⟨{
    carrier := F
    normal := ν
    numComponents_pos := hn
    isCompact := isCompact_iff_compactSpace.2 inferInstance
    isConnected := isConnected_iff_connectedSpace.2 inferInstance
    image_subset := k.image_toPeriodOne ▸ fun p hp => (hedge p hp).mem hp
    continuousOn_normal := hν.continuous.continuousOn
    norm_normal := hν1
    exists_chart := fun x hx hxk => ?_
    exists_boundary_chart := fun i s => ?_ }, rfl, rfl⟩
  · rw [k.image_toPeriodOne] at hxk
    obtain ⟨φ, hφ, hxφ, hs⟩ := hint x ⟨hx, hxk⟩
    have h0 : φ x 0 = 0 := Knot.chart_mem_of_mem hs hxφ hx
    obtain ⟨c, hc, hm, -, hf, hd⟩ := exists_equation h hφ hs hxφ hx fun j hj t _ => by
      simp [h0, hj.symm]
    refine ⟨φ.source, φ.open_source, hxφ, fun y => c * φ y 0, hf, ?_, ?_,
      fun v hv => (hd v).trans hv⟩
    · ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mul_eq_zero, hc, false_or]
      exact ⟨fun hy => ⟨hy.2, (hm y hy.2).1 hy.1⟩, fun hy => ⟨(hm y hy.1).2 hy.2, hy.1⟩⟩
    · rw [hd, real_inner_self_eq_norm_sq, hν1 x hx, one_pow]
      exact one_pos
  · obtain ⟨U, hU, hx, f, g, hf, hg, hFU, hg0, hfν, hfv, hgu⟩ :=
      exists_edge_equations h i (2 * Real.pi * s)
    refine ⟨U, hU, hx, f, g, hf, hg, hFU, hg0, hfν, hfv, ?_⟩
    refine (mul_pos Real.two_pi_pos hgu).trans_eq (((fderiv ℝ g (k i (2 * Real.pi * s))).map_smul
      (2 * Real.pi) _).symm.trans (congrArg (fderiv ℝ g (k i (2 * Real.pi * s))) ?_))
    rw [Knot.cross_eq_crossProduct, ← WithLp.toLp_smul, ← LinearMap.map_smul, ← WithLp.ofLp_smul,
      ← Knot.Link.deriv_curve_comp_const_mul (k i) (2 * Real.pi) s]
    rfl

end Published3.Links
