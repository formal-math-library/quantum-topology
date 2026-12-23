/-
Seifert surfaces of least genus with a field of normals.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.NormalTransport
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SpanBoundaryOrientation
import Canon.Lemmas.Knot.UnitNormalEdge
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Seifert surfaces of least genus

A Seifert surface of a knot of `ℝ³` is two-sided, and one of its two normals induces the direction
of the knot.  So the least genus is attained by a surface that carries a normal.

## Main results

* `InstantonKnot.exists_isOrientedSpan`
* `InstantonKnot.hasSeifertGenus_genus`
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace FurtherProofs.InstantonKnot

variable {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A Seifert surface of a knot of space has a continuous field of unit normals. -/
theorem exists_isOrientedSpan (h : Knot.IsSeifertSurface k F) :
    ∃ ν, Knot.IsOrientedSpan k F ν := by
  obtain ⟨g, D, P, -, -, -, -, ⟨e⟩⟩ := h.1
  have hd := Surface.contDiff_defect g
  have hr := Surface.isRegularLevelSet_standard g
  set d := Surface.StandardModel.defect g
  have hv : ∀ q v, ⟪gradient d q, v⟫ = fderiv ℝ d q v := fun q v =>
    InnerProductSpace.toDual_symm_apply
  have hc : Continuous (gradient d) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hd.continuous_fderiv (by simp))
  have hne : ∀ q ∈ Surface.standard g, gradient d q ≠ 0 := fun q hq h0 =>
    hr.fderiv_ne_zero q hq (ContinuousLinearMap.ext fun v => by rw [← hv, h0, inner_zero_left]; rfl)
  have hN : Knot.IsUnitNormal (Surface.standard g) fun q => ‖gradient d q‖⁻¹ • gradient d q := by
    refine ⟨(hc.norm.continuousOn.inv₀ fun q hq => norm_ne_zero_iff.2 (hne q hq)).smul
      hc.continuousOn, fun q hq => by simp [norm_smul, hne q hq], fun γ w hγ hw => ?_⟩
    have h1 := (hd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hw
    have h2 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1
      ((hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => (hr.mem_iff _).1 (hγ s hs)) ((hr.mem_iff _).1 (hγ 0 le_rfl)))
    rw [real_inner_smul_left, hv, h2, mul_zero]
  have hf : ∀ q : F, Function.extend Subtype.val (fun q : F => ((e q).1 : EuclideanSpace ℝ (Fin 3)))
      id q = (e q).1 := fun q => Subtype.val_injective.extend_apply _ _ q
  obtain ⟨ν, hν⟩ := Knot.exists_isUnitNormal_of_injOn (S₁ := F \ k.carrier)
    (fun p hp => (h.2.1 p hp).diff_of_isClosed k.isClosed_carrier hp.2)
    (fun p hp => Knot.isSurfaceAt_of_levelSet isOpen_univ trivial hd.contMDiff.contMDiffOn
      (by rw [mfderiv_eq_fderiv]; exact hr.fderiv_ne_zero p hp)
      (by ext x; simpa using hr.mem_iff x))
    (f := Function.extend Subtype.val (fun q : F => ((e q).1 : EuclideanSpace ℝ (Fin 3))) id)
    (.mono (continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (continuous_subtype_val.comp e.continuous)).congr fun q => (hf q).symm)) sdiff_subset)
    (fun p hp q hq hpq => congrArg Subtype.val (e.injective (Subtype.ext (Subtype.ext
      ((hf ⟨p, hp.1⟩).symm.trans (hpq.trans (hf ⟨q, hq.1⟩)))))))
    (fun p hp => (hf ⟨p, hp.1⟩).symm ▸ (e ⟨p, hp.1⟩).1.2) hN
  obtain ⟨μ, hμ⟩ := Knot.exists_isUnitNormal_of_diff h.2.1 h.2.2 hν
  exact ⟨μ, .of_isSeifertSurface h hμ.continuousOn hμ.norm_eq_one hμ.inner_eq_zero⟩

/-- Where a chart flattens a two-sided surface, the surface has an equation with the normal for its
gradient. -/
private theorem exists_equation {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Knot.IsOrientedSpan k F ν)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {H : Set (EuclideanSpace ℝ (Fin 3))} (hF : φ '' (φ.source ∩ F) = φ.target ∩ H)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ φ.source) (hxF : x ∈ F)
    (hH : ∀ j : Fin 3, j ≠ 0 → ∀ s : ℝ, 0 ≤ s → φ x + s • EuclideanSpace.single j (1 : ℝ) ∈ H) :
    ∃ c ≠ 0, (∀ y ∈ φ.source, y ∈ F ↔ φ y ∈ H) ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ∀ v, ⟪ν x, v⟫ = c * fderiv ℝ φ x v 0 ∧ fderiv ℝ (fun y => c * φ y 0) x v = ⟪ν x, v⟫ := by
  have hc := Knot.inner_eq_mul_of_surface_chart hφ hF hx (hH 1 (by decide)) (hH 2 (by decide))
    (a := ν x) fun γ w hγ h0 hw => h0 ▸ h.inner_eq_zero γ w hγ hw
  refine ⟨_, fun h0 => ?_, fun y hy => ⟨Knot.chart_mem_of_mem hF hy, fun hyH => ?_⟩,
    (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn, fun v => ⟨(hc v).trans (mul_comm _ _), ?_⟩⟩
  · have h1 := hc (ν x)
    rw [h0, mul_zero, real_inner_self_eq_norm_sq, h.norm_eq_one x hxF] at h1
    norm_num at h1
  · obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := hF.superset ⟨φ.map_source hy, hyH⟩
    rwa [← φ.injOn hz hy hzy]
  · rw [((Knot.hasFDerivAt_chart_zero hφ hx).const_mul _).fderiv]
    exact (mul_comm _ _).trans (hc v).symm

/-- **A Seifert surface carries a normal that induces the direction of the knot.** -/
private theorem exists_seifertSurface (hF : Knot.IsSeifertSurface k F) :
    ∃ S : Canon.SeifertSurface k.toPeriodOne, S.carrier = F := by
  obtain ⟨ν, h, hdet⟩ : ∃ ν, Knot.IsOrientedSpan k F ν ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → ∀ t, γ 0 = k 0 t →
          0 ≤ ⟪w, Knot.cross (ν (γ 0)) (deriv (k 0) t)⟫ := by
    have hd : ∀ a b c : EuclideanSpace ℝ (Fin 3),
        (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det = ⟪a, Knot.cross b c⟫ := fun a b c => by
      rw [Knot.inner_eq_three, Matrix.det_fin_three]
      simp [Knot.cross]
      ring
    obtain ⟨ν, h⟩ := exists_isOrientedSpan hF
    rcases h.forall_det_nonneg_or_forall_det_nonpos with h1 | h1
    · exact ⟨ν, h, fun γ w hγ hw t ht => (hd _ _ _).subst (h1 γ w hγ hw t ht)⟩
    · refine ⟨_, h.neg, fun γ w hγ hw t ht => ?_⟩
      have h2 := h1 γ w hγ hw t ht
      rw [hd, Knot.inner_eq_three] at h2
      rw [Knot.inner_eq_three]
      simp [Knot.cross] at h2 ⊢
      linarith
  have hν : ∀ x ∈ F, (0 : ℝ) < ⟪ν x, ν x⟫ := fun x hx => by
    rw [real_inner_self_eq_norm_sq, h.norm_eq_one x hx]
    norm_num
  have key : ∀ t, ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ k 0 t ∈ U ∧
      ∃ f h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ h U ∧
        F ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y} ∧ h (k 0 t) = 0 ∧
        0 < fderiv ℝ f (k 0 t) (ν (k 0 t)) ∧
        (∀ v, ⟪ν (k 0 t), v⟫ = 0 → fderiv ℝ f (k 0 t) v = 0) ∧
        0 < fderiv ℝ h (k 0 t) (Knot.cross (ν (k 0 t)) (deriv (k 0) t)) := fun t => by
    have hxk : k 0 t ∈ k.carrier := k.apply_mem_carrier 0 t
    have hx := h.carrier_subset hxk
    obtain ⟨φ, hφ, hxφ, hs, hsk⟩ := h.isSurfaceWithEdgeAt _ hxk
    have h0 : φ (k 0 t) 0 = 0 ∧ φ (k 0 t) 1 = 0 := Knot.chart_mem_of_mem hsk hxφ hxk
    obtain ⟨c, hc, hm, hφs, hd⟩ := exists_equation h hφ hs hxφ hx fun j hj t ht => by
      fin_cases j <;> simp_all
    have hj : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun y => φ y j) φ.source := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hφs
    refine ⟨φ.source, φ.open_source, hxφ, fun y => c * φ y 0, fun y => φ y 1,
      contDiffOn_const.mul (hj 0), hj 1, ?_, h0.2, (hν _ hx).trans_eq (hd _).2.symm,
      fun v hv => (hd v).2.trans hv, ?_⟩
    · ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mul_eq_zero, hc, false_or]
      exact ⟨fun hy => ⟨hy.2, (hm y hy.2).1 hy.1⟩, fun hy => ⟨(hm y hy.1).2 hy.2, hy.1⟩⟩
    set u := Knot.cross (ν (k 0 t)) (deriv (k 0) t) with hu
    have hk := ((k.contDiff 0).differentiable (by simp) t).hasDerivAt
    have hkν : ⟪ν (k 0 t), deriv (k 0) t⟫ = 0 := by
      have h1 := h.inner_eq_zero (fun s => k 0 (t + s)) (deriv (k 0) t)
        (fun s _ => h.carrier_subset (k.apply_mem_carrier 0 _))
        (HasDerivAt.comp_const_add t 0 (by rwa [add_zero])).hasDerivWithinAt
      rwa [add_zero] at h1
    have huu : 0 < ⟪u, u⟫ := by
      rw [Knot.inner_cross_cross, hkν, zero_pow two_ne_zero, sub_zero]
      exact mul_pos (hν _ hx) (real_inner_self_pos.2 (k.deriv_ne_zero 0 t))
    have hu0 : fderiv ℝ φ (k 0 t) u 0 = 0 := (mul_eq_zero.1 ((hd u).1.symm.trans
      ((real_inner_comm _ _).trans (Knot.inner_cross_left _ _)))).resolve_left hc
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp (k 0 t)
      (Knot.differentiableAt_chart hφ hxφ).hasFDerivAt
    refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun h2.fderiv u).symm
    by_contra hle
    obtain ⟨γ, δ, hδ, hγ, hγ0, hγd⟩ := Knot.exists_curve_of_chart hφ hs hxφ
      (v := fderiv ℝ φ (k 0 t) (-u)) fun s hs => by
        have := mul_nonpos_of_nonneg_of_nonpos hs (not_lt.1 hle)
        simpa [h0, hu0] using this
    have h1 := hdet γ _ hγ hγd t hγ0
    rw [Knot.fderiv_chart_symm_comp hφ hxφ, hγ0, ← hu, real_inner_smul_left, inner_neg_left] at h1
    nlinarith
  refine ⟨{
    carrier := F
    normal := ν
    numComponents_pos := one_pos
    isCompact := h.isCompact
    isConnected := h.isConnected
    image_subset := k.image_toPeriodOne ▸ h.carrier_subset
    continuousOn_normal := h.continuousOn
    norm_normal := h.norm_eq_one
    exists_chart := fun x hx hxk => ?_
    exists_boundary_chart := fun i s => ?_ }, rfl⟩
  · rw [k.image_toPeriodOne] at hxk
    obtain ⟨φ, hφ, hxφ, hs⟩ := h.isSurfaceAt x ⟨hx, hxk⟩
    have h0 : φ x 0 = 0 := Knot.chart_mem_of_mem hs hxφ hx
    obtain ⟨c, hc, hm, hφs, hd⟩ := exists_equation h hφ hs hxφ hx fun j hj t _ => by
      simp [h0, hj.symm]
    refine ⟨φ.source, φ.open_source, hxφ, fun y => c * φ y 0, contDiffOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hφs), ?_,
      (hν x hx).trans_eq (hd _).2.symm, fun v hv => (hd v).2.trans hv⟩
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mul_eq_zero, hc, false_or]
    exact ⟨fun hy => ⟨hy.2, (hm y hy.2).1 hy.1⟩, fun hy => ⟨(hm y hy.1).2 hy.2, hy.1⟩⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨U, hU, hx, f, g, hf, hg, hFU, hg0, hfν, hfv, hgu⟩ := key (2 * Real.pi * s)
    refine ⟨U, hU, hx, f, g, hf, hg, hFU, hg0, hfν, hfv, ?_⟩
    have h1 := Knot.Link.deriv_curve_comp_const_mul (k 0) (2 * Real.pi) s
    refine (mul_pos Real.two_pi_pos hgu).trans_eq (((fderiv ℝ g (k 0 (2 * Real.pi * s))).map_smul
      (2 * Real.pi) _).symm.trans (congrArg (fderiv ℝ g (k 0 (2 * Real.pi * s))) ?_))
    rw [Knot.cross_eq_crossProduct, ← WithLp.toLp_smul, ← LinearMap.map_smul, ← WithLp.ofLp_smul,
      ← h1]
    rfl

/-- **The Seifert genus of a knot of space** in period one is its genus. -/
theorem hasSeifertGenus_genus (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    k.toPeriodOne.HasSeifertGenus (Knot.genus k) := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface k
  obtain ⟨F, hF, hg⟩ := Knot.exists_isSeifertSurface_genus hF
  obtain ⟨S, rfl⟩ := exists_seifertSurface hF
  exact ⟨⟨S, (Knot.hasGenus_iff_of_isOfType S hg).2 rfl⟩,
    fun _ ⟨S', hS'⟩ => Knot.genus_le_of_hasGenus S' hS'⟩

end FurtherProofs.InstantonKnot

end
