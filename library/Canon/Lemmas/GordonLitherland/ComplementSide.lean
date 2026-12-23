/-
Push-offs of a curve of a surface off that surface.
-/
import Canon.Lemmas.GordonLitherland.ComplementRing
import Canon.Lemmas.GordonLitherland.Colouring
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.GordonLitherland.Transfer
import Canon.Lemmas.Knot.SphereTangents

/-!
# Rings of push-offs and one surface

In a chart of a surface the coordinate that vanishes on it has as differential a multiple of the
inner product with a unit normal.  So push-offs in directions that are not tangent, or that point
out of the edge, leave the surface when they are short, and push-offs to opposite sides compute
the transfer linking numbers.

## Main results

* `Knot.GordonLitherland.eventually_forall_add_smul_notMem`.
* `Knot.GordonLitherland.exists_coord_eq_inner`,
  `Knot.GordonLitherland.mem_tangentConeAt_of_inner_eq_zero`.
* `Knot.GordonLitherland.IsSideFrame.eventually_ringPush_notMem`,
  `Knot.GordonLitherland.IsSideFrame.eventually_transfer_eq`.
-/

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Knot.GordonLitherland

variable {F E : Set E3}

/-- Short steps that decrease a function which is nonnegative on `F` and zero at the start leave
`F`. -/
theorem eventually_forall_add_smul_notMem {P : Type*} [TopologicalSpace P] {Pc : Set P}
    (hPc : IsCompact Pc) {p N : P → E3} (hp : Continuous p) (hN : Continuous N)
    (hdec : ∀ x ∈ Pc, ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 (p x) ∧
      HasStrictFDerivAt f D (p x) ∧ (∀ q ∈ U ∩ F, 0 ≤ f q) ∧ (∀ q ∈ U ∩ range p, f q = 0) ∧
      D (N x) < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Pc, p x + ε • N x ∉ F := by
  have h := hPc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε x => 0 < ε → p x + ε • N x ∉ F) fun x hx => by
      obtain ⟨f, D, U, hU, hf, hpos, hzero, hneg⟩ := hdec x hx
      set η := -D (N x) / (2 * (‖N x‖ + 1)) with hη
      have hη0 : 0 < η := div_pos (neg_pos.2 hneg) (by positivity)
      have hg : Continuous fun z : ℝ × P => D (N z.2) + η * ‖N z.2‖ :=
        (D.continuous.comp (hN.comp continuous_snd)).add
          (continuous_const.mul (hN.comp continuous_snd).norm)
      have h1 : ∀ᶠ z : ℝ × P in 𝓝 (0, x), D (N z.2) + η * ‖N z.2‖ < 0 := by
        have h0 : D (N x) + η * ‖N x‖ < 0 := by
          have h' : η * (2 * (‖N x‖ + 1)) = -D (N x) := div_mul_cancel₀ _ (by positivity)
          nlinarith [norm_nonneg (N x)]
        exact (hg.tendsto (0, x)).eventually (gt_mem_nhds h0)
      have hpair : Tendsto (fun z : ℝ × P => (p z.2 + z.1 • N z.2, p z.2)) (𝓝 (0, x))
          (𝓝 (p x, p x)) := by
        have hc : Continuous fun z : ℝ × P => (p z.2 + z.1 • N z.2, p z.2) :=
          ((hp.comp continuous_snd).add (continuous_fst.smul (hN.comp continuous_snd))).prodMk
            (hp.comp continuous_snd)
        simpa using hc.tendsto (0, x)
      have h2 := hpair.eventually ((hf.isLittleO.def hη0).and (prod_mem_nhds hU hU))
      filter_upwards [h1, h2] with z hz hz2 hε hmem
      obtain ⟨hb, hzU, hzU'⟩ := hz2
      simp only [hzero _ ⟨hzU', mem_range_self _⟩, sub_zero, add_sub_cancel_left, map_smul,
        smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at hb
      have h3 := hpos _ ⟨hzU, hmem⟩
      nlinarith [(abs_le.1 hb).2, mul_neg_of_pos_of_neg hε hz]
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with ε hε hε0 x hx
  exact hε x hx hε0

variable {φ : OpenPartialHomeomorph E3 E3} {p : E3}

/-- A coordinate of a chart whose differential vanishes on all vectors normal to a unit vector is
a nonzero multiple of the inner product with it. -/
theorem exists_coord_eq_inner (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) (hp : p ∈ φ.source)
    {i : Fin 3} {ν : E3} (hν : ‖ν‖ = 1) (h : ∀ w, ⟪ν, w⟫ = 0 → fderiv ℝ φ p w i = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ w, fderiv ℝ φ p w i = k * ⟪ν, w⟫ := by
  have hlin : ∀ w, fderiv ℝ φ p w i = fderiv ℝ φ p ν i * ⟪ν, w⟫ := fun w => by
    have h0 := h (w - ⟪ν, w⟫ • ν) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring)
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_zero] at h0
    rw [h0, mul_comm]
  refine ⟨fderiv ℝ φ p ν i, fun hk => ?_, hlin⟩
  have := hlin (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single i 1))
  rw [fderiv_chart_comp_symm hφ hp, hk, zero_mul] at this
  simp at this

/-- A vector orthogonal to a unit normal of a surface with edge is tangent to it. -/
theorem mem_tangentConeAt_of_inner_eq_zero (hint : ∀ q ∈ F \ E, IsSurfaceAt F q)
    (hedge : ∀ q ∈ E, IsSurfaceWithEdgeAt F E q) (hp : p ∈ F) {ν w : E3} (hν : ‖ν‖ = 1)
    (hperp : ∀ x ∈ tangentConeAt ℝ F p, ⟪ν, x⟫ = 0) (hw : ⟪ν, w⟫ = 0) :
    w ∈ tangentConeAt ℝ F p := by
  obtain ⟨ψ, hψ, hps, hiff⟩ : ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, p ∈ ψ.source ∧
      ∀ x, x ∈ tangentConeAt ℝ F p ↔ fderiv ℝ ψ p x 0 = 0 := by
    by_cases hE : p ∈ E
    · obtain ⟨ψ, hψ, hps, hF, -⟩ := hedge p hE
      exact ⟨ψ, hψ, hps, fun x => mem_tangentConeAt_iff_of_edgeChart hψ hF hps hp⟩
    · obtain ⟨ψ, hψ, hps, hF⟩ := hint p ⟨hp, hE⟩
      exact ⟨ψ, hψ, hps, fun x => mem_tangentConeAt_iff_of_surfaceChart hψ hF hps hp⟩
  set e := fderiv ℝ ψ.symm (ψ p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hdec : ∀ x, ⟪ν, x⟫ = fderiv ℝ ψ p x 0 * ⟪ν, e⟫ := fun x => by
    have h0 := hperp (x - fderiv ℝ ψ p x 0 • e) ((hiff _).2 (by
      rw [map_sub, map_smul, fderiv_chart_comp_symm hψ hps]; simp))
    rwa [inner_sub_right, real_inner_smul_right, sub_eq_zero] at h0
  have he : ⟪ν, e⟫ ≠ 0 := fun he => by
    have := hdec ν
    rw [he, mul_zero, real_inner_self_eq_norm_sq, hν] at this
    norm_num at this
  exact (hiff w).2 ((mul_eq_zero.1 ((hdec w).symm.trans hw)).resolve_right he)

/-- Where a coordinate of a chart is constant on a surface with edge, its differential is a
nonzero multiple of the inner product with a unit normal. -/
theorem exists_coord_eq_inner_of_surface (hint : ∀ q ∈ F \ E, IsSurfaceAt F q)
    (hedge : ∀ q ∈ E, IsSurfaceWithEdgeAt F E q)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) (hp : p ∈ φ.source) {i : Fin 3}
    (hzero : ∀ q ∈ φ.source ∩ F, φ q i = 0) (hpF : p ∈ F) {ν : E3} (hν : ‖ν‖ = 1)
    (hperp : ∀ x ∈ tangentConeAt ℝ F p, ⟪ν, x⟫ = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ w, fderiv ℝ φ p w i = k * ⟪ν, w⟫ :=
  exists_coord_eq_inner hφ hp hν fun w hw =>
    fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp
      (fun q hq => by rw [hzero q hq, hzero p ⟨hp, hpF⟩])
      (mem_tangentConeAt_of_inner_eq_zero hint hedge hpF hν hperp hw)

/-- Near every point of a surface with edge some function vanishing on it has as differential a
nonzero multiple of the inner product with a unit normal. -/
theorem exists_strictFDeriv_eq_inner (hint : ∀ q ∈ F \ E, IsSurfaceAt F q)
    (hedge : ∀ q ∈ E, IsSurfaceWithEdgeAt F E q) (hp : p ∈ F) {ν : E3} (hν : ‖ν‖ = 1)
    (hperp : ∀ x ∈ tangentConeAt ℝ F p, ⟪ν, x⟫ = 0) :
    ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3) (k : ℝ), U ∈ 𝓝 p ∧ HasStrictFDerivAt f D p ∧
      (∀ q ∈ U ∩ F, f q = 0) ∧ k ≠ 0 ∧ ∀ w, D w = k * ⟪ν, w⟫ := by
  obtain ⟨ψ, hψ, hps, h0⟩ : ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, p ∈ ψ.source ∧
      ∀ q ∈ ψ.source ∩ F, ψ q 0 = 0 := by
    by_cases hE : p ∈ E
    · obtain ⟨ψ, hψ, hps, hF, -⟩ := hedge p hE
      exact ⟨ψ, hψ, hps, fun q hq => (hF.subset (mem_image_of_mem ψ hq)).2.1⟩
    · obtain ⟨ψ, hψ, hps, hF⟩ := hint p ⟨hp, hE⟩
      exact ⟨ψ, hψ, hps, fun q hq => (hF.subset (mem_image_of_mem ψ hq)).2⟩
  obtain ⟨k, hk, hD⟩ := exists_coord_eq_inner_of_surface hint hedge hψ hps h0 hp hν hperp
  exact ⟨fun q => ψ q 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ ψ p), ψ.source,
    k, ψ.open_source.mem_nhds hps,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasStrictFDerivAt.comp p
      ((contMDiffAt_iff_contDiffAt.1
        (contMDiffAt_of_mem_maximalAtlas hψ hps)).hasStrictFDerivAt (by simp)),
    h0, hk, hD⟩

/-- Short steps in directions that are not tangent leave a surface. -/
theorem eventually_forall_add_smul_notMem_of_inner_ne_zero {P : Type*} [TopologicalSpace P]
    {Pc : Set P} (hPc : IsCompact Pc) (hint : ∀ q ∈ F \ E, IsSurfaceAt F q)
    (hedge : ∀ q ∈ E, IsSurfaceWithEdgeAt F E q) {p N ν : P → E3} (hp : Continuous p)
    (hpF : ∀ x, p x ∈ F) (hN : Continuous N)
    (hν : ∀ x ∈ Pc, ‖ν x‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (p x), ⟪ν x, w⟫ = 0)
    (hne : ∀ x ∈ Pc, ⟪ν x, N x⟫ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Pc, p x + ε • N x ∉ F := by
  refine eventually_forall_add_smul_notMem hPc hp hN fun x hx => ?_
  obtain ⟨f, D, U, k, hU, hf, h0, hk, hD⟩ :=
    exists_strictFDeriv_eq_inner hint hedge (hpF x) (hν x hx).1 (hν x hx).2
  have hrange : ∀ q ∈ U ∩ range p, f q = 0 := fun q hq => h0 q ⟨hq.1, by
    obtain ⟨y, rfl⟩ := hq.2
    exact hpF y⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hk (hne x hx)) with h | h
  · exact ⟨f, D, U, hU, hf, fun q hq => (h0 q hq).ge, hrange, by rwa [hD]⟩
  · exact ⟨-f, -D, U, hU, hf.neg, fun q hq => by simp [h0 q hq],
      fun q hq => by simp [hrange q hq], by
        simpa only [neg_apply, hD, neg_lt_zero] using h⟩

/-- The ring frame `u`, `v` along the curve `d` of `F` has `u` tangent to `F` and `v` not; `ν` is
a unit normal along `d`. -/
structure IsSideFrame (F E : Set E3) (d u v ν : ℝ → E3) : Prop extends IsRingFrame d u v where
  /-- The surface has charts without edge off the edge. -/
  isSurfaceAt : ∀ q ∈ F \ E, IsSurfaceAt F q
  /-- The surface has charts with edge at the edge. -/
  isSurfaceWithEdgeAt : ∀ q ∈ E, IsSurfaceWithEdgeAt F E q
  /-- The curve runs in the surface. -/
  mem : ∀ t, d t ∈ F
  /-- The normal field. -/
  isNormalAlong : IsTransferLinkingNumber.IsNormalAlong F d ν
  /-- The first field is tangent. -/
  inner_fst : ∀ t, ⟪ν t, u t⟫ = 0
  /-- The second field is not. -/
  inner_snd : ∀ t, ⟪ν t, v t⟫ ≠ 0

namespace IsSideFrame

variable {d u v ν : ℝ → E3} (h : IsSideFrame F E d u v ν)
include h

/-- Push-offs at angles not a multiple of half a turn, or not of a whole one when `u` points into
the surface, leave the surface. -/
theorem eventually_ringPush_notMem {K : Set ℝ} (hK : IsCompact K)
    (hK' : ∀ θ ∈ K, Real.sin θ ≠ 0 ∨ (Real.cos θ < 0 ∧
      ∀ t, ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 (d t) ∧
        HasStrictFDerivAt f D (d t) ∧ (∀ q ∈ U ∩ F, 0 ≤ f q) ∧
        (∀ q ∈ U ∩ range d, f q = 0) ∧ 0 < D (u t))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ ∈ K, ∀ t, ringPush d u v ε θ t ∉ F := by
  have hd := h.contDiff_curve.continuous
  have hu := h.contDiff_fst.continuous
  have hv := h.contDiff_snd.continuous
  have hp : Continuous fun x : ℝ × ℝ => d (2 * x.2) := by fun_prop
  have hN : Continuous fun x : ℝ × ℝ =>
      Real.cos x.1 • u (2 * x.2) + Real.sin x.1 • v (2 * x.2) := by fun_prop
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      d (2 * x.2) + ε • (Real.cos x.1 • u (2 * x.2) + Real.sin x.1 • v (2 * x.2)) ∉ F := by
    refine eventually_forall_add_smul_notMem (hK.prod isCompact_Icc) hp hN fun x hx => ?_
    have hrange : range (fun x : ℝ × ℝ => d (2 * x.2)) ⊆ range d := by
      rintro _ ⟨y, rfl⟩
      exact mem_range_self _
    obtain ⟨f, D, U, k, hU, hf, h0, hk, hD⟩ := exists_strictFDeriv_eq_inner h.isSurfaceAt
      h.isSurfaceWithEdgeAt (h.mem (2 * x.2)) (h.isNormalAlong.2 _).1 (h.isNormalAlong.2 _).2
    have hDN : D (Real.cos x.1 • u (2 * x.2) + Real.sin x.1 • v (2 * x.2)) =
        Real.sin x.1 * (k * ⟪ν (2 * x.2), v (2 * x.2)⟫) := by
      simp only [hD, inner_add_right, real_inner_smul_right, h.inner_fst, mul_zero, zero_add]
      ring
    have hr : ∀ q ∈ U ∩ range (fun x : ℝ × ℝ => d (2 * x.2)), f q = 0 := fun q hq => by
      obtain ⟨y, hy⟩ := hrange hq.2
      exact h0 q ⟨hq.1, hy ▸ h.mem y⟩
    by_cases hs : Real.sin x.1 = 0
    · obtain ⟨hc, hin⟩ := (hK' x.1 hx.1).resolve_left (not_not.2 hs)
      obtain ⟨g, G, W, hW, hg, hpos, hz, hG⟩ := hin (2 * x.2)
      exact ⟨g, G, W, hW, hg, hpos, fun q hq => hz q ⟨hq.1, hrange hq.2⟩, by
        simp only [hs, zero_smul, add_zero, map_smul, smul_eq_mul]
        exact mul_neg_of_neg_of_pos hc hG⟩
    · have hne := mul_ne_zero hs (mul_ne_zero hk (h.inner_snd (2 * x.2)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨f, D, U, hU, hf, fun q hq => (h0 q hq).ge, hr, by rwa [hDN]⟩
      · exact ⟨-f, -D, U, hU, hf.neg, fun q hq => by simp [h0 q hq],
          fun q hq => by simp [hr q hq], by
            simpa only [neg_apply, hDN, neg_lt_zero] using hgt⟩
  filter_upwards [key] with ε hε θ hθ t
  obtain ⟨t', ht', e⟩ :=
    (h.toIsRingFrame.periodic_ringPush ε θ).exists_mem_Ico₀ Real.two_pi_pos t
  rw [e]
  exact hε (θ, t') ⟨hθ, Ico_subset_Icc_self ht'⟩

/-- Two short pushes of one loop to the same side have one linking number with every loop of the
surface. -/
theorem exists_pos_curveLinkingNumber_eq {μ N : ℝ → E3}
    (hμ : IsTransferLinkingNumber.IsNormalAlong F d μ) (hN : ContDiff ℝ ∞ N)
    (hNp : ∀ t, N (2 * (t + 2 * Real.pi)) = N (2 * t))
    (hpos : ∀ t, 0 < ⟪μ t, N t⟫) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Ioo 0 δ, ∀ r ∈ Ioo 0 δ, ∀ x, IsLoopIn F x →
      curveLinkingNumber x (fun t => d (2 * t) + ε • N (2 * t)) =
        curveLinkingNumber x (fun t => d (2 * t) + r • μ (2 * t)) := by
  have hd := h.contDiff_curve.continuous
  have hμc := hμ.1.continuous
  have hNc := hN.continuous
  have key : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      d (2 * x.2) + l • ((1 - x.1) • N (2 * x.2) + x.1 • μ (2 * x.2)) ∉ F := by
    refine eventually_forall_add_smul_notMem_of_inner_ne_zero (isCompact_Icc.prod isCompact_Icc)
      h.isSurfaceAt h.isSurfaceWithEdgeAt (ν := fun x : ℝ × ℝ => μ (2 * x.2)) (by fun_prop)
      (fun x => h.mem _) (by fun_prop) (fun x _ => hμ.2 _) fun x hx => ne_of_gt ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (hμ.2 _).1, one_pow, mul_one]
    rcases hx.1.1.eq_or_lt with h0 | h0
    · rw [← h0, sub_zero, one_mul, add_zero]
      exact hpos _
    · linarith [mul_nonneg (sub_nonneg.2 hx.1.2) (hpos (2 * x.2)).le]
  obtain ⟨δ, hδ, hoff⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 key
  refine ⟨δ, hδ, fun ε hε r hr x hx => ?_⟩
  have hμp := hμ.periodic_double h.isSurfaceAt h.isSurfaceWithEdgeAt h.mem h.periodic
  set w : ℝ → ℝ → E3 := fun s t => d (2 * t) +
    (((1 - Real.smoothTransition s) * ε) • N (2 * t) +
      (Real.smoothTransition s * r) • μ (2 * t)) with hw
  have hwp : ∀ s, Function.Periodic (w s) (2 * Real.pi) := fun s t => by
    simp only [hw, (h.toIsRingFrame.periodic_double t).2.2, hNp t,
      show μ (2 * (t + 2 * Real.pi)) = μ (2 * t) from hμp t]
  have hwne : ∀ s a t, x a ≠ w s t := fun s a t he => by
    obtain ⟨t', ht', e⟩ := (hwp s).exists_mem_Ico₀ Real.two_pi_pos t
    set σ := Real.smoothTransition s
    have hσ0 : 0 ≤ σ := Real.smoothTransition.nonneg s
    have hσ1 : σ ≤ 1 := Real.smoothTransition.le_one s
    set l := (1 - σ) * ε + σ * r with hl
    have hlmem : l ∈ Ioo 0 δ := (convex_Ioo 0 δ) hε hr (sub_nonneg.2 hσ1) hσ0 (by ring)
    have h1 : (1 - σ * r / l) * l = (1 - σ) * ε := by
      field_simp [hlmem.1.ne']
      rw [hl]
      ring
    have h2 : σ * r / l * l = σ * r := div_mul_cancel₀ _ hlmem.1.ne'
    have hmem : (σ * r / l, t') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨⟨by have := hr.1; have := hlmem.1; positivity, by
        rw [div_le_one hlmem.1, hl]
        linarith [mul_nonneg (sub_nonneg.2 hσ1) hε.1.le]⟩, Ico_subset_Icc_self ht'⟩
    refine hoff hlmem _ hmem ?_
    simp only [smul_add, smul_smul, mul_comm l, h1, h2]
    have hmemF := hx.mem a
    rw [he.trans e] at hmemF
    exact hmemF
  have hws : ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 q.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * q.2 :=
      _root_.contDiff_const.mul _root_.contDiff_snd
    have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp _root_.contDiff_fst
    exact (h.contDiff_curve.comp h2).add ((((_root_.contDiff_const.sub hσ).mul
      _root_.contDiff_const).smul (hN.comp h2)).add
        ((hσ.mul _root_.contDiff_const).smul (hμ.1.comp h2)))
  have e := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => x) (g₂ := w)
    ((hx.contDiff.comp _root_.contDiff_snd).of_le ENat.LEInfty.out)
    (hws.of_le ENat.LEInfty.out) (fun _ => hx.periodic) hwp hwne 0 1
  simp only [hw, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self,
    one_mul, zero_mul, zero_smul, add_zero, zero_add] at e
  rw [curveLinkingNumber, curveLinkingNumber, e]

/-- Two short push-offs half a turn apart, not along the surface, link every loop as the two-sided
push-off does. -/
theorem eventually_transfer_eq {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x m, IsLoopIn F x → IsTransferLinkingNumber F x d m →
      curveLinkingNumber x (ringPush d u v ε θ) +
        curveLinkingNumber x (ringPush d u v ε (θ + Real.pi)) = 2 * m := by
  set N : ℝ → E3 := fun t => Real.cos θ • u t + Real.sin θ • v t with hN
  have hNd : ContDiff ℝ ∞ N :=
    (h.contDiff_fst.const_smul _).add (h.contDiff_snd.const_smul _)
  have hNp : ∀ t, N (2 * (t + 2 * Real.pi)) = N (2 * t) := fun t => by
    obtain ⟨h1, h2, -⟩ := h.toIsRingFrame.periodic_double t
    simp only [hN, h1, h2]
  have hinner : ∀ t, ⟪ν t, N t⟫ = Real.sin θ * ⟪ν t, v t⟫ := fun t => by
    simp only [hN, inner_add_right, real_inner_smul_right, h.inner_fst, mul_zero, zero_add]
  -- the normal on the side of the push-off
  obtain ⟨μ, hμ, hpos⟩ : ∃ μ, IsTransferLinkingNumber.IsNormalAlong F d μ ∧
      ∀ t, 0 < ⟪μ t, N t⟫ := by
    have hc : Continuous fun t => ⟪ν t, N t⟫ :=
      h.isNormalAlong.1.continuous.inner hNd.continuous
    have hne : ∀ t, ⟪ν t, N t⟫ ≠ 0 := fun t => by
      rw [hinner]; exact mul_ne_zero hθ (h.inner_snd t)
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0
    · refine ⟨-ν, h.isNormalAlong.neg, fun t => ?_⟩
      rw [Pi.neg_apply, inner_neg_left, neg_pos]
      by_contra hle
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, h0.le⟩ ⟨t, not_lt.1 hle⟩
      exact hne s hs
    · refine ⟨ν, h.isNormalAlong, fun t => ?_⟩
      by_contra hle
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 hle⟩ ⟨0, h0.le⟩
      exact hne s hs
  obtain ⟨δ₁, hδ₁, e₁⟩ := h.exists_pos_curveLinkingNumber_eq hμ hNd hNp hpos
  obtain ⟨δ₂, hδ₂, e₂⟩ := h.exists_pos_curveLinkingNumber_eq hμ.neg hNd.neg
    (fun t => congrArg Neg.neg (hNp t))
    (fun t => by simpa only [Pi.neg_apply, inner_neg_neg] using hpos t)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with ε hε x m hx hm
  obtain ⟨μ', hμ', hev⟩ := hm
  obtain ⟨r, hsum, hr⟩ := (hev.and (Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂))).exists
  have hr₁ : r ∈ Ioo 0 δ₁ := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hr₂ : r ∈ Ioo 0 δ₂ := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have a₁ : curveLinkingNumber x (ringPush d u v ε θ) =
      curveLinkingNumber x (fun t => d (2 * t) + r • μ (2 * t)) :=
    e₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ r hr₁ x hx
  have a₂ : curveLinkingNumber x (ringPush d u v ε (θ + Real.pi)) =
      curveLinkingNumber x (fun t => d (2 * t) - r • μ (2 * t)) := by
    have := e₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ r hr₂ x hx
    simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg] at this
    rw [← this]
    congr 1
    funext t
    simp only [ringPush, hN, Real.cos_add_pi, Real.sin_add_pi, neg_smul, ← neg_add, smul_neg,
      sub_eq_add_neg]
  rw [a₁, a₂]
  rcases hμ.eq_or_eq_neg h.isSurfaceAt h.isSurfaceWithEdgeAt h.mem hμ' with rfl | rfl
  · exact hsum
  · simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at hsum
    rw [add_comm]
    exact hsum

end IsSideFrame

end Knot.GordonLitherland
