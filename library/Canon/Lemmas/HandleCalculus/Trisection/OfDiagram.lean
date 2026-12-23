/-
The charts of a trisection from the tubular neighbourhood of a trisection diagram.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Model.Basic

/-!
# Trisections from diagrams

In `Trisection.IsDiagramOf T X` the pieces are sectors in one tube about the surface, and the map
of the model onto a piece closes the half disc to the sector in that tube.  Shrinking the tube
about a point gives the two corner charts that `HandleCalculus.IsTrisection` asks for; that the
model is on one side of the chart follows as zero is a regular value of its height.

* `HandleCalculus.exists_piece_of_isDiagramOf`: the pieces of a diagram of `X` form a trisection
  as soon as their common faces are smooth handlebodies.
-/

open Set Function Topology Metric Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- A smooth function on four-space which vanishes on the hyperplane `x 3 = 0` with nonzero
differential at the origin and is nonpositive above the hyperplane is positive just below it. -/
theorem exists_pos_below {G : EuclideanSpace ℝ (Fin 4) → ℝ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ x, x 3 = 0 → G x = 0) (hle : ∀ x, 0 ≤ x 3 → G x ≤ 0) (hd : fderiv ℝ G 0 ≠ 0) :
    ∃ r > 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r, x 3 < 0 → 0 < G x := by
  set e := EuclideanSpace.single (3 : Fin 4) (1 : ℝ) with he
  have hdiff : ∀ z, HasFDerivAt G (fderiv ℝ G z) z := fun z =>
    ((hG.differentiable (by simp)) z).hasFDerivAt
  have hline : ∀ v : EuclideanSpace ℝ (Fin 4),
      HasDerivAt (fun t : ℝ => G (t • v)) (fderiv ℝ G 0 v) 0 := fun v => by
    have h := (hdiff 0).hasLineDerivAt v
    simpa [HasLineDerivAt] using h
  have hflat : ∀ v, v 3 = 0 → fderiv ℝ G 0 v = 0 := fun v hv => by
    refine (hline v).unique ?_
    have : (fun t : ℝ => G (t • v)) = fun _ => (0 : ℝ) := funext fun t => h0 _ (by simp [hv])
    rw [this]
    exact hasDerivAt_const _ _
  have hne : fderiv ℝ G 0 e ≠ 0 := fun h => hd (ContinuousLinearMap.ext fun v => by
    have : v = (v - v 3 • e) + v 3 • e := by abel
    rw [this, map_add, hflat _ (by simp [he]), map_smul, h]
    simp)
  have hneg : fderiv ℝ G 0 e < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hne
    have ht := ((hasDerivAt_iff_tendsto_slope.1 (hline e)).mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))).eventually_const_lt hpos
    obtain ⟨t, ht1, ht2⟩ := (ht.and self_mem_nhdsWithin).exists
    have htp : (0 : ℝ) < t := ht2
    rw [slope_def_field] at ht1
    have h2 := hle (t • e) (by simp [he, htp.le])
    have h3 : G ((0 : ℝ) • e) = 0 := h0 _ (by simp)
    rw [h3, sub_zero, sub_zero] at ht1
    exact absurd ht1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h2 htp.le))
  have hc : Continuous fun z => fderiv ℝ G z e :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) 0 hneg
  refine ⟨r, hr, fun x hx hx3 => ?_⟩
  have hd' : ∀ t, HasDerivAt (fun s : ℝ => G (x + s • e)) (fderiv ℝ G (x + t • e) e) t :=
      fun t => by
    have := (hdiff (x + t • e)).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const e).const_add x)
    rw [one_smul] at this
    exact this
  have hanti : StrictAntiOn (fun s : ℝ => G (x + s • e)) (Icc 0 (-(x 3))) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd' t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hd' t).deriv]
    refine hball ?_
    rw [mem_ball_zero_iff] at hx ⊢
    rw [interior_Icc] at ht
    refine lt_of_le_of_lt ?_ hx
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [he]
    nlinarith [ht.1, ht.2]
  have h := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [zero_smul, add_zero] at h
  rwa [h0 (x + (-(x 3)) • e) (by simp [he])] at h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The point map of a chart is a local diffeomorphism. -/
theorem IsSectorTube.isLocalDiffeomorph_tubePoint (h : IsSectorTube T Φ) {y : S} {ρ : ℝ}
    (hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Φ ∘ tubePoint y ρ)) :
    IsLocalDiffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (tubePoint y ρ) := fun x => by
  obtain ⟨Ψ, h1, h2⟩ := h.isLocalDiffeomorph (tubePoint y ρ x)
  have h3 : Ψ.toPartialEquiv (tubePoint y ρ x) = Φ (tubePoint y ρ x) := (h2 h1).symm
  have hd : IsLocalDiffeomorphAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ Ψ.symm (Φ (tubePoint y ρ x)) :=
    ⟨Ψ.symm, h3 ▸ Ψ.map_source h1, fun _ _ => rfl⟩
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp ((𝓡 2).prod (𝓡 2)) (S × EuclideanSpace ℝ (Fin 2)) (hl x) hd) ?_
  have hy' : ∀ᶠ z in 𝓝 x, Φ (tubePoint y ρ z) ∈ Ψ.toPartialEquiv '' Ψ.source :=
    (hl.isLocalHomeomorph.continuous.continuousAt (x := x)).eventually_mem
      ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source Ψ.open_source
        subset_rfl).mem_nhds ⟨_, h1, h3⟩)
  filter_upwards [hy'] with z ⟨u, hu, e⟩
  rw [comp_apply, comp_apply, ← e]
  have hu' : u = tubePoint y ρ z := h.isOpenEmbedding.injective ((h2 hu).trans e)
  exact (Ψ.left_inv hu).trans hu'

/-- A tube in which a piece is read from the model by closing the half disc has the corner charts
of a trisection. -/
theorem IsSectorTube.exists_corner_chart (h : IsSectorTube T Φ) {k : ℕ} {c : Fin 3}
    {f : EuclideanSpace ℝ (Fin 4) → M} {e : S × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    (he : IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc))
    (hmem : ∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model k ∧
      (e (x, w) ∈ frontier (Trisection.model k) ↔ w 1 = 0))
    (hfe : ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π → f (e (x, Trisection.polar r θ)) =
      Φ (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))) (y : S) :
    ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = e (y, 0) ∧
      a ⁻¹' Trisection.model k = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
      IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x) := by
  have hy0 : (y, (0 : EuclideanSpace ℝ (Fin 2))) ∈ (univ : Set S) ×ˢ Trisection.halfDisc :=
    ⟨mem_univ _, by simp [Trisection.halfDisc]⟩
  obtain ⟨E, hE, heE⟩ := he ⟨_, hy0⟩
  have hdisc : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → ∀ x : EuclideanSpace ℝ (Fin 4), 0 ≤ x 3 →
      shrink ρ (planesEquiv x).2 ∈ Trisection.halfDisc := fun hρ hρ₁ x hx =>
    ⟨(norm_shrink_lt hρ _).trans_le hρ₁, by
      simpa [shrink, planesEquiv_apply] using mul_nonneg (by positivity) hx⟩
  have hzero : ∀ ρ, tubePoint y ρ 0 = (y, 0) := fun ρ => by
    simp [tubePoint, shrink, (chartAt (EuclideanSpace ℝ (Fin 2)) y).left_inv
      (mem_chart_source _ y)]
  obtain ⟨ρ, hρ, hρ₁, ⟨hφe, hφl, -⟩, hρW⟩ := h.exists_chart y
    (h.isOpenEmbedding.isOpenMap _ E.open_source) ⟨_, hE, rfl⟩
  have hsrc : ∀ x, tubePoint y ρ x ∈ E.source := fun x => by
    obtain ⟨p, hp, hpe⟩ := hρW x
    rwa [← h.isOpenEmbedding.injective hpe]
  have hA : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (e ∘ tubePoint y ρ) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (h.isLocalDiffeomorph_tubePoint hφl x) ⟨E, hsrc x, heE⟩
  have hAs : ContDiff ℝ ∞ (e ∘ tubePoint y ρ) :=
    contMDiff_iff_contDiff.1 fun x => (hA x).contMDiffAt
  set G := Model.height k ∘ e ∘ tubePoint y ρ with hG
  have hG0 : ∀ x, x 3 = 0 → G x = 0 := fun x hx => by
    have h1 := (hmem (tubePoint y ρ x).1 _ (hdisc hρ hρ₁ x hx.ge)).2.2
      (by simp [shrink, planesEquiv_apply, hx])
    rw [Model.frontier_model] at h1
    exact h1
  have hGle : ∀ x, 0 ≤ x 3 → G x ≤ 0 := fun x hx =>
    Model.mem_model_iff.1 (hmem (tubePoint y ρ x).1 _ (hdisc hρ hρ₁ x hx)).1
  have hGd : fderiv ℝ G 0 ≠ 0 := by
    rw [hG, fderiv_comp 0 ((Model.contDiff_height k).differentiable (by simp) _)
      (hAs.differentiable (by simp) 0)]
    intro hc
    have hq : Model.height k ((e ∘ tubePoint y ρ) 0) = 0 := hG0 0 (by simp)
    refine Model.fderiv_height_ne_zero hq (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, hu⟩ :=
      (((hA 0).mfderivToContinuousLinearEquiv (by simp)).surjective v :
        ∃ u, _ = v)
    have := DFunLike.congr_fun hc u
    change fderiv ℝ (Model.height k) _ (fderiv ℝ (e ∘ tubePoint y ρ) 0 u) = 0 at this
    rw [← hu]
    change fderiv ℝ (Model.height k) _ (mfderiv (𝓡 4) (𝓡 4) (e ∘ tubePoint y ρ) 0 u) = 0
    rw [mfderiv_eq_fderiv]
    exact this
  obtain ⟨r, hr, hpos⟩ := exists_pos_below
    ((Model.contDiff_height k).comp hAs) hG0 hGle hGd
  have hW : IsOpen (Φ '' (tubePoint y ρ '' ball 0 r)) := by
    rw [← image_comp]
    exact hφe.isOpenMap _ isOpen_ball
  obtain ⟨σ, hσ, hσ₁, hφ, hσW⟩ := h.exists_chart y hW
    ⟨_, ⟨0, mem_ball_self hr, hzero ρ⟩, rfl⟩
  have hlift : ∀ x, ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r,
      tubePoint y ρ z = tubePoint y σ x := fun x => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hpe⟩ := hσW x
    exact ⟨z, hz, h.isOpenEmbedding.injective hpe⟩
  have hsrc' : ∀ x, tubePoint y σ x ∈ E.source := fun x => by
    obtain ⟨z, -, hz⟩ := hlift x
    exact hz ▸ hsrc z
  have hinj : Injective (e ∘ tubePoint y σ) := fun x x' he' => by
    have := E.toPartialEquiv.injOn (hsrc' x) (hsrc' x')
      ((heE (hsrc' x)).symm.trans (he'.trans (heE (hsrc' x'))))
    exact hφ.1.injective (congrArg Φ this)
  have hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (e ∘ tubePoint y σ) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (h.isLocalDiffeomorph_tubePoint hφ.2.1 x) ⟨E, hsrc' x, heE⟩
  refine ⟨e ∘ tubePoint y σ, Φ ∘ tubePoint y σ,
    hal.isLocalHomeomorph.isOpenEmbedding_of_injective hinj, hal,
    congrArg e (hzero σ), ?_, hφ, fun x hx => ?_⟩
  · ext x
    refine ⟨fun hx => ?_, fun hx => (hmem (tubePoint y σ x).1 _ (hdisc hσ hσ₁ x hx)).1⟩
    by_contra hneg
    obtain ⟨z, hz, hze⟩ := hlift x
    have h3 : z 3 < 0 := by
      have h2 := congrArg (fun p : S × EuclideanSpace ℝ (Fin 2) => p.2 1) hze
      simp [tubePoint, shrink, planesEquiv_apply] at h2
      by_contra hz3
      push Not at hz3
      simp only [mem_ofPred_eq, not_le] at hneg
      have hl : 0 ≤ ρ * (√(1 + ‖(!₂[z 2, z 3] : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ * z 3 :=
        mul_nonneg (by positivity) hz3
      rw [h2] at hl
      exact absurd hl (not_le.2 (mul_neg_of_pos_of_neg (by positivity) hneg))
    have := hpos z hz h3
    rw [comp_apply, comp_apply, hze] at this
    exact absurd (Model.mem_model_iff.1 hx) (not_le.2 this)
  · simp only [comp_apply, tubePoint, planesEquiv_cornerMap]
    set v := (planesEquiv x).2 with hv
    have hv1 : 0 ≤ v 1 := by simpa [hv, planesEquiv_apply] using hx
    set θ := (planeEquiv.symm v).arg with hθ
    have hp : Trisection.polar ‖v‖ θ = v := by
      rw [← planeEquiv_exp, ← LinearIsometryEquiv.norm_map planeEquiv.symm v,
        Complex.norm_mul_exp_arg_mul_I, LinearIsometryEquiv.apply_symm_apply]
    have ht : 0 ≤ σ * (√(1 + ‖v‖ ^ 2))⁻¹ * ‖v‖ := by positivity
    have hs : shrink σ v = Trisection.polar (σ * (√(1 + ‖v‖ ^ 2))⁻¹ * ‖v‖) θ := by
      rw [shrink, ← smul_polar, hp]
    have hlt : σ * (√(1 + ‖v‖ ^ 2))⁻¹ * ‖v‖ < 1 := by
      have := (norm_shrink_lt hσ v).trans_le hσ₁
      rwa [hs, norm_polar ht] at this
    rw [hs, hfe _ _ _ ht hlt (Complex.arg_nonneg_iff.2 (by rwa [im_planeEquiv_symm]))
      (Complex.arg_le_pi _)]
    simp only [shrink, norm_polar (norm_nonneg v), smul_polar]
    rfl

/-- A tube in which a piece is read from the model by closing the half disc gives the clause of a
trisection for this piece. -/
theorem IsSectorTube.exists_piece (h : IsSectorTube T Φ) {k : ℕ} {c : Fin 3}
    (hp : ∃ (f : EuclideanSpace ℝ (Fin 4) → M)
        (e : S × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)),
      ContinuousOn f (Trisection.model k) ∧ InjOn f (Trisection.model k) ∧
      f '' Trisection.model k = T c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model k \ e '' (univ ×ˢ {0})) ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc) ∧
      InjOn e (univ ×ˢ Trisection.halfDisc) ∧
      (∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model k ∧
        (e (x, w) ∈ frontier (Trisection.model k) ↔ w 1 = 0)) ∧
      ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π → f (e (x, Trisection.polar r θ)) =
        Φ (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3))) :
    ∃ f : EuclideanSpace ℝ (Fin 4) → M,
      ContinuousOn f (Trisection.model k) ∧ InjOn f (Trisection.model k) ∧
      f '' Trisection.model k = T c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model k \ f ⁻¹' ⋂ c', T c') ∧
      ∀ q ∈ Trisection.model k, f q ∈ ⋂ c', T c' →
        ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
          a ⁻¹' Trisection.model k = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
          IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x) := by
  obtain ⟨f, e, hfc, hfi, hfim, hfl, hel, -, hmem, hfe⟩ := hp
  have hi : ⋂ c, T c = Φ '' (univ ×ˢ {0}) := h.iInter_eq
  have hzero : ∀ x, f (e (x, 0)) = Φ (x, 0) := fun x => by
    have hp0 : ∀ t, Trisection.polar 0 t = 0 := fun t => by
      ext i; fin_cases i <;> simp [Trisection.polar]
    simpa [hp0] using hfe x 0 0 le_rfl one_pos le_rfl Real.pi_pos.le
  refine ⟨f, hfc, hfi, hfim, fun ⟨q, hq, hqS⟩ => hfl ⟨q, hq, fun ⟨⟨x, w⟩, ⟨_, hw⟩, hxe⟩ => hqS ?_⟩,
    fun q hq hqS => ?_⟩
  · rw [mem_singleton_iff] at hw
    subst hw
    rw [mem_preimage, ← hxe, hzero, hi]
    exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  · rw [hi] at hqS
    obtain ⟨⟨x, w⟩, ⟨-, hw⟩, hxq⟩ := hqS
    rw [mem_singleton_iff] at hw
    subst hw
    have : q = e (x, 0) :=
      hfi hq (hmem x 0 (by simp [Trisection.halfDisc])).1 (hxq.symm.trans (hzero x).symm)
    subst this
    exact h.exists_corner_chart hel hmem hfe x

/-- The pieces of a diagram of `X` form a trisection with the genus and parameters of the diagram
as soon as their common faces are smooth handlebodies. -/
theorem exists_piece_of_isDiagramOf {T : Trisection.Diagram}
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} (hT : Trisection.IsDiagramOf T X) :
    ∃ piece : Fin 3 → Set X.carrier,
      (∀ c, ∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody T.genus,
        ∀ x : ↥(piece (c + 2) ∩ piece c), (x : X.carrier) ∈ piece (c + 1) ↔
          (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody T.genus)) ∧
      ((∀ c : Fin 3, ∃ (h : EuclideanSpace ℝ (Fin 3) → X.carrier)
          (U : Set (EuclideanSpace ℝ (Fin 3))),
        IsOpen U ∧ Manifold3.smoothHandlebody T.genus ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U ∧
        (∀ x ∈ Manifold3.smoothHandlebody T.genus, Injective (mfderiv (𝓡 3) (𝓡 4) h x)) ∧
        InjOn h (Manifold3.smoothHandlebody T.genus) ∧
        h '' Manifold3.smoothHandlebody T.genus = piece (c + 2) ∩ piece c ∧
        h '' frontier (Manifold3.smoothHandlebody T.genus) = ⋂ c', piece c') →
        IsTrisection T.genus T.k piece) := by
  obtain ⟨Φ, piece, hΦ, hΦl, -, hcov, hpre, htri, hp⟩ := hT
  have hi : ⋂ c, piece c = Φ '' (univ ×ˢ {0}) := by
    rw [← htri]
    ext x
    simp [Fin.forall_fin_succ, and_assoc]
  have htube : IsSectorTube piece Φ := ⟨hΦ, hΦl, hpre, hi⟩
  exact ⟨piece, fun c => (hp c).2.1, fun hinter => ⟨hcov, fun c => htube.exists_piece (hp c).1,
    hinter⟩⟩

end HandleCalculus

end
