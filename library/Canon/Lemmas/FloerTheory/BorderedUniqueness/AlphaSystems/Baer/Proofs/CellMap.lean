/-
A map between the cells of two pairs of loops with one frame.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.CornerSmoothing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.DiscExtension
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.TubeGerm

/-!
# The map of the cells

The germ near the graphs of two pairs of loops with one frame extends over the cells: after the
corners are smoothed the cells are smooth discs.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.LoopPair.HasFrame.exists_cellMap`.
-/

open Set Filter Topology Metric Function Jordan
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer.LoopPair

variable {P P' : LoopPair} {K : CornerFrame}

/-- The edges of the boundary. -/
theorem mem_boundary_iff {z : ℂ} : z ∈ P.boundary ↔
    ∃ i w, w ∈ lattice ∧ P.edge i w ⊆ P.boundary ∧ z ∈ P.edge i w := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, hs, hz⟩ => hs hz⟩
  rcases h with (h | h) | (h | h)
  exacts [⟨0, 0, zero_mem _, fun y hy => Or.inl (Or.inl hy), h⟩,
    ⟨1, 1, one_mem_lattice, fun y hy => Or.inl (Or.inr hy), h⟩,
    ⟨1, 0, zero_mem _, fun y hy => Or.inr (Or.inl hy), h⟩,
    ⟨0, _, I_mem_lattice, fun y hy => Or.inr (Or.inr hy), h⟩]

/-- The differential of a homeomorphism smooth both ways is injective, and so is that of its
inverse. -/
private theorem injective_fderiv_of_smooth (Φ : ℂ ≃ₜ ℂ) {x : ℂ}
    (h : ContDiffAt ℝ ∞ Φ x ∧ ContDiffAt ℝ ∞ Φ.symm (Φ x)) :
    Injective (fderiv ℝ Φ x) ∧ Injective (fderiv ℝ Φ.symm (Φ x)) := by
  have e1 := fderiv_comp x (h.2.differentiableAt (by simp)) (h.1.differentiableAt (by simp))
  rw [show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, fderiv_id] at e1
  have e2 : ∀ v, fderiv ℝ Φ.symm (Φ x) (fderiv ℝ Φ x v) = v := fun v =>
    (congrArg (fun T : ℂ →L[ℝ] ℂ => T v) e1).symm
  have hi : Injective (fderiv ℝ Φ x).toLinearMap := LeftInverse.injective e2
  refine ⟨hi, fun u v huv => ?_⟩
  obtain ⟨u', rfl⟩ := LinearMap.injective_iff_surjective.1 hi u
  obtain ⟨v', rfl⟩ := LinearMap.injective_iff_surjective.1 hi v
  exact congrArg _ ((e2 u').symm.trans (huv.trans (e2 v')))

/-- The boundary is smooth off the corners. -/
private theorem exists_defining (P : LoopPair) {Φ : ℂ ≃ₜ ℂ} {z : ℂ} (hz : z ∈ P.boundary)
    (hzl : z ∉ lattice)
    (hΦ : ∀ x, x ∉ range corner → ContDiffAt ℝ ∞ Φ x ∧ ContDiffAt ℝ ∞ Φ.symm (Φ x)) :
    PlaneCurve.IsCurveAt (Φ '' P.boundary) (Φ z) := by
  obtain ⟨i, w, hw, hsub, t, ht, rfl⟩ := mem_boundary_iff.1 hz
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 fun e => hzl (by simpa [← e, P.start] using hw),
    lt_of_le_of_ne ht.2 fun e => hzl (by simpa [e, P.finish] using add_mem hw (step_mem_lattice i))⟩
  obtain ⟨ε, hε, hsm⟩ := P.smooth i
  set d := deriv (P.path i) t
  -- the edge is the real axis of this chart
  let φ : ℂ → ℂ := fun a => w + P.path i a.re + (a.im : ℂ) * (Complex.I * d)
  have hti : (t : ℂ).re ∈ Ioo (-ε) (1 + ε) := by
    simp only [Complex.ofReal_re]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp : ContDiffAt ℝ ∞ (P.path i) (t : ℂ).re := hsm.contDiffAt (isOpen_Ioo.mem_nhds hti)
  have hφ : ContDiffAt ℝ ∞ φ t :=
    (contDiffAt_const.add (hp.comp (t : ℂ) Complex.reCLM.contDiff.contDiffAt)).add
      (((Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffAt).mul contDiffAt_const)
  have hdφ : HasFDerivAt φ
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight d).comp Complex.reCLM) +
        (Complex.I * d) • (Complex.ofRealCLM.comp Complex.imCLM)) (t : ℂ) := by
    refine ((((hp.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp (t : ℂ)
      Complex.reCLM.hasFDerivAt).const_add w).add
      ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.mul_const (Complex.I * d))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [d]
  have hd0 : d ≠ 0 := P.deriv_ne i t ht
  set e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight d).comp Complex.reCLM) +
        (Complex.I * d) • (Complex.ofRealCLM.comp Complex.imCLM)).toLinearMap (by
    intro a b hab
    have h : ∀ v : ℂ, ((((ContinuousLinearMap.id ℝ ℝ).smulRight d).comp Complex.reCLM) +
        (Complex.I * d) • (Complex.ofRealCLM.comp Complex.imCLM)) v = d * v := fun v => by
      refine Complex.ext ?_ ?_ <;> simp [mul_comm]; ring
    exact mul_left_cancel₀ hd0 ((h a).symm.trans (hab.trans (h b))))).toContinuousLinearEquiv
  have he : HasFDerivAt φ (e : ℂ →L[ℝ] ℂ) (t : ℂ) :=
    hdφ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  -- keep to where the differential is invertible
  let Q : Set ℂ := Complex.re ⁻¹' Ioo 0 1 ∩
    fderiv ℝ φ ⁻¹' range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)
  have hQ : IsOpen Q := by
    have hφs : ∀ a, a.re ∈ Ioo (0 : ℝ) 1 → ContDiffAt ℝ ∞ φ a := fun a ha =>
      (contDiffAt_const.add ((hsm.contDiffAt (x := a.re) (isOpen_Ioo.mem_nhds
        ⟨by linarith [ha.1], by linarith [ha.2]⟩)).comp a Complex.reCLM.contDiff.contDiffAt)).add
        (((Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffAt).mul contDiffAt_const)
    exact ((show ContDiffOn ℝ ∞ φ (Complex.re ⁻¹' Ioo 0 1) from fun a ha =>
      (hφs a ha).contDiffWithinAt).continuousOn_fderiv_of_isOpen
        (isOpen_Ioo.preimage Complex.continuous_re) (by simp)).isOpen_inter_preimage
      (isOpen_Ioo.preimage Complex.continuous_re) ContinuousLinearEquiv.isOpen
  set g := (hφ.toOpenPartialHomeomorph φ he (by simp)).restrOpen Q hQ
  have hgt : (t : ℂ) ∈ g.source :=
    ⟨hφ.mem_toOpenPartialHomeomorph_source he (by simp), by simpa using ht', e, he.fderiv.symm⟩
  have hgood : ∀ a ∈ g.source, ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) = fderiv ℝ φ a :=
    fun a ha => ha.2.2
  have hg0 : g (t : ℂ) = w + P.path i t := by
    show φ (t : ℂ) = _
    simp [φ]
  have hzt : w + P.path i t ∈ g.target := hg0 ▸ g.map_source hgt
  have hsymm0 : g.symm (w + P.path i t) = (t : ℂ) := by rw [← hg0, g.left_inv hgt]
  have hsm' : ContDiffAt ℝ ∞ g.symm (w + P.path i t) := by
    refine g.contDiffAt_symm (f₀' := e) hzt ?_ ?_ <;> rw [hsymm0]
    exacts [he, hφ]
  have hfd : fderiv ℝ g.symm (w + P.path i t) = (e.symm : ℂ →L[ℝ] ℂ) :=
    (g.hasFDerivAt_symm hzt (by rw [hsymm0]; exact he)).fderiv
  -- near the point only this stretch of this edge
  have hopen : IsOpen ((fun s : ℝ => (s : ℂ)) ⁻¹' g.source) :=
    g.open_source.preimage Complex.continuous_ofReal
  have hothers : ∀ᶠ y in 𝓝 (w + P.path i t), y ∈ P.boundary →
      ∃ s : ℝ, (s : ℂ) ∈ g.source ∧ y = w + P.path i s := by
    have h1 : ∀ j v, v ∈ lattice → P.edge j v ⊆ P.boundary →
        ∀ᶠ y in 𝓝 (w + P.path i t), y ∈ P.edge j v → j = i ∧ v = w := by
      intro j v hv _
      by_cases hmem : w + P.path i t ∈ P.edge j v
      · obtain h | h := P.mem_lattice_of_mem_edges hv hw hmem ⟨t, ht, rfl⟩
        exacts [absurd h hzl, Eventually.of_forall fun _ _ => h]
      · filter_upwards [(P.isArc_edge j v).isClosed.isOpen_compl.mem_nhds hmem] with y hy hy'
        exact absurd hy' hy
    have h2 : ∀ᶠ y in 𝓝 (w + P.path i t),
        y ∉ (fun s => w + P.path i s) '' (Icc (0 : ℝ) 1 \ (fun s : ℝ => (s : ℂ)) ⁻¹' g.source) := by
      refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).diff hopen).image_of_continuousOn
        ((continuousOn_const.add (P.continuousOn_path i)).mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds
          ?_
      rintro ⟨s, hs, e⟩
      exact hs.2 (by rw [P.injOn_path i hs.1 ht (add_left_cancel e)]; exact hgt)
    filter_upwards [h2, h1 0 0 (zero_mem _) (fun y hy => Or.inl (Or.inl hy)),
      h1 1 1 one_mem_lattice (fun y hy => Or.inl (Or.inr hy)),
      h1 1 0 (zero_mem _) (fun y hy => Or.inr (Or.inl hy)),
      h1 0 Complex.I I_mem_lattice (fun y hy => Or.inr (Or.inr hy))] with y hy a b c d' hyb
    have hye : y ∈ P.edge i w := by
      rcases hyb with (h | h) | (h | h)
      · obtain ⟨rfl, rfl⟩ := a h; exact h
      · obtain ⟨rfl, rfl⟩ := b h; exact h
      · obtain ⟨rfl, rfl⟩ := c h; exact h
      · obtain ⟨rfl, rfl⟩ := d' h; exact h
    obtain ⟨s, hs, rfl⟩ := hye
    exact ⟨s, by_contra fun h => hy ⟨s, ⟨hs, h⟩, rfl⟩, rfl⟩
  obtain ⟨N, hN, hNo, hNz⟩ := _root_.eventually_nhds_iff.1 hothers
  have hcl : IsClosed (range corner) := (finite_range corner).isClosed
  have hzc : w + P.path i t ∉ range corner := fun ⟨q, hq⟩ =>
    hzl (show w + P.path i t ∈ lattice from hq ▸ corner_mem_lattice q)
  refine ⟨Φ '' (g.target ∩ N ∩ (range corner)ᶜ), fun y => (g.symm (Φ.symm y)).im,
    Φ.isOpenMap _ ((g.open_target.inter hNo).inter hcl.isOpen_compl),
    mem_image_of_mem _ ⟨⟨hzt, hNz⟩, hzc⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, ⟨⟨hx, -⟩, hxc⟩, rfl⟩
    refine (Complex.imCLM.contDiff.contDiffAt.comp (Φ x) (ContDiffAt.comp (g := g.symm) (Φ x) ?_
      (hΦ x hxc).2)).contDiffWithinAt
    rw [Φ.symm_apply_apply]
    set a := g.symm x
    have ha : a ∈ g.source := g.map_target hx
    have hre : a.re ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ha.2.1.1], by linarith [ha.2.1.2]⟩
    have hp' : ContDiffAt ℝ ∞ (P.path i) a.re := hsm.contDiffAt (isOpen_Ioo.mem_nhds hre)
    have hφa : ContDiffAt ℝ ∞ φ a :=
      (contDiffAt_const.add (hp'.comp a Complex.reCLM.contDiff.contDiffAt)).add
        (((Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffAt).mul contDiffAt_const)
    have hda : HasFDerivAt φ (fderiv ℝ φ a) a := (hφa.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨A, hA⟩ := hgood a ha
    exact g.contDiffAt_symm (f₀' := A) hx (hda.congr_fderiv hA.symm) hφa
  · intro hd
    have h1 : DifferentiableAt ℝ Φ.symm (Φ (w + P.path i t)) :=
      (hΦ _ hzc).2.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ g.symm (Φ.symm (Φ (w + P.path i t))) := by
      rw [Φ.symm_apply_apply]; exact hsm'.differentiableAt (by simp)
    have h3 : fderiv ℝ (fun y => (g.symm (Φ.symm y)).im) (Φ (w + P.path i t)) =
        Complex.imCLM.comp ((e.symm : ℂ →L[ℝ] ℂ).comp
          (fderiv ℝ Φ.symm (Φ (w + P.path i t)))) := by
      rw [show (fun y => (g.symm (Φ.symm y)).im) = Complex.imCLM ∘ (g.symm ∘ Φ.symm) from rfl,
        fderiv_comp _ Complex.imCLM.differentiableAt (h2.comp _ h1),
        fderiv_comp _ h2 h1, Φ.symm_apply_apply, hfd, ContinuousLinearMap.fderiv]
    rw [h3] at hd
    -- the differentials of the two inverses undo that of the homeomorphism
    have h4 := fderiv_comp (w + P.path i t) h1 ((hΦ _ hzc).1.differentiableAt (by simp))
    rw [show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, fderiv_id] at h4
    have h5 := congrArg (fun T : ℂ →L[ℝ] ℝ =>
      T (fderiv ℝ Φ (w + P.path i t) (e Complex.I))) hd
    have h6 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (e Complex.I)) h4
    simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq] at h5 h6
    simp [← h6] at h5
  · ext y
    constructor
    · rintro ⟨⟨x, hxb, rfl⟩, hy⟩
      obtain ⟨x', ⟨⟨-, hxN⟩, -⟩, hxe⟩ := hy
      obtain rfl := Φ.injective hxe
      obtain ⟨s, hs, rfl⟩ := hN _ hxN hxb
      refine ⟨?_, mem_image_of_mem _ ⟨⟨?_, hxN⟩, ?_⟩⟩
      rotate_left
      · exact (show g (s : ℂ) = w + P.path i s by show φ (s : ℂ) = _; simp [φ]) ▸ g.map_source hs
      · rintro ⟨q, hq⟩
        have hl : P.path i s ∈ lattice := by
          simpa using sub_mem (hq ▸ corner_mem_lattice q : w + P.path i s ∈ lattice) hw
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := by simpa using hs.2.1
        exact P.path_notMem_lattice i hs01 hl
      · show (g.symm (Φ.symm (Φ _))).im = 0
        rw [Φ.symm_apply_apply, ← show g (s : ℂ) = w + P.path i s by show φ (s : ℂ) = _; simp [φ],
          g.left_inv hs]
        simp
    · rintro ⟨h0, x, hx, rfl⟩
      simp only [mem_ofPred_eq, Φ.symm_apply_apply] at h0
      refine ⟨mem_image_of_mem _ ?_, mem_image_of_mem _ hx⟩
      set a := g.symm x
      have ha : a ∈ g.source := g.map_target hx.1.1
      have hxa : g a = x := g.right_inv hx.1.1
      have hre : a.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha.2.1
      refine hsub ⟨a.re, hre, ?_⟩
      rw [← hxa]
      show _ = φ a
      simp [φ, h0]

/-- **The map of the cells.**  A germ near the graph carries the one pair to the other, commutes
with the lattice and extends to a diffeomorphism of the insides of the cells. -/
theorem HasFrame.exists_cellMap (h : P.HasFrame K) (h' : P'.HasFrame K) :
    ∃ (W : Set ℂ) (F G : ℂ → ℂ), IsOpen W ∧ P.graph ⊆ W ∧
      (∀ z ∈ W, ∀ v ∈ lattice, z + v ∈ W ∧ F (z + v) = F z + v) ∧
      (∀ z ∈ W, ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F (P.path i t) = P'.path i t) ∧
      (∀ᶠ z in 𝓝 0, F z = z) ∧
      ContinuousOn G (cell P.boundary) ∧ BijOn G (inside P.boundary) (inside P'.boundary) ∧
      (∀ z ∈ inside P.boundary, ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z)) ∧
      ∀ᶠ z in 𝓝ˢ P.boundary, G z = F z := by
  obtain ⟨W, F, hW, hgW, hper, hFs, hFp, hF0⟩ := exists_germ (h.eventuallyEq h')
  obtain ⟨Φ, hΦc, hΦs, hΦr⟩ := K.exists_smoothing
  have hFe : ∀ i, ∀ w ∈ lattice, ∀ t ∈ Icc (0 : ℝ) 1,
      F (w + P.path i t) = w + P'.path i t := fun i w hw t ht => by
    have hm : P.path i t ∈ W := hgW (P.edge_subset_graph i (zero_mem _) ⟨t, ht, zero_add _⟩)
    rw [add_comm, (hper _ hm w hw).2, hFp i t ht, add_comm]
  have hFc : ∀ q, ∀ᶠ z in 𝓝 (corner q), F z = z := fun q => by
    have hWc : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ W :=
      hW.mem_nhds (hgW (P.edge_subset_graph 0 (zero_mem _) (P.left_mem_edge 0 0)))
    have ht : Tendsto (fun z => z - corner q) (𝓝 (corner q)) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [ht.eventually (hF0.and hWc)] with z hz
    have := (hper _ hz.2 _ (corner_mem_lattice q)).2
    rwa [sub_add_cancel, hz.1, sub_add_cancel] at this
  have hJ : ∀ Q : LoopPair, Q.HasFrame K → (∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧
      range γ = Φ '' Q.boundary) ∧ ∀ p ∈ Φ '' Q.boundary,
        PlaneCurve.IsCurveAt (Φ '' Q.boundary) p := fun Q hQ => by
    obtain ⟨γ, hγ, hγi, hγr⟩ := Q.isJordanCurve_boundary
    refine ⟨⟨Φ ∘ γ, Φ.continuous.comp hγ, Φ.injective.comp hγi, by rw [range_comp, hγr]⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzl : z ∈ lattice
    · obtain ⟨q, rfl⟩ : z ∈ range corner := by
        rw [range_corner]; exact Q.mem_corners_of_mem_boundary hz hzl
      rw [hΦc]
      exact hΦr q _ (hQ.eventually_mem_boundary_iff q)
    · exact exists_defining Q hz hzl hΦs
  obtain ⟨⟨γ, hγ, hγi, hγr⟩, hcur⟩ := hJ P h
  obtain ⟨⟨γ', hγ', hγi', hγr'⟩, hcur'⟩ := hJ P' h'
  -- the domain of the smoothed germ
  let W₁ : Set ℂ := (W ∩ F ⁻¹' (range corner)ᶜ ∩ (range corner)ᶜ) ∪
    ⋃ q, interior {z | F z = z} ∩ W ∩ {z | z = corner q ∨ z ∉ range corner}
  have hW₁ : IsOpen W₁ := by
    have hFcont : ContinuousOn F W := fun z hz => (hFs z hz).1.continuousAt.continuousWithinAt
    refine ((hFcont.isOpen_inter_preimage hW (finite_range corner).isClosed.isOpen_compl).inter
      (finite_range corner).isClosed.isOpen_compl).union (isOpen_iUnion fun q => ?_)
    refine (isOpen_interior.inter hW).inter ?_
    rw [show {z | z = corner q ∨ z ∉ range corner} = (range corner \ {corner q})ᶜ by
      ext z; simp only [mem_compl_iff, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq]; tauto]
    exact ((finite_range corner).subset sdiff_subset).isClosed.isOpen_compl
  let F₁ : ℂ → ℂ := fun y => Φ (F (Φ.symm y))
  have hbW₁ : P.boundary ⊆ W₁ := fun z hz => by
    by_cases hzl : z ∈ lattice
    · obtain ⟨q, rfl⟩ : z ∈ range corner := by
        rw [range_corner]; exact P.mem_corners_of_mem_boundary hz hzl
      exact Or.inr (mem_iUnion.2 ⟨q, ⟨mem_interior_iff_mem_nhds.2 (hFc q),
        hgW (P.boundary_subset_graph hz)⟩, Or.inl rfl⟩)
    · refine Or.inl ⟨⟨hgW (P.boundary_subset_graph hz), ?_⟩,
        fun ⟨q, hq⟩ => hzl (hq ▸ corner_mem_lattice q)⟩
      obtain ⟨i, w, hw, -, t, ht, rfl⟩ := mem_boundary_iff.1 hz
      rintro ⟨q, hq⟩
      rw [hFe i w hw t ht] at hq
      have hl : P'.path i t ∈ lattice := by
        simpa using sub_mem (hq ▸ corner_mem_lattice q : w + P'.path i t ∈ lattice) hw
      rcases P'.eq_zero_or_one_of_mem_lattice ht hl with rfl | rfl
      · exact hzl (by simpa [P.start] using hw)
      · exact hzl (by simpa [P.finish] using add_mem hw (step_mem_lattice i))
  have hF₁ : ∀ y ∈ Φ '' W₁, ContDiffAt ℝ ∞ F₁ y ∧ Injective (fderiv ℝ F₁ y) := by
    rintro _ ⟨z, hz, rfl⟩
    have hid : ∀ x, F =ᶠ[𝓝 x] id → ContDiffAt ℝ ∞ F₁ (Φ x) ∧ Injective (fderiv ℝ F₁ (Φ x)) :=
      fun x hx => by
        have he : F₁ =ᶠ[𝓝 (Φ x)] id := by
          filter_upwards [(Φ.symm.continuous.tendsto' _ _ (Φ.symm_apply_apply x)).eventually hx]
            with y hy
          simp only [F₁, hy, id_eq, Φ.apply_symm_apply]
        rw [he.fderiv_eq, fderiv_id]
        exact ⟨contDiffAt_id.congr_of_eventuallyEq he, injective_id⟩
    rcases hz with ⟨⟨hzW, hFz⟩, hzc⟩ | hz
    swap
    · obtain ⟨q, ⟨hzi, -⟩, -⟩ := mem_iUnion.1 hz
      exact hid z (mem_interior_iff_mem_nhds.1 hzi)
    obtain ⟨h1, h1'⟩ := hFs z hzW
    obtain ⟨h2, h3⟩ := hΦs z hzc
    obtain ⟨h4, h5⟩ := hΦs (F z) hFz
    have h13 : ContDiffAt ℝ ∞ (F ∘ Φ.symm) (Φ z) :=
      ContDiffAt.comp (g := F) (Φ z) (by rw [Φ.symm_apply_apply]; exact h1) h3
    have h413 : ContDiffAt ℝ ∞ F₁ (Φ z) :=
      ContDiffAt.comp (g := Φ) (f := F ∘ Φ.symm) (Φ z)
        (by simpa [comp_apply, Φ.symm_apply_apply] using h4) h13
    refine ⟨h413, ?_⟩
    rw [show F₁ = Φ ∘ (F ∘ Φ.symm) from rfl,
      fderiv_comp (Φ z) (by simpa [comp_apply] using h4.differentiableAt (by simp))
        (h13.differentiableAt (by simp)),
      fderiv_comp (Φ z) (by rw [Φ.symm_apply_apply]; exact h1.differentiableAt (by simp))
        (h3.differentiableAt (by simp))]
    simp only [comp_apply, Φ.symm_apply_apply, ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_of_smooth Φ ⟨h4, h5⟩).1.comp
      (h1'.comp (injective_fderiv_of_smooth Φ ⟨h2, h3⟩).2)
  have hFinj : InjOn F P.boundary := by
    intro z hz z' hz' e
    obtain ⟨i, w, hw, -, t, ht, rfl⟩ := mem_boundary_iff.1 hz
    obtain ⟨j, v, hv, -, s, hs, rfl⟩ := mem_boundary_iff.1 hz'
    rw [hFe i w hw t ht, hFe j v hv s hs] at e
    rcases P'.eq_of_sub_mem ht hs (by
        rw [show P'.path i t - P'.path j s = v - w by linear_combination e]
        exact sub_mem hv hw) with ⟨hl, hl'⟩ | ⟨rfl, rfl⟩
    · have hend : ∀ (l : Fin 2) (r : ℝ), r ∈ Icc (0 : ℝ) 1 → P'.path l r ∈ lattice →
          P.path l r = P'.path l r := fun l r hr hrl => by
        rcases P'.eq_zero_or_one_of_mem_lattice hr hrl with rfl | rfl
        · rw [P.start, P'.start]
        · rw [P.finish, P'.finish]
      show w + P.path i t = v + P.path j s
      rw [hend i t ht hl, hend j s hs hl', e]
    · rw [add_left_injective _ e]
  have hFimg : F '' P.boundary = P'.boundary := by
    have he : ∀ (i : Fin 2) (w : ℂ), w ∈ lattice → F '' P.edge i w = P'.edge i w := fun i w hw => by
      rw [edge, edge, image_image]
      exact image_congr fun t ht => hFe i w hw t ht
    simp only [boundary, image_union, he 0 0 (zero_mem _), he 1 1 one_mem_lattice,
      he 1 0 (zero_mem _), he 0 _ I_mem_lattice]
  have hF₁img : F₁ '' range γ = range γ' := by
    rw [hγr, hγr', image_image, ← hFimg, image_image]
    exact image_congr fun z _ => by simp [F₁]
  obtain ⟨G₁, hG₁c, hG₁b, hG₁s, hG₁F⟩ := exists_disc_extension hγ hγi hγ' hγi'
    (by rw [hγr]; exact hcur) (by rw [hγr']; exact hcur') (Φ.isOpenMap _ hW₁)
    (by rw [hγr]; exact image_mono hbW₁) hF₁
    (by
      rw [hγr]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
      simp only [F₁, Φ.symm_apply_apply] at e
      rw [hFinj ha hb (Φ.injective e)])
    hF₁img (z₀ := Φ 0)
    (by rw [hγr]; exact mem_image_of_mem _ (Or.inl (Or.inl (P.left_mem_edge 0 0))))
    (by
      have hout : ∀ (S : Set ℂ) z, z ∈ outside S → Φ z ∈ outside (Φ '' S) := fun S z hz => by
        have h1 : Φ z ∉ Φ '' S := fun hm => hz.1 (Φ.injective.mem_set_image.1 hm)
        refine (inside_union_outside _).ge h1 |>.resolve_left fun hm => ?_
        rw [inside_image, Φ.injective.mem_set_image] at hm
        exact disjoint_left.1 (disjoint_inside_outside S) hm hz
      rw [hγr, hγr']
      refine (Φ.continuous.tendsto 0).frequently
        (((h.frequently_mem_outside h').and_eventually hF0).mono ?_)
      rintro z ⟨⟨h1, h2⟩, h3⟩
      exact ⟨hout _ z h1, by simpa [F₁, h3] using hout _ z h2⟩)
  rw [hγr, hγr', cell_image, inside_image, inside_image] at *
  refine ⟨W, F, fun z => Φ.symm (G₁ (Φ z)), hW, hgW, hper, hFs, hFp, hF0, ?_,
    ⟨fun z hz => ?_, fun a ha b hb e => ?_, fun y hy => ?_⟩, fun z hz => ?_, ?_⟩
  · exact Φ.symm.continuous.comp_continuousOn (hG₁c.comp Φ.continuous.continuousOn
      fun z hz => mem_image_of_mem _ hz)
  · obtain ⟨x, hx, hxe⟩ := hG₁b.mapsTo (mem_image_of_mem Φ hz)
    show Φ.symm (G₁ (Φ z)) ∈ _
    rw [← hxe, Φ.symm_apply_apply]
    exact hx
  · exact Φ.injective (hG₁b.injOn (mem_image_of_mem Φ ha) (mem_image_of_mem Φ hb)
      (Φ.symm.injective e))
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hG₁b.surjOn (mem_image_of_mem Φ hy)
    exact ⟨x, hx, by show Φ.symm (G₁ (Φ x)) = y; rw [hxe, Φ.symm_apply_apply]⟩
  · have hcor : ∀ {Q : LoopPair} {x : ℂ}, x ∈ inside Q.boundary → x ∉ range corner :=
      fun {Q x} hx ⟨q, hq⟩ => disjoint_left.1 Q.disjoint_inside_graph hx (by
        rw [← hq]
        have := Q.add_mem_graph (Q.edge_subset_graph 0 (zero_mem _) (Q.left_mem_edge 0 0))
          (corner_mem_lattice q)
        simpa using this)
    obtain ⟨h1, h1'⟩ := hG₁s _ (mem_image_of_mem Φ hz)
    obtain ⟨x, hx, hxe⟩ := hG₁b.mapsTo (mem_image_of_mem Φ hz)
    obtain ⟨h2, -⟩ := hΦs z (hcor hz)
    obtain ⟨-, h3⟩ := hΦs x (hcor hx)
    rw [hxe] at h3
    have h12 : ContDiffAt ℝ ∞ (fun w => G₁ (Φ w)) z := h1.comp z h2
    refine ⟨h3.comp z h12, ?_⟩
    rw [fderiv_fun_comp z (h3.differentiableAt (by simp)) (h12.differentiableAt (by simp)),
      fderiv_fun_comp z (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.coe_comp]
    refine (hxe ▸ (injective_fderiv_of_smooth Φ (hΦs x (hcor hx))).2).comp
      (h1'.comp (injective_fderiv_of_smooth Φ (hΦs z (hcor hz))).1)
  · refine eventually_nhdsSet_iff_forall.2 fun z hz => ?_
    filter_upwards [(Φ.continuous.tendsto z).eventually
      (eventually_nhdsSet_iff_forall.1 hG₁F _ (mem_image_of_mem Φ hz))] with y hy
    rw [hy]
    simp [F₁]

end FloerTheory.BorderedUniqueness.Baer.LoopPair

end
