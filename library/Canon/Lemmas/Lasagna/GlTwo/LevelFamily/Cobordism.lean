/-
The cobordism of a transversal path in a level family.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Orientation

/-!
# Path cobordisms

The levels of a family along a transversal path, between level links at its two ends, are a link
cobordism with the co-orientation, and it is unique up to isotopy.  A parametrised piece of a path
cobordism is positive exactly when its partial derivatives are a positive frame.

## Main results

* `LevelFamily.exists_pathCobordism`: existence.
* `LevelFamily.IsPathCobordism.isPositiveFrame`, `.isPositiveChart`: the two orientations agree.
* `LevelFamily.IsPathCobordism.isotopicB`: uniqueness.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}

theorem linearIndependent_of_wedge_ne_zero {ab : ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ)}
    {u w : R3 × ℝ} (h : Knot.wedge ab u w ≠ 0) (x y : ℝ) (hxy : x • u + y • w = 0) :
    x = 0 ∧ y = 0 := by
  have h1 := congrArg ab.1 hxy
  have h2 := congrArg ab.2 hxy
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at h1 h2
  constructor <;> refine (mul_eq_zero.1 ?_).resolve_right h <;> simp only [Knot.wedge]
  · linear_combination ab.2 w * h1 - ab.1 w * h2
  · linear_combination ab.1 u * h2 - ab.2 u * h1

/-- The partial derivatives of a positive parametrisation of the levels form a tangent frame. -/
theorem isTangentFrame_chart (hγ : ContDiff ℝ ∞ γ) {c : R3 × ℝ → _} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → R3 × ℝ}
    (hφ : Knot.IsPositiveChart {z | pathPoint γ z ∈ W.carrier} c V φ) {r : ℝ × ℝ} (hr : r ∈ V) :
    W.IsTangentFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) := by
  have hev : ∀ᶠ x in 𝓝 r, pathPoint γ (φ x) ∈ W.carrier := by
    filter_upwards [hφ.isOpen.mem_nhds hr] with x hx using hφ.mapsTo hx
  exact ⟨fun U g hg hU =>
    ⟨fderiv_eqn_eq_zero hγ (hφ.differentiableAt hr) hev hg hU _,
      fderiv_eqn_eq_zero hγ (hφ.differentiableAt hr) hev hg hU _⟩,
    linearIndependent_of_wedge_ne_zero (hφ.wedge_pos hr).ne'⟩

/-- Every point of the levels has a parametrisation with positive frames. -/
theorem exists_frameChart (hγ : W.IsTransversal γ) {z : R3 × ℝ} (hz : pathPoint γ z ∈ W.carrier) :
    ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → R3 × ℝ), IsOpen V ∧ ContDiffOn ℝ ∞ φ V ∧ InjOn φ V ∧
      (∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ φ '' V' = {y | pathPoint γ y ∈ W.carrier} ∩ U) ∧
      (∀ r ∈ V, W.IsTangentFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) ∧
        W.IsPositiveFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1))) ∧
      z ∈ φ '' V := by
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hz (hγ.2.2.1 z.2)
  obtain ⟨hO, hs, hzero⟩ := eqn_comp hγ.1 hg
  obtain ⟨π, hπ, hpos⟩ := exists_positive_complement _ (hγ.2.2.2 U g hg z ⟨hU, hz⟩)
  obtain ⟨Φ, hzΦ, hΦU, hΦ, hΦs, hΦb⟩ := exists_straightening_of_equation hO hs hU π hπ
  set σ := Φ.symm
  -- the derivative of the inverse coordinates
  have hσ : ∀ y ∈ Φ.target, ∀ v,
      π (fderiv ℝ σ y v) = v.1 ∧ fderiv ℝ (g ∘ pathPoint γ) (σ y) (fderiv ℝ σ y v) = v.2 := by
    intro y hy v
    have hdσ : DifferentiableAt ℝ σ y :=
      (hΦs.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (g ∘ pathPoint γ) (σ y) :=
      (hs.contDiffAt (hO.mem_nhds (hΦU (Φ.map_target hy)))).differentiableAt (by simp)
    have hev : (fun y' => (π (σ y'), (g ∘ pathPoint γ) (σ y'))) =ᶠ[𝓝 y] id := by
      filter_upwards [Φ.open_target.mem_nhds hy] with y' hy'
      rw [← hΦ _ (Φ.map_target hy')]
      exact Φ.right_inv hy'
    have hd : HasFDerivAt (fun y' => (π (σ y'), (g ∘ pathPoint γ) (σ y')))
        ((π.comp (fderiv ℝ σ y)).prod
          ((fderiv ℝ (g ∘ pathPoint γ) (σ y)).comp (fderiv ℝ σ y))) y :=
      (π.hasFDerivAt.comp y hdσ.hasFDerivAt).prodMk (hdg.hasFDerivAt.comp y hdσ.hasFDerivAt)
    have h := DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hev)) v
    simpa [Prod.ext_iff] using h
  set φ : ℝ × ℝ → R3 × ℝ := fun r => σ (r, 0)
  set P : ℝ × ℝ → ℝ := fun r => frameDet (fderiv ℝ σ (r, 0) ((1, 0), 0))
    (fderiv ℝ σ (r, 0) ((0, 1), 0)) (fderiv ℝ σ (r, 0) (0, (1, 0)))
    (fderiv ℝ σ (r, 0) (0, (0, 1)))
  set V₀ : Set (ℝ × ℝ) := {r | (r, (0 : ℝ × ℝ)) ∈ Φ.target}
  have hV₀ : IsOpen V₀ := Φ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hcont : ContinuousOn (fun r : ℝ × ℝ => fderiv ℝ σ (r, (0 : ℝ × ℝ))) V₀ :=
    (hΦs.continuousOn_fderiv_of_isOpen Φ.open_target (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr => hr
  have hP : ContinuousOn P V₀ := by
    have happ : ∀ v, ContinuousOn (fun r : ℝ × ℝ => fderiv ℝ σ (r, (0 : ℝ × ℝ)) v) V₀ :=
      fun v => hcont.clm_apply continuousOn_const
    have hc : ∀ i v, ContinuousOn (fun r : ℝ × ℝ => stCoord (fderiv ℝ σ (r, (0 : ℝ × ℝ)) v) i) V₀ := by
      intro i v
      have hi : Continuous fun p : R3 × ℝ => stCoord p i := by
        fin_cases i <;> simp [stCoord] <;> fun_prop
      exact hi.comp_continuousOn (happ v)
    simp only [P, frameDet, minor]
    fun_prop (disch := exact hc _ _)
  set V := V₀ ∩ P ⁻¹' Ioi 0
  have hV : IsOpen V := hP.isOpen_inter_preimage hV₀ isOpen_Ioi
  have hmem : ∀ r ∈ V₀, pathPoint γ (φ r) ∈ W.carrier := fun r hr => by
    refine (hzero _ (hΦU (Φ.map_target hr))).2 ?_
    have h := Φ.right_inv hr
    rw [hΦ _ (Φ.map_target hr)] at h
    exact congrArg Prod.snd h
  have hφd : ∀ r ∈ V₀, ∀ v, fderiv ℝ φ r v = fderiv ℝ σ (r, 0) (v, 0) := fun r hr v => by
    have hd : HasFDerivAt φ ((fderiv ℝ σ (r, 0)).comp (ContinuousLinearMap.inl ℝ _ _)) r :=
      ((hΦs.contDiffAt (Φ.open_target.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt.comp r
        (hasFDerivAt_prodMk_left r 0)
    rw [hd.fderiv]
    rfl
  have hφs : ContDiffOn ℝ ∞ φ V₀ :=
    hΦs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr => hr
  refine ⟨V, φ, hV, hφs.mono inter_subset_left, fun r hr r' hr' h => ?_, fun V' hV' hV'o => ?_,
    fun r hr => ?_, ?_⟩
  · have h' := congrArg Φ h
    simp only [φ, σ, Φ.right_inv hr.1, Φ.right_inv hr'.1] at h'
    exact congrArg Prod.fst h'
  · refine ⟨Φ.source ∩ Φ ⁻¹' (V' ×ˢ univ), Φ.continuousOn.isOpen_inter_preimage Φ.open_source
      (hV'o.prod isOpen_univ), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨hmem r (hV' hr).1, Φ.map_target (hV' hr).1, ?_⟩
      simp only [φ, σ, mem_preimage, Φ.right_inv (hV' hr).1]
      exact ⟨hr, trivial⟩
    · rintro y ⟨hy, hys, hyV, -⟩
      refine ⟨(Φ y).1, hyV, ?_⟩
      have h0 : (Φ y).2 = 0 := by rw [hΦ y hys]; exact (hzero _ (hΦU hys)).1 hy
      show σ ((Φ y).1, 0) = y
      rw [← h0]
      exact Φ.left_inv hys
  · have hd : DifferentiableAt ℝ φ r :=
      (hφs.contDiffAt (hV₀.mem_nhds hr.1)).differentiableAt (by simp)
    have hev : ∀ᶠ x in 𝓝 r, pathPoint γ (φ x) ∈ W.carrier := by
      filter_upwards [hV₀.mem_nhds hr.1] with x hx using hmem x hx
    have ht : W.IsTangentFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) := by
      refine ⟨fun U' g' hg' hU' => ⟨fderiv_eqn_eq_zero hγ.1 hd hev hg' hU' _,
        fderiv_eqn_eq_zero hγ.1 hd hev hg' hU' _⟩, fun x y h => ?_⟩
      have h' := congrArg π h
      simpa [hφd r hr.1, (hσ _ hr.1 _).1, Prod.ext_iff] using h'
    refine ⟨ht, isPositiveFrame_of_eqn hγ (hmem r hr.1) ht hg (hΦU (Φ.map_target hr.1))
      (hσ _ hr.1 (0, (1, 0))).2 (hσ _ hr.1 (0, (0, 1))).2 ?_⟩
    rw [hφd r hr.1, hφd r hr.1]
    exact hr.2
  · have h0 : Φ z = (π z, 0) := by rw [hΦ z hzΦ]; exact Prod.ext rfl ((hzero _ hU).1 hz)
    have hm : (π z, (0 : ℝ × ℝ)) ∈ Φ.target := h0 ▸ Φ.map_source hzΦ
    have hz' : σ (π z, 0) = z := by rw [← h0]; exact Φ.left_inv hzΦ
    refine ⟨π z, ⟨hm, ?_⟩, hz'⟩
    have h1 := fun v => hσ _ hm v
    rw [hz'] at h1
    exact hpos _ _ _ _ (h1 _).1 (h1 _).2 (h1 _).1 (h1 _).2 (h1 _).1 (h1 _).2 (h1 _).1 (h1 _).2

/-- Near a time at which the path rests the levels are the cylinder over the level link, and a
pair of forms with a positive multiple of the collar's exterior product has the co-orientation. -/
theorem collar_wedge_pos_iff (hγ : W.IsTransversal γ) {L : SpaceLink} {t : ℝ}
    (hrest : γ =ᶠ[𝓝 t] fun _ => γ t) (hL : W.IsLevelLink (γ t) L) (i : Fin L.1) (s : ℝ)
    {u w : R3 × ℝ} (ht : W.IsTangentFrame γ (L.2 i s, t) u w) :
    0 < Knot.wedge (Knot.collarCoframe (deriv (L.2 i) s)) u w ↔
      W.IsPositiveFrame γ (L.2 i s, t) u w := by
  have hd0 : deriv γ t = 0 := by rw [hrest.deriv_eq, deriv_const]
  have hmem : ∀ s', (γ t, L.2 i s') ∈ W.carrier := fun s' =>
    (Set.ext_iff.1 hL.1 (L.2 i s')).1 (mem_iUnion.2 ⟨i, s', rfl⟩)
  have hreg := hγ.isRegular hd0
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ (hmem s) (hγ.2.2.1 t)
  set v := deriv (L.2 i) s
  have hv : v ≠ 0 := L.2.deriv_ne_zero i s
  have hframe : W.IsTangentFrame γ (L.2 i s, t) (v, 0) (0, 1) := by
    refine ⟨fun U' g' hg' hU' => ⟨?_, ?_⟩, fun x y h => ?_⟩
    · have hc : DifferentiableAt ℝ (fun s' => (L.2 i s', t)) s :=
        ((L.2.contDiff i).differentiable (by simp) s).prodMk (differentiableAt_const t)
      have h := fderiv_eqn_eq_zero hγ.1 hc (Eventually.of_forall hmem) hg' hU' (1 : ℝ)
      have hd : HasDerivAt (fun s' => (L.2 i s', t)) (v, 0) s :=
        ((L.2.contDiff i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s t)
      rwa [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
    · rw [fderiv_comp_pathPoint hγ.1 hg' hU']
      simp [pathPoint, hd0]
      exact map_zero _
    · simp [Prod.ext_iff] at h
      exact ⟨h.1.resolve_right hv, h.2⟩
  obtain ⟨a, ha⟩ := hreg.2 U g hg _ ⟨hU, hmem s⟩ (1, 0)
  obtain ⟨b, hb⟩ := hreg.2 U g hg _ ⟨hU, hmem s⟩ (0, 1)
  have ha' : fderiv ℝ (g ∘ pathPoint γ) (L.2 i s, t) (a, 0) = (1, 0) := by
    rw [fderiv_comp_pathPoint hγ.1 hg (z := (L.2 i s, t)) hU]; simpa [pathPoint] using ha
  have hb' : fderiv ℝ (g ∘ pathPoint γ) (L.2 i s, t) (b, 0) = (0, 1) := by
    rw [fderiv_comp_pathPoint hγ.1 hg (z := (L.2 i s, t)) hU]; simpa [pathPoint] using hb
  have hpos : W.IsPositiveFrame γ (L.2 i s, t) (v, 0) (0, 1) := by
    refine isPositiveFrame_of_eqn hγ (hmem s) hframe hg hU ha' hb' ?_
    have h := frameDet_collar v a b 1 0 0 1
    simp at h
    rw [h]
    exact hL.2 U g hg i s hU a b ha hb
  obtain ⟨x, y, hu⟩ := exists_eq_of_mem_ker (hframe.1 U g hg hU).1 (hframe.1 U g hg hU).2
    hframe.2 ha' hb' (ht.1 U g hg hU).1
  obtain ⟨p, q, hw⟩ := exists_eq_of_mem_ker (hframe.1 U g hg hU).1 (hframe.1 U g hg hU).2
    hframe.2 ha' hb' (ht.1 U g hg hU).2
  rw [hu, hw, isPositiveFrame_combination_iff hγ (z := (L.2 i s, t)) (hmem s) hpos]
  have hvv : 0 < ‖v‖ ^ 2 := by positivity
  have hwe : Knot.wedge (Knot.collarCoframe v) (x • (v, (0 : ℝ)) + y • ((0 : R3), (1 : ℝ)))
      (p • (v, (0 : ℝ)) + q • ((0 : R3), (1 : ℝ))) = ‖v‖ ^ 2 * (x * q - y * p) := by
    simp [Knot.wedge, Knot.collarCoframe]
    ring
  rw [hwe]
  exact mul_pos_iff_of_pos_left hvv

/-- **Path cobordisms exist.** -/
theorem exists_pathCobordism (hγ : W.IsTransversal γ) {L M : SpaceLink}
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) :
    ∃ S : Knot.LinkCobordism L.2 M.2, W.IsPathCobordism γ S := by
  classical
  obtain ⟨ε₀, hε₀, hbot, htop⟩ := hγ.2.1
  set ε := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hb : ∀ t < ε, γ t = γ 0 := fun t ht => hbot t (ht.trans_le (min_le_left _ _))
  have ht : ∀ t > 1 - ε, γ t = γ 1 := fun t ht => htop t (by
    have := min_le_left ε₀ (1 / 2 : ℝ); linarith)
  set C := {z | pathPoint γ z ∈ W.carrier}
  have hCb : ∀ t < ε, ∀ x, (x, t) ∈ C ↔ x ∈ L.2.carrier := fun t h x => by
    show (γ t, x) ∈ W.carrier ↔ _
    rw [hb t h, hL.1]; rfl
  have hCt : ∀ t > 1 - ε, ∀ x, (x, t) ∈ C ↔ x ∈ M.2.carrier := fun t h x => by
    show (γ t, x) ∈ W.carrier ↔ _
    rw [ht t h, hM.1]; rfl
  set c : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ) := fun z =>
    if z.2 < ε then Knot.collarCoframe (L.2.velocityAt z.1)
    else if 1 - ε < z.2 then Knot.collarCoframe (M.2.velocityAt z.1)
    else if h : z ∈ C then (exists_forms hγ h).choose else (0, 0)
  have hc : ∀ z ∈ C, ∀ u w, W.IsTangentFrame γ z u w →
      (0 < Knot.wedge (c z) u w ↔ W.IsPositiveFrame γ z u w) := by
    rintro ⟨x, t⟩ hz u w hf
    by_cases h1 : t < ε
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hCb t h1 x).1 hz)
      simp only [c, if_pos h1, L.2.velocityAt_apply]
      refine collar_wedge_pos_iff hγ ?_ ((hb t h1).symm ▸ hL) i s hf
      filter_upwards [Iio_mem_nhds h1] with t' ht' using (hb t' ht').trans (hb t h1).symm
    by_cases h2 : 1 - ε < t
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hCt t h2 x).1 hz)
      simp only [c, if_neg h1, if_pos h2, M.2.velocityAt_apply]
      refine collar_wedge_pos_iff hγ ?_ ((ht t h2).symm ▸ hM) i s hf
      filter_upwards [Ioi_mem_nhds h2] with t' ht' using (ht t' ht').trans (ht t h2).symm
    · simp only [c, if_neg h1, if_neg h2, dif_pos hz]
      exact (exists_forms hγ hz).choose_spec u w hf
  have hchart : ∀ z ∈ C, ∃ V φ, Knot.IsPositiveChart C c V φ ∧ z ∈ φ '' V := by
    intro z hz
    obtain ⟨V, φ, h1, h2, h3, h4, h5, h6⟩ := exists_frameChart hγ hz
    refine ⟨V, φ, ⟨h1, h2, h3, h4, fun r hr => ?_⟩, h6⟩
    obtain ⟨U, -, hUeq⟩ := h4 V subset_rfl h1
    exact (hc _ (hUeq ▸ mem_image_of_mem φ hr).1 _ _ (h5 r hr).1).2 (h5 r hr).2
  have hK : IsCompact (W.carrier ∩ (γ '' Icc 0 1) ×ˢ univ) :=
    W.proper' _ (image_subset_iff.2 fun t _ => hγ.2.2.1 t)
      (isCompact_Icc.image hγ.1.continuous)
  have hset : C ∩ {z | 0 ≤ z.2 ∧ z.2 ≤ 1} =
      pathPoint γ ⁻¹' (W.carrier ∩ (γ '' Icc 0 1) ×ˢ univ) ∩ univ ×ˢ Icc 0 1 := by
    ext ⟨x, t⟩
    exact ⟨fun h => ⟨⟨h.1, ⟨t, h.2, rfl⟩, trivial⟩, trivial, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
  refine ⟨⟨C, c, hchart, ?_, ⟨ε, hε, fun t h => ⟨fun x => hCb t h x, fun i s => ?_⟩⟩,
    ⟨ε, hε, fun t h => ⟨fun x => hCt t h x, fun i s => ?_⟩⟩⟩, rfl, fun V φ hφ r hr => ?_⟩
  · rw [hset]
    refine (((hK.image continuous_snd).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      ?_ ?_)
    · exact (hK.isClosed.preimage (contDiff_pathPoint hγ.1).continuous).inter
        (isClosed_univ.prod isClosed_Icc)
    · rintro ⟨x, t⟩ ⟨hx, -, htI⟩
      exact ⟨⟨_, hx, rfl⟩, htI⟩
  · simp only [c, if_pos h, L.2.velocityAt_apply]
  · have h1 : ¬ t < ε := by
      have := min_le_right ε₀ (1 / 2 : ℝ); linarith
    simp only [c, if_neg h1, if_pos h, M.2.velocityAt_apply]
  · exact (hc _ (hφ.mapsTo hr) _ _ (isTangentFrame_chart hγ.1 hφ hr)).1 (hφ.wedge_pos hr)

variable {L M : SpaceLink} {S S' : Knot.LinkCobordism L.2 M.2}

/-- The partial derivatives of a positive parametrisation of a path cobordism form a positive
tangent frame. -/
theorem IsPathCobordism.isPositiveFrame (h : W.IsPathCobordism γ S) (hγ : W.IsTransversal γ)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ)
    {r : ℝ × ℝ} (hr : r ∈ V) :
    W.IsTangentFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) ∧
      W.IsPositiveFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) :=
  ⟨isTangentFrame_chart hγ.1 (h.1 ▸ hφ) hr, fun U g hg hU a b => h.2 V φ hφ r hr U g hg hU a b⟩

/-- A parametrisation of a piece of a path cobordism with positive frames is positive. -/
theorem IsPathCobordism.isPositiveChart (h : W.IsPathCobordism γ S) (hγ : W.IsTransversal γ)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ φ V)
    (hinj : InjOn φ V)
    (himg : ∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ φ '' V' = S.carrier ∩ U)
    (hpos : ∀ r ∈ V, W.IsPositiveFrame γ (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1))) :
    Knot.IsPositiveChart S.carrier S.coframe V φ := by
  refine ⟨hV, hs, hinj, himg, fun r hr => ?_⟩
  have hmem : ∀ x ∈ V, φ x ∈ S.carrier := fun x hx => by
    obtain ⟨U, -, hU⟩ := himg V subset_rfl hV
    exact (hU ▸ mem_image_of_mem φ hx).1
  obtain ⟨W', ξ, hξ, q, hq, hqr⟩ := S.exists_chart' (φ r) (hmem r hr)
  have hd : DifferentiableAt ℝ φ r := (hs.contDiffAt (hV.mem_nhds hr)).differentiableAt (by simp)
  have hev : ∀ᶠ x in 𝓝 r, φ x ∈ S.carrier := by
    filter_upwards [hV.mem_nhds hr] with x hx using hmem x hx
  obtain ⟨⟨x, p⟩, h1⟩ := hξ.fderiv_mem_range_of_eventually_mem hd hev hq hqr.symm (1, 0)
  obtain ⟨⟨y, q'⟩, h2⟩ := hξ.fderiv_mem_range_of_eventually_mem hd hev hq hqr.symm (0, 1)
  have e1 : fderiv ℝ φ r (1, 0) = x • fderiv ℝ ξ q (1, 0) + p • fderiv ℝ ξ q (0, 1) := by
    rw [← h1, ← Knot.continuousLinearMap_apply_prodMk]; rfl
  have e2 : fderiv ℝ φ r (0, 1) = y • fderiv ℝ ξ q (1, 0) + q' • fderiv ℝ ξ q (0, 1) := by
    rw [← h2, ← Knot.continuousLinearMap_apply_prodMk]; rfl
  have hp := (h.isPositiveFrame hγ hξ hq).2
  have hh := hpos r hr
  have hm : pathPoint γ (φ r) ∈ W.carrier := (Set.ext_iff.1 h.1 _).1 (hmem r hr)
  rw [e1, e2] at hh ⊢
  rw [hqr] at hp
  rw [isPositiveFrame_combination_iff hγ hm hp] at hh
  have hwx := hξ.wedge_pos hq
  rw [hqr] at hwx
  simp only [Knot.wedge, map_add, map_smul, smul_eq_mul] at hwx ⊢
  nlinarith [mul_pos hh hwx]

/-- **Path cobordisms of one path are isotopic.** -/
theorem IsPathCobordism.isotopicB (h : W.IsPathCobordism γ S) (h' : W.IsPathCobordism γ S')
    (hγ : W.IsTransversal γ) : S.IsotopicB S' := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun p => rfl, fun _ _ _ => rfl, ?_,
    fun V φ hφ => h'.isPositiveChart hγ hφ.isOpen hφ.contDiffOn hφ.injOn ?_
      fun r hr => (h.isPositiveFrame hγ hφ hr).2⟩
  · rw [h.1, h'.1]
    exact image_id' _
  · rw [h'.1, ← h.1]
    exact fun V' hV' ho => hφ.exists_isOpen_image hV' ho

end Lasagna.GlTwo.LevelFamily

end
