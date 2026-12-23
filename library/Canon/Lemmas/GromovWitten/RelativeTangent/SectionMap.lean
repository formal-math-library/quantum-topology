/-
The relative tangent line on a section.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.Fibre

/-!
# The relative tangent line on a section

Let `σ_i` be the section of the map that forgets the last mark at the mark `i`.  The relative
tangent line of the curve on the section over `C` is the tangent line of `C` at the mark `i`, by the
derivative of the stabilisation map.  So the tangent lines at the mark `i` are the pull-back of the
relative tangent line along `σ_i`.

## Main results

* `GromovWitten.exists_tangentToRelative`: the map of the total spaces over `σ_i` is continuous.
-/

open Filter Function Metric Set Topology StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open FurtherTheory.DeligneMumford (pointSection)
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g m : ℕ} {C' : StableNodalCurve g (m + 2)} {C : StableNodalCurve g (m + 1)}
  {i₀ : C.carrier → C'.carrier} {i : Fin (m + 1)}

/-- Maps of the stabilised curves which extend to the curves follow them. -/
theorem follows_of_apply_eq {D' : ℕ → StableNodalCurve g (m + 2)}
    {D : ℕ → StableNodalCurve g (m + 1)} {j : ∀ k, (D k).carrier → (D' k).carrier}
    {h : ∀ k, C'.carrier → (D' k).carrier} {f : ∀ k, C.carrier → (D k).carrier}
    (h₀ : IsStabilisationMap C' C i₀) (hf : ∀ k x, h k (i₀ x) = j k (f k x)) :
    Follows i₀ j h f where
  mapsTo x _ V hV := ⟨_, h₀.2.1.isOpenMap.image_mem_nhds hV, .of_forall fun k => by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (hf k v).symm⟩⟩
  mapsTo_symm x _ V hV := ⟨_, h₀.2.1.continuous.continuousAt hV, .of_forall fun k y hy =>
    ⟨_, hy, hf k y⟩⟩

/-- An injective holomorphic map of a disc to a Riemann surface is an open embedding. -/
theorem isOpenEmbedding_ball_of_injective {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {P : ℂ → X} {ρ : ℝ}
    (hP : ∀ z : ℂ, ‖z‖ < ρ → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P z)
    (hinj : ∀ z w : ℂ, ‖z‖ < ρ → ‖w‖ < ρ → P z = P w → z = w) :
    IsOpenEmbedding (fun z : ball (0 : ℂ) ρ => P z) := by
  have hopen : ∀ z : ℂ, ‖z‖ < ρ → 𝓝 (P z) ≤ Filter.map P (𝓝 z) := by
    intro z hz
    obtain ⟨φ, hφa, hφ⟩ : ∃ φ : OpenPartialHomeomorph X ℂ, φ ∈ atlas ℂ X ∧ P z ∈ φ.source :=
      ⟨chartAt ℂ (P z), chart_mem_atlas ℂ (P z), mem_chart_source ℂ (P z)⟩
    have hb : ball (0 : ℂ) ρ ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
    have hsrc : ∀ᶠ w in 𝓝 z, P w ∈ φ.source :=
      (hP z hz).continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ)
    have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (φ ∘ P) w := by
      filter_upwards [hb, hsrc] with w hw hw'
      exact mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) hφa hw').comp w (hP w (mem_ball_zero_iff.1 hw)))
    have ha : AnalyticAt ℂ (φ ∘ P) z :=
      Complex.analyticAt_iff_eventually_differentiableAt.2 hd
    rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
    · have h₁ : ∀ᶠ w in 𝓝 z, w = z := by
        filter_upwards [h, hb, hsrc] with w hw hw₁ hw₂
        exact hinj _ _ (mem_ball_zero_iff.1 hw₁) hz (φ.injOn hw₂ hφ hw)
      have h₂ : ∀ᶠ w in 𝓝[≠] z, w = z := h₁.filter_mono nhdsWithin_le_nhds
      obtain ⟨w, hw, hne⟩ := (h₂.and eventually_mem_nhdsWithin).exists
      exact (hne hw).elim
    · intro s hs
      have hT' : φ.symm ⁻¹' s ∈ Filter.map (φ ∘ P) (𝓝 z) := Filter.mem_map.2 (by
        filter_upwards [Filter.mem_map.1 hs, hsrc] with w hw hw'
        change φ.symm (φ (P w)) ∈ s
        rw [φ.left_inv hw']
        exact hw)
      have hT : φ.symm ⁻¹' s ∈ 𝓝 (φ (P z)) := h hT'
      filter_upwards [(φ.continuousAt hφ).preimage_mem_nhds hT, φ.open_source.mem_nhds hφ]
        with x hx hx'
      have hx₁ : φ.symm (φ x) ∈ s := hx
      rwa [φ.left_inv hx'] at hx₁
  have hc : Continuous (fun z : ball (0 : ℂ) ρ => P z) := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := (Subtype.val : ball (0 : ℂ) ρ → ℂ)) (g := P)
      (hP z (mem_ball_zero_iff.1 z.2)).continuousAt continuousAt_subtype_val
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc (fun z w h => Subtype.ext
    (hinj _ _ (mem_ball_zero_iff.1 z.2) (mem_ball_zero_iff.1 w.2) h))
    (IsOpenMap.of_nhds_le fun z => ?_)
  have hmap : Filter.map P (Filter.map Subtype.val (𝓝 z)) = Filter.map P (𝓝 (z : ℂ)) :=
    congrArg (Filter.map P)
      ((isOpen_ball : IsOpen (ball (0 : ℂ) ρ)).isOpenEmbedding_subtypeVal.map_nhds_eq z)
  rw [Filter.map_map] at hmap
  exact (hopen z (mem_ball_zero_iff.1 z.2)).trans hmap.ge

/-- **The tangent lines at a mark are the relative tangent lines** on the section at this mark: the
derivatives of the stabilisation maps form a continuous map of the total spaces. -/
theorem exists_tangentToRelative (hg : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) :
    ∃ Φ : C((tangentBundle (g := g) i).Total, (relativeTangent (n := m + 1) hg).Total),
      ∀ {C' : StableNodalCurve g (m + 2)} {C : StableNodalCurve g (m + 1)}
        {i₀ : C.carrier → C'.carrier}, IsStabilisationMap C' C i₀ →
        i₀ (C.mark i) = verticalPoint C' → ∀ v : ℂ,
          Φ (CurveBundle.Total.mk (V := tangentBundle i) (C := C) v) =
            CurveBundle.Total.mk (C := C') (curveDeriv i₀ (C.mark i) v : ℂ) := by
  obtain ⟨B, -⟩ := exists_threePointedSphere
  choose S ι _ hS hi hl using exists_isStabilisationMap_moduliSection hg i (.mk B)
  have hv : ∀ C, ι C (C.mark i) = verticalPoint (S C) := fun C =>
    ((hS C).isTailPoint (hi C) (hl C)).verticalPoint_eq.symm
  have hmk : ∀ {C' D' : StableNodalCurve g (m + 2)} {C D : StableNodalCurve g (m + 1)}
      {i₀ : C.carrier → C'.carrier} {j₀ : D.carrier → D'.carrier}, IsStabilisationMap C' C i₀ →
      IsStabilisationMap D' D j₀ → i₀ (C.mark i) = verticalPoint C' →
      j₀ (D.mark i) = verticalPoint D' → ∀ {e : Biholomorph C.carrier D.carrier},
        IsNodalIso C D e → ∀ v : ℂ,
          CurveBundle.Total.mk (V := relativeTangent hg) (C := C') (curveDeriv i₀ (C.mark i) v : ℂ) =
            CurveBundle.Total.mk (C := D') (curveDeriv j₀ (D.mark i) (markDeriv i e v) : ℂ) :=
    fun hC hD h h' e he v => by
      rw [he.2] at h' ⊢
      exact relativeTangent_mk_eq hg hC hD he h h' v
  let G : ∀ C : StableNodalCurve g (m + 1), ℂ → (relativeTangent (n := m + 1) hg).Total :=
    fun C v => CurveBundle.Total.mk (C := S C) (curveDeriv (ι C) (C.mark i) v : ℂ)
  let Φ : (tangentBundle (g := g) i).Total → (relativeTangent (n := m + 1) hg).Total :=
    Quotient.lift (fun x => G x.1 x.2) fun x y ⟨e, he, hxy⟩ =>
      (hmk (hS _) (hS _) (hv _) (hv _) he x.2).trans (congrArg (G y.1) hxy)
  have hΦ : Continuous Φ := by
    refine CurveBundle.Total.continuous_iff.2 fun C F hN q hq => tendsto_of_seq_tendsto
      fun u hu => ?_
    replace hu := hu.mono_right nhdsWithin_le_nhds
    obtain ⟨f, hf⟩ := exists_isModelLimit hN hq.1.2 ((continuous_fst.tendsto _).comp hu)
    obtain ⟨h, hh, hhf⟩ := exists_isNearLimit_extend (hS _) (hi _) (hl _) (fun k => hS _)
      (fun k => hi _) (fun k => hl _) hf.isNearLimit
    have hv' : ∀ a, ι (F.curveFamily hN a) (familyPatch F hN i a 0) =
        verticalPoint (S (F.curveFamily hN a)) := fun a => by rw [familyPatch_zero, hv]
    -- The discs about the mark converge, if they are so small that they avoid the other special points.
    obtain ⟨ρ, hd⟩ : ∃ ρ : ℝ, IsDiscLimit f ρ (fun k => familyPatch F hN i (u k).1)
        (familyPatch F hN i q.1) := by
      have hw : ∀ a : Fin F.paramDim → ℂ, ‖(F.familyParam a).2.2 i‖ < 1 / 8 := fun a =>
        ((norm_le_pi_norm (F.familyParam a).2.2 i).trans
          ((norm_snd_le (F.familyParam a).2).trans (norm_snd_le (F.familyParam a)))).trans_lt
          (F.norm_familyParam_lt a)
      have hmd : ∀ (a : Fin F.paramDim → ℂ) (z : ℂ), ‖z‖ < 1 →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (familyPatch F hN i a) z := fun a z hz =>
        mdifferentiableAt_familyPatch (by simpa using hz)
      have hinj : ∀ (a : Fin F.paramDim → ℂ) (z z' : ℂ), ‖z‖ < 1 → ‖z'‖ < 1 →
          familyPatch F hN i a z = familyPatch F hN i a z' → z = z' := fun a z z' hz hz' h =>
        add_left_cancel (discPoint_injective (F := F) (F.norm_familyParam_lt a) (i := i) (j := i)
          (ζ := (F.familyParam a).2.2 i + z) (ζ' := (F.familyParam a).2.2 i + z')
          (by linarith [norm_add_le ((F.familyParam a).2.2 i) z, hw a])
          (by linarith [norm_add_le ((F.familyParam a).2.2 i) z', hw a]) h).2
      have hfin : (F.curveFamily hN q.1).branchSet.Finite := by
        first
          | exact Set.finite_range _
          | exact Set.toFinite _
          | exact (F.curveFamily hN q.1).finite_branchSet
          | exact (F.curveFamily hN q.1).branchSet_finite
          | exact (Set.finite_range _).union (Set.finite_range _)
          | exact Set.finite_iUnion fun _ => Set.toFinite _
          | exact (Set.finite_range (specialPoint (F.curveFamily hN q.1))).subset
              fun _ ⟨b, hb⟩ => ⟨.inl b, hb⟩
      have hnear : (((F.curveFamily hN q.1).branchSet ∪ range (F.curveFamily hN q.1).mark) \
          {familyPatch F hN i q.1 0})ᶜ ∈ 𝓝 (familyPatch F hN i q.1 0) :=
        ((hfin.union (Set.finite_range _)).subset diff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 (mem_singleton _)
      obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
        ((hmd q.1 0 (by simp)).continuousAt.preimage_mem_nhds hnear)
      obtain ⟨ρ, hρ, hρ₈, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ ρ ≤ δ :=
        ⟨min (1 / 8) δ, lt_min (by norm_num) hδ, min_le_left _ _, min_le_right _ _⟩
      have hρ₁ : ρ < 1 := by linarith
      have hdisc : ∀ a, IsDisc ρ (familyPatch F hN i a) := fun a =>
        ⟨isOpenEmbedding_ball_of_injective (P := familyPatch F hN i a)
          (fun z hz => hmd a z (hz.trans hρ₁))
          (fun z z' hz hz' => hinj a z z' (hz.trans hρ₁) (hz'.trans hρ₁)), fun z hz => by
            have hz' : ‖z‖ < ρ := by simpa using hz
            exact hmd a z (hz'.trans hρ₁)⟩
      refine ⟨ρ, hρ, .of_forall fun _ => hdisc _, hdisc _, fun z hz hzρ h => ?_,
        fun z hz hzρ V hV => ?_⟩
      · have hn : familyPatch F hN i q.1 z ∉ ((F.curveFamily hN q.1).branchSet ∪
            range (F.curveFamily hN q.1).mark) \ {familyPatch F hN i q.1 0} :=
          hδs (mem_ball_zero_iff.2 (hzρ.trans_le hρδ))
        exact hn ⟨h, fun e => hz (hinj q.1 z 0 (hzρ.trans hρ₁) (by simp) (mem_singleton_iff.1 e))⟩
      · refine ⟨familyPatch F hN i q.1 ⁻¹' V ∩ ball (0 : ℂ) (1 / 8), Filter.inter_mem
          ((hmd q.1 z (hzρ.trans hρ₁)).continuousAt.preimage_mem_nhds hV)
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hzρ.trans_le hρ₈))),
          hf.apply_mark.mono fun k hk v hv => ?_⟩
        refine ⟨familyPatch F hN i q.1 v, hv.1, ?_⟩
        have hv₈ : ‖v‖ < 1 / 8 := mem_ball_zero_iff.1 hv.2
        have hn : ‖(F.familyParam q.1).2.2 i + v‖ ≤ 1 / 4 := by
          linarith [norm_add_le ((F.familyParam q.1).2.2 i) v, hw q.1]
        have e : (F.familyParam q.1).2.2 i + v +
            ((F.familyParam (u k).1).2.2 i - (F.familyParam q.1).2.2 i) =
              (F.familyParam (u k).1).2.2 i + v := by ring
        have e' := congrArg
          (discPoint F (F.familyParam (u k).1) (F.norm_familyParam_lt (u k).1) i) e
        exact (hk i _ hn).trans e'
    have key := tendsto_relativeTangent_mk hg hh ((follows_of_apply_eq (hS _) hhf).isDiscLimit hg
      (hS _) (fun k => hS _) hd fun z _ _ h => hl _ ⟨_, h⟩) (.of_forall fun k =>
        hv' _) (hv' _) (((continuous_apply ()).tendsto _).comp ((continuous_snd.tendsto _).comp hu))
    have hG : ∀ q : (Fin F.paramDim → ℂ) × (Unit → ℂ), Φ (CurveBundle.Total.ofFrame _ F hN q) =
        CurveBundle.Total.mk (C := S (F.curveFamily hN q.1)) (q.2 () *
          curveDeriv (ι (F.curveFamily hN q.1) ∘ familyPatch F hN i q.1) 0 1 : ℂ) := fun q => by
      refine congrArg (fun v : ℂ => CurveBundle.Total.mk (V := relativeTangent hg) (C := S _) v) ?_
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one,
        curveDeriv_comp_at ((hS _).1 _) (mdifferentiableAt_familyPatch (by simp)), familyPatch_zero]
      rfl
    simp only [comp_def, hG]
    exact key
  refine ⟨⟨Φ, hΦ⟩, fun {C' C i₀} h₀ hx v => ?_⟩
  refine (hmk (hS _) h₀ (hv _) hx (isNodalIso_refl C) v).trans ?_
  exact congrArg (fun w : ℂ => CurveBundle.Total.mk (V := relativeTangent hg) (C := C')
    (curveDeriv i₀ (C.mark i) w)) (DFunLike.congr_fun (curveDeriv_id (C.mark i)) v)

/-- **The tangent lines at a mark are the pull-back** of the relative tangent lines along the
section at this mark. -/
theorem exists_map_relativeTangent (hg : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) :
    ∃ Φ : C((tangentBundle (g := g) i).Total, (relativeTangent (n := m + 1) hg).Total),
      (∀ x, (Φ x).proj = pointSection i x.proj) ∧ (∀ (a : ℂ) x, Φ (a • x) = a • Φ x) ∧
        ∀ x, (0 : ℂ) • Φ x = Φ x → (0 : ℂ) • x = x := by
  obtain ⟨Φ, hΦ⟩ := exists_tangentToRelative hg i
  obtain ⟨B, -⟩ := exists_threePointedSphere
  choose S ι hm hS hi hl using exists_isStabilisationMap_moduliSection hg i (.mk B)
  replace hΦ : ∀ C (v : ℂ), Φ (CurveBundle.Total.mk (V := tangentBundle i) (C := C) v) =
      CurveBundle.Total.mk (C := S C) (curveDeriv (ι C) (C.mark i) v : ℂ) := fun C v =>
    hΦ (hS C) ((hS C).isTailPoint (hi C) (hl C)).verticalPoint_eq.symm v
  refine ⟨Φ, fun x => ?_, fun a x => ?_, fun x hx => ?_⟩
  all_goals obtain ⟨C, v, rfl⟩ := CurveBundle.Total.exists_mk x
  · rw [hΦ C v, pointSection_eq_moduliSection i (.mk B)]
    exact hm C
  · refine (hΦ C (a * (show ℂ from v))).trans ?_
    rw [hΦ C v, ← smul_eq_mul, map_smul]
    rfl
  · rw [hΦ C v] at hx
    obtain ⟨e, he, h⟩ := CurveBundle.Total.mk_eq_mk_iff.1 hx
    -- a disc at the mark
    obtain ⟨ρ, hρ⟩ := exists_isDiscLimit_const (tendsto_const_nhds (x := C.mark i))
    have hP := hρ.isDisc_limit
    have h0 : (chartAt ℂ (C.mark i)).symm (chartAt ℂ (C.mark i) (C.mark i) + 0) = C.mark i := by
      rw [add_zero, (chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
    have hne := (hP.comp (hS C).1 (hS C).2.1).curveDeriv_ne_zero hρ.pos
    rw [curveDeriv_comp_at ((hS C).1 _) (hP.mdifferentiableAt 0 (by simpa using hρ.pos)), h0] at hne
    have hw : curveDeriv (ι C) (C.mark i) (show ℂ from v) = 0 :=
      h.symm.trans ((congrArg _ (zero_smul ℂ (_ : ℂ))).trans (map_zero _))
    have hv : (show ℂ from v) = 0 := by
      by_contra hv
      refine hne ?_
      rw [← div_mul_cancel₀ (curveDeriv _ 0 1) hv, ← smul_eq_mul, map_smul, hw, smul_zero]
    exact congrArg CurveBundle.Total.mk ((zero_smul ℂ (show ℂ from v)).trans hv.symm)

end GromovWitten
