/-
Moves of systems of circles on the connected sum of a surface with a torus.
-/
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.ModelSystems

/-!
# Joined systems on the model of a stabilised surface

Isotopies and handleslides of a system of circles off a coordinate disc stay such on the connected
sum with a torus, the circle of the torus standing still.  So joined systems stay joined when the
disc is chosen off the closed track of the moves.

## Main results

* `FurtherProofs.RibbonDiagrams.isSmoothCircleIsotopy_modelCircles`: isotopies.
* `FurtherProofs.RibbonDiagrams.isSmoothHandleslide_modelCircles`: handleslides.
* `FurtherProofs.RibbonDiagrams.exists_systemsJoined_modelCircles`: joined systems stay joined.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab
open HeegaardFloer (AngleTorus velocity)

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {δ : Circle → AngleTorus}
  {γ γ' : Fin D.d → Circle → D.Surface}

/-- An isotopy off a coordinate disc and marked points is one on the connected sum, the new circle
standing still. -/
theorem isSmoothCircleIsotopy_modelCircles (hc : (c.coord 0).target = ball 0 4)
    (hδ : IsTorusCircle δ) {W : Set D.Surface} (hW : Disjoint W (c.coord 0).source)
    (h : IsSmoothCircleIsotopy (W ∪ (c.coord 0).source) γ γ') :
    IsSmoothCircleIsotopy (oldMap c '' W) (modelCircles D c γ δ) (modelCircles D c γ' δ) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  let s : ℝ → ℝ := Real.smoothTransition
  have hs : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsrc : ∀ {x}, x ∉ (c.coord 0).source → x ∈ (oldMap c).source := fun hx => by
    rw [oldMap_source]
    exact notMem_small_disc c hx
  have hFs : ∀ t i u, F i (s t, u) ∈ (oldMap c).source := fun t i u =>
    hsrc fun hx => disjoint_left.1 ((ht _ (hs t)).1 i).2 ⟨u, rfl⟩ (.inr hx)
  have hlast : ∀ β : Fin D.d → Circle → D.Surface,
      modelCircles D c β δ (Fin.last _) = newMap c ∘ δ := fun β => by simp [modelCircles]
  have hcast : ∀ (β : Fin D.d → Circle → D.Surface) i,
      modelCircles D c β δ i.castSucc = oldMap c ∘ β i := fun β i => by simp [modelCircles]
  have hemb : ∀ t, ∀ i : Fin (D.d + 1), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (modelCircles D c (fun a u => F a (s t, u)) δ i) := fun t =>
    isSmoothEmbedding_modelCircles hc (hFs t) (fun i => ((ht _ (hs t)).1 i).1) hδ.notMem
      hδ.injective hδ.contMDiff hδ.velocity_ne_zero
  have hr : ∀ β : Fin D.d → Circle → D.Surface, range (range ∘ modelCircles D c β δ) =
      insert (range (newMap c ∘ δ)) (image (oldMap c) '' range (range ∘ β)) := fun β => by
    rw [modelCircles, Fin.comp_snoc, Fin.range_snoc, ← range_comp]
    exact congrArg (insert _) (congrArg range (funext fun i => range_comp _ _))
  have hend : ∀ (t : ℝ) (β : Fin D.d → Circle → D.Surface),
      (range fun i => range fun u => F i (s t, u)) = range (range ∘ β) →
      range (range ∘ modelCircles D c (fun a u => F a (s t, u)) δ) =
        range (range ∘ modelCircles D c β δ) := fun t β hβ => by
    rw [hr, hr, ← hβ]
    rfl
  refine ⟨fun i p => modelCircles D c (fun a u => F a (s p.1, u)) δ i p.2, fun i => ?_,
    hend 0 γ (by simpa [s] using h0), hend 1 γ' (by simpa [s] using h1), fun t _ =>
      ⟨fun i => ⟨hemb t i, disjoint_left.2 ?_⟩,
        disjoint_modelCircles hc (hFs t) (ht _ (hs t)).2 hδ.notMem⟩⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · have h := (hemb 0 (Fin.last _)).contMDiff
      simp only [hlast] at h ⊢
      exact h.comp contMDiff_snd
    · simp only [hcast]
      exact (contMDiffOn_real (contMDiffOn_oldMap c).1).comp_contMDiff
        ((hF i).comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)) fun p => hFs p.1 i p.2
  · rintro _ ⟨u, rfl⟩ ⟨x, hx, he⟩
    have hxs := hsrc (disjoint_left.1 hW hx)
    revert he
    refine Fin.lastCases (fun he => ?_) (fun i he => ?_) i
    · exact oldMap_notMem_newMap_image c hxs (disjoint_right.2 (forall_mem_range.2 hδ.notMem)) hc
        ⟨δ u, ⟨u, rfl⟩, (he.trans (congrFun (hlast _) u)).symm⟩
    · obtain rfl := (oldMap c).injOn hxs (hFs t i u) (he.trans (congrFun (hcast _ i) u))
      exact disjoint_left.1 ((ht _ (hs t)).1 i).2 ⟨u, rfl⟩ (.inl hx)

/-- A handleslide off a coordinate disc and marked points is one on the connected sum, the new
circle standing still. -/
theorem isSmoothHandleslide_modelCircles (hc : (c.coord 0).target = ball 0 4)
    (hδ : IsTorusCircle δ) {W : Set D.Surface} (hW : Disjoint W (c.coord 0).source)
    (hγ : ∀ i t, γ i t ∉ (c.coord 0).source)
    (h : IsSmoothHandleslide (W ∪ (c.coord 0).source) γ γ') :
    IsSmoothHandleslide (oldMap c '' W) (modelCircles D c γ δ) (modelCircles D c γ' δ) := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hdis, hbd⟩ := h
  have hlast : ∀ β : Fin D.d → Circle → D.Surface,
      modelCircles D c β δ (Fin.last _) = newMap c ∘ δ := fun β => by simp [modelCircles]
  have hcast : ∀ (β : Fin D.d → Circle → D.Surface) i,
      modelCircles D c β δ i.castSucc = oldMap c ∘ β i := fun β i => by simp [modelCircles]
  have hδT : Disjoint (torusCoordinates.coord 0).source (range δ) :=
    disjoint_right.2 (forall_mem_range.2 hδ.notMem)
  have hsrc : ∀ {x}, x ∉ (c.coord 0).source → x ∈ (oldMap c).source := fun hx => by
    rw [oldMap_source]
    exact notMem_small_disc c hx
  have hPs : ∀ ζ ∈ Manifold3.discWithHoles 2, P ζ ∉ (c.coord 0).source := fun ζ hζ h =>
    disjoint_left.1 hav ⟨ζ, hζ, rfl⟩ (.inr h)
  have hPsrc : ∀ ζ ∈ Manifold3.discWithHoles 2, P ζ ∈ (oldMap c).source := fun ζ hζ =>
    hsrc (hPs ζ hζ)
  have hUo : IsOpen (U ∩ P ⁻¹' (oldMap c).source) :=
    hP.continuousOn.isOpen_inter_preimage hU (oldMap c).open_source
  have hmd : (oldMap c).MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨(contMDiffOn_real (contMDiffOn_oldMap c).1).mdifferentiableOn (by simp),
      (contMDiffOn_real (contMDiffOn_oldMap c).2).mdifferentiableOn (by simp)⟩
  let σ' : Fin (D.d + 1) ≃ Fin (D.d + 1) :=
    finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm)
  have hσ : ∀ l : Fin D.d, σ' l.castSucc = (σ l).castSucc := fun l => by simp [σ']
  have hσ' : σ' (Fin.last _) = Fin.last _ := by simp [σ']
  refine ⟨σ', i.castSucc, j.castSucc, fun e => hij (Fin.castSucc_injective _ e), ?_,
    U ∩ P ⁻¹' (oldMap c).source, oldMap c ∘ P, hUo, fun ζ hζ => ⟨hsub hζ, hPsrc ζ hζ⟩,
    fun ζ hζ ζ' hζ' he => hinj hζ.1 hζ'.1 ((oldMap c).injOn hζ.2 hζ'.2 he),
    (contMDiffOn_real (contMDiffOn_oldMap c).1).comp (hP.mono inter_subset_left) fun ζ hζ => hζ.2,
    fun ζ hζ => ?_, ?_, ?_, ?_⟩
  · refine Fin.lastCases (fun _ => by rw [hσ', hlast, hlast]) fun l hlj => ?_
    rw [hσ, hcast, hcast, range_comp, range_comp, hl l fun e => hlj (congrArg Fin.castSucc e)]
  · rw [mfderiv_comp ζ (hmd.mdifferentiableAt hζ.2)
      ((hP.contMDiffAt (hU.mem_nhds hζ.1)).mdifferentiableAt (by simp))]
    exact (hmd.mfderiv_injective hζ.2).comp (hd ζ hζ.1)
  · rw [image_comp]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ ⟨x, hx, he⟩
    refine disjoint_left.1 hav ⟨ζ, hζ, rfl⟩ (.inl ?_)
    rwa [← (oldMap c).injOn (hsrc (disjoint_left.1 hW hx)) (hPsrc ζ hζ) he]
  · refine Fin.lastCases (fun _ _ => ?_) fun l hli hlj => ?_
    · rw [hlast, image_comp, range_comp]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ h
      exact oldMap_notMem_newMap_image c (hPsrc ζ hζ) hδT hc h
    · rw [hcast, image_comp, range_comp]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, he⟩
      exact disjoint_left.1 (hdis l (fun e => hli (congrArg Fin.castSucc e))
        fun e => hlj (congrArg Fin.castSucc e)) ⟨ζ, hζ, rfl⟩
          ⟨t, (oldMap c).injOn (hsrc (hγ l t)) (hPsrc ζ hζ) he⟩
  · have := congrArg (image (image (oldMap c))) hbd
    simp only [image_insert_eq, image_singleton, ← image_comp, ← range_comp] at this
    rw [hσ, hcast, hcast, hcast]
    exact this

/-- **Joined systems stay joined on the connected sum**, when the disc lies off the closed track of
the moves and off the basepoints. -/
theorem exists_systemsJoined_modelCircles (hk : D.k = 1) (h : SystemsJoined (range D.w) γ γ') :
    ∃ T : Set D.Surface, IsClosed T ∧ Disjoint T (range D.w) ∧
      ∀ (c : BoundaryCoordinates D.Surface 1), (c.coord 0).target = ball 0 4 →
        Disjoint (c.coord 0).source (T ∪ range D.w) → ∀ δ, IsTorusCircle δ →
          SystemsJoined (oldMap c '' range D.w) (modelCircles D c γ δ) (modelCircles D c γ' δ) := by
  induction h with
  | refl => exact ⟨∅, isClosed_empty, empty_disjoint _, fun c _ _ δ _ => .refl _ _⟩
  | @tail β β' _ hs ih =>
    obtain ⟨T, hT, hTw, ih⟩ := ih
    obtain ⟨hβ, hβ', hs⟩ := hs
    have hcl : IsClosed ((⋃ i, range (β i)) ∪ ⋃ i, range (β' i)) :=
      (isClosed_iUnion_range hβ).union (isClosed_iUnion_range hβ')
    have hcw : Disjoint ((⋃ i, range (β i)) ∪ ⋃ i, range (β' i)) (range D.w) :=
      (disjoint_iUnion_left.2 hβ.disjoint_avoid).union_left
        (disjoint_iUnion_left.2 hβ'.disjoint_avoid)
    obtain ⟨T', hT', hTw', hstep⟩ : ∃ T' : Set D.Surface, IsClosed T' ∧ Disjoint T' (range D.w) ∧
        ∀ avoid', Disjoint avoid' T' →
          IsSmoothCircleIsotopy avoid' β β' ∨ IsSmoothHandleslide avoid' β β' := by
      rcases hs with hs | hs
      · obtain ⟨F, hF, h0, h1, ht⟩ := hs
        refine ⟨⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle)),
          isClosed_iUnion_of_finite fun i =>
            ((isCompact_Icc.prod isCompact_univ).image (hF i).continuous).isClosed,
          disjoint_iUnion_left.2 fun i => disjoint_left.2 ?_, fun a ha => .inl
            ⟨F, hF, h0, h1, fun t h => ⟨fun i => ⟨((ht t h).1 i).1, disjoint_left.2 ?_⟩,
              (ht t h).2⟩⟩⟩
        · rintro _ ⟨⟨t, u⟩, ⟨h, -⟩, rfl⟩ hx
          exact disjoint_left.1 ((ht t h).1 i).2 ⟨u, rfl⟩ hx
        · rintro _ ⟨u, rfl⟩ hx
          exact disjoint_left.1 ha hx (mem_iUnion.2 ⟨i, (t, u), ⟨h, mem_univ _⟩, rfl⟩)
      · obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hdis, hbd⟩ := hs
        have hK : IsCompact (Manifold3.discWithHoles 2) := by
          apply Manifold3.isCompact_discWithHoles
        exact ⟨P '' Manifold3.discWithHoles 2,
          (hK.image_of_continuousOn (hP.continuousOn.mono hsub)).isClosed, hav, fun a ha => .inr
            ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, ha.symm, hdis, hbd⟩⟩
    refine ⟨T ∪ T' ∪ ((⋃ i, range (β i)) ∪ ⋃ i, range (β' i)), (hT.union hT').union hcl,
      (hTw.union_left hTw').union_left hcw, fun c hc hdis δ hδ => ?_⟩
    obtain ⟨hdis, hw⟩ := disjoint_union_right.1 hdis
    obtain ⟨hdis, hβs⟩ := disjoint_union_right.1 hdis
    obtain ⟨hcT, hcT'⟩ := disjoint_union_right.1 hdis
    obtain ⟨hcβ, hcβ'⟩ := disjoint_union_right.1 hβs
    refine (ih c hc (disjoint_union_right.2 ⟨hcT, hw⟩) δ hδ).tail
      ⟨isSystem_modelCircles hk hc hδ hw.symm (isSystem_union hβ hcβ),
        isSystem_modelCircles hk hc hδ hw.symm (isSystem_union hβ' hcβ'), ?_⟩
    rcases hstep _ (hTw'.symm.union_left hcT') with hs | hs
    · exact .inl (isSmoothCircleIsotopy_modelCircles hc hδ hw.symm hs)
    · exact .inr (isSmoothHandleslide_modelCircles hc hδ hw.symm (fun i t ht =>
        disjoint_left.1 hcβ ht (mem_iUnion.2 ⟨i, t, rfl⟩)) hs)

end FurtherProofs.RibbonDiagrams

end
