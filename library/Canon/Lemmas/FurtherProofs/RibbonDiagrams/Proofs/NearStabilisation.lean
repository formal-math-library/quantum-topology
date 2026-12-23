/-
Stabilisations next to the basepoint and the moves which keep the genus.
-/
import Canon.Lemmas.FloerAnalysis.INV.PointsJoined
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.LevelDiagrams
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.JoinedModelSystems
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.NearModels

/-!
# Stabilisations next to the basepoint

A diagram with one basepoint has one stabilisation in the region of the basepoint up to
diffeomorphism, and stabilisations there of level diagrams are level: the disc of the connected sum
is chosen off the isotopies and handleslides.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsNearStabilisation`: a stabilisation in the region of a
  basepoint.

## Main results

* `FurtherProofs.RibbonDiagrams.IsNearStabilisation.areLevel`: stabilisations of level diagrams
  are level.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab

/-- The diagram `D'` is a stabilisation of `D` at a point of the region of a basepoint. -/
def IsNearStabilisation (D D' : PointedDiagram) : Prop :=
  ∃ (p : D.Surface) (f : OpenPartialHomeomorph D.Surface D'.Surface) (m : Fin D.k),
    D.IsStabilisationMap D' p f ∧ f '' range D.w = range D'.w ∧
      p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)

variable {D D' D₁ D₁' : PointedDiagram}

/-- The number of basepoints does not change. -/
theorem k_eq_of_image {f : D.Surface → D'.Surface} (hf : InjOn f (range D.w))
    (hw : f '' range D.w = range D'.w) : D.k = D'.k := by
  have h := congrArg Set.ncard hw
  rw [hf.ncard_image, Set.ncard_range_of_injective D.w_injective,
    Set.ncard_range_of_injective D'.w_injective] at h
  simpa using h

/-- A stabilisation has as many basepoints. -/
theorem IsNearStabilisation.k_eq (h : IsNearStabilisation D D') : D.k = D'.k := by
  obtain ⟨p, f, m, ⟨a, b, x, hp, -, hs, -⟩, hw, -⟩ := h
  exact k_eq_of_image (f.injOn.mono fun y hy => hs ▸ fun h => hp (.inr (h ▸ hy))) hw

/-- The model in a disc in the region of a basepoint. -/
theorem isNearStabilisation_modelDiagram {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {m : Fin D.k}
    (hm : c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    IsNearStabilisation D (modelDiagram D c hc hdis) := by
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram D c hc hdis
  refine ⟨c.point 0, f, m, hf, ?_, hm⟩
  show f '' range D.w = range (oldMap c ∘ D.w)
  rw [range_comp]
  exact EqOn.image_eq fun x hx => hold fun h => disjoint_left.1 hdis h (.inr hx)

/-- A coordinate disc next to the basepoint, off the circles, the basepoints and a closed set which
misses the basepoints. -/
theorem exists_nearCoordinates (D : PointedDiagram) (m : Fin D.k) {T : Set D.Surface}
    (hT : IsClosed T) (hTw : Disjoint T (range D.w)) :
    ∃ c : BoundaryCoordinates D.Surface 1, (c.coord 0).target = ball 0 4 ∧
      Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) ∧
      Disjoint (c.coord 0).source T ∧ c.point 0 ∈
        connectedComponentIn ((⋃ j, range (D.lower j) ∪ range (D.upper j)) ∪ T)ᶜ (D.w m) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U : Set D.Surface := ⋃ j, range (D.lower j) ∪ range (D.upper j) with hU
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun j =>
    (D.isClosed_circles j).1.union (D.isClosed_circles j).2
  have hUw : D.w m ∉ U := fun h => D.w_notMem m (iUnion_union_distrib _ _ ▸ h)
  have hopen : IsOpen (connectedComponentIn (U ∪ T)ᶜ (D.w m)) :=
    (hUc.union hT).isOpen_compl.connectedComponentIn
  have hmem : D.w m ∈ connectedComponentIn (U ∪ T)ᶜ (D.w m) := mem_connectedComponentIn
    fun h => h.elim hUw fun h => disjoint_left.1 hTw h ⟨m, rfl⟩
  have : ∀ p : D.Surface, Filter.NeBot (𝓝[≠] p) := fun p => INV.neBot_punctured p
  obtain ⟨p, hp, -, hpw⟩ := (dense_univ.sdiff_finite (finite_range D.w)).inter_open_nonempty _ hopen
    ⟨_, hmem⟩
  obtain ⟨c, hcp, hct, hcR⟩ := exists_coordinates (hopen.sdiff (finite_range D.w).isClosed)
    ⟨hp, hpw⟩
  have hoff : ∀ z ∈ (c.coord 0).source, z ∉ U ∪ T := fun z hz =>
    connectedComponentIn_subset _ _ (hcR hz).1
  refine ⟨c, hct, disjoint_left.2 fun z hz h => h.elim
      (fun h => hoff z hz (.inl (hU ▸ iUnion_union_distrib _ _ ▸ h))) (hcR hz).2,
    disjoint_left.2 fun z hz h => hoff z hz (.inr h), hcp.symm ▸ hp⟩

/-- **Stabilisations in the region of the basepoint are level.** -/
theorem IsNearStabilisation.areLevel_of_same (hk : D.k = 1) (h : IsNearStabilisation D D₁)
    (h' : IsNearStabilisation D D₁') : AreLevel D₁ D₁' := by
  have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have key : ∀ {E : PointedDiagram}, IsNearStabilisation D E →
      ∀ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4) hdis
        (m : Fin D.k), c.point 0 ∈
          connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) →
        AreLevel (modelDiagram D c hc hdis) E := by
    intro E hE c hc hdis m hm
    have hkE := hE.k_eq.symm.trans hk
    obtain ⟨p, f, m', hf, hw, hp⟩ := hE
    obtain rfl := hs.elim m m'
    obtain ⟨Φ, hΦ, -⟩ := exists_isPointedDiffeomorphism_modelDiagram (hc := hc) (hdis := hdis)
      hf hw m hp hm
    exact areLevel_of_isPointedDiffeomorphism hk hkE hΦ
  obtain ⟨c, hc, hdis, -, hm⟩ := exists_nearCoordinates D (⟨0, by omega⟩ : Fin D.k)
    isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm
  exact (key h c hc hdis _ hm).symm.trans (key h' c hc hdis _ hm)

/-- The circles of a diagram cover the image of those of a diffeomorphic one. -/
theorem iUnion_range_eq_image {X Y : Type*} {φ : X → Y} {n n' : ℕ} {γ' : Fin n' → Circle → X}
    {γ : Fin n → Circle → Y} (h : range (fun i => range (φ ∘ γ' i)) = range (range ∘ γ)) :
    ⋃ i, range (γ i) = φ '' ⋃ i, range (γ' i) := by
  rw [image_iUnion, ← sUnion_range fun i => range (γ i)]
  simp only [← range_comp]
  rw [← sUnion_range fun i => range (φ ∘ γ' i), h]
  rfl

/-- A map which forms the connected sum forms it on a diffeomorphic diagram as well. -/
theorem isStabilisationMap_trans {φ : D'.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hφ : D'.IsPointedDiffeomorphism D φ) {p : D.Surface}
    {f : OpenPartialHomeomorph D.Surface D₁.Surface} (h : D.IsStabilisationMap D₁ p f) :
    D'.IsStabilisationMap D₁ (φ.symm p) (φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ f) := by
  obtain ⟨ho, hl, hu, hw⟩ := hφ
  obtain ⟨a, b, x, hp, hx, hs, ht, hf, hf', hor, hfl, hfu⟩ := h
  have hins : ∀ {n n' : ℕ} {γ' : Fin n' → Circle → D'.Surface} {γ : Fin n → Circle → D.Surface},
      range (fun i => range (φ ∘ γ' i)) = range (range ∘ γ) →
      (range fun i => range (f ∘ γ i)) = range fun i => range ((f ∘ φ) ∘ γ' i) := by
    intro n n' γ' γ h
    have := congrArg (fun A => image f '' A) h.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp only [comp_apply, ← range_comp]; rfl)
  refine ⟨a, b, x, fun h => hp ?_, hx, ?_, ?_, ?_, ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [iUnion_range_eq_image hl, iUnion_range_eq_image hu, ← hw, ← image_union, ← image_union]
    exact ⟨_, h, φ.apply_symm_apply p⟩
  · ext y
    simp only [OpenPartialHomeomorph.trans_source, hs, mem_inter_iff, mem_preimage,
      mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h e => h.2 (e ▸ φ.apply_symm_apply p), fun h => ⟨mem_univ _,
      fun e => h (φ.injective (e.trans (φ.apply_symm_apply p).symm))⟩⟩
  · simp [ht]
  · exact hf.comp φ.contMDiff.contMDiffOn fun x hx => hx.2
  · exact φ.symm.contMDiff.comp_contMDiffOn (hf'.mono inter_subset_left)
  · exact BP.det_mfderiv_comp_pos (f := φ) (g := f) (φ.mdifferentiable (by simp) y)
      ((hf.contMDiffAt (f.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp))
      (ho _ trivial) (hor _ hy.2)
  · rw [hfl, hins hl]
    rfl
  · rw [hfu, hins hu]
    rfl

/-- The region of a basepoint is carried to that of a basepoint by every diffeomorphism of
diagrams. -/
theorem exists_symm_mem_component {φ : D'.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hφ : D'.IsPointedDiffeomorphism D φ) {p : D.Surface} {m : Fin D.k}
    (hm : p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    ∃ m', φ.symm p ∈
      connectedComponentIn (⋃ j, range (D'.lower j) ∪ range (D'.upper j))ᶜ (D'.w m') := by
  obtain ⟨-, hl, hu, hw⟩ := hφ
  obtain ⟨_, ⟨m', rfl⟩, hm'⟩ := hw.ge (mem_range_self m)
  have hset : (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ =
      φ '' (⋃ j, range (D'.lower j) ∪ range (D'.upper j))ᶜ := by
    rw [image_compl_eq (f := φ) φ.bijective, iUnion_union_distrib, iUnion_union_distrib,
      image_union, iUnion_range_eq_image hl, iUnion_range_eq_image hu]
  have hw' : D'.w m' ∈ (⋃ j, range (D'.lower j) ∪ range (D'.upper j))ᶜ := fun h =>
    D'.w_notMem m' (iUnion_union_distrib _ _ ▸ h)
  have := φ.toHomeomorph.image_connectedComponentIn hw'
  rw [Diffeomorph.coe_toHomeomorph] at this
  rw [hset, ← hm', ← this] at hm
  obtain ⟨y, hy, rfl⟩ := hm
  exact ⟨m', by rwa [φ.symm_apply_apply]⟩

/-- Stabilisations of a diagram are stabilisations of the diffeomorphic ones. -/
theorem IsNearStabilisation.of_isPointedDiffeomorphism
    {φ : D'.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hφ : D'.IsPointedDiffeomorphism D φ)
    (h : IsNearStabilisation D D₁) : IsNearStabilisation D' D₁ := by
  obtain ⟨p, f, m, hf, hfw, hm⟩ := h
  obtain ⟨m', hm'⟩ := exists_symm_mem_component hφ hm
  refine ⟨φ.symm p, _, m', isStabilisationMap_trans hφ hf, ?_, hm'⟩
  rw [← hfw, ← hφ.2.2.2, image_image]
  rfl

/-- The circles of `D` carried to the surface of `D'`. -/
def carriedDiagram (hk : D.k = 1) (hk' : D'.k = 1) (hd : D.d = D'.d)
    (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hw : φ '' range D.w = range D'.w) :
    PointedDiagram :=
  ofSystems hk' hd subset_rfl (isSystem_lower_map hk φ hw) (isSystem_upper_map hk φ hw)
    (crosses_comp φ (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse)

/-- The diagram `D'` with another name for the index of its circles. -/
def renamedDiagram (hk' : D'.k = 1) {n : ℕ} (hd : n = D'.d) : PointedDiagram :=
  ofSystems hk' hd subset_rfl (isSystem_lower_cast hk' hd) (isSystem_upper_cast hk' hd)
    fun _ _ => D'.transverse _ _

/-- The diagram on the other surface is diffeomorphic to the old one. -/
theorem isPointedDiffeomorphism_carriedDiagram (hk : D.k = 1) (hk' : D'.k = 1) (hd : D.d = D'.d)
    {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (hφ : IsOrientationPreservingOn φ univ)
    (hw : φ '' range D.w = range D'.w) :
    (carriedDiagram hk hk' hd φ hw).IsPointedDiffeomorphism D φ.symm :=
  isPointedDiffeomorphism_symm (D := D) (D' := carriedDiagram hk hk' hd φ hw) ⟨hφ, rfl, rfl, hw⟩

/-- The diagram with another name for the index is diffeomorphic to the old one. -/
theorem isPointedDiffeomorphism_renamedDiagram (hk' : D'.k = 1) {n : ℕ} (hd : n = D'.d) :
    (renamedDiagram hk' hd).IsPointedDiffeomorphism D'
      (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞) :=
  ⟨isOrientationPreservingOn_refl D',
    (finCongr hd).surjective.range_comp fun j => range (D'.lower j),
    (finCongr hd).surjective.range_comp fun j => range (D'.upper j), image_id _⟩

/-- Two diagrams on one surface have a common coordinate disc in the regions of the basepoint, off
a closed set which misses the basepoints. -/
theorem exists_common_coordinates (hk : D.k = 1) (hk' : D'.k = 1) (hd : D.d = D'.d)
    {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (hw : φ '' range D.w = range D'.w)
    {T : Set D'.Surface} (hT : IsClosed T) (hTw : Disjoint T (range D'.w)) :
    ∃ (c : BoundaryCoordinates D'.Surface 1) (m : Fin D'.k), (c.coord 0).target = ball 0 4 ∧
      Disjoint (c.coord 0).source (Manifold3.circleSet (carriedDiagram hk hk' hd φ hw).lower ∪
        Manifold3.circleSet (carriedDiagram hk hk' hd φ hw).upper ∪ range D'.w) ∧
      Disjoint (c.coord 0).source (Manifold3.circleSet (renamedDiagram hk' hd).lower ∪
        Manifold3.circleSet (renamedDiagram hk' hd).upper ∪ range D'.w) ∧
      Disjoint (c.coord 0).source T ∧
      c.point 0 ∈ connectedComponentIn (⋃ j, range ((carriedDiagram hk hk' hd φ hw).lower j) ∪
        range ((carriedDiagram hk hk' hd φ hw).upper j))ᶜ (D'.w m) ∧
      c.point 0 ∈ connectedComponentIn (⋃ j, range ((renamedDiagram hk' hd).lower j) ∪
        range ((renamedDiagram hk' hd).upper j))ᶜ (D'.w m) := by
  set E : PointedDiagram := carriedDiagram hk hk' hd φ hw
  set E' : PointedDiagram := renamedDiagram hk' hd
  set C' : Set D'.Surface := ⋃ j, range (E'.lower j) ∪ range (E'.upper j) with hC'
  have hC'c : IsClosed C' := isClosed_iUnion_of_finite fun j =>
    (E'.isClosed_circles j).1.union (E'.isClosed_circles j).2
  have hC'w : Disjoint C' (range D'.w) := disjoint_right.2 fun _ ⟨m, hm⟩ h =>
    E'.w_notMem m (iUnion_union_distrib (fun j => range (E'.lower j)) _ ▸ hm ▸ h)
  obtain ⟨c, hc, hdis, hTC, hm⟩ := exists_nearCoordinates E
    (⟨0, by show 0 < D'.k; omega⟩ : Fin E.k) (hT.union hC'c) (hTw.union_left hC'w)
  obtain ⟨hcT, hcC⟩ := disjoint_union_right.1 hTC
  refine ⟨c, _, hc, hdis, ?_, hcT, connectedComponentIn_mono _
    (compl_subset_compl.2 subset_union_left) hm, connectedComponentIn_mono _
      (compl_subset_compl.2 (subset_union_right.trans subset_union_right)) hm⟩
  refine disjoint_union_right.2 ⟨hcC.mono_right ?_, hdis.mono_right subset_union_right⟩
  rw [hC', iUnion_union_distrib]
  exact subset_rfl

/-- **Two diagrams on one surface are stabilised in one disc**, off a closed set which misses the
basepoints. -/
theorem exists_common_disc (hk : D.k = 1) (hk' : D'.k = 1) (hd : D.d = D'.d)
    {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (hφ : IsOrientationPreservingOn φ univ)
    (hw : φ '' range D.w = range D'.w) (h₁ : IsNearStabilisation D D₁)
    (h₁' : IsNearStabilisation D' D₁') {T : Set D'.Surface} (hT : IsClosed T)
    (hTw : Disjoint T (range D'.w)) :
    ∃ (c : BoundaryCoordinates D'.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hE : Disjoint (c.coord 0).source (Manifold3.circleSet (carriedDiagram hk hk' hd φ hw).lower ∪
        Manifold3.circleSet (carriedDiagram hk hk' hd φ hw).upper ∪ range D'.w))
      (hE' : Disjoint (c.coord 0).source (Manifold3.circleSet (renamedDiagram hk' hd).lower ∪
        Manifold3.circleSet (renamedDiagram hk' hd).upper ∪ range D'.w)),
      Disjoint (c.coord 0).source T ∧
        AreLevel D₁ (modelDiagram (carriedDiagram hk hk' hd φ hw) c hc hE) ∧
        AreLevel (modelDiagram (renamedDiagram hk' hd) c hc hE') D₁' := by
  set E : PointedDiagram := carriedDiagram hk hk' hd φ hw
  set E' : PointedDiagram := renamedDiagram hk' hd
  obtain ⟨c, m, hc, hdis, hdis', hcT, hm, hm'⟩ := exists_common_coordinates hk hk' hd hw hT hTw
  exact ⟨c, hc, hdis, hdis', hcT,
    (h₁.of_isPointedDiffeomorphism
      (isPointedDiffeomorphism_carriedDiagram hk hk' hd hφ hw)).areLevel_of_same (D := E) hk'
        (isNearStabilisation_modelDiagram (D := E) hc hdis hm),
    (isNearStabilisation_modelDiagram (D := E') hc hdis' hm').areLevel_of_same (D := E') hk'
      (h₁'.of_isPointedDiffeomorphism (isPointedDiffeomorphism_renamedDiagram hk' hd))⟩

/-- **Stabilisations of level diagrams in the region of the basepoint are level.** -/
theorem IsNearStabilisation.areLevel (hk : D.k = 1) (h : AreLevel D D')
    (h₁ : IsNearStabilisation D D₁) (h₁' : IsNearStabilisation D' D₁') : AreLevel D₁ D₁' := by
  obtain ⟨hd, φ, hφ, hw, hl, hu⟩ := h
  have hk' : D'.k = 1 := (k_eq_of_image φ.injective.injOn hw).symm.trans hk
  obtain ⟨Tl, hTl, hTlw, hjl⟩ :=
    exists_systemsJoined_modelCircles (D := carriedDiagram hk hk' hd φ hw) hk' hl
  obtain ⟨Tu, hTu, hTuw, hju⟩ :=
    exists_systemsJoined_modelCircles (D := carriedDiagram hk hk' hd φ hw) hk' hu
  obtain ⟨c, hc, hE, hE', hT, h, h'⟩ := exists_common_disc hk hk' hd hφ hw h₁ h₁' (hTl.union hTu)
    (hTlw.union_left hTuw)
  obtain ⟨hTl', hTu'⟩ := disjoint_union_right.1 hT
  have hsw : Disjoint (c.coord 0).source (range D'.w) := hE.mono_right subset_union_right
  refine h.trans (AreLevel.trans ?_ h')
  refine ⟨rfl, Diffeomorph.refl 𝓘(ℝ, ℂ) (ModelSurface c) ∞,
    isOrientationPreservingOn_refl (modelDiagram (carriedDiagram hk hk' hd φ hw) c hc hE),
    image_id _, ?_, ?_⟩
  · have := hjl c hc (disjoint_union_right.2 ⟨hTl', hsw⟩) torusLower isTorusCircle_torusLower
    rw [← range_comp] at this
    exact this
  · have := hju c hc (disjoint_union_right.2 ⟨hTu', hsw⟩) torusUpper isTorusCircle_torusUpper
    rw [← range_comp] at this
    exact this

end FurtherProofs.RibbonDiagrams

end
