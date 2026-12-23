/-
One-handles and stabilisations in disjoint discs.
-/
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.NearHandle
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.NearStabilisation

/-!
# One-handles on stabilised diagrams

A stabilisation which carries a disc along extends over the torus that a one-handle sews in there.
So the diagram of a one-handle on a stabilisation is a stabilisation of the diagram of the
one-handle, when both are made in disjoint discs of one region.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.IsOriented`: diffeomorphisms which preserve the orientation.
* `FurtherProofs.InvolutiveCobordism.carriedDisc`: a disc of the old piece in the model.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_extension_modelSurface`: maps which carry the disc
  along extend.
* `FurtherProofs.InvolutiveCobordism.exists_isStabilisationMap_oneHandleDiagram`: stabilisations
  which carry the disc along.
* `FurtherProofs.InvolutiveCobordism.exists_isNearStabilisation_oneHandleDiagram`: the two
  constructions commute.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle HeegaardFloer RibbonDiagrams

section Oriented

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The partial homeomorphism is a diffeomorphism and preserves the orientation. -/
def IsOriented (e : OpenPartialHomeomorph X Y) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
    IsOrientationPreservingOn e e.source

/-- Oriented partial diffeomorphisms compose. -/
theorem IsOriented.trans {e : OpenPartialHomeomorph X Y} {e' : OpenPartialHomeomorph Y Z}
    (h : IsOriented e) (h' : IsOriented e') : IsOriented (e ≫ₕ e') := by
  refine ⟨h'.1.comp (h.1.mono fun x hx => hx.1) fun x hx => hx.2,
    h.2.1.comp (h'.2.1.mono fun x hx => hx.1) fun x hx => hx.2, fun x hx => ?_⟩
  exact BP.det_mfderiv_comp_pos (f := e) (g := e')
    ((h.1.contMDiffAt (e.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
    ((h'.1.contMDiffAt (e'.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
    (h.2.2 x hx.1) (h'.2.2 _ hx.2)

/-- Biholomorphisms are oriented. -/
theorem isOriented_of_holomorphic {e : OpenPartialHomeomorph X Y}
    (h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) :
    IsOriented e ∧ IsOriented e.symm :=
  ⟨⟨contMDiffOn_real h.1, contMDiffOn_real h.2, fun _ hx => det_mfderiv_pos e h.1 h.2 hx⟩,
    contMDiffOn_real h.2, contMDiffOn_real h.1, fun _ hx => det_mfderiv_pos e.symm h.2 h.1 hx⟩

/-- Oriented partial diffeomorphisms which agree glue to one. -/
theorem exists_isOriented_glue {e₁ e₂ : OpenPartialHomeomorph X Y} (h₁ : IsOriented e₁)
    (h₂ : IsOriented e₂) (heq : EqOn e₁ e₂ (e₁.source ∩ e₂.source))
    (hinj : ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y → x = y) :
    ∃ f : OpenPartialHomeomorph X Y, IsOriented f ∧ f.source = e₁.source ∪ e₂.source ∧
      f.target = e₁.target ∪ e₂.target ∧ EqOn f e₁ e₁.source ∧ EqOn f e₂ e₂.source := by
  obtain ⟨f, hs, ht, hf₁, hf₂, hf₁', hf₂'⟩ := exists_glue e₁ e₂ heq hinj
  refine ⟨f, ⟨?_, ?_, ?_⟩, hs, ht, hf₁, hf₂⟩
  · rw [hs]
    exact (h₁.1.congr hf₁).union_of_isOpen (h₂.1.congr hf₂) e₁.open_source e₂.open_source
  · rw [ht]
    exact (h₁.2.1.congr hf₁').union_of_isOpen (h₂.2.1.congr hf₂') e₁.open_target e₂.open_target
  · rw [hs]
    rintro x (hx | hx)
    · rw [(Filter.eventuallyEq_of_mem (e₁.open_source.mem_nhds hx) hf₁).mfderiv_eq]
      exact h₁.2.2 x hx
    · rw [(Filter.eventuallyEq_of_mem (e₂.open_source.mem_nhds hx) hf₂).mfderiv_eq]
      exact h₂.2.2 x hx

end Oriented

section Extension

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The old piece of a set which holds the disc and the torus piece cover the model without the
rest of the old surface. -/
theorem image_union_newMap_target {c : BoundaryCoordinates X 1} {S : Set X}
    (hS : (c.coord 0).source ⊆ S) :
    oldMap c '' ((oldMap c).source ∩ S) ∪ (newMap c).target = (oldMap c '' Sᶜ)ᶜ := by
  have hn : ∀ x ∉ S, x ∈ (oldMap c).source := fun x hx => by
    rw [oldMap_source]; exact notMem_small_disc c fun h => hx (hS h)
  ext q
  refine ⟨?_, fun hq => (mem_oldMap_target_or c q).imp_left fun h => ?_⟩
  · rintro (⟨x, hx, rfl⟩ | hq) ⟨x', hx', he⟩
    · exact hx' ((oldMap c).injOn (hn x' hx') hx.1 he ▸ hx.2)
    · exact hx' (hS (mem_coord_source_of_mem_newMap_target c (hn x' hx') (he ▸ hq)))
  · exact ⟨_, ⟨(oldMap c).map_target h, by_contra fun h' => hq ⟨_, h', (oldMap c).right_inv h⟩⟩,
      (oldMap c).right_inv h⟩

/-- **An oriented map which carries a disc along extends over the connected sums there.** -/
theorem exists_extension_modelSurface {c : BoundaryCoordinates X 1} {d : BoundaryCoordinates Y 1}
    (hc : (c.coord 0).target = ball 0 4) (hd : (d.coord 0).target = ball 0 4)
    {f : OpenPartialHomeomorph X Y} (hf : IsOriented f) (hs : (c.coord 0).source ⊆ f.source)
    (hfs : f '' (c.coord 0).source = (d.coord 0).source)
    (hcd : ∀ x ∈ (c.coord 0).source, d.coord 0 (f x) = c.coord 0 x) :
    ∃ F : OpenPartialHomeomorph (ModelSurface c) (ModelSurface d), IsOriented F ∧
      F.source = (oldMap c '' f.sourceᶜ)ᶜ ∧ F.target = (oldMap d '' f.targetᶜ)ᶜ ∧
      (∀ x ∈ (oldMap c).source ∩ f.source, F (oldMap c x) = oldMap d (f x)) ∧
      ∀ y ∈ (newMap c).source, F (newMap c y) = newMap d y := by
  have hcl : closedBall (0 : ℂ) (1 / 4) ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have hmem : ∀ x ∈ f.source, f x ∈ (oldMap d).source ↔ x ∈ (oldMap c).source := fun x hx => by
    have hv' : ∀ v ∈ closedBall (0 : ℂ) (1 / 4), (c.coord 0).symm v ∈ (c.coord 0).source ∧
        f ((c.coord 0).symm v) = (d.coord 0).symm v := fun v hv => by
      have h := (c.coord 0).map_target (hc ▸ hcl hv)
      exact ⟨h, ((d.coord 0).eq_symm_apply (hfs.le ⟨_, h, rfl⟩) (hd ▸ hcl hv)).2
        ((hcd _ h).trans ((c.coord 0).right_inv (hc ▸ hcl hv)))⟩
    rw [oldMap_source, oldMap_source]
    refine not_congr ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, f.injOn (hs (hv' v hv).1) hx ?_⟩, ?_⟩
    · rw [(hv' v hv).2, he]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hv' v hv).2.symm⟩
  have hds : (d.coord 0).source ⊆ f.target :=
    hfs ▸ image_subset_iff.2 fun x hx => f.map_source (hs hx)
  set e₁ : OpenPartialHomeomorph (ModelSurface c) (ModelSurface d) :=
    (oldMap c).symm ≫ₕ f ≫ₕ oldMap d
  set e₂ : OpenPartialHomeomorph (ModelSurface c) (ModelSurface d) := (newMap c).symm ≫ₕ newMap d
  have he₁ : ∀ x ∈ (oldMap c).source, e₁ (oldMap c x) = oldMap d (f x) := fun x hx =>
    congrArg (fun x => oldMap d (f x)) ((oldMap c).left_inv hx)
  have hs₁ : e₁.source = oldMap c '' ((oldMap c).source ∩ f.source) := by
    ext q
    refine ⟨fun ⟨hq, hq', _⟩ => ⟨_, ⟨(oldMap c).map_target hq, hq'⟩, (oldMap c).right_inv hq⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨(oldMap c).map_source hx.1, ?_⟩
    change (oldMap c).symm (oldMap c x) ∈ (f ≫ₕ oldMap d).source
    rw [(oldMap c).left_inv hx.1]
    exact ⟨hx.2, (hmem x hx.2).2 hx.1⟩
  have ht₁ : e₁.target = oldMap d '' ((oldMap d).source ∩ f.target) := by
    rw [← e₁.image_source_eq_target, hs₁, image_image]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨(hmem x hx.2).2 hx.1, f.map_source hx.2⟩, (he₁ x hx.1).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hx := (hmem _ (f.map_target hy.2)).1 (by rw [f.right_inv hy.2]; exact hy.1)
      exact ⟨f.symm y, ⟨hx, f.map_target hy.2⟩,
        (he₁ _ hx).trans (congrArg (oldMap d) (f.right_inv hy.2))⟩
  have hnew : (newMap d).source = (newMap c).source := by
    rw [newMap_source c hc, newMap_source d hd]
  have hs₂ : e₂.source = (newMap c).target ∧ e₂.target = (newMap d).target :=
    ⟨inter_eq_left.2 fun q hq => hnew.ge ((newMap c).map_target hq),
      inter_eq_left.2 fun q hq => hnew.le ((newMap d).map_target hq)⟩
  obtain ⟨F, hF, hFs, hFt, h₁, h₂⟩ := exists_isOriented_glue (e₁ := e₁) (e₂ := e₂)
    ((isOriented_of_holomorphic (contMDiffOn_oldMap c)).2.trans
      (hf.trans (isOriented_of_holomorphic (contMDiffOn_oldMap d)).1))
    ((isOriented_of_holomorphic (contMDiffOn_newMap c)).2.trans
      (isOriented_of_holomorphic (contMDiffOn_newMap d)).1) (fun q hq => by
      obtain ⟨⟨x, hx, rfl⟩, hq'⟩ := hs₁ ▸ hs₂.1 ▸ hq
      obtain ⟨hxc, -, hyT, hy⟩ := coord_of_oldMap_eq_newMap c hx.1 ((newMap c).map_target hq')
        ((newMap c).right_inv hq').symm
      rw [he₁ x hx.1, oldMap_eq_newMap d ((hmem x hx.2).2 hx.1) (hfs.le ⟨x, hxc, rfl⟩), hcd x hxc,
        ← hy, (torusCoordinates.coord 0).left_inv hyT]
      rfl) fun q hq q' hq' he => by
      obtain ⟨x, hx, rfl⟩ := hs₁ ▸ hq
      have hq'' : q' ∈ (newMap c).target := hs₂.1.le hq'
      obtain ⟨hfx, -, hyT, hy⟩ := coord_of_oldMap_eq_newMap d (y := (newMap c).symm q')
        ((hmem x hx.2).2 hx.1) (hnew.ge ((newMap c).map_target hq'')) ((he₁ x hx.1).symm.trans he)
      obtain ⟨x', hx', hxx'⟩ := hfs.ge hfx
      obtain rfl := f.injOn (hs hx') hx.2 hxx'
      rw [oldMap_eq_newMap c hx.1 hx', ← hcd _ hx', ← hy, (torusCoordinates.coord 0).left_inv hyT,
        (newMap c).right_inv hq'']
  refine ⟨F, hF, ?_, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hFs, hs₁, hs₂.1, image_union_newMap_target hs]
  · rw [hFt, ht₁, hs₂.2, image_union_newMap_target hds]
  · rw [h₁ (hs₁ ▸ mem_image_of_mem _ hx)]
    exact congrArg (fun x => oldMap d (f x)) ((oldMap c).left_inv hx.1)
  · rw [h₂ (hs₂.1 ▸ (newMap c).map_source hy)]
    exact congrArg (newMap d) ((newMap c).left_inv hy)

/-- A coordinate disc of the old piece, carried to the model. -/
def carriedDisc {c c' : BoundaryCoordinates X 1} (h : (c.coord 0).source ⊆ (oldMap c').source) :
    BoundaryCoordinates (ModelSurface c') 1 where
  point _ := oldMap c' (c.point 0)
  coord _ := (oldMap c').symm ≫ₕ c.coord 0
  coord_mem _ := OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0)).comp
      ((contMDiffOn_oldMap c').2.mono fun _ hx => hx.1) fun _ hx => hx.2)
    ((contMDiffOn_oldMap c').1.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)).mono fun _ hx => hx.1)
      fun _ hx => hx.2)
  point_mem _ := ⟨(oldMap c').map_source (h (c.point_mem 0)), by
    change (oldMap c').symm (oldMap c' (c.point 0)) ∈ (c.coord 0).source
    rw [(oldMap c').left_inv (h (c.point_mem 0))]
    exact c.point_mem 0⟩
  coord_point _ := by
    change c.coord 0 ((oldMap c').symm (oldMap c' (c.point 0))) = 0
    rw [(oldMap c').left_inv (h (c.point_mem 0)), c.coord_point]
  closedBall_subset _ v hv := ⟨c.closedBall_subset 0 hv,
    h ((c.coord 0).map_target (c.closedBall_subset 0 hv))⟩
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- The carried disc has the same coordinates. -/
theorem carriedDisc_coord {c c' : BoundaryCoordinates X 1}
    (h : (c.coord 0).source ⊆ (oldMap c').source) :
    ((carriedDisc h).coord 0).target = (c.coord 0).target ∧
      ((carriedDisc h).coord 0).source = oldMap c' '' (c.coord 0).source ∧
      ∀ x ∈ (c.coord 0).source, (carriedDisc h).coord 0 (oldMap c' x) = c.coord 0 x := by
  refine ⟨inter_eq_left.2 fun v hv => h ((c.coord 0).map_target hv), ?_, fun x hx =>
    congrArg (c.coord 0) ((oldMap c').left_inv (h hx))⟩
  ext q
  refine ⟨fun hq => ⟨_, hq.2, (oldMap c').right_inv hq.1⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  refine ⟨(oldMap c').map_source (h hx), ?_⟩
  change (oldMap c').symm (oldMap c' x) ∈ (c.coord 0).source
  rwa [(oldMap c').left_inv (h hx)]

/-- Points of a region of the old surface which holds the disc lie in one region of the model. -/
theorem oldMap_mem_region {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    {A : Set X} {T : Set AngleTorus} (hA : IsClosed A) (hAs : Disjoint (c.coord 0).source A)
    (hTs : Disjoint (torusCoordinates.coord 0).source T) {x y : X} (hx : x ∉ (c.coord 0).source)
    (hy : y ∉ (c.coord 0).source) (hxy : y ∈ connectedComponentIn Aᶜ x)
    (hcx : c.point 0 ∈ connectedComponentIn Aᶜ x) :
    oldMap c y ∈ connectedComponentIn (oldMap c '' A ∪ newMap c '' T)ᶜ (oldMap c x) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hxA : x ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩
  have hold : ∀ z ∉ (c.coord 0).symm '' closedBall 0 (1 / 4), z ∈ (oldMap c).source :=
    fun z hz => by rwa [oldMap_source]
  have hAo : ∀ z ∈ A, z ∈ (oldMap c).source := fun z hz =>
    hold z (notMem_small_disc c fun h => disjoint_left.1 hAs h hz)
  have hcC : (c.coord 0).source ⊆ connectedComponentIn Aᶜ x := by
    rw [connectedComponentIn_eq hcx]
    refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0)
      fun z hz h => disjoint_left.1 hAs hz h
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  refine ((isPreconnected_sdiff_disc (c.coord 0) hc (r := 1 / 4) (by norm_num) (by norm_num)
    hA.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn hcC).image _
      ((oldMap c).continuousOn.mono fun z hz => hold z hz.2)).subset_connectedComponentIn
    ⟨x, ⟨mem_connectedComponentIn hxA, notMem_small_disc c hx⟩, rfl⟩ ?_
    ⟨y, ⟨hxy, notMem_small_disc c hy⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩ (⟨z', hz', he⟩ | h)
  · exact connectedComponentIn_subset _ _ hz.1
      ((oldMap c).injOn (hAo z' hz') (hold z hz.2) he ▸ hz')
  · exact oldMap_notMem_newMap_image c (hold z hz.2) hTs hc h

end Extension

section Diagrams

variable {D D' : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {d : BoundaryCoordinates D'.Surface 1}

/-- The sets of a family with one more circle. -/
theorem range_range_snoc {Y : Type*} {n : ℕ} (A : Fin n → Circle → Y) (x : Circle → Y) :
    range (range ∘ (Fin.snoc A x : Fin (n + 1) → Circle → Y)) =
      insert (range x) (range fun i => range (A i)) := by
  rw [range_comp, Fin.range_snoc, image_insert_eq, ← range_comp]
  rfl

/-- A map of the models carries the circles of a family to all but one circle when the map of the
old surfaces does. -/
theorem range_range_modelCircles {f : D.Surface → D'.Surface} {F : ModelSurface c → ModelSurface d}
    {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface}
    {δ : Circle → AngleTorus} {a : Fin D'.d}
    (hl : range (range ∘ γ') = insert (range (γ' a)) (range fun i => range (f ∘ γ i)))
    (hold : ∀ i t, F (oldMap c (γ i t)) = oldMap d (f (γ i t)))
    (hnew : ∀ t, F (newMap c (δ t)) = newMap d (δ t)) :
    range (range ∘ modelCircles D' d γ' δ) =
      insert (range (modelCircles D' d γ' δ (Fin.castSucc a)))
        (range fun i => range (F ∘ modelCircles D c γ δ i)) := by
  have hF : (fun i => F ∘ modelCircles D c γ δ i) =
      (Fin.snoc (fun i => oldMap d ∘ f ∘ γ i) (newMap d ∘ δ) :
        Fin (D.d + 1) → Circle → ModelSurface d) := by
    ext i t
    induction i using Fin.lastCases with
    | last => simp [modelCircles, hnew]
    | cast i => simp [modelCircles, hold]
  have h1 : (range fun i => range (F ∘ modelCircles D c γ δ i)) =
      insert (range (newMap d ∘ δ)) (range fun i => range (oldMap d ∘ f ∘ γ i)) :=
    (congrArg (fun g => range (range ∘ g)) hF).trans (range_range_snoc _ _)
  have h2 := congrArg (image (image (oldMap d))) hl
  rw [image_insert_eq] at h2
  rw [h1, modelCircles, range_range_snoc, Fin.snoc_castSucc, insert_comm]
  refine congrArg (insert _) ?_
  simp only [range_comp (oldMap d)]
  exact (range_comp (image (oldMap d)) (range ∘ γ')).trans
    (h2.trans (congrArg _ (range_comp (image (oldMap d)) _).symm))

/-- The regions of the model. -/
theorem iUnion_range_union_modelCircles (δ δ' : Circle → AngleTorus) :
    ⋃ j, range (modelCircles D c D.lower δ j) ∪ range (modelCircles D c D.upper δ' j) =
      oldMap c '' (⋃ j, range (D.lower j) ∪ range (D.upper j)) ∪
        newMap c '' (range δ ∪ range δ') := by
  rw [iUnion_union_distrib, iUnion_union_distrib, iUnion_range_modelCircles,
    iUnion_range_modelCircles, image_union, image_union, union_union_union_comm]

/-- A point of the old piece off the circles and basepoints is off those of the model. -/
theorem oldMap_notMem_modelCircles (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {δ δ' : Circle → AngleTorus} (hδ : Disjoint (torusCoordinates.coord 0).source (range δ))
    (hδ' : Disjoint (torusCoordinates.coord 0).source (range δ')) {x : D.Surface}
    (hx : x ∈ (oldMap c).source)
    (h : x ∉ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ range D.w) :
    oldMap c x ∉ (⋃ i, range (modelCircles D c D.lower δ i)) ∪
      (⋃ i, range (modelCircles D c D.upper δ' i)) ∪ range (oldMap c ∘ D.w) := by
  have key : ∀ S ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ range D.w,
      oldMap c x ∉ oldMap c '' S := fun S hS ⟨y, hy, he⟩ => h <| by
    have hys : y ∈ (oldMap c).source := by
      rw [oldMap_source]; exact notMem_small_disc c fun h => disjoint_left.1 hdis h (hS hy)
    exact (oldMap c).injOn hys hx he ▸ hS hy
  rw [iUnion_range_modelCircles, iUnion_range_modelCircles, range_comp (oldMap c)]
  rintro (((h | h) | h | h) | h)
  · exact key _ (fun _ h => .inl (.inl h)) h
  · exact oldMap_notMem_newMap_image c hx hδ hc h
  · exact key _ (fun _ h => .inl (.inr h)) h
  · exact oldMap_notMem_newMap_image c hx hδ' hc h
  · exact key _ subset_union_right h

/-- **A stabilisation which carries the disc of a one-handle along stabilises the diagram of the
one-handle.** -/
theorem exists_isStabilisationMap_oneHandleDiagram {p : D.Surface}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} (h : D.IsStabilisationMap D' p f)
    (hc : (c.coord 0).target = ball 0 4) (hd : (d.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (hdis' : Disjoint (d.coord 0).source
      (Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper ∪ range D'.w))
    (hp : p ∉ (c.coord 0).source) (hfs : f '' (c.coord 0).source = (d.coord 0).source)
    (hcd : ∀ x ∈ (c.coord 0).source, d.coord 0 (f x) = c.coord 0 x) :
    ∃ F, (oneHandleDiagram D c hc hdis).IsStabilisationMap (oneHandleDiagram D' d hd hdis')
        (oldMap c p) F ∧ ∀ x ∈ (oldMap c).source, x ≠ p → F (oldMap c x) = oldMap d (f x) := by
  obtain ⟨a, b, x, hpc, hx, hs, ht, hf, hf', hor, hl, hu⟩ := h
  obtain ⟨F, ⟨hF, hF', hFo⟩, hFs, hFt, hFold, hFnew⟩ := exists_extension_modelSurface hc hd
    ⟨hf, hf', hor⟩ (fun y hy => hs ▸ fun h => hp (h ▸ hy)) hfs hcd
  have hold : ∀ y ∉ (c.coord 0).source, y ∈ (oldMap c).source := fun y hy => by
    rw [oldMap_source]; exact notMem_small_disc c hy
  have hold' : ∀ y ∉ (d.coord 0).source, y ∈ (oldMap d).source := fun y hy => by
    rw [oldMap_source]; exact notMem_small_disc d hy
  obtain ⟨hcl, hcu, hcw⟩ := notMem_coord_source D c hdis
  obtain ⟨hdl, hdu, hdw⟩ := notMem_coord_source D' d hdis'
  have hnew : ∀ y ∈ handleCore, y ∈ (newMap c).source := handleCore_subset_source c hc
  refine ⟨F, ⟨Fin.castSucc a, Fin.castSucc b, oldMap d x, ?_, ?_, ?_, ?_, hF, hF', hFo, ?_, ?_⟩,
    fun y hy hyp => hFold y ⟨hy, hs ▸ hyp⟩⟩
  · change oldMap c p ∉ (⋃ i, range (modelCircles D c D.lower torusLower i)) ∪
      (⋃ i, range (modelCircles D c D.upper handleUpper i)) ∪ range (oldMap c ∘ D.w)
    exact oldMap_notMem_modelCircles hc hdis disjoint_torusCoord_source.1
      (disjoint_right.2 (forall_mem_range.2 handleCircle_notMem_torusCoord_source)) (hold p hp) hpc
  · change range (modelCircles D' d D'.lower torusLower _) ∩
      range (modelCircles D' d D'.upper handleUpper _) = _
    simp only [modelCircles, Fin.snoc_castSucc, range_comp (oldMap d)]
    rw [← (oldMap d).injOn.image_inter (range_subset_iff.2 fun t => hold' _ (hdl a t))
      (range_subset_iff.2 fun t => hold' _ (hdu b t)), hx, image_singleton]
    rfl
  · rw [hFs, hs, compl_compl, image_singleton]
    rfl
  · change F.target = (range (modelCircles D' d D'.lower torusLower _) ∪
      range (modelCircles D' d D'.upper handleUpper _))ᶜ
    simp only [modelCircles, Fin.snoc_castSucc, range_comp (oldMap d)]
    rw [hFt, ht, compl_compl, image_union]
  · exact range_range_modelCircles hl (fun i t => hFold _ ⟨hold _ (hcl i t),
      hs ▸ fun h => hpc (.inl (.inl (mem_iUnion.2 ⟨i, t, h⟩)))⟩)
      fun t => hFnew _ (hnew _ (torusLower_mem_core t))
  · exact range_range_modelCircles hu (fun i t => hFold _ ⟨hold _ (hcu i t),
      hs ▸ fun h => hpc (.inl (.inr (mem_iUnion.2 ⟨i, t, h⟩)))⟩)
      fun t => hFnew _ (hnew _ (handleUpper_mem_core t))

/-- **A one-handle and a stabilisation in disjoint discs commute.**  The diagram of a one-handle on
a stabilisation is a stabilisation of the diagram of the one-handle. -/
theorem exists_isNearStabilisation_oneHandleDiagram {c' : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (hc' : (c'.coord 0).target = ball 0 4)
    (hdis' : Disjoint (c'.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (hcc' : Disjoint (c.coord 0).source (c'.coord 0).source) {m : Fin D.k}
    (hm : c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hm' : c'.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    ∃ E, IsNearStabilisation (oneHandleDiagram D c hc hdis) E ∧
      IsNearHandle (modelDiagram D c' hc' hdis') E := by
  obtain ⟨f, hf, hfold⟩ := exists_isStabilisationMap_modelDiagram D c' hc' hdis'
  have hsub : (c.coord 0).source ⊆ (oldMap c').source := fun x hx => by
    rw [oldMap_source]
    exact notMem_small_disc c' (disjoint_left.1 hcc' hx)
  have hfc : ∀ x ∈ (c.coord 0).source, f x = oldMap c' x := fun x hx =>
    hfold (disjoint_left.1 hcc' hx)
  obtain ⟨d, hdp, hd, hds, hdv⟩ : ∃ d : BoundaryCoordinates (modelDiagram D c' hc' hdis').Surface 1,
      d.point 0 = oldMap c' (c.point 0) ∧ (d.coord 0).target = ball 0 4 ∧
      f '' (c.coord 0).source = (d.coord 0).source ∧
        ∀ x ∈ (c.coord 0).source, d.coord 0 (f x) = c.coord 0 x := by
    obtain ⟨hd, hds, hdv⟩ := carriedDisc_coord hsub
    exact ⟨carriedDisc hsub, rfl, hd.trans hc, (image_congr hfc).trans hds.symm,
      fun x hx => (congrArg _ (hfc x hx)).trans (hdv x hx)⟩
  have hdisE : Disjoint (d.coord 0).source
      (Manifold3.circleSet (modelDiagram D c' hc' hdis').lower ∪
        Manifold3.circleSet (modelDiagram D c' hc' hdis').upper ∪
          range (modelDiagram D c' hc' hdis').w) := by
    rw [← hds, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    rw [hfc x hx]
    exact oldMap_notMem_modelCircles hc' hdis' disjoint_torusCoord_source.1
      disjoint_torusCoord_source.2 (hsub hx) (disjoint_left.1 hdis hx)
  obtain ⟨F, hF, hFold⟩ := exists_isStabilisationMap_oneHandleDiagram hf hc hd hdis hdisE
    (fun h => disjoint_left.1 hcc' h (c'.point_mem 0)) hds hdv
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  obtain ⟨-, -, hw'⟩ := notMem_coord_source D c' hdis'
  have hA : IsClosed (⋃ j, range (D.lower j) ∪ range (D.upper j)) :=
    isClosed_iUnion_of_finite fun j => (D.isClosed_circles j).1.union (D.isClosed_circles j).2
  have hAd : ∀ {U : Set D.Surface}, Disjoint U
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) →
        Disjoint U (⋃ j, range (D.lower j) ∪ range (D.upper j)) := fun h =>
    h.mono_right (iUnion_union_distrib _ _ ▸ subset_union_left)
  refine ⟨oneHandleDiagram (modelDiagram D c' hc' hdis') d hd hdisE,
    ⟨_, F, m, hF, ?_, ?_⟩, ⟨_, _, _, m, ?_, AreLevel.refl _⟩⟩
  · change F '' range (oldMap c ∘ D.w) = range (oldMap d ∘ oldMap c' ∘ D.w)
    rw [← range_comp]
    refine congrArg range (funext fun i => (hFold _ ?_ fun h => hw' i ?_).trans
      (congrArg (oldMap d) (hfold (hw' i))))
    · rw [oldMap_source]; exact notMem_small_disc c (hw i)
    · exact h ▸ c'.point_mem 0
  · change _ ∈ connectedComponentIn (⋃ j, range (modelCircles D c D.lower torusLower j) ∪
      range (modelCircles D c D.upper handleUpper j))ᶜ (oldMap c (D.w m))
    rw [iUnion_range_union_modelCircles]
    exact oldMap_mem_region hc hA (hAd hdis) (disjoint_union_right.2 ⟨disjoint_torusCoord_source.1,
      disjoint_right.2 (forall_mem_range.2 handleCircle_notMem_torusCoord_source)⟩) (hw m)
      (fun h => disjoint_left.1 hcc' h (c'.point_mem 0)) hm' hm
  · change d.point 0 ∈ connectedComponentIn (⋃ j, range (modelCircles D c' D.lower torusLower j) ∪
      range (modelCircles D c' D.upper torusUpper j))ᶜ (oldMap c' (D.w m))
    rw [hdp, iUnion_range_union_modelCircles]
    exact oldMap_mem_region hc' hA (hAd hdis') (disjoint_union_right.2 disjoint_torusCoord_source)
      (hw' m) (disjoint_left.1 hcc' (c.point_mem 0)) hm hm'

end Diagrams

end FurtherProofs.InvolutiveCobordism
