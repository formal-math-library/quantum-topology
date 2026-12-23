import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode

/-!
# Handlebodies cut along null-homotopic circles

A handlebody is modelled on the closed side below a middle surface of the three-sphere so that the
boundary surfaces correspond smoothly. Let the circles of a maximal cut system of the boundary be
null-homotopic in the handlebody. Some diffeomorphism of the middle surface takes the cores of the
saddle bands to the circles; it extends over the side, so that the handlebody, like the side, can
be cut into a ball along the circles. With both sides of a Heegaard splitting cut in this way, the
splitting is that of the node of the two systems.

## Main results

* `FurtherProofs.DInvariant.exists_sphereSide`: the model of a handlebody;
* `FurtherProofs.DInvariant.nonempty_cuttingMap_of_circles`: the cut into a ball;
* `FurtherProofs.DInvariant.exists_node_zeros_of_circles`: the node of two systems.
-/

noncomputable section

open Set Function Metric Topology Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant

section Model

variable {H : HeegaardFlow orientedSphereThree} {m : H.MiddleSurface} {g : ℕ}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : S → Y} {U F : Set Y}

/-- A handlebody with parametrised boundary is homeomorphic to the side below a middle surface of
the three-sphere, if that is a handlebody of its genus, by a homeomorphism that is smooth in the
parameters of the two surfaces. -/
theorem exists_sphereSide (hm : IsHeegaardSplitting g (closure m.lowSide) m.lowSideᶜ)
    (hU : IsHandlebody g U) (hF : Subtype.val '' manifoldBoundary 3 U = F) (hι : IsEmbedding ι)
    (hr : range ι = F) :
    ∃ (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier) (χ : closure m.lowSide ≃ₜ U),
      ∀ (x : closure m.lowSide) (p : S), m.collar (Φ p, 0) = x → (χ x : Y) = ι p := by
  obtain ⟨χ⟩ : Nonempty (closure m.lowSide ≃ₜ U) :=
    ⟨hm.isHandlebody_left.some.trans hU.some.symm⟩
  let k : m.surface.carrier → closure m.lowSide := fun q =>
    ⟨m.collar (q, 0), (Bridge.collar_mem_closure_lowSide_iff m q 0).2 le_rfl⟩
  have hk : Continuous k := (m.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  have hki : Injective k := fun q q' h =>
    congrArg Prod.fst (m.injective (congrArg Subtype.val h))
  have hkr : range k = manifoldBoundary 3 (closure m.lowSide) := by
    refine Subtype.val_injective.image_injective ?_
    rw [hm.inter_eq_boundary_left, Bridge.closure_lowSide_inter_compl, m.closure_lowSide.1,
      prod_singleton, image_image, image_univ, ← range_comp]
    rfl
  -- the change from the parameters of the boundary to the middle surface
  have hj : IsEmbedding fun q => (χ (k q) : Y) := ((by fun_prop : Continuous fun q =>
    (χ (k q) : Y)).isClosedEmbedding (Subtype.val_injective.comp
      (χ.injective.comp hki))).isEmbedding
  have hjr : (range fun q => (χ (k q) : Y)) = F := by
    rw [← hF, ← image_manifoldBoundary χ, ← hkr, ← range_comp, ← range_comp]
    rfl
  let σ : m.surface.carrier ≃ₜ F := hj.toHomeomorph.trans (Homeomorph.setCongr hjr)
  let τ : S ≃ₜ F := hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  obtain ⟨Φ, G, hG, hG0, hG1⟩ := exists_diffeomorph_areIsotopic (τ.trans σ.symm)
  -- its isotopy to a diffeomorphism, extended over the handlebody
  have hlevel : ∀ s, Bijective fun p => (G (s, p)).2 := fun s =>
    ⟨fun p q h => congrArg Prod.snd (G.injective (Prod.ext ((hG (s, p)).trans (hG (s, q)).symm) h)),
      fun q => ⟨(G.symm (s, q)).2, by
        have h : (s, (G.symm (s, q)).2) = G.symm (s, q) := Prod.ext
          (by simpa using hG (G.symm (s, q))) rfl
        simp [h]⟩⟩
  obtain ⟨r, -, hr⟩ := hU.exists_homeomorph_eq_of_isotopy hF
    (Φ := fun t x => σ (G (projIcc 0 1 zero_le_one t, τ.symm x)).2)
    (σ.continuous.comp (continuous_snd.comp (G.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (τ.symm.continuous.comp continuous_snd)))))
    (fun t => σ.bijective.comp ((hlevel _).comp τ.symm.bijective))
    (funext fun x => by simp [hG0])
  refine ⟨Φ, χ.trans r.symm, fun x p hx => ?_⟩
  obtain rfl : k (Φ p) = x := Subtype.ext hx
  have hp : ι p ∈ F := (τ p).2
  have hpU : ι p ∈ U := by
    rw [← hF] at hp
    obtain ⟨u, -, hu⟩ := hp
    exact hu ▸ u.2
  have h1 : r ⟨ι p, hpU⟩ = χ (k (Φ p)) := Subtype.ext (by
    rw [hr ⟨ι p, hpU⟩ hp, show (⟨ι p, hp⟩ : F) = τ p from rfl]
    simp only [projIcc_right, Homeomorph.symm_apply_apply]
    rw [show (1 : unitInterval) = ⟨1, _⟩ from rfl] at hG1
    rw [hG1]
    rfl)
  rw [Homeomorph.trans_apply, ← h1, r.symm_apply_apply]

end Model

/-- A loop on the points of an injective null-homotopic loop is null-homotopic. -/
private theorem nullhomotopic_of_range_subset {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {f h : C(Circle, Z)} (hf : f.Nullhomotopic) (hfi : Injective f) (hh : range h ⊆ range f) :
    h.Nullhomotopic := by
  choose κ hκ using fun z => hh (mem_range_self z)
  have hκc : Continuous κ := (f.continuous.isClosedEmbedding hfi).isEmbedding.continuous_iff.2
    (h.continuous.congr fun z => (hκ z).symm)
  rw [show h = f.comp ⟨κ, hκc⟩ from ContinuousMap.ext fun z => (hκ z).symm]
  exact hf.comp_left _

/-- A simple closed curve is a map of the circle. -/
private theorem exists_circleMap {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (γ : SimpleClosedCurve (𝓡 2) S) :
    ∃ c : C(Circle, S), (∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t) ∧
      ∀ z, c z ∈ γ.range := by
  let e := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  have he : ∀ t : ℝ, e.symm (Circle.exp (2 * Real.pi * t)) = (t : AddCircle (1 : ℝ)) := fun t =>
    e.symm_apply_eq.2 (by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one])
  refine ⟨⟨fun z => γ.periodic.lift (e.symm z),
    (continuous_coinduced_dom.2 γ.contMDiff_toFun.continuous :
      Continuous (γ.periodic.lift : AddCircle (1 : ℝ) → S)).comp e.symm.continuous⟩,
    fun t => congrArg γ.periodic.lift (he t), fun z => ?_⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm z)
  exact ⟨t, congrArg γ.periodic.lift ht⟩

variable {g : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : S → Y} {U F : Set Y}

/-- A handlebody is cut into a ball along discs on the circles of a maximal cut system of its
boundary if each of the circles is null-homotopic in it. -/
theorem nonempty_cuttingMap_of_circles (a : CutVertex g S) (hU : IsHandlebody g U)
    (hF : Subtype.val '' manifoldBoundary 3 U = F) (hι : IsEmbedding ι) (hr : range ι = F)
    (ha : ∀ i, ∃ f : C(Circle, U), f.Nullhomotopic ∧ Injective f ∧
      ι '' (a.curve i).range ⊆ range fun z => (f z : Y)) :
    Nonempty (CuttingMap U F fun i => ι '' (a.curve i).range) := by
  classical
  -- a side of the sphere with cores
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨H, hH⟩ := exists_heegaardFlow_sphere g
  have hg : (H.zeros 1).card = g := by
    have := H.card_zeros_zero
    simp only [LinearZeroFlow.genus] at hH
    omega
  obtain ⟨m⟩ := H.nonempty_middleSurface
  have := m.connectedSpace
  obtain ⟨B⟩ := m.nonempty_saddleBands
  let e : Fin g ≃ H.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hg)).symm
  obtain ⟨P⟩ := B.nonempty_cuttingMap e
  -- the handlebody is that side, and the circles are the images of the cores
  obtain ⟨Φ, χ, hχ⟩ := exists_sphereSide (m := m)
    (hg ▸ SplittingNode.isHeegaardSplitting_lowSide ⟨H, m⟩) hU hF hι hr
  obtain ⟨α, -, hα⟩ := CutVertex.exists_diffeomorph_image_eq (B.cutVertex e) (a.map Φ)
  have hα' : ∀ i, α '' (B.core (e i)).range = Φ '' (a.curve i).range := fun i =>
    (hα i).trans (a.range_map_curve Φ i)
  have hmem : ∀ q, m.collar (q, 0) ∈ closure m.lowSide := fun q =>
    (Bridge.collar_mem_closure_lowSide_iff m q 0).2 le_rfl
  have hmc : Continuous fun q => m.collar (q, 0) :=
    m.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hball : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 u.norm_coe
  obtain ⟨Ψ, δ, hδ, hs, hi, hΨ⟩ := Export.SideExtension.exists_extension m.isSideCollar
    m.isSideCollar α (B.cutVertex e)
    (fun i => by
      obtain ⟨d, hd, -, hdi, hdS, hdB⟩ :=
        (B.boundDisjointDiscsIn_lowSide e.injective).boundsDiscIn i
      obtain ⟨c, hc, hcr⟩ := exists_circleMap (B.core (e i))
      have hdm : ∀ w : closedBall (0 : ℂ) 1, d w ∈ closure m.lowSide := fun w => by
        rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h | h
        · exact subset_closure (hdB ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
        · obtain ⟨q, -, hq⟩ := hdS.subset ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
          exact hq ▸ hmem q
      let D : C(closedBall (0 : ℂ) 1, closure m.lowSide) :=
        ⟨fun w => ⟨d w, hdm w⟩, (hd.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let k : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
      refine ⟨⟨fun z => ⟨m.collar (c z, 0), hmem _⟩, (hmc.comp c.continuous).subtype_mk _⟩,
        nullhomotopic_of_range_subset (f := D.comp k)
          ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨D, fun _ => rfl⟩)
          (fun u v h => ?_) ?_, fun t => ?_⟩
      · exact Subtype.ext (hdi (sphere_subset_closedBall (hball u))
          (sphere_subset_closedBall (hball v)) (congrArg Subtype.val h))
      · rintro _ ⟨z, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hdS.superset ⟨c z, hcr z, rfl⟩
        exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩
      · exact congrArg (fun q => m.collar (q, 0)) (hc t))
    (fun i => by
      obtain ⟨f, hf, hfi, hfr⟩ := ha i
      obtain ⟨c, hc, hcr⟩ := exists_circleMap (B.core (e i))
      refine ⟨⟨fun z => ⟨m.collar (α (c z), 0), hmem _⟩,
        (hmc.comp (α.continuous.comp c.continuous)).subtype_mk _⟩,
        nullhomotopic_of_range_subset (f := (χ.symm : C(U, closure m.lowSide)).comp f)
          (hf.comp_right _) (χ.symm.injective.comp hfi) ?_, fun t => ?_⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨p, hp, hpz⟩ := (hα' i).subset ⟨c z, hcr z, rfl⟩
        obtain ⟨w, hw⟩ := hfr ⟨p, hp, rfl⟩
        refine ⟨w, χ.symm_apply_eq.2 (Subtype.ext (hw.trans (hχ _ p ?_).symm))⟩
        exact congrArg (fun q => m.collar (q, 0)) hpz
      · exact congrArg (fun q => m.collar (α q, 0)) (hc t))
  -- the cut of the side, carried to the handlebody
  have hmaps : MapsTo Ψ (closure m.lowSide) (closure m.lowSide) := mapsTo_iff_image_subset.2 hi.le
  let E : orientedSphereThree.carrier → Y := fun x =>
    if hx : x ∈ closure m.lowSide then χ ⟨Ψ x, hmaps hx⟩
    else ι (Φ.symm (Classical.arbitrary _))
  have hE : ∀ x (hx : x ∈ closure m.lowSide), E x = χ ⟨Ψ x, hmaps hx⟩ := fun x hx => dif_pos hx
  have hEc : ContinuousOn E (closure m.lowSide) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (χ.continuous.comp
      ((Ψ.contMDiffOn.continuousOn.mono hs).domRestrict.subtype_mk fun x => hmaps x.2))).congr
        fun x => (hE x.1 x.2).symm
  have hEi : InjOn E (closure m.lowSide) := fun x hx y hy h => by
    rw [hE x hx, hE y hy] at h
    exact Ψ.toPartialEquiv.injOn (hs hx) (hs hy)
      (congrArg Subtype.val (χ.injective (Subtype.ext h)))
  have hEU : E '' closure m.lowSide = U := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · rw [mem_preimage, hE x hx]
      exact Subtype.prop _
    · obtain ⟨x, hx, hxy⟩ := hi.superset (χ.symm ⟨y, hy⟩).2
      refine ⟨x, hx, (hE x hx).trans ?_⟩
      rw [show (⟨Ψ x, hmaps hx⟩ : closure m.lowSide) = χ.symm ⟨y, hy⟩ from Subtype.ext hxy,
        χ.apply_symm_apply]
  have hEq : ∀ q, E (m.collar (q, 0)) = ι (Φ.symm (α q)) := fun q =>
    (hE _ (hmem q)).trans (hχ _ _ (by
      rw [Φ.apply_symm_apply]
      exact (hΨ q 0 (by simpa using hδ)).2.symm))
  have P' := P.transport hEc hEi
  have hEF : E '' (m.collar '' univ ×ˢ {0}) = F := by
    rw [prod_singleton, image_image, image_image, image_univ, ← hr]
    simp only [hEq]
    exact (Φ.symm.surjective.comp α.surjective).range_comp ι
  have hEa : ∀ i, E '' ((fun q => m.collar (q, 0)) '' (B.core (e i)).range) =
      ι '' (a.curve i).range := fun i => by
    have h := congrArg (fun s => ι '' (Φ.symm '' s)) (hα' i)
    simp only [image_image, Φ.symm_apply_apply] at h
    rw [image_image, ← h]
    exact image_congr fun q _ => hEq q
  rw [hEU, hEF] at P'
  simp only [hEa] at P'
  exact ⟨P'⟩

/-- A circle on a side with a continuous disc is a null-homotopic loop of the side. -/
private theorem exists_loop_of_disc {Y : Type*} [TopologicalSpace Y] {U : Set Y} {α : Circle → Y}
    {D : C(closedBall (0 : ℂ) 1, U)} (hα : IsEmbedding α)
    (hD : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : Y) = α u) :
    ∃ f : C(Circle, U), f.Nullhomotopic ∧ Injective f ∧ ∀ u, (f u : Y) = α u := by
  let k : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
  have h : ∀ u, ((D.comp k) u : Y) = α u := fun u => hD _ u rfl
  exact ⟨D.comp k, (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨D, fun _ => rfl⟩,
    fun u v e => hα.injective ((h u).symm.trans ((congrArg Subtype.val e).trans (h v))), h⟩

/-- Two maximal cut systems of a Heegaard surface whose circles bound discs, embedded or not, on
the two sides are the systems of the saddles of a node, and the manifold of the node is
homeomorphic to the given one, sides and surface corresponding. -/
theorem exists_node_zeros_of_circles {g : ℕ} {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] (a b : CutVertex g S.carrier) {T : ClosedOrientedManifold 3}
    {ι : S.carrier → T.carrier} (hι : IsEmbedding ι) {U V : Set T.carrier}
    (h : Canon.IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = α u)
    (hb : ∀ i, ∃ (β : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, V)), IsEmbedding β ∧
      ι '' (b.curve i).range = range β ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = β u) :
    ∃ (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier)
      (e : Fin g ≃ N.flow.zeros 1) (e' : Fin g ≃ N.flow.reverse.zeros 1)
      (Ψ : M.carrier ≃ₜ T.carrier),
      IsOrientationPreserving S.orientation N.middle.surface.orientation φ ∧
      (∀ i, N.middle.comingFrom (e i).1 = φ '' (a.curve i).range) ∧
      (∀ i, N.middle.reverse.comingFrom (e' i).1 = φ '' (b.curve i).range) ∧
      Canon.IsHeegaardSplitting g (closure N.middle.lowSide) N.middle.lowSideᶜ ∧
      Floer.Heegaard.BoundsDiscSystem (closure N.middle.lowSide)
        (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (a.curve i).range) ∧
      Floer.Heegaard.BoundsDiscSystem N.middle.lowSideᶜ
        (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range) ∧
      (∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p) ∧ Ψ '' closure N.middle.lowSide = U ∧
      Ψ '' N.middle.lowSideᶜ = V := by
  obtain ⟨PU⟩ := nonempty_cuttingMap_of_circles a h.isHandlebody_left h.inter_eq_boundary_left hι
    hr fun i => by
      obtain ⟨α, D, hα, hαr, hD⟩ := ha i
      obtain ⟨f, hf, hfi, hfα⟩ := exists_loop_of_disc hα hD
      exact ⟨f, hf, hfi, (hαr.trans (congrArg range (funext hfα)).symm).subset⟩
  obtain ⟨PV⟩ := nonempty_cuttingMap_of_circles b h.isHandlebody_right h.inter_eq_boundary_right hι
    hr fun i => by
      obtain ⟨α, D, hα, hαr, hD⟩ := hb i
      obtain ⟨f, hf, hfi, hfα⟩ := exists_loop_of_disc hα hD
      exact ⟨f, hf, hfi, (hαr.trans (congrArg range (funext hfα)).symm).subset⟩
  obtain ⟨M, N, φ, hφ, rfl, ⟨e, he⟩, ⟨e', he'⟩⟩ := a.exists_splittingNode b
  obtain ⟨B⟩ := N.middle.nonempty_saddleBands
  obtain ⟨B'⟩ := N.middle.reverse.nonempty_saddleBands
  obtain ⟨Ψ, hΨ⟩ := N.middle.exists_homeomorph_of_cutting φ B B' e e'
    (fun i => (he i).symm.trans (B.range_core (e i)).symm)
    (fun i => (he' i).symm.trans (B'.range_core (e' i)).symm) hι h.isClosed_left h.isClosed_right
    h.union_eq_univ hr PU PV
  have hU := N.middle.boundsDiscSystem_sideBelow e
  have hV := N.middle.boundsDiscSystem_sideBelow_reverse e'
  have hh := Bridge.reverse_sideBelow_zero N.middle
  rw [neg_zero] at hh
  rw [Bridge.sideBelow_zero N.middle, hh] at hU hV
  simp only [he, he', image_image] at hU hV ⊢
  exact ⟨M, N, φ, e, e', Ψ, hφ, he, he', N.isHeegaardSplitting_lowSide, hU, hV, hΨ⟩

/-- Two maximal cut systems of a Heegaard surface whose circles bound discs, embedded or not, on
the two sides bound disc systems in a node, whose manifold is homeomorphic to the given one, sides
and surface corresponding. -/
theorem exists_node_of_circles {g : ℕ} {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] (a b : CutVertex g S.carrier) {T : ClosedOrientedManifold 3}
    {ι : S.carrier → T.carrier} (hι : IsEmbedding ι) {U V : Set T.carrier}
    (h : Canon.IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = α u)
    (hb : ∀ i, ∃ (β : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, V)), IsEmbedding β ∧
      ι '' (b.curve i).range = range β ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = β u) :
    ∃ (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier) (Ψ : M.carrier ≃ₜ T.carrier),
      IsOrientationPreserving S.orientation N.middle.surface.orientation φ ∧
      Canon.IsHeegaardSplitting g (closure N.middle.lowSide) N.middle.lowSideᶜ ∧
      Floer.Heegaard.BoundsDiscSystem (closure N.middle.lowSide)
        (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (a.curve i).range) ∧
      Floer.Heegaard.BoundsDiscSystem N.middle.lowSideᶜ
        (closure N.middle.lowSide ∩ N.middle.lowSideᶜ)
        (fun i => (fun p => N.middle.collar (φ p, 0)) '' (b.curve i).range) ∧
      (∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p) ∧ Ψ '' closure N.middle.lowSide = U ∧
      Ψ '' N.middle.lowSideᶜ = V := by
  obtain ⟨M, N, φ, -, -, Ψ, hφ, -, -, hN⟩ := exists_node_zeros_of_circles a b hι h hr ha hb
  exact ⟨M, N, φ, Ψ, hφ, hN⟩

end FurtherProofs.DInvariant

end
