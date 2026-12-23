/-
Lemmas only: a Heegaard diagram with a cell code is smoothed to a pointed diagram with this code.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.SystemDiagram
import Canon.Lemmas.FloerAnalysis.SURG.CodePullback
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.FurtherProofs.Proofs.CutVertexOfCircles

/-!
# Pointed diagrams with a given code

The circles of a topological Heegaard diagram with a cell code cross as the axes of charts.  The
diagram is, up to a homeomorphism of its surface, a smooth diagram of the same oriented manifold:
the smoothed circles are two smooth cut systems, and the manifold of their node is homeomorphic,
hence diffeomorphic, to the given one.  With a complex structure on the surface it is an admissible
pointed diagram with the same code.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_pointedDiagram_of_isCellCode`: the pointed diagram.
-/

open Set Function Filter Topology Metric HeegaardFloer
open Canon Canon.Floer.Heegaard FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Diag (IsSmoothDiagram level exists_generic_complexStructure)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The complement of finitely many circles on a surface in space is preconnected when the
complement of their images is. -/
private theorem isPreconnected_compl_of_image {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {n : ℕ} {A : Fin n → Circle → S} {a : Fin n → Circle → Y}
    (hA : ∀ i u, (A i u : Y) = a i u) (h : IsPreconnected (S \ ⋃ i, range (a i))) :
    IsPreconnected (⋃ i, range (A i))ᶜ := by
  have himg : (Subtype.val : S → Y) '' (⋃ i, range (A i))ᶜ = S \ ⋃ i, range (a i) := by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, image_iUnion]
    refine congrArg (S \ ·) (iUnion_congr fun i => ?_)
    rw [← range_comp]
    exact congrArg range (funext (hA i))
  exact IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 (himg ▸ h)

/-- A homeomorphism carries two circle systems crossing in a chart to two crossing in a chart. -/
private theorem exists_chart_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) {S A B : Set M} {p : M} {c : OpenPartialHomeomorph S ℂ}
    (hc : Manifold3.IsCrossingChart S A B p c) {T : Set N} (hT : T = e '' S) (q : T)
    (hq : (q : N) = e p) :
    ∃ c' : OpenPartialHomeomorph T ℂ, q ∈ c'.source ∧ c' q = 0 ∧
      ∀ z ∈ c'.source, ((z : N) ∈ e '' A ↔ (c' z).im = 0) ∧
        ((z : N) ∈ e '' B ↔ (c' z).re = 0) := by
  subst hT
  obtain ⟨htgt, hp, hax⟩ := hc
  let θ : S ≃ₜ (e '' S : Set N) := e.image S
  have h0 : (0 : ℂ) ∈ c.target := htgt ▸ mem_ball_self one_pos
  have hθ : θ.symm q = c.symm 0 := by
    rw [θ.symm_apply_eq]
    exact Subtype.ext (hq.trans (congrArg e hp.symm))
  refine ⟨θ.symm.toOpenPartialHomeomorph.trans c, ?_, ?_, fun z hz => ?_⟩
  · simpa [hθ] using c.map_target h0
  · simp [hθ, c.right_inv h0]
  · simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply] at hz
    have hmem := hax _ (htgt ▸ c.map_source hz)
    rw [c.left_inv hz] at hmem
    have hz' : (z : N) = e (θ.symm z : S) := congrArg Subtype.val (θ.apply_symm_apply z).symm
    simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
      comp_apply, hz', e.injective.mem_set_image]
    exact hmem

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Smoothing of a Heegaard diagram.**  A topological Heegaard diagram of a closed connected
oriented manifold whose circles cross as the axes of charts, with a point `w` off them, is carried
by an embedding `ι` of a smooth surface onto the Heegaard surface from a smooth diagram of the
same oriented manifold with one basepoint. -/
theorem exists_isSmoothDiagram (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    {H₁ H₂ : Set M} {a b : Fin g → Circle → M} {w : M}
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcross : ∀ p ∈ (⋃ i, range (a i)) ∩ ⋃ i, range (b i), ∃ c : OpenPartialHomeomorph
      (H₁ ∩ H₂ : Set M) ℂ, Manifold3.IsCrossingChart (H₁ ∩ H₂) (⋃ i, range (a i))
        (⋃ i, range (b i)) p c)
    (hw : w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i))) :
    ∃ (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (K₁ K₂ : Set M)
      (a' b' : Fin (g + 1 - 1) → Circle → X) (w' : X) (ι : X → M),
      IsSmoothDiagram o g 1 oX C K₁ K₂ a' b' ![w'] ∧ IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
        (∀ i : Fin g, range (ι ∘ a' i) = range (a i)) ∧
        (∀ i : Fin g, range (ι ∘ b' i) = range (b i)) ∧ ι w' = w := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  -- the diagram in the small model and its surface
  let e : M ≃ₜ N.carrier := Φ.toHomeomorph.symm
  have h' := h.image e
  let T : Set N.carrier := e '' H₁ ∩ e '' H₂
  have hT : T = e '' (H₁ ∩ H₂) := (image_inter e.injective).symm
  obtain ⟨eS⟩ := h'.isHeegaardSplitting.nonempty_homeomorph_inter
  have hS : Canon.IsSurfaceOfType g 0 T :=
    (Manifold3.isOfType_frontier_handlebody g).isSurfaceOfType.of_homeomorph eS.symm
  have := hS.compactSpace
  have := hS.connectedSpace
  let A : Fin g → Circle → T := fun i u => ⟨e (a i u), h'.lower_subset i (mem_range_self u)⟩
  let B : Fin g → Circle → T := fun i u => ⟨e (b i u), h'.upper_subset i (mem_range_self u)⟩
  have hAe : ∀ i, IsEmbedding (A i) := fun i =>
    (h'.lower_isEmbedding i).codRestrict T fun u => h'.lower_subset i (mem_range_self u)
  have hBe : ∀ i, IsEmbedding (B i) := fun i =>
    (h'.upper_isEmbedding i).codRestrict T fun u => h'.upper_subset i (mem_range_self u)
  have hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1 (h'.lower_disjoint hij)
      ⟨u, rfl⟩ ⟨v, congrArg Subtype.val (hv.trans hu.symm)⟩
  have hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1 (h'.upper_disjoint hij)
      ⟨u, rfl⟩ ⟨v, congrArg Subtype.val (hv.trans hu.symm)⟩
  have hmemA : ∀ z : T, z ∈ ⋃ i, range (A i) ↔ (z : N.carrier) ∈ e '' ⋃ i, range (a i) :=
    fun z => by simp [A, Subtype.ext_iff]
  have hmemB : ∀ z : T, z ∈ ⋃ i, range (B i) ↔ (z : N.carrier) ∈ e '' ⋃ i, range (b i) :=
    fun z => by simp [B, Subtype.ext_iff]
  let w₀ : T := ⟨e w, hT ▸ mem_image_of_mem e hw.1⟩
  have hw₀ : w₀ ∉ (⋃ i, range (A i)) ∪ ⋃ i, range (B i) := by
    rw [mem_union, hmemA, hmemB, ← mem_union, ← image_union, e.injective.mem_set_image]
    exact hw.2
  -- smoothing
  obtain ⟨cs, hman, oT, hA, hB, htrans⟩ := Bridge.exists_smooth_curveSystem hS A B ![w₀] hAe hBe
    hAd hBd fun q hq => by
      obtain ⟨p, hp, hpq⟩ : (q : N.carrier) ∈ e '' ((⋃ i, range (a i)) ∩ ⋃ i, range (b i)) := by
        rw [image_inter e.injective]
        exact ⟨(hmemA q).1 hq.1, (hmemB q).1 hq.2⟩
      obtain ⟨c, hc⟩ := hcross p hp
      obtain ⟨c', h1, h2, h3⟩ := exists_chart_image e hc hT q hpq.symm
      exact ⟨c', h1, h2, fun z hz =>
        ⟨(hmemA z).trans (h3 z hz).1, (hmemB z).trans (h3 z hz).2⟩⟩
  have hconnA : IsPreconnected (⋃ i, range (A i))ᶜ :=
    isPreconnected_compl_of_image (fun _ _ => rfl) h'.lower_connected.isPreconnected
  have hconnB : IsPreconnected (⋃ i, range (B i))ᶜ :=
    isPreconnected_compl_of_image (fun _ _ => rfl) h'.upper_connected.isPreconnected
  have huniq : ∀ {U : Set T}, IsPreconnected U → w₀ ∈ U → ∀ z ∈ U,
      ∃! i : Fin 1, ![w₀] i ∈ connectedComponentIn U z := fun {U} hU hwU z hz =>
    ⟨0, hU.subset_connectedComponentIn hz subset_rfl hwU, fun i _ => Subsingleton.elim i 0⟩
  let P : PointedHeegaardDiagram :=
    { surface := T
      orientation := oT
      genus := g
      numBasepoints := 1
      isSurfaceOfGenus := hS
      numBasepoints_pos := one_pos
      curves := ⟨fun i => range (A i), fun i => range (B i), ![w₀]⟩
      alpha_circle := hA
      beta_circle := hB
      alpha_disjoint := hAd
      beta_disjoint := hBd
      isTransverse := htrans
      base_mem_complement := fun i => by
        rw [Subsingleton.elim i 0]
        exact hw₀
      existsUnique_base_alpha := huniq hconnA fun hm => hw₀ (Or.inl hm)
      existsUnique_base_beta := huniq hconnB fun hm => hw₀ (Or.inr hm) }
  have : ConnectedSpace P.surface := hS.connectedSpace
  choose f hf hfr using fun i => hA i
  choose f' hf' hfr' using fun i => hB i
  let S : ClosedOrientedManifold 2 := { carrier := P.surface, orientation := P.orientation }
  have : ConnectedSpace S.carrier := hS.connectedSpace
  obtain ⟨cA, hcA⟩ := exists_cutVertex_of_circles (T := S) hS
    (Diffeomorph.refl (𝓡 2) P.surface ∞) hf (fun i j hij => by
      simpa only [hfr] using hAd hij) (by
      simp only [hfr]
      exact ⟨⟨w₀, fun hm => hw₀ (Or.inl hm)⟩, hconnA⟩)
  obtain ⟨cB, hcB⟩ := exists_cutVertex_of_circles (T := S) hS
    (Diffeomorph.refl (𝓡 2) P.surface ∞) hf' (fun i j hij => by
      simpa only [hfr'] using hBd hij) (by
      simp only [hfr']
      exact ⟨⟨w₀, fun hm => hw₀ (Or.inr hm)⟩, hconnB⟩)
  have hcAr : ∀ i, (cA.curve i).range = range (A i) := fun i =>
    (hcA i).trans ((image_id _).trans (hfr i))
  have hcBr : ∀ i, (cB.curve i).range = range (B i) := fun i =>
    (hcB i).trans ((image_id _).trans (hfr' i))
  -- the node
  obtain ⟨M', Nd, φ, Ψ, -, hs, hU, hV, -, -, -⟩ :=
    CutVertex.exists_node_of_boundingCircles (S := S) cA cB
      (T := N) (ι := (Subtype.val : T → N.carrier)) IsEmbedding.subtypeVal
      (Bridge.isHeegaardSplitting_toOther h'.isHeegaardSplitting) Subtype.range_coe
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDb⟩ := h'.lower_bounds i
        refine ⟨e ∘ a i, ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩, hD.continuous.subtype_mk _⟩,
          h'.lower_isEmbedding i, ?_, hDb⟩
        rw [hcAr, ← range_comp]
        rfl)
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDb⟩ := h'.upper_bounds i
        refine ⟨e ∘ b i, ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩, hD.continuous.subtype_mk _⟩,
          h'.upper_isEmbedding i, ?_, hDb⟩
        rw [hcBr, ← range_comp]
        rfl)
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  obtain ⟨D₀⟩ := Canon.nonempty_diffeomorph_of_homeomorph M'.orientation N.orientation Ψ
  let D : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := D₀.trans Φ
  let m := Nd.middle
  have := m.connectedSpace
  have hl : closure m.lowSide = m.sideBelow 0 := by
    rw [closure_eq_self_union_frontier, m.closure_lowSide.1]
    simp only [HeegaardFlow.MiddleSurface.lowSide, HeegaardFlow.MiddleSurface.sideBelow,
      union_assoc, ← image_union, ← prod_union, Iio_union_right]
  have hh : m.lowSideᶜ = m.reverse.sideBelow 0 := by
    have h1 := m.reverse_sideBelow 0
    rw [neg_zero] at h1
    rw [h1, m.compl_lowSide, HeegaardFlow.MiddleSurface.highSide, union_left_comm,
      ← image_union, ← prod_union, singleton_union, Ioi_insert]
  let C : P.surface × ℝ → M := fun x => D (m.collar (φ x.1, x.2))
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    D.isLocalDiffeomorph_diffeomorph_comp_iff.2
      ((φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
        m.isLocalDiffeomorph)
  have hinj : Injective C := fun x y hxy => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (m.injective (D.injective hxy))
    exact Prod.ext (φ.injective e1) e2
  let K₁ : Set M := D '' closure m.lowSide
  let K₂ : Set M := D '' m.lowSideᶜ
  have h₁ : ∀ p t, C (p, t) ∈ K₁ ↔ t ≤ 0 := fun p t => by
    refine D.injective.mem_set_image.trans ?_
    rw [hl]
    exact m.collar_mem_sideBelow_iff
  have h₂ : ∀ p t, C (p, t) ∈ K₂ ↔ 0 ≤ t := fun p t => by
    refine D.injective.mem_set_image.trans ?_
    rw [hh, show m.collar (φ p, t) = m.reverse.collar (φ p, -t) by
      rw [m.reverse_collar, neg_neg]]
    exact m.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
  have hr : range (level C) = K₁ ∩ K₂ := by
    have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
      simpa using m.sideBelow_inter_reverse 0
    simp only [K₁, K₂]
    rw [← image_inter (f := D) D.injective, hl, hh, hmid, prod_singleton, image_image, image_image,
      show level C = (fun y => D (m.collar (y, 0))) ∘ φ from rfl,
      (show Surjective φ from φ.surjective).range_comp, image_univ]
  have hdisc : ∀ {U V : Set M'.carrier} {c : Fin g → Set M'.carrier},
      BoundsDiscSystem U (U ∩ V) c → ∀ i {s : Set P.surface},
      (fun p => m.collar (φ p, 0)) '' s = c i → ∀ γ : Circle → M, IsEmbedding γ →
      range γ = level C '' s →
      ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ D '' U ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ D '' V ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u := by
    intro U V c hb i s hs γ hγ hγr
    obtain ⟨F, hF, hFU, hFV, hFb⟩ := Manifold3.exists_disc_of_boundsDiscSystem hb i
      (α := D.symm ∘ γ) (D.symm.toHomeomorph.isEmbedding.comp hγ) (by
        rw [range_comp, hγr, ← hs, image_image]
        exact image_congr' fun p => D.symm_apply_apply _)
    refine ⟨D ∘ F, D.toHomeomorph.isEmbedding.comp hF,
      range_comp D F ▸ image_mono hFU, fun z => D.injective.mem_set_image.trans
        ⟨fun hz => (hFV z).1 ⟨hFU (mem_range_self z), hz⟩, fun hz => ((hFV z).2 hz).2⟩,
      fun z u hz => ?_⟩
    rw [comp_apply, hFb z u hz, comp_apply, D.apply_symm_apply]
  obtain ⟨oX, a', b', hd, ha', hb'⟩ := Diag.exists_isSmoothDiagram_of_system o P hC hinj
    ((Bridge.isHeegaardSplitting_ofOther hs).image D.toHomeomorph) h₁ h₂ hr
    (fun i γ hγ hγr => hdisc hU i (by rw [hcAr]; rfl) γ hγ hγr)
    (fun i γ hγ hγr => hdisc (U := m.lowSideᶜ) (V := closure m.lowSide)
      (by rw [inter_comm]; exact hV) i (by rw [hcBr]; rfl) γ hγ hγr)
  have hι : IsEmbedding (Φ ∘ (Subtype.val : T → N.carrier)) :=
    Φ.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨P.surface, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oX, C, K₁, K₂, a', b', w₀, _, hd, hι, ?_, fun i => ?_, fun i => ?_,
    e.symm_apply_apply w⟩
  · rw [range_comp, Subtype.range_coe, hT]
    exact e.toEquiv.symm_image_image _
  · rw [range_comp, ha']
    change (Φ ∘ (Subtype.val : T → N.carrier)) '' range (A i) = _
    rw [← range_comp]
    exact congrArg range (funext fun u => e.symm_apply_apply _)
  · rw [range_comp, hb']
    change (Φ ∘ (Subtype.val : T → N.carrier)) '' range (B i) = _
    rw [← range_comp]
    exact congrArg range (funext fun u => e.symm_apply_apply _)

/-- **A diagram with a given code.**  A diagram of positive genus with an admissible cell code
gives an admissible singly pointed diagram of the manifold with the same code. -/
theorem exists_pointedDiagram_of_isCellCode (o : Manifold.Orientation (𝓡 3) M) {g m : ℕ}
    {H₁ H₂ : Set M} {a b : Fin g → Circle → M} {w : M}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hadm : IsAdmissibleCode edge P) (hg : 0 < g) :
    ∃ (D : PointedDiagram) (e : g = D.d) (w' : D.Surface), D.k = 1 ∧ D.IsDiagramOf o ∧
      D.IsAdmissible ∧ (∀ i, D.w i = w') ∧
      IsCellCode (univ : Set D.Surface) (uncurry D.lower) (uncurry D.upper) w' edge
        (Fin.cast e ∘ circ) P := by
  have hu : ∀ u : Fin g → Circle → M, range (uncurry u) = ⋃ i, range (u i) := fun u => by
    ext; simp
  have hw : w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i)) := by
    obtain ⟨-, -, -, -, -, -, -, ⟨hw, -⟩, -⟩ := id hcode
    rwa [hu, hu] at hw
  obtain ⟨X, i1, i2, i3, i4, i5, i6, oX, C, K₁, K₂, a', b', w', ι, h, hι, hr, ha, hb, hιw⟩ :=
    exists_isSmoothDiagram o hd
      (fun p hp => exists_isCrossingChart_of_isCellCode hcode hp) hw
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  have hd' : 0 < g + 1 - 1 := by omega
  refine ⟨h.toPointedDiagram hoS hΦ hd', rfl, Φ.symm w', rfl,
    h.isDiagramOf hoS hΦ hd', ?_, fun i => ?_, ?_⟩
  · show Manifold3.IsAdmissibleDiagram (univ : Set S) (fun i => Φ.symm ∘ a' i)
      (fun j => Φ.symm ∘ b' j) (range (Φ.symm ∘ ![w']))
    have hw' : range (Φ.symm ∘ ![w']) = {Φ.symm w'} := by
      rw [range_comp, Matrix.range_cons, Matrix.range_empty, union_empty, image_singleton]
    rw [hw']
    refine isAdmissibleDiagram_of_isCellCode (circ := circ) (isCellCode_pullback
      (hι.comp Φ.toHomeomorph.isEmbedding) (by
        rw [range_comp, Φ.toHomeomorph.surjective.range_eq, image_univ, hr])
      (fun i => ?_) (fun i => ?_) ?_ hcode) hadm
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (a' i u)))).trans (ha i)
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (b' i u)))).trans (hb i)
    · exact (congrArg ι (Φ.apply_symm_apply w')).trans hιw
  · show Φ.symm (![w'] i) = Φ.symm w'
    fin_cases i
    rfl
  · refine isCellCode_pullback (hι.comp Φ.toHomeomorph.isEmbedding) (by
        rw [range_comp, Φ.toHomeomorph.surjective.range_eq, image_univ, hr])
      (fun i => ?_) (fun i => ?_) ?_ hcode
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (a' i u)))).trans (ha i)
    · exact (congrArg range (funext fun u => congrArg ι (Φ.apply_symm_apply (b' i u)))).trans (hb i)
    · exact (congrArg ι (Φ.apply_symm_apply w')).trans hιw

end FurtherProofs.LensSpaceIntegral
