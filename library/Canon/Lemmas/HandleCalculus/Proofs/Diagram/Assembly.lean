/-
A trisection has a diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.CircleCurves
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.CornerData
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.FaceTransfer
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.GeneralPosition
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.SectorTube
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.TubeOrientation
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.SideIsotopy
import Canon.Trisection.Manifold
import Canon.Trisection.Proofs.DiagramPieces

/-!
# A trisection has a diagram

The surface of a trisection, with a cut system of each of the three faces moved to general
position, is a diagram of the manifold: two of the faces of a piece are the two sides of a
splitting of the boundary of its model.

* `HandleCalculus.IsTrisection.exists_diagramTube`, `HandleCalculus.IsTrisection.exists_diagram`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Canon Manifold3

private theorem fin_three_add : ∀ c : Fin 3, c + 1 + 2 = c ∧ c + 1 + 1 = c + 2 := by decide

private theorem fin_three_cases : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

/-- A point is on the surface exactly when it is in the piece and both the others. -/
theorem mem_iInter_fin_three {M : Type*} {T : Fin 3 → Set M} (c : Fin 3) {x : M} :
    x ∈ ⋂ d, T d ↔ x ∈ T c ∧ x ∈ T (c + 1) ∧ x ∈ T (c + 2) := by
  rw [mem_iInter]
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun h d => ?_⟩
  rcases fin_three_cases c d with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- A face is a handlebody bounded by the surface. -/
theorem IsTrisection.exists_faceHomeomorph (h : IsTrisection g k T) (c : Fin 3) :
    ∃ e : ↥(T (c + 2) ∩ T c) ≃ₜ handlebody g, ∀ x : ↥(T (c + 2) ∩ T c),
      (x : M) ∈ T (c + 1) ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨u, U, -, hHU, hu, -, hui, himg, hufr⟩ := h.inter c
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  let j : smoothHandlebody g → ↥(T (c + 2) ∩ T c) := fun q =>
    ⟨u q, himg ▸ mem_image_of_mem u q.2⟩
  have hj : Continuous j := ((hu.continuousOn.mono hHU).domRestrict).subtype_mk _
  have hjb : Bijective j := ⟨fun a b e => Subtype.ext (hui a.2 b.2 (congrArg Subtype.val e)),
    fun ⟨x, hx⟩ => by
      obtain ⟨q, hq, rfl⟩ := himg.ge hx
      exact ⟨⟨q, hq⟩, rfl⟩⟩
  refine ⟨(hj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)).symm.trans e₀, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := hjb.2 x
  rw [Homeomorph.trans_apply,
    show (hj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)).symm (j q) = q from
      (Equiv.ofBijective j hjb).symm_apply_apply q, ← he₀]
  show u q ∈ T (c + 1) ↔ _
  have hq : u q ∈ T (c + 2) ∩ T c := (j q).2
  refine ⟨fun h1 => ?_, fun hfr => (mem_iInter.1 (hufr ▸ mem_image_of_mem u hfr) (c + 1))⟩
  obtain ⟨p, hp, e⟩ := hufr.ge ((mem_iInter_fin_three c).2 ⟨hq.2, h1, hq.1⟩)
  exact hui ((isClosed_smoothHandlebody g).frontier_subset hp) q.2 e ▸ hp

/-- The curve `a` of the surface is the rim of a disc in the face `c`. -/
def BoundsFaceDisc (T : Fin 3 → Set M) (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (c : Fin 3)
    (a : Circle → S) : Prop :=
  ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ T (c + 2) ∩ T c ∧
    (∀ z : closedBall (0 : ℂ) 1, F z ∈ T (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = Φ (a u, 0)

/-- The surface has a cut system whose isotopes bound discs in a given face. -/
theorem IsTrisection.exists_faceSystem
    (hT : IsTrisection g k T) (h : IsSectorTube T Φ) (c : Fin 3) :
    ∃ (_ : ManifoldOrientation (𝓡 2) S) (x : CutVertex g S), ∀ z : CutVertex g S,
      x.IsIsotopyStep z → ∀ (i : Fin g) (a : Circle → S), Continuous a → Injective a →
        range a = (z.curve i).range → BoundsFaceDisc T Φ c a := by
  obtain ⟨u, U, hU, hHU, hu, himm, hui, himg, hufr⟩ := hT.inter c
  obtain ⟨H, m, ⟨f, hf, hinj, hV⟩, ⟨e⟩⟩ := Standard.exists_sphereSide g
  have hC := m.isSideCollar
  obtain ⟨α, θ, hθc, hθi, hθimg, hθC, hθS⟩ :=
    h.exists_faceTransfer hU hHU hu himm hui himg hufr hf hinj hC hV.symm
  obtain ⟨B⟩ := m.nonempty_saddleBands
  refine ⟨m.surface.orientation.comap α.symm (α.symm.contMDiff.of_le (by simp))
    fun p => bijective_differential (α.symm.isLocalDiffeomorph p) (by simp),
    (B.cutVertex e).map α, fun z hz i a hac hai har => ?_⟩
  obtain ⟨φ, σ, hφ, hφs⟩ := hz.map α.symm
  obtain ⟨l, rfl⟩ := σ.surjective i
  have hl : φ '' (B.core (e l)).range = α.symm '' (z.curve (σ l)).range := by
    rw [← CutVertex.range_map_curve z α.symm, ← hφs]
    simp only [CutVertex.range_map_curve, image_image, Diffeomorph.symm_apply_apply, image_id']
    rfl
  have hcore : BoundsSmoothDiscIn m.lowSide
      ((fun p => m.collar (p, 0)) '' (B.core (e l)).range) := by
    obtain ⟨d, h1, h2, h3, h4, h5⟩ := B.boundsSmoothDiscIn_unstable (e l)
    exact ⟨d, h1, h2, h3, h4, h5.trans inter_subset_left⟩
  obtain ⟨d, hd, -, hdi, hrim, hin⟩ := (hC.boundsDiscIn_isotopy hφ _).1 hcore
  have hmem : MapsTo d (closedBall 0 1) (closure m.lowSide) := fun w hw => by
    rcases (mem_closedBall.1 hw).lt_or_eq with h1 | h1
    · exact subset_closure (hin (mem_image_of_mem d (mem_ball.2 h1)))
    · obtain ⟨p, -, hp⟩ := hrim.subset (mem_image_of_mem d (mem_sphere.2 h1))
      exact hp ▸ frontier_subset_closure (hC.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  have hb : range (fun t => Φ (a t, 0)) = (θ ∘ d) '' sphere 0 1 := by
    rw [image_comp, hrim, hl, image_image, image_image, ← har, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show Φ (a t, 0) = θ (m.collar (α.symm (a t), 0))
    rw [hθC, α.apply_symm_apply]
  obtain ⟨F, hF, hFr, hFb, hFa⟩ := exists_embedding_eqOn_circle
    (hθc.comp hd.continuous.continuousOn hmem) (fun p hp q hq e' =>
      hdi hp hq (hθi (hmem hp) (hmem hq) e'))
    (h.isOpenEmbedding.continuous.comp (hac.prodMk continuous_const))
    (fun p q e' => hai (congrArg Prod.fst (h.isOpenEmbedding.injective e'))) hb
  have hsub : range F ⊆ T (c + 2) ∩ T c := by
    rw [hFr, image_comp, ← hθimg]
    exact image_mono hmem.image_subset
  refine ⟨F, hF, hsub, fun w => ?_, hFa⟩
  rw [← hFb w]
  have hw := hsub (mem_range_self w)
  refine ⟨fun h1 => ?_, fun ⟨t, ht⟩ => ?_⟩
  · obtain ⟨y, hy, hyw⟩ := hFr.le (mem_range_self w)
    have hS := (hθS _ (hmem hy)).1 (by
      show θ (d y) ∈ _
      rw [show θ (d y) = F w from hyw]
      exact (mem_iInter_fin_three c).2 ⟨hw.2, h1, hw.1⟩)
    rcases (mem_closedBall.1 hy).lt_or_eq with h2 | h2
    · obtain ⟨p, hp⟩ := hS
      exact absurd ((hC.mem_iff p 0).1 (show m.collar (p, 0) ∈ m.lowSide from
        (show m.collar (p, 0) = d y from hp) ▸ hin (mem_image_of_mem d (mem_ball.2 h2))))
        (lt_irrefl _)
    · rw [← hyw]
      exact hb.ge (mem_image_of_mem _ (mem_sphere.2 h2))
  · rw [← ht]
    exact mem_iInter.1 (h.iInter_eq.ge ⟨(a t, 0), ⟨mem_univ _, rfl⟩, rfl⟩) (c + 1)

omit [IsManifold (𝓡 2) ∞ S] in
/-- Two faces of a piece split the boundary of its model, the surface being their common part;
systems bounding discs in them form a Heegaard diagram there. -/
theorem IsTrisection.exists_heegaard [CompactSpace S] (hT : IsTrisection g k T)
    (h : IsSectorTube T Φ) (γ : Fin 3 → Fin g → Circle → S) (hemb : ∀ c i, IsEmbedding (γ c i))
    (hdisj : ∀ c, Pairwise fun i i' => Disjoint (range (γ c i)) (range (γ c i')))
    (hconn : ∀ c, IsConnected (⋃ i, range (γ c i))ᶜ)
    (hdisc : ∀ c i, BoundsFaceDisc T Φ c (γ c i)) (c : Fin 3) :
    ∃ (j : S → frontier (Trisection.model (k c)))
        (H₁ H₂ : Set (frontier (Trisection.model (k c)))),
      IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ γ c i) (fun i => j ∘ γ (c + 1) i) := by
  obtain ⟨f, hfs, hfi, hfe, hfl, hcorner⟩ := hT.piece c
  have hiff : ∀ {q}, q ∈ Trisection.model (k c) →
      (q ∈ frontier (Trisection.model (k c)) ↔ f q ∈ T (c + 1) ∪ T (c + 2)) := fun hq =>
    hT.mem_frontier_model_iff hfs hfi hfe hfl hcorner hq
  have hfr : frontier (Trisection.model (k c)) ⊆ Trisection.model (k c) :=
    (Model.isClosed_model _).frontier_subset
  have : CompactSpace (frontier (Trisection.model (k c))) := isCompact_iff_compactSpace.1
    ((Model.isCompact_model _).of_isClosed_subset isClosed_frontier hfr)
  set E : frontier (Trisection.model (k c)) → M := fun q => f q
  have hEc : Continuous E := (hfs.mono hfr).domRestrict
  have hEi : Injective E := fun p q e => Subtype.ext (hfi (hfr p.2) (hfr q.2) e)
  have hE : IsEmbedding E := (hEc.isClosedEmbedding hEi).isEmbedding
  have hEc' : ∀ q, E q ∈ T c := fun q => hfe ▸ mem_image_of_mem f (hfr q.2)
  have hEcov : ∀ q, E q ∈ T (c + 1) ∪ T (c + 2) := fun q => (hiff (hfr q.2)).1 q.2
  have hlift : ∀ x ∈ T c, x ∈ T (c + 1) ∪ T (c + 2) → ∃ q, E q = x := fun x hx hx' => by
    obtain ⟨q, hq, rfl⟩ := hfe.ge hx
    exact ⟨⟨q, (hiff hq).2 hx'⟩, rfl⟩
  -- the surface
  have hS0 : ∀ p, Φ (p, 0) ∈ ⋂ d, T d := fun p =>
    h.iInter_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  choose j hj using fun p : S =>
    hlift (Φ (p, 0)) (mem_iInter.1 (hS0 p) c) (.inl (mem_iInter.1 (hS0 p) _))
  have hjemb : IsEmbedding j := by
    have hc : Continuous (E ∘ j) := (h.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)).congr fun p => (hj p).symm
    exact ((hE.continuous_iff.2 hc).isClosedEmbedding fun p q e =>
      congrArg Prod.fst (h.isOpenEmbedding.injective (a₁ := (p, (0 : EuclideanSpace ℝ (Fin 2))))
        ((hj p).symm.trans ((congrArg E e).trans (hj q))))).isEmbedding
  set H₁ := E ⁻¹' T (c + 2) with hH₁
  set H₂ := E ⁻¹' T (c + 1) with hH₂
  have hcap : range j = H₁ ∩ H₂ := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun q hq => ?_
    · exact ⟨show E (j p) ∈ T (c + 2) by rw [hj]; exact mem_iInter.1 (hS0 p) _,
        show E (j p) ∈ T (c + 1) by rw [hj]; exact mem_iInter.1 (hS0 p) _⟩
    · obtain ⟨⟨p, w⟩, ⟨-, rfl : w = 0⟩, e⟩ :=
        h.iInter_eq.le ((mem_iInter_fin_three c).2 ⟨hEc' q, hq.2, hq.1⟩)
      exact ⟨p, hEi ((hj p).trans e)⟩
  -- a side is homeomorphic to its face
  have hside : ∀ d : Fin 3, ∀ A : Set (frontier (Trisection.model (k c))),
      A = E ⁻¹' (T (d + 2) ∩ T d) → (T (d + 2) ∩ T d ⊆ range E) →
      ∃ e : A ≃ₜ handlebody g, ∀ q : A,
        E q ∈ T (d + 1) ↔ (e q : ℂ × ℝ) ∈ frontier (handlebody g) := by
    intro d A hA hsub
    obtain ⟨e, he⟩ := hT.exists_faceHomeomorph d
    subst hA
    let r : ↥(E ⁻¹' (T (d + 2) ∩ T d)) → ↥(T (d + 2) ∩ T d) := fun q => ⟨E q, q.2⟩
    have hr : Continuous r := (hEc.comp continuous_subtype_val).subtype_mk _
    have : CompactSpace ↥(E ⁻¹' (T (d + 2) ∩ T d)) := isCompact_iff_compactSpace.1
      (((hT.isClosed_piece _).inter (hT.isClosed_piece _)).preimage hEc).isCompact
    have hrb : Bijective r := ⟨fun p q e' => Subtype.ext (hEi (congrArg Subtype.val e')),
      fun ⟨x, hx⟩ => by
        obtain ⟨q, rfl⟩ := hsub hx
        exact ⟨⟨q, hx⟩, rfl⟩⟩
    exact ⟨(hr.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r hrb)).trans e,
      fun q => he (r q)⟩
  have hA₁ : H₁ = E ⁻¹' (T (c + 2) ∩ T c) :=
    ext fun q => ⟨fun hq => ⟨hq, hEc' q⟩, fun hq => hq.1⟩
  have hA₂ : H₂ = E ⁻¹' (T (c + 1 + 2) ∩ T (c + 1)) := by
    rw [(fin_three_add c).1]
    exact ext fun q => ⟨fun hq => ⟨hEc' q, hq⟩, fun hq => hq.2⟩
  obtain ⟨e₁, he₁⟩ := hside c H₁ hA₁ fun x hx => hlift x hx.2 (.inr hx.1)
  obtain ⟨e₂, he₂⟩ := hside (c + 1) H₂ hA₂ fun x hx =>
    hlift x ((fin_three_add c).1 ▸ hx.1) (.inl hx.2)
  -- a disc of a face, lifted
  have hlow : ∀ d : Fin 3, ∀ A B : Set (frontier (Trisection.model (k c))),
      A = E ⁻¹' (T (d + 2) ∩ T d) → B = E ⁻¹' T (d + 1) →
      (T (d + 2) ∩ T d ⊆ range E) → ∀ i,
      ∃ F : closedBall (0 : ℂ) 1 → frontier (Trisection.model (k c)), IsEmbedding F ∧
        range F ⊆ A ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = j (γ d i u) := by
    intro d A B hA hB hsub i
    obtain ⟨F, hF, hFr, hFb, hFa⟩ := hdisc d i
    choose G hG using fun w => hsub (hFr (mem_range_self w))
    have hGc : Continuous G := hE.continuous_iff.2 (hF.continuous.congr fun w => (hG w).symm)
    refine ⟨G, IsEmbedding.of_comp hGc hEc (by rwa [show E ∘ G = F from funext hG]),
      range_subset_iff.2 fun w => ?_, fun w => ?_, fun w u e => hEi ?_⟩
    · rw [hA, mem_preimage, hG]
      exact hFr (mem_range_self w)
    · rw [hB, mem_preimage, hG]
      exact hFb w
    · rw [hG, hj]
      exact hFa w u e
  have hsubj : ∀ d i, range (j ∘ γ d i) ⊆ H₁ ∩ H₂ := fun d i =>
    hcap ▸ range_comp_subset_range _ _
  have hpw : ∀ d, Pairwise fun i i' => Disjoint (range (j ∘ γ d i)) (range (j ∘ γ d i')) :=
    fun d i i' hii => by
      simp only [range_comp]
      exact disjoint_image_of_injective hjemb.injective (hdisj d hii)
  have hco : ∀ d, IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (j ∘ γ d i)) := fun d => by
    simp only [range_comp, ← image_iUnion]
    rw [← hcap, ← image_univ, ← image_sdiff hjemb.injective, ← compl_eq_univ_sdiff]
    exact (hconn d).image j hjemb.continuous.continuousOn
  refine ⟨j, H₁, H₂, hjemb, hcap, ⟨?_, ⟨e₁, he₁⟩, ⟨e₂, fun q => ?_⟩⟩,
    fun i => hjemb.comp (hemb c i), fun i => hjemb.comp (hemb (c + 1) i), hsubj c, hsubj (c + 1),
    hpw c, hpw (c + 1),
    hlow c H₁ H₂ hA₁ rfl fun x hx => hlift x hx.2 (.inr hx.1),
    hlow (c + 1) H₂ H₁ hA₂ (by rw [(fin_three_add c).2]) fun x hx =>
      hlift x ((fin_three_add c).1 ▸ hx.1) (.inl hx.2), hco c, hco (c + 1)⟩
  · exact eq_univ_of_forall fun q => (hEcov q).symm
  · rw [← he₂ q, (fin_three_add c).2]
    rfl

variable {X : Manifold.OrientedManifold.{0} (𝓡 4)} {Tr : Fin 3 → Set X.carrier}

/-- A trisection has a diagram tube with its own three pieces. -/
theorem IsTrisection.exists_diagramTube (hT : IsTrisection g k Tr) :
    ∃ (D : Trisection.Diagram)
      (Φ : D.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier),
      D.genus = g ∧ D.k = k ∧ IsDiagramTube D X Φ Tr := by
  have := hT.compactSpace
  obtain ⟨S, _, _, _, _, _, _, _, Φ, h⟩ := hT.isLocallyTrisected.exists_sectorTube
    (isClosed_iInter hT.isClosed_piece)
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨R, hR⟩ := exists_orientation_preserves_prod X.orientation h.isLocalDiffeomorph
    (by rw [finrank_euclideanSpace_fin]; decide)
  choose o x hx using hT.exists_faceSystem h
  obtain ⟨z, hz, htr, hno⟩ := exists_generalPosition (o 0) x
  choose γ hγ hγt using fun (c : Fin 3) (i : Fin g) =>
    ((z c).curve i).exists_isSmoothEmbedding_circle (o 0)
  have hrange : ∀ c i, range (γ c i) = ((z c).curve i).range := fun c i => by
    rw [← SimpleClosedCurve.range_ofCircle (hγ c i)]
    exact congrArg SimpleClosedCurve.range (SimpleClosedCurve.ext_toFun (funext (hγt c i)))
  have hdisc : ∀ c i, BoundsFaceDisc Tr Φ c (γ c i) := fun c i =>
    hx c (z c) (hz c) i _ (hγ c i).isEmbedding.continuous (hγ c i).isEmbedding.injective
      (hrange c i)
  have hTD : Trisection.AreDiagramCurves g k γ :=
    { isSmoothEmbedding := hγ
      transverse := fun c c' hne i l s t e =>
        linearIndependent_velocity_of_isTransverse (htr c c' hne i l) (hγt c i) (hγt c' l) e
      noTriple := fun i l m => by simpa only [hrange] using hno i l m
      heegaard := fun c => hT.exists_heegaard h γ (fun c i => (hγ c i).isEmbedding)
        (fun c i i' hii => by simpa only [hrange] using (z c).isCutSystem.1 hii)
        (fun c => by simpa only [hrange] using (z c).isCutSystem.2) hdisc c }
  refine ⟨.ofCurves { carrier := S, orientation := R } hTD, Φ, rfl, rfl,
    h.isOpenEmbedding, h.isLocalDiffeomorph, hR, hT.iUnion_eq, h.preimage_eq, ?_, fun c => ?_,
    fun c => hT.exists_faceHomeomorph c, hdisc⟩
  · refine Eq.trans ?_ h.iInter_eq
    ext y
    rw [mem_iInter_fin_three 0]
    exact ⟨fun hy => ⟨hy.1.1, hy.1.2, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := hT.piece c
    exact h.exists_cornerData ⟨h1, h2, h3, h4, h5⟩

/-- **A trisection has a diagram** of the same genus and parameters. -/
theorem IsTrisection.exists_diagram (hT : IsTrisection g k Tr) :
    ∃ D : Trisection.Diagram, D.genus = g ∧ D.k = k ∧ Trisection.IsDiagramOf D X := by
  obtain ⟨D, Φ, hg, hk, h⟩ := hT.exists_diagramTube
  exact ⟨D, hg, hk, Φ, Tr, h.isOpenEmbedding, h.isLocalDiffeomorph, h.preserves, h.iUnion_eq,
    h.preimage_eq, h.inter_eq, fun c => ⟨h.pieceMap c, h.face c, h.disc c⟩⟩

end HandleCalculus
