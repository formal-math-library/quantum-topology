/-
Readings of a coloured triple from space are its coloured surgery presentations.
-/
import Canon.Lemmas.Links3.Proofs.CGP.SurgeryPresentation

/-!
# Readings of coloured triples from space

The proofs read a coloured triple from space (`Canon.ColouredTriple.IsReadBy`): surgery on a framed
link carries a graph in space onto that of the triple, and the class takes given degrees on the
meridians of the link.  Officially this is a surgery presentation with the colouring induced by the
class (`CGP.IsPresentationColouring`), a closed ribbon diagram of the cube with annuli over the
link.  The two agree up to a motion of space, for links on which surgery gives the manifold.

## Main results

* `Published3.Links.SurgeryReading.isReadBy_annuliLink`
* `Published3.Links.SurgeryReading.isReadBy_iff`
-/

open CategoryTheory Set Function Canon AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SurgeryReading

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X : ColouredTriple r}

section Motion

variable {L L' : SpatialFramedLink} {G G' : SpaceRibbonGraph r}
  {τ' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ ψ' : SphereThree → X.manifold.carrier}
  {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier}
  {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

omit [NeZero r] in
/-- **Readings are pulled back by motions of space.** -/
theorem isReadBy_of_motion (hg : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    (h' : X.IsReadBy L' ψ' G' g') {Φ : AmbientIsotopy}
    {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (hc : ∀ i t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) t)
    (hψ : ∀ x ∉ L.toLink.image, ψ' (toSphereThree (Φ.toFun 1 x)) = ψ (toSphereThree x))
    (hG : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1) :
    X.IsReadBy L ψ G (g' ∘ e) := by
  have hnm : ∀ {x}, x ∉ L'.toLink.image → toSphereThree x ∉ L'.toLink.sphereImage :=
    fun {x} hx hm => hx (toSphereThree_injective.mem_set_image.1 hm)
  have himg : Φ.toFun 1 '' G.1.image = G'.1.image := hG.image_eq
  have hdis : Disjoint L.toLink.image G.1.image := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 h'.disjoint ((motion_mem_image_iff hc x).2 hx)
      (himg ▸ mem_image_of_mem _ hx')
  have hmem : ∀ x, Φ.toFun 1 x ∈ L'.toLink.image ∪ G'.1.image ↔
      x ∈ L.toLink.image ∪ G.1.image := fun x => by
    rw [← himg, mem_union, mem_union, motion_mem_image_iff hc, (Φ.injective_at 1).mem_set_image]
  have hloc : ∀ x ∉ L'.toLink.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (ψ' ∘ toSphereThree) x := fun x hx =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp
      (hg := hg.exterior_localDiffeomorph _ (hnm hx))
  refine ⟨hdis, ?_, fun i γ γ' hγ hγ' => ?_⟩
  · refine (hG.trans_of_contMDiffOn (g := ψ' ∘ toSphereThree) (U := L'.toLink.imageᶜ)
      (fun x _ => ((Φ.smooth_at 1).differentiable (by simp) x).mdifferentiableAt)
      L'.toLink.isCompact_image.isClosed.isOpen_compl
      (fun x hx hxL => disjoint_left.1 h'.disjoint hxL hx)
      (fun x hx => (hloc x hx).contMDiffAt.contMDiffWithinAt) (fun y hy => ?_)
      h'.carried).congr fun x hx => ?_
    · have hd := hloc y fun hyL => disjoint_left.1 h'.disjoint hyL hy
      exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective
    · filter_upwards [L.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds
        (fun hxL => disjoint_left.1 hdis hxL hx)] with z hz
      exact (hψ z hz).symm
  · let Φd : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
      { toFun := Φ.toFun 1
        invFun := Φ.invFun 1
        left_inv := Φ.left_inv 1
        right_inv := Φ.right_inv 1
        contMDiff_toFun := (Φ.smooth_at 1).contMDiff
        contMDiff_invFun := (Φ.smooth_inv_at 1).contMDiff }
    let δ : C(Circle, ↥(L'.toLink.image ∪ G'.1.image)ᶜ) :=
      ⟨fun z => ⟨Φ.toFun 1 (γ z), fun hz => (γ z).2 ((hmem _).1 hz)⟩,
        ((Φ.smooth_at 1).continuous.comp
          (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
    exact h'.degree (e i) δ γ' (hγ.map_isLocalDiffeomorph (o' := standardOrientation 3)
      Φd.isLocalDiffeomorph Φd.injective (Φ.preservesOrientationAt_toFun 1) hmem strictMono_id
      continuous_id (mapsTo_univ _ _) (fun t _ => hc i t) fun _ => rfl)
      fun z => (hγ' z).trans (hψ _ fun hz => (γ z).2 (Or.inl hz)).symm

end Motion

variable {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

omit [NeZero r] in
/-- The identity of the manifold of a triple keeps its orientation, read officially. -/
theorem isOrientationPreserving_refl : IsOrientationPreserving X.manifold.orientation
    (Manifold.Orientation.ofOther X.manifold.orientation).toOther
    (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) := by
  rw [Manifold.Orientation.toOther_ofOther]
  exact isOrientationPreserving_id _

/-- **A coloured presentation is a reading** of every triple that reads the presented graph with
its class: by the link of the annuli and the graph of the rest. -/
theorem isReadBy_annuliLink (hX : CGP.IsTripleReading X T w) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.manifold.carrier}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons}
    {k : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : CGP.IsPresentationColouring Tb φ Λ κ T w k) (R : h.1.rest.Realisation) :
    X.IsReadBy (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1) φ (h.1.readingGraph R)
      fun i => k (κ i) := by
  have hi : X.graph.image = T.support := hX.image_eq
  obtain ⟨P, RP, rfl, hc, hω⟩ := hX
  obtain ⟨τ, σ, hτ, hg⟩ := h.1.exists_gluing_copy isOrientationPreserving_refl
  set Y : ColouredTriple r := ⟨X.manifold, _, (RP.embedded (CGP.weightLabelling
    P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).2, 0⟩
  have hG := h.1.isReadingGraph R P rfl RP (Y := Y)
    (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) rfl
  have hGX : CGP.IsReadingGraph (Y := X) h.1 (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞)
      (h.1.readingGraph R) := by
    refine ⟨hG.disjoint, hG.cover, ?_⟩
    refine hG.carried.trans_of_contMDiffOn (g := id) (fun x hx => ?_) isOpen_univ (subset_univ _)
      contMDiffOn_id (fun y _ => ?_) (EmbeddedRibbonGraph.IsCarriedBy.symm
        (φ := Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) hc)
    · exact ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp
        (hg := hg.exterior_localDiffeomorph _ fun hm => disjoint_left.1 hG.disjoint
          (toSphereThree_injective.mem_set_image.1 hm) hx)).mdifferentiableAt (by simp)
    · rw [differential, mfderiv_id]
      exact fun _ _ h => h
  exact hGX.isReadBy (h := h) ((image_id _).trans hi) fun γ γ' hγ => hω γ γ' hγ

/-- **Readings of coloured triples are coloured surgery presentations.**  Let the coloured triple
`X` read the ribbon graph `T` with the class `w`, and let the map `ψ` exhibit the manifold of `X` as
the result of surgery on the framed link `L` in space.  Then `X` is read by `L`, `ψ` and the graph
`G` in space, with the degrees `g`, exactly when there are a surgery presentation `Λ` of `T`,
coloured by `w`, and a motion of space that respects the two surgery maps and carries `L` onto the
annuli of `Λ` and `G` onto the rest of `Λ`, and `g` lists the colours of these annuli. -/
theorem isReadBy_iff (hX : CGP.IsTripleReading X T w) {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → X.manifold.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (G : SpaceRibbonGraph r)
    (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    X.IsReadBy L ψ G g ↔
      ∃ (n : ℕ) (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Tb : Knot.Tube Lk) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.manifold.carrier)
        (Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
          RibbonGraphB.Boundary.empty)
        (κ : Fin n → Fin Λ.graph.ribbons)
        (k : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (h : CGP.IsPresentationColouring Tb φ Λ κ T w k) (R : h.1.rest.Realisation)
        (e : Fin L.numComponents ≃ Fin n) (Φ : AmbientIsotopy),
        (∀ i t, Φ.toFun 1 (L.curve i t) = Skein.ofCoords3 (Λ.strand (κ (e i)) t)) ∧
        (∀ x ∉ L.toLink.image, φ (toSphereThree (Φ.toFun 1 x)) = ψ (toSphereThree x)) ∧
        EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 (h.1.readingGraph R).1 ∧
        ∀ i, g i = k (κ (e i)) := by
  constructor
  · intro hR
    obtain ⟨P, rfl⟩ : ∃ P, P.graph = T := hX.imp fun _ h => h.choose_spec.1
    obtain ⟨a, ha, v, e, Φ, ψ', Lk, Tb, Λ, κ, hpres, hc, hψ, hΛ, -, -⟩ :=
      CGP.exists_presentation_of_covered isOrientationPreserving_refl P hτ hg fun q hq => by
        have h : P.chart q ∈ P.graph.support := P.support_graph.symm ▸ mem_image_of_mem _ hq
        have hi : (ψ ∘ toSphereThree) '' G.1.image = P.graph.support :=
          hR.carried.image_eq.trans hX.image_eq
        rw [← hi] at h
        obtain ⟨x, hx, hxq⟩ := h
        exact ⟨x, fun hxL => disjoint_left.1 hR.disjoint hxL hx, hxq⟩
    obtain ⟨k, hk⟩ := hpres.exists_colouring w
    obtain ⟨R⟩ := hpres.rest.exists_realisation
    have hR' := isReadBy_annuliLink hX hk R
    obtain ⟨τ', σ', hτ', hg'⟩ := hpres.exists_gluing_copy isOrientationPreserving_refl
    have hc' : ∀ i t, Φ.toFun 1 (L.curve i t) =
        (Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).curve (e i) t := fun i t =>
      (hc i t).trans (hΛ (e i) t).symm
    have hT := isCarriedBy_of_motion (Y := X) hg' hR.disjoint hR.carried hR'.disjoint hR'.carried
      hc' hψ
    exact ⟨_, Lk, Tb, _, Λ, κ, k, hk, R, e, Φ, hc', hψ, hT, fun i =>
      (degree_eq_of_motion (Y := X) hg hR hR' hc' hψ hT.image_eq i).symm⟩
  · rintro ⟨n, Lk, Tb, φ, Λ, κ, k, h, R, e, Φ, hc, hψ, hG, hk⟩
    obtain ⟨τ', σ', hτ', hg'⟩ := h.1.exists_gluing_copy isOrientationPreserving_refl
    obtain rfl : g = (fun i => k (κ i)) ∘ e := funext hk
    exact isReadBy_of_motion hg' (isReadBy_annuliLink hX h R) (e := e) hc hψ hG

end Published3.Links.SurgeryReading

end
