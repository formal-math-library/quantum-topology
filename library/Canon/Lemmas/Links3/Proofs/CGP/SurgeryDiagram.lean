/-
Diagrams of a framed link and a coloured graph are those of the official surgery diagrams.
-/
import Canon.Lemmas.Links3.Proofs.CGP.SurgeryPresentation
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Published3.CGP.SurgeryDiagram

/-!
# Surgery diagrams with a ribbon graph

An official surgery diagram, `Published3.SurgeryDiagram`, is a ribbon graph of the cube with
numbered annuli, the components of the link.  A diagram of the proofs,
`Canon.SurgeryRibbonDiagram`, is a sliced diagram on the numbers of the components and the colours
of the graph.  Every official surgery diagram has a diagram of the proofs, and the diagrams of the
proofs that depict a framed link and a graph in space are the diagrams of the official ones.

## Main definition

* `Published3.Links.IsDiagramOf D S`: the diagram `D` is one of the surgery diagram `S`.

## Main results

* `Published3.Links.exists_isDiagramOf`
* `Published3.Links.exists_isDiagramOf_iff`
-/

open CategoryTheory Set Function Canon AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

section Link

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  (S : Published3.SurgeryDiagram C)

/-- The framed link of a surgery diagram, read in Euclidean space: the annuli `component i`, run in
their directions. -/
def surgeryLink : SpatialFramedLink :=
  (S.diagram.annuliLink S.component.injective S.annular_component).reverseComponents
    fun i => !S.diagram.graph.dir (S.component i)

/-- The ribbon graph of a surgery diagram: all of it but the link. -/
def surgeryRest : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty :=
  S.diagram.withoutAnnuli
    (RibbonGraphB.Diagram.Realisation.annular_of_mem_image S.annular_component)

/-- The link of a surgery diagram misses its ribbon graph. -/
theorem disjoint_surgeryLink : Disjoint (surgeryLink S).toLink.image
    (Skein.ofCoords3 '' (surgeryRest S).support) := by
  have hX := RibbonGraphB.Diagram.Realisation.annular_of_mem_image S.annular_component
  rw [show (surgeryLink S).toLink.image = (S.diagram.annuliLink S.component.injective
    S.annular_component).toLink.image from Link.image_reverseComponents_eq _, Set.disjoint_left]
  rintro x hx ⟨p, hp, rfl⟩
  obtain ⟨i, t, hit⟩ := mem_iUnion.1 hx
  obtain rfl := RibbonGraphB.injective_ofCoords3 hit
  rw [surgeryRest, RibbonGraphB.Diagram.support_withoutAnnuli] at hp
  rcases hp with hp | hp
  · simp only [mem_iUnion, Finset.mem_compl] at hp
    obtain ⟨ρ, hρ, s, hs, e⟩ := hp
    exact S.diagram.strand_ne_of_notMem hX hρ
      (Finset.mem_image_of_mem S.component (Finset.mem_univ i)) hs t e
  · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp
    rw [← S.diagram.strand_fract (S.annular_component i)] at e
    obtain ⟨b, top, hl, -⟩ := S.diagram.strand_plaque _ c _ q
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hq e.symm
    exact S.diagram.graph.annular_not_leg _ _ _ _ (S.annular_component i) hl

end Link

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- `D` is a diagram of the surgery diagram `S`: of its link, the numbers of the components
corresponding, and of its ribbon graph, read in Euclidean space. -/
def IsDiagramOf (D : SurgeryRibbonDiagram r) (S : Published3.SurgeryDiagram (WeightModuleB r)) :
    Prop :=
  ∃ (R : (surgeryRest S).Realisation) (num : Fin S.numComponents ≃ Fin D.numSurgery),
    D.Depicts (surgeryLink S) num (R.embedded (CGP.weightLabelling (surgeryRest S).colouring)
      RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) (surgeryRest S).not_isFree_empty).1

/-- **Every official surgery diagram has a diagram.** -/
theorem exists_isDiagramOf (S : Published3.SurgeryDiagram (WeightModuleB r)) :
    ∃ D : SurgeryRibbonDiagram r, IsDiagramOf D S := by
  obtain ⟨R⟩ := (surgeryRest S).exists_realisation
  obtain ⟨D, num, hD⟩ := SurgeryRibbonDiagram.exists_depicts (surgeryLink S)
    (R.embedded (CGP.weightLabelling (surgeryRest S).colouring)
      RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) (surgeryRest S).not_isFree_empty) (by
        rw [R.image_embedded]; exact disjoint_surgeryLink S)
  exact ⟨D, R, num, hD⟩

/-- **A diagram depicts a framed link and a coloured graph exactly when it is one of an official
surgery diagram.** -/
theorem exists_isDiagramOf_iff (D : SurgeryRibbonDiagram r) :
    (∃ S, IsDiagramOf D S) ↔ ∃ L num T, D.Depicts L num T := by
  refine ⟨fun ⟨S, R, num, h⟩ => ⟨surgeryLink S, num, _, h⟩, fun ⟨L, num, T, h⟩ => ?_⟩
  obtain ⟨τ, hτ⟩ := L.exists_hasTubeFramings
  obtain ⟨N, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  have hnm : ∀ {x}, x ∉ L.toLink.image → toSphereThree x ∉ L.toLink.sphereImage :=
    fun {x} hx hm => hx (toSphereThree_injective.mem_set_image.1 hm)
  have hloc : ∀ x ∈ L.toLink.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x :=
    fun x hx => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp
      (hg := g.exterior_localDiffeomorph _ (hnm hx))
  obtain ⟨T', h0, -, hT', -⟩ := EmbeddedRibbonGraph.exists_image_of_injOn (f := ψ ∘ toSphereThree)
    L.toLink.isCompact_image.isClosed.isOpen_compl
    (fun x hx y hy hxy => toSphereThree_injective (g.exterior_injective (hnm hx) (hnm hy) hxy))
    (fun x hx => (hloc x hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx => (hloc x hx).mfderivToContinuousLinearEquiv_coe (by simp) ▸
      ((hloc x hx).mfderivToContinuousLinearEquiv (by simp)).injective) T
    (subset_compl_iff_disjoint_left.2 h.disjoint)
  let X : Canon.ColouredTriple r := ⟨N, T', h0.trans h.1, 0⟩
  have hP : D.Presents X 0 L := ⟨num, T, τ, ψ, σ, h, hτ, g, hT', fun _ _ _ _ _ => rfl⟩
  have : Nonempty X.manifold.carrier := ⟨ψ SphereThree.northPole⟩
  obtain ⟨U, w, hX⟩ := exists_isTripleReading X
  obtain ⟨n, L', Tb, φ, Λ, κ, k, h', R, num', hD, -⟩ := (exists_presents_iff hX).1 ⟨L, hP⟩
  have hrev : ∀ rev : Fin n → Bool, (∀ i, rev i = false) → D.Depicts ((Λ.annuliLink h'.1.2.1
      fun j => (h'.1.2.2.1 j).1).reverseComponents rev) num' (h'.1.readingGraph R).1 :=
    fun rev hrev => by
      obtain rfl : rev = fun _ => false := funext hrev
      exact hD
  exact ⟨⟨n, Λ, ⟨κ, h'.1.2.1⟩, fun i => (h'.1.2.2.1 i).1⟩, R, num',
    hrev _ fun i => congrArg not (h'.1.2.2.1 i).2.1⟩

end Published3.Links

end
