import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.Proofs.ArcPlacedMoves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageClassCarried
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageClassClosed

/-!
# Tuples of a class on the surface of a stage

On the surface of a stage at a side let two systems of circles bound discs, the first in the
closed side and the second in its complement.  With the map of the stage they form a stage at the
same side, so every tuple of common points has a class of nowhere vanishing fields.  The tuples
with one class make a label of all pairs of systems, closed under classes of discs and depending
on the circles as sets; moves of the circles keep the bounding.

## Main definitions

* `FloerAnalysis.MOV.Stage.BoundsDiscs A H a`: the circles bound discs in `H`.
* `FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage.withFamilies`: the stage of two bounding
  systems.
* `FloerAnalysis.MOV.Stage.spinTuples A s a c`: the tuples of the class `s`.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage.mem_spinTuples_iff`,
  `mem_spinTuples_lower_upper`: reading the label.
* `FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage.isClassClosed_spinTuples`: classes of discs
  keep it.
* `FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage.exists_mem_spinTuples`,
  `eq_of_mem_spinTuples`: one class for each. -/

open scoped Manifold ContDiff Topology

open Set Function Metric HeegaardFloer HeegaardFloer.IsGeneratorSpinClass SymmetricProductSpace
  FloerAnalysis.Isotopy Canon

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage

open FurtherProofs.DInvariant

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {s t : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {H : Set M.carrier}
  {a a' c c' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The circles, carried by the map of the stage, bound discs in the set. -/
def BoundsDiscs (A : Stage M) (H : Set M.carrier)
    (a : Fin A.diagram.d → Circle → A.diagram.Surface) : Prop :=
  ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ H \ ∅ ∧
    ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = A.map (a i u)

/-- Other parametrisations and numberings of the same circles bound as well. -/
theorem BoundsDiscs.of_range_eq (h : A.BoundsDiscs H a) (ha : IsDiagramFamily A.diagram a)
    (ha' : IsDiagramFamily A.diagram a') (e : range (range ∘ a) = range (range ∘ a')) :
    A.BoundsDiscs H a' :=
  (BP.discs_and_shadows_of_range_eq A.placed.isEmbedding
    (fun i => (ha.isSmoothEmbedding i).isEmbedding)
    (fun i => (ha'.isSmoothEmbedding i).isEmbedding.continuous) e h).1

/-- Isotopies keep the bounding in a set containing the surface. -/
theorem BoundsDiscs.of_isotopy (h : A.BoundsDiscs H a) (hH : ∀ q, A.map q ∈ H)
    (ha : IsDiagramFamily A.diagram a) (ha' : IsDiagramFamily A.diagram a') {Q : Set
        A.diagram.Surface}
    (hiso : IsSmoothCircleIsotopy Q a a') : A.BoundsDiscs H a' :=
  (BP.discs_and_shadows_of_isotopy isClosed_empty A.placed.isEmbedding hH
    (fun i => (ha.isSmoothEmbedding i).isEmbedding)
    (fun i => (ha'.isSmoothEmbedding i).isEmbedding.continuous)
    (isSmoothCircleIsotopy_mono hiso (by simp)) h).1

/-- Handleslides keep the bounding in a set containing the surface. -/
theorem BoundsDiscs.of_handleslide (h : A.BoundsDiscs H a) (hH : ∀ q, A.map q ∈ H)
    (ha : IsDiagramFamily A.diagram a) (ha' : IsDiagramFamily A.diagram a') {Q : Set
        A.diagram.Surface}
    (hsl : IsSmoothHandleslide Q a a') : A.BoundsDiscs H a' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ A.diagram.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨σ, i, j, hij, hs, U, P, hU, hsub, hinj, hP, hd, -, hdis, hbd⟩ := hsl
  exact (BP.discs_and_shadows_of_handleslide isClosed_empty A.placed.isEmbedding hH
    (fun i => (ha.isSmoothEmbedding i).isEmbedding)
    (fun i => (ha'.isSmoothEmbedding i).isEmbedding.continuous)
    ⟨σ, i, j, hij, hs, U, P, hU, hsub, hinj, hP, hd, by simp, hdis, hbd⟩ h).1

variable (A) in
/-- The stage of two crossing systems bounding on the two sides. -/
def withFamilies (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hx : CurveFamily.Crosses a c)
    (hl : A.BoundsDiscs (closure A.side) a) (hu : A.BoundsDiscs A.sideᶜ c) : Stage M where
  diagram := withCircles ha hc hx
  k_eq_one := A.k_eq_one
  side := A.side
  isOpen_side := A.isOpen_side
  map := A.map
  placed := A.placed.change (D' := withCircles ha hc hx)
    (Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞)
    (BP.isOrientationPreservingOn_biholomorphism
      (Diffeomorph.refl 𝓘(ℂ) A.diagram.Surface ∞)) hl hu

/-- The tuples with the class `s` for two systems which, as sets of circles, bound on the two
sides. -/
def spinTuples (A : Stage M) (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (a c : Fin A.diagram.d → Circle → A.diagram.Surface) :
    Set (SymmetricProductSpace A.diagram.Surface A.diagram.d) :=
  {x | ∃ (a₀ c₀ : Fin A.diagram.d → Circle → A.diagram.Surface) (ha : IsDiagramFamily A.diagram a₀)
    (hc : IsDiagramFamily A.diagram c₀) (hx : CurveFamily.Crosses a₀ c₀)
    (hl : A.BoundsDiscs (closure A.side) a₀) (hu : A.BoundsDiscs A.sideᶜ c₀),
    range (range ∘ a₀) = range (range ∘ a) ∧ range (range ∘ c₀) = range (range ∘ c) ∧
    ∃ hxm : x ∈ torus (range ∘ a₀) ∩ torus (range ∘ c₀),
      (⟨x, hxm⟩ : (A.withFamilies ha hc hx hl hu).diagram.Generator) ∈
        (A.withFamilies ha hc hx hl hu).spinSet s}

/-- The label depends on the circles as sets. -/
theorem spinTuples_of_range_eq (ea : range (range ∘ a') = range (range ∘ a))
    (ec : range (range ∘ c') = range (range ∘ c)) : A.spinTuples s a' c' = A.spinTuples s a c := by
  simp only [spinTuples, ea, ec]

/-- The same circles with another numbering have the same torus. -/
private theorem torus_eq_of_equiv {S : Type*} [TopologicalSpace S] {d : ℕ} {γ γ' : Fin d → Set S}
    (σ : Equiv.Perm (Fin d)) (h : ∀ i, γ' i = γ (σ i)) : torus γ' ⊆ torus γ := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨p ∘ σ.symm, fun k => ?_, (mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => by simp⟩⟩
  have := hp (σ.symm k)
  rwa [h, σ.apply_symm_apply] at this

/-- **Reading the label**: it is the set of the class on the stage of the two systems. -/
theorem mem_spinTuples_iff (ha : IsDiagramFamily A.diagram a) (hc : IsDiagramFamily A.diagram c)
    (hx : CurveFamily.Crosses a c) {x : SymmetricProductSpace A.diagram.Surface A.diagram.d} :
    x ∈ A.spinTuples s a c ↔ ∃ (hl : A.BoundsDiscs (closure A.side) a)
      (hu : A.BoundsDiscs A.sideᶜ c) (hxm : x ∈ torus (range ∘ a) ∩ torus (range ∘ c)),
      (⟨x, hxm⟩ : (A.withFamilies ha hc hx hl hu).diagram.Generator) ∈
        (A.withFamilies ha hc hx hl hu).spinSet s := by
  refine ⟨?_, fun ⟨hl, hu, hxm, h⟩ => ⟨a, c, ha, hc, hx, hl, hu, rfl, rfl, hxm, h⟩⟩
  rintro ⟨a₀, c₀, ha₀, hc₀, hx₀, hl₀, hu₀, ea, ec, hxm, h⟩
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint ha.disjoint)
    (Transport.injective_range_of_disjoint ha₀.disjoint) ea.symm
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint hc.disjoint)
    (Transport.injective_range_of_disjoint hc₀.disjoint) ec.symm
  have hxm' : x ∈ torus (range ∘ a) ∩ torus (range ∘ c) :=
    ⟨torus_eq_of_equiv σ hσ hxm.1, torus_eq_of_equiv τ hτ hxm.2⟩
  obtain ⟨p, hp, hcls⟩ := h
  refine ⟨hl₀.of_range_eq ha₀ ha ea, hu₀.of_range_eq hc₀ hc ec, hxm', p, hp,
    SpinClass.isGeneratorSpinClass_of_range_eq σ.symm τ.symm (Equiv.refl _) (fun i => ?_)
      (fun j => ?_) (fun _ => rfl) hcls⟩
  · show range (A.map ∘ a i) = range (A.map ∘ a₀ (σ.symm i))
    rw [range_comp, range_comp]
    exact congrArg _ ((hσ (σ.symm i)).trans (congrArg (range ∘ a) (σ.apply_symm_apply i))).symm
  · show range (A.map ∘ c j) = range (A.map ∘ c₀ (τ.symm j))
    rw [range_comp, range_comp]
    exact congrArg _ ((hτ (τ.symm j)).trans (congrArg (range ∘ c) (τ.apply_symm_apply j))).symm

/-- On the circles of the stage it is the set of the class. -/
theorem mem_spinTuples_lower_upper {x : A.diagram.Generator} :
    x.1 ∈ A.spinTuples s A.diagram.lower A.diagram.upper ↔ x ∈ A.spinSet s := by
  rw [mem_spinTuples_iff (isDiagramFamily_lower _) (isDiagramFamily_upper _) A.diagram.transverse]
  exact ⟨fun ⟨_, _, _, p, hp, h⟩ => ⟨p, hp, h⟩,
    fun ⟨p, hp, h⟩ => ⟨A.placed.lower_null, A.placed.upper_null, x.2, p, hp, h⟩⟩

/-- The surface lies in the two closed sides. -/
theorem map_mem_sides (A : Stage M) :
    (∀ q, A.map q ∈ closure A.side) ∧ ∀ q, A.map q ∈ A.sideᶜ :=
  ⟨fun q => (A.map_mem_level q).1, fun q => (A.map_mem_level q).2⟩

/-- The surface of a stage at a side is preconnected. -/
theorem preconnectedSpace_surface (hA : IsSide A.side) : PreconnectedSpace A.diagram.Surface := by
  have hC := (A.isComplexHeegaardDiagram hA).complexStructure
  refine ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ, hC.range_eq]
  exact hC.isHeegaardSplitting.isConnected_inter.isPreconnected

variable [ConnectedSpace M.carrier]

/-- **Classes of discs keep the label.** -/
theorem isClassClosed_spinTuples (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hx : CurveFamily.Crosses a c) :
    FlavourLevels.IsClassClosed (withCircles ha hc hx) (Subtype.val ⁻¹' A.spinTuples s a c) := by
  intro x y hxy
  have key : ∀ (hl : A.BoundsDiscs (closure A.side) a) (hu : A.BoundsDiscs A.sideᶜ c),
      (x ∈ (A.withFamilies ha hc hx hl hu).spinSet s ↔
        y ∈ (A.withFamilies ha hc hx hl hu).spinSet s) := fun hl hu =>
    isClassClosed_spinSet (A := A.withFamilies ha hc hx hl hu) hA s x y hxy
  simp only [mem_preimage, mem_spinTuples_iff ha hc hx]
  exact ⟨fun ⟨hl, hu, _, h⟩ => ⟨hl, hu, y.2, (key hl hu).1 h⟩,
    fun ⟨hl, hu, _, h⟩ => ⟨hl, hu, x.2, (key hl hu).2 h⟩⟩

/-- **Common points of two bounding systems have a class.** -/
theorem exists_mem_spinTuples (hA : IsSide A.side) (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hx : CurveFamily.Crosses a c)
    (hl : A.BoundsDiscs (closure A.side) a) (hu : A.BoundsDiscs A.sideᶜ c)
    {x : SymmetricProductSpace A.diagram.Surface A.diagram.d}
    (hxm : x ∈ torus (range ∘ a) ∩ torus (range ∘ c)) : ∃ t, x ∈ A.spinTuples t a c :=
  let ⟨t, ht, _⟩ := existsUnique_mem_spinSet (A := A.withFamilies ha hc hx hl hu) hA ⟨x, hxm⟩
  ⟨t, (mem_spinTuples_iff ha hc hx).2 ⟨hl, hu, hxm, ht⟩⟩

/-- A tuple has one class. -/
theorem eq_of_mem_spinTuples (hA : IsSide A.side) (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hx : CurveFamily.Crosses a c)
    {x : SymmetricProductSpace A.diagram.Surface A.diagram.d} (hs : x ∈ A.spinTuples s a c)
    (ht : x ∈ A.spinTuples t a c) : s = t := by
  obtain ⟨hl, hu, hxm, hs⟩ := (mem_spinTuples_iff ha hc hx).1 hs
  obtain ⟨_, _, _, ht⟩ := (mem_spinTuples_iff ha hc hx).1 ht
  exact (existsUnique_mem_spinSet (A := A.withFamilies ha hc hx hl hu) hA ⟨x, hxm⟩).unique hs ht

/-- Respect of two tuples in one direction, for every class, gives both. -/
theorem mem_spinTuples_iff_of_forall (hA : IsSide A.side) (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hx : CurveFamily.Crosses a c)
    (ha' : IsDiagramFamily A.diagram a') (hc' : IsDiagramFamily A.diagram c')
    (hx' : CurveFamily.Crosses a' c')
    {x y : SymmetricProductSpace A.diagram.Surface A.diagram.d}
    (hxm : x ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hback : A.BoundsDiscs (closure A.side) a' → A.BoundsDiscs A.sideᶜ c' →
      A.BoundsDiscs (closure A.side) a ∧ A.BoundsDiscs A.sideᶜ c)
    (h : ∀ t, x ∈ A.spinTuples t a c → y ∈ A.spinTuples t a' c') :
    x ∈ A.spinTuples s a c ↔ y ∈ A.spinTuples s a' c' := by
  refine ⟨h s, fun hy => ?_⟩
  obtain ⟨hl', hu', -, -⟩ := (mem_spinTuples_iff ha' hc' hx').1 hy
  obtain ⟨hl, hu⟩ := hback hl' hu'
  obtain ⟨t, ht⟩ := exists_mem_spinTuples hA ha hc hx hl hu hxm
  obtain rfl := eq_of_mem_spinTuples hA ha' hc' hx' hy (h t ht)
  exact ht

end FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage
