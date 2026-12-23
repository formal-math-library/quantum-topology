/-
Nice diagrams of supporting open books with their contact generators.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModel
import Canon.Lemmas.FloerAnalysis.BDC.SignedCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram

/-!
# Contact codes

A contact code of a contact structure is a nice admissible diagram, as a cell code, of an open book
that supports the structure.  The crossings in the strips about the basis of arcs form its contact
generator.  In the complex of an L-space the question is whether this generator has the sign of the
Euler characteristic.

## Main definitions

* `FurtherProofs.TautFoliation.ContactCode`: the contact codes of a contact structure.
* `FurtherProofs.TautFoliation.ContactCode.generator`: the contact generator.
* `FurtherProofs.TautFoliation.ContactCode.HasRightSign`: its sign is that of the sum.
-/

open Set Function HeegaardFloer FloerAnalysis.BDC FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A *contact code* of the contact form `α`: an open book that supports it, with tubes, a page turn
and strips about a basis of arcs, their diagram and a nice admissible cell code of this diagram. -/
structure ContactCode (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) where
  /-- The number of components of the binding. -/
  n : ℕ
  /-- The binding. -/
  binding : Knot.Link (𝓡 3) M n
  /-- The angle of the pages. -/
  angle : M → ℂ
  /-- The open book supports the contact structure. -/
  isSupportingOpenBook : Manifold3.IsSupportingOpenBook o α binding angle
  /-- Tubes about the binding. -/
  tube : Knot.Tube binding
  /-- The tubes are positive. -/
  preservesOrientation : tube.PreservesOrientation o
  /-- In the tubes the angle of the pages is that of the disc. -/
  angle_tube : ∀ i t (w : ℂ), w ≠ 0 → angle (tube i (t, w)) = w / (‖w‖ : ℂ)
  /-- The page turn. -/
  turn : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M
  /-- The page turn is smooth. -/
  contMDiff_turn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => turn p.1 p.2
  /-- The page turn is a flow. -/
  turn_add : ∀ s t x, turn (s + t) x = turn s (turn t x)
  /-- It turns the pages. -/
  isPageTurn : IsContactDiagram.IsPageTurn binding angle fun t => (turn t).toHomeomorph
  /-- It rotates the tubes. -/
  turn_tube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
    turn u (tube i p) = tube i (p.1, (Circle.exp u : ℂ) * p.2)
  /-- The genus of the diagram. -/
  g : ℕ
  /-- The strips about the basis of arcs. -/
  strip : Fin g → ℝ × ℝ → M
  /-- The length of the straight ends of the strips. -/
  δ : ℝ
  /-- The height of the level arcs. -/
  c : ℝ
  /-- The lower body. -/
  lowerBody : Set M
  /-- The upper body. -/
  upperBody : Set M
  /-- The lower circles. -/
  lower : Fin g → Circle → M
  /-- The upper circles. -/
  upper : Fin g → Circle → M
  /-- The basepoint. -/
  basepoint : M
  /-- The diagram is one of the open book. -/
  isBookDiagram : IsBookDiagram angle tube δ (turn π) c strip lowerBody upperBody lower upper
    basepoint
  /-- It is a Heegaard diagram. -/
  isHeegaardDiagram : Manifold3.IsHeegaardDiagram g lowerBody upperBody lower upper
  /-- The number of crossings. -/
  m : ℕ
  /-- The other end of an arc. -/
  edge : Fin m × ZMod 4 → Fin m × ZMod 4
  /-- The circles through a crossing. -/
  circ : Fin m × Bool → Fin g
  /-- The corners at the basepoint. -/
  corners : Finset (Fin m × ZMod 4)
  /-- The crossings. -/
  pt : Fin m → M
  /-- The charts at the crossings. -/
  chart : Fin m → OpenPartialHomeomorph ↥(lowerBody ∩ upperBody) ℂ
  /-- The code is read off the diagram. -/
  isReadOff : IsReadOff (lowerBody ∩ upperBody) (uncurry lower) (uncurry upper) basepoint edge circ
    corners pt chart
  /-- The code is nice. -/
  hasBigonSquareFaces : HasBigonSquareFaces edge corners
  /-- The code is admissible. -/
  isAdmissibleCode : IsAdmissibleCode edge corners

namespace ContactCode

variable (D : ContactCode o α)

open Classical in
/-- The contact generator consists of the crossings in the strips. -/
def generator : Finset (Fin D.m) :=
  {p | ∃ i, D.pt p = D.strip i (crossTime D.c, stripHeight D.c)}

variable {D} in
theorem mem_generator {p : Fin D.m} :
    p ∈ D.generator ↔ ∃ i, D.pt p = D.strip i (crossTime D.c, stripHeight D.c) := by
  simp [generator]

/-- In every strip there is one crossing, on the two circles of this strip. -/
theorem exists_crossing (i : Fin D.g) :
    ∃ p, D.pt p = D.strip i (crossTime D.c, stripHeight D.c) ∧ ∀ s, D.circ (p, s) = i := by
  have hc := D.isBookDiagram.abs_lt
  have hct : crossTime D.c ∈ Icc (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec hc).2.1.le (mem_image_of_mem _ (by norm_num))
  have hlow : D.strip i (crossTime D.c, stripHeight D.c) ∈ range (D.lower i) :=
    (D.isBookDiagram.range_lower i).ge (Or.inl ⟨crossTime D.c, hct, by rw [← climb_crossTime hc]⟩)
  have hup : D.strip i (crossTime D.c, stripHeight D.c) ∈ range (D.upper i) :=
    (D.isBookDiagram.range_upper i).ge (Or.inl ⟨crossTime D.c, hct, rfl⟩)
  obtain ⟨p, hp⟩ := (D.isReadOff.crossings.2 _).2
    ⟨hlow.imp' (Prod.mk i) fun _ => id, hup.imp' (Prod.mk i) fun _ => id⟩
  obtain ⟨⟨u, hu⟩, v, hv⟩ := D.isReadOff.circles p
  refine ⟨p, hp, fun s => by_contra fun h => ?_⟩
  cases s
  · exact disjoint_left.1 (D.isHeegaardDiagram.lower_disjoint h) ⟨u, hu⟩ (hp ▸ hlow)
  · exact disjoint_left.1 (D.isHeegaardDiagram.upper_disjoint h) ⟨v, hv⟩ (hp ▸ hup)

/-- The contact generator is a generator. -/
theorem isGenerator_generator : IsGenerator D.circ D.generator := by
  intro s i
  obtain ⟨p, hp, hs⟩ := D.exists_crossing i
  refine Finset.card_eq_one.2 ⟨p, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨mem_generator.2 ⟨i, hp⟩, hs s⟩, fun q hq => ?_⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
  obtain ⟨j, hj⟩ := mem_generator.1 h1
  obtain ⟨r, hr, hrs⟩ := D.exists_crossing j
  obtain rfl := D.isReadOff.crossings.1 (hj.trans hr.symm)
  obtain rfl := (hrs s).symm.trans h2
  exact D.isReadOff.crossings.1 (hj.trans hp.symm)

/-- The contact generator *has the right sign*: that of the sum of the signs of all generators.  The
sign of a generator is that of its permutation times those of its crossings, for any orientations
of the circles. -/
def HasRightSign : Prop :=
  ∀ (s : Fin D.m × ZMod 4 → ℤˣ) (sg : {x : Finset (Fin D.m) // IsGenerator D.circ x} → ℤˣ),
    IsEndOrientation D.edge s →
    (∀ x (c : Fin D.g → Fin D.m) (σ : Equiv.Perm (Fin D.g)),
      (∀ i, c i ∈ x.1 ∧ D.circ (c i, true) = i ∧ D.circ (c i, false) = σ i) →
        sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, crossingSign s p) →
    0 < (sg ⟨D.generator, D.isGenerator_generator⟩ : ℤ) * ∑ y, (sg y : ℤ)

end ContactCode

end FurtherProofs.TautFoliation
