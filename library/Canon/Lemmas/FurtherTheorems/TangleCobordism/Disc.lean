import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Plane

/-!
# Marked frames matched outside a region of the plane

An elementary cobordism between two frames changes the first one only over a region of the plane.
Here the marks on the links of the frames are matched outside that region by their places.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsReidemeisterStepIn`, `FurtherTheorems.TangleCobordism.IsBirthStepIn`,
  `FurtherTheorems.TangleCobordism.IsDeathStepIn`, `FurtherTheorems.TangleCobordism.IsSaddleStepIn`: steps
  inside a given region.
* `FurtherTheorems.TangleCobordism.MarksMatchedOff`: marks matched outside a region.
* `FurtherTheorems.TangleCobordism.MarksAgreeOff`: the same marks off a region, and few marks in it.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The cobordism `E` between the frames `F` and `G` is one Reidemeister move inside the closed disc
with centre `c` and radius `r`, followed by the step `s`. -/
def IsReidemeisterStepIn (F : Knot.Frame X) (G : Knot.Frame Y)
    (E : Knot.LinkCobordism F.link G.link) (s : Knot.MovieStep X Y) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : Prop :=
  ∃ (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (D : Diagram.PlaneDiagram F.n) (t₀ : ℝ),
    Knot.IsTrace F G E Φ e ∧ D.IsProjectionOf (Φ 1) ∧ 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∃ D' : Diagram.PlaneDiagram F.n, D'.IsProjectionOf (Φ t)) ↔ t ≠ t₀) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ Knot.vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ Knot.vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ Knot.vertCylinder (Metric.closedBall c r))) ∧
    ((∃ i a b u v, F.diagram.AddsKink D c r i a b u v ∨ D.AddsKink F.diagram c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.diagram.AddsBigon D c r i j a b a' b' p q ∨
        D.AddsBigon F.diagram c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z') ∧
    Knot.TracksFamily F G Φ e s

/-- A Reidemeister step takes place inside some disc. -/
theorem isReidemeisterStep_iff {F : Knot.Frame X} {G : Knot.Frame Y}
    {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} :
    Knot.IsReidemeisterStep F G E s ↔ ∃ c r, IsReidemeisterStepIn F G E s c r :=
  ⟨fun ⟨Φ, e, D, c, r, t₀, h⟩ => ⟨c, r, Φ, e, D, t₀, h⟩,
    fun ⟨c, r, Φ, e, D, t₀, h⟩ => ⟨Φ, e, D, c, r, t₀, h⟩⟩

/-- The cobordism `E` between the frames `F` and `G` is the birth of a circle inside the closed disc
with centre `c` and radius `r`, followed by the step `s`. -/
def IsBirthStepIn (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link)
    (s : Knot.MovieStep X Y) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (h t₀ : ℝ) (ρ : ℝ → ℝ), 0 < r ∧ 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ‖Diagram.vertProj x - c‖ ^ 2 = ρ t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (t < t₀ → ρ t < 0) ∧ (t₀ < t → 0 < ρ t ∧ ρ t < r ^ 2)) ∧
    Knot.TracksStatic F G s

/-- A birth takes place inside some disc. -/
theorem isBirthStep_iff {F : Knot.Frame X} {G : Knot.Frame Y}
    {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} :
    Knot.IsBirthStep F G E s ↔ ∃ c r, IsBirthStepIn F G E s c r :=
  Iff.rfl

/-- The cobordism `E` between the frames `F` and `G` is the death of a circle inside the closed disc
with centre `c` and radius `r`, followed by the step `s`. -/
def IsDeathStepIn (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link)
    (s : Knot.MovieStep X Y) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (h t₀ : ℝ) (ρ : ℝ → ℝ), 0 < r ∧ 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ‖Diagram.vertProj x - c‖ ^ 2 = ρ t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (t < t₀ → 0 < ρ t ∧ ρ t < r ^ 2) ∧ (t₀ < t → ρ t < 0)) ∧
    Knot.TracksStatic F G s

/-- A death takes place inside some disc. -/
theorem isDeathStep_iff {F : Knot.Frame X} {G : Knot.Frame Y}
    {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} :
    Knot.IsDeathStep F G E s ↔ ∃ c r, IsDeathStepIn F G E s c r :=
  Iff.rfl

/-- The cobordism `E` between the frames `F` and `G` is a saddle over the image of the square under
the affine bijection `e` of the plane, followed by the step `s`. -/
def IsSaddleStepIn (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link)
    (s : Knot.MovieStep X Y) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (h t₀ : ℝ) (γ : ℝ → ℝ → ℝ), 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (e '' Knot.unitSquare) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (e '' Knot.unitSquare) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ∃ z, e z = Diagram.vertProj x ∧ z 0 ^ 2 = γ (z 1) t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (-1 : ℝ) 1, γ q t < 1) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, (t < t₀ → Knot.IsThroughProfile fun q => γ q t) ∧
        (t₀ < t → Knot.IsCutProfile fun q => γ q t)) ∨
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (t < t₀ → Knot.IsCutProfile fun q => γ q t) ∧
        (t₀ < t → Knot.IsThroughProfile fun q => γ q t)) ∧
    Knot.TracksStatic F G s

/-- A saddle takes place over the image of the square under some affine bijection. -/
theorem isSaddleStep_iff {F : Knot.Frame X} {G : Knot.Frame Y}
    {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} :
    Knot.IsSaddleStep F G E s ↔ ∃ e, IsSaddleStepIn F G E s e :=
  Iff.rfl

/-- Off the region `V` of the plane the two frames have the same marks, and `τ` matches these. -/
structure MarksMatchedOff {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*} [Finite ι]
    [Finite ι'] (M : PlacedMarks (framePlacement F) ι) (M' : PlacedMarks (framePlacement G) ι')
    (τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar) (V : Set (EuclideanSpace ℝ (Fin 2))) :
    Prop where
  /-- Matched marks are the marks at one point off `V`. -/
  mem_iff : ∀ x x', x' ∈ τ x ↔
    planePoint F (M.mark (M.linkIndex x)) = planePoint G (M'.mark (M'.linkIndex x')) ∧
      planePoint F (M.mark (M.linkIndex x)) ∉ V
  /-- Every mark of the first frame off `V` is matched. -/
  exists_mem : ∀ x, planePoint F (M.mark (M.linkIndex x)) ∉ V → ∃ x', x' ∈ τ x
  /-- Every mark of the second frame off `V` is matched. -/
  exists_mem' : ∀ x', planePoint G (M'.mark (M'.linkIndex x')) ∉ V → ∃ x, x' ∈ τ x

/-- Off the interior `V` of the region `U` the two frames have the same marks, which `τ` matches,
the diagrams cross the boundary of `U` in marks, and over `V` there are only the marks that must be:
no arc between consecutive marks has an end there. -/
structure MarksAgreeOff {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*} [Finite ι] [Finite ι']
    (M : PlacedMarks (framePlacement F) ι) (M' : PlacedMarks (framePlacement G) ι')
    (τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar) (U V : Set (EuclideanSpace ℝ (Fin 2))) :
    Prop extends MarksMatchedOff M M' τ V where
  /-- The first diagram crosses the boundary of `U` in marks. -/
  exists_mark : ∀ i θ, F.diagram i θ ∈ U \ V → ∃ x, M.mark x = circlePoint i θ
  /-- No arc of the first frame has an end over `V`. -/
  notMem : ∀ x ∈ M.linkMarking.linkArcs, planePoint F (M.mark (M.linkIndex x.1)) ∉ V ∧
    planePoint F (M.mark (M.linkIndex x.2)) ∉ V
  /-- No arc of the second frame has an end over `V`. -/
  notMem' : ∀ x ∈ M'.linkMarking.linkArcs, planePoint G (M'.mark (M'.linkIndex x.1)) ∉ V ∧
    planePoint G (M'.mark (M'.linkIndex x.2)) ∉ V

end FurtherTheorems.TangleCobordism
