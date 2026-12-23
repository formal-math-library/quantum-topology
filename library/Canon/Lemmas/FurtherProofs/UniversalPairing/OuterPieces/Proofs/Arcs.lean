/-
Arcs from the base point of a manifold through its outer pieces to the boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Family

/-!
# The outer pieces and their groups

Let `A` be a three-manifold with boundary `S`, cut along tori.  The outer pieces are those which
meet `S` in a component that is no torus.  Each gets a point, an arc from the base point of `A` to
it, and arcs inside from this point to the components of `S` in the piece.  So the groups of these
components are mapped to the group of the piece, and then to that of `A`.

## Main definitions

* `UniversalPairing.nonTori`: the components of the surface which are no tori.
* `UniversalPairing.OuterPiece`: the pieces at these components.
* `UniversalPairing.OuterArcs`: points in the pieces and arcs.
* `UniversalPairing.OuterArcs.pieceHom`: the homomorphism of the group of a piece.
* `UniversalPairing.OuterArcs.componentHom`: that of the group of a component.

## Main results

* `UniversalPairing.OuterArcs.pieceHom_componentHom`: their composite.
* `UniversalPairing.OuterArcs.mem_pieceArcs_toSurface`: the loops through a piece.
-/

open BordismB Function NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2}

variable (S) in
/-- The components of a surface which are no tori. -/
def nonTori : Set (ConnectedComponents S.carrier) :=
  {c | IsEmpty (connectedComponent (Quotient.out c) ≃ₜ Circle × Circle)}

variable (A : SigmaManifold S) (F : TopBandFamily A.carrier)

/-- The pieces of a manifold which meet its boundary in a component that is no torus. -/
abbrev OuterPiece : Type :=
  ↥(range fun i : nonTori S => F.piece (boundaryInclusion A (Quotient.out i.1)))

/-- The piece at a component of the boundary. -/
abbrev outerPiece (i : nonTori S) : OuterPiece A F := ⟨_, mem_range_self i⟩

variable {A F}

/-- The components of the boundary at an outer piece lie in it. -/
theorem boundaryInclusion_mem_outerPiece {v : OuterPiece A F} (i : {i // outerPiece A F i = v}) :
    ∀ t ∈ connectedComponent (Quotient.out i.1.1), boundaryInclusion A t ∈ v.1 := fun t ht => by
  obtain ⟨i, rfl⟩ := i
  exact boundaryInclusion_mem_piece A F ht

/-- The fundamental group of an outer piece is finitely presented. -/
instance (v : OuterPiece A F) (y : v.1) : Group.IsFinitelyPresented (FundamentalGroup v.1 y) := by
  obtain ⟨_, i, rfl⟩ := v
  exact isFinitelyPresented_piece A (boundaryInclusion_mem_cut A F _) y

/-- The fundamental group of an outer piece embeds in that of the manifold. -/
theorem peripheral_outerPiece_injective {v : OuterPiece A F} {a : A.carrier} {y : v.1}
    (g : Path a (inclusionMap v.1 y)) : Injective (peripheral (inclusionMap v.1) g) := by
  obtain ⟨_, i, rfl⟩ := v
  exact peripheral_piece_injective A g

/-- A component of the boundary in its piece. -/
def outerMap {v : OuterPiece A F} (i : {i // outerPiece A F i = v}) :
    C(connectedComponent (Quotient.out i.1.1), v.1) :=
  componentMap (boundaryInclusion A) (boundaryInclusion_mem_outerPiece i)

variable (A F) in
/-- A point in each outer piece, arcs to these points, and arcs inside the pieces from the points to
the components of the boundary. -/
structure OuterArcs (a : A.carrier) where
  /-- The point of a piece. -/
  point : ∀ v : OuterPiece A F, v.1
  /-- The arc to the point. -/
  arc : ∀ v, Path a (inclusionMap v.1 (point v))
  /-- The arcs inside the piece. -/
  inner : ∀ v (i : {i // outerPiece A F i = v}), Path (point v) (outerMap i (componentPoint _))

namespace OuterArcs

variable {a : A.carrier} (Γ : OuterArcs A F a)

/-- The group of an outer piece in that of the manifold. -/
def pieceHom (v : OuterPiece A F) :
    FundamentalGroup v.1 (Γ.point v) →* FundamentalGroup A.carrier a :=
  peripheral (inclusionMap v.1) (Γ.arc v)

/-- The group of a component of the boundary in that of its piece. -/
def componentHom (v : OuterPiece A F) (i : {i // outerPiece A F i = v}) :
    FundamentalGroup S.carrier (Quotient.out i.1.1) →* FundamentalGroup v.1 (Γ.point v) :=
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  (peripheral (outerMap i) (Γ.inner v i)).comp (componentEquiv _).symm.toMonoidHom

/-- The arc through the piece to a component of the boundary. -/
def toSurface (i : nonTori S) : Path a (boundaryInclusion A (Quotient.out i.1)) :=
  (Γ.arc _).trans ((Γ.inner _ ⟨i, rfl⟩).map (inclusionMap _).continuous)

/-- The group of a component of the boundary is mapped to that of the manifold through its piece. -/
theorem pieceHom_componentHom (v : OuterPiece A F) (i : {i // outerPiece A F i = v})
    (c : FundamentalGroup S.carrier (Quotient.out i.1.1)) :
    Γ.pieceHom v (Γ.componentHom v i c) =
      peripheral (boundaryInclusion A) (Γ.toSurface i.1) c := by
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨i, rfl⟩ := i
  obtain ⟨c, rfl⟩ := (componentEquiv _).surjective c
  refine Eq.trans (congrArg (Γ.pieceHom _) ?_)
    (peripheral_componentMap (boundaryInclusion A) (boundaryInclusion_mem_outerPiece ⟨i, rfl⟩)
      (Γ.arc _) (Γ.inner _ ⟨i, rfl⟩) c)
  exact congrArg (peripheral (outerMap _) (Γ.inner _ ⟨i, rfl⟩)) (MulEquiv.symm_apply_apply _ c)

/-- The arc to a component of the boundary runs through its piece. -/
theorem toSurface_eq (v : OuterPiece A F) (i : {i // outerPiece A F i = v}) :
    Γ.toSurface i.1 = (Γ.arc v).trans ((Γ.inner v i).map (inclusionMap v.1).continuous) := by
  obtain ⟨i, rfl⟩ := i
  rfl

/-- **The loops through an outer piece** along the arcs to two components of the boundary: if both
lie in the piece, they are the group of the piece, and otherwise there are none. -/
theorem mem_pieceArcs_toSurface {i j : nonTori S} {l : FundamentalGroup A.carrier a} :
    l ∈ pieceArcs (outerPiece A F i).1 (Γ.toSurface i) (Γ.toSurface j) ↔
      outerPiece A F j = outerPiece A F i ∧ l ∈ (Γ.pieceHom (outerPiece A F i)).range := by
  by_cases h : outerPiece A F j = outerPiece A F i
  · have key := pieceArcs_trans (Γ.arc (outerPiece A F i)) (Γ.inner _ ⟨i, rfl⟩) (Γ.inner _ ⟨j, h⟩)
    rw [Γ.toSurface_eq _ ⟨i, rfl⟩, Γ.toSurface_eq _ ⟨j, h⟩]
    exact (Set.ext_iff.1 key l).trans (and_iff_right h).symm
  · refine iff_of_false (fun ⟨γ, hγ, _⟩ => h (Subtype.ext ?_)) fun h' => h h'.1
    exact (connectedComponentIn_eq (γ.target ▸ hγ 1)).symm

/-- The image of the loops through an outer piece. -/
theorem mem_image_pieceArcs_toSurface {P : Type*} [Group P]
    (e : FundamentalGroup A.carrier a →* P) {i k : nonTori S} {p : P} :
    p ∈ e '' pieceArcs (outerPiece A F i).1 (Γ.toSurface i) (Γ.toSurface k) ↔
      outerPiece A F k = outerPiece A F i ∧
        p ∈ (e.comp (Γ.pieceHom (outerPiece A F i))).range := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨h, x, rfl⟩ := Γ.mem_pieceArcs_toSurface.1 hl
    exact ⟨h, x, rfl⟩
  · rintro ⟨h, x, rfl⟩
    exact ⟨_, Γ.mem_pieceArcs_toSurface.2 ⟨h, x, rfl⟩, rfl⟩

variable (A F a) in
/-- There are such points and arcs. -/
theorem nonempty [ConnectedSpace A.carrier] : Nonempty (OuterArcs A F a) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have hv (v : OuterPiece A F) : PathConnectedSpace v.1 := by
    obtain ⟨_, i, rfl⟩ := v
    have hi := boundaryInclusion_mem_cut A F (Quotient.out i.1)
    have := connectedSpace_piece A hi
    exact (isTopologicalManifold_piece A hi).pathConnectedSpace
  exact ⟨{
    point := fun v => (hv v).nonempty.some
    arc := fun v => PathConnectedSpace.somePath _ _
    inner := fun v i => PathConnectedSpace.somePath _ _ }⟩

end OuterArcs

end UniversalPairing
