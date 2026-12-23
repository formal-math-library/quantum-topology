/-
Lattice models of sutured pieces and the induction along the hierarchy.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Twin
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Slope
import Canon.Other.Proofs.Lemmas.Knot.SphereThree

/-!
# Lattice models of sutured pieces

A region between lattice sheets has roundings in space, one for each width of overlap: the points
whose smoothed share of cubes of their sector is at least fifteen sixteenths.  A sutured piece is
modelled in the region when a diffeomorphism carries it to the rounding, the sign is that of the
faces where only one sign is near, and elsewhere it grows along one tangential direction at each
vertex, along which the share of the positive faces does not fall against that of the negative
ones.  A region is a product relative to its signs if for either sign a path connected part of
its rounding sees that sign and carries all its loops.
A piece has lattice completions if every region modelling it can be completed by finer sheets of
higher levels to regions that are balls with one suture or products relative to their signs.  It has
collared completions if this holds of the models in collared regions; these pass from children to
parents along a sheet.

## Main definitions

* `FloerLinks.Lattice.roundedSide`, `FloerLinks.Lattice.balanceSlope`,
  `FloerLinks.Lattice.IsModel`
* `FloerLinks.Lattice.HasCompletion`, `FloerLinks.Lattice.HasCollaredCompletion`
* `FloerLinks.Lattice.PassesToParents`

## Main results

* `FloerLinks.Lattice.hasCompletion_of_hierarchy`
-/

noncomputable section

open Set Metric Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- Space, in which the lattice lies. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinate of space along the normal of a plane, in the order of
`Grid.Cubical.latticePoint`. -/
def axisIndex : Plane → Fin 3
  | .yz => 1
  | .xz => 0
  | .xy => 2

/-- Different planes have different axes. -/
theorem axisIndex_injective : Function.Injective axisIndex := by
  intro p q h
  cases p <;> cases q <;> simp [axisIndex] at h ⊢

variable (N : ℕ) (κ : ℝ)

/-- A point of space in the units and the order of axes of the lattice of mesh `1 / N`. -/
def latticeCoords (y : Space) : ℝ × ℝ × ℝ :=
  (y 1 * N, y 0 * N, y 2 * N)

/-- The vertex of mesh `1 / N` nearest to a point of space. -/
def vertexNear (y : Space) : Vertex := nearestVertex (latticeCoords N y)

/-- The octant of a point at its nearest vertex. -/
def octantOf (y : Space) : Octant :=
  let u := fun p => decide ((normalCoord p (vertexNear N y) : ℝ) ≤ pointCoord p (latticeCoords N y))
  (u .yz, u .xz, u .xy)

/-- The cube of a point. -/
def cubeOf (y : Space) : Vertex := octantCube (vertexNear N y) (octantOf N y)

/-- The coordinates of the lattice magnified `1 / κ` times about a vertex. -/
def magnified (v : Vertex) (y : Space) : ℝ × ℝ × ℝ :=
  (v.x + (y 1 * N - v.x) / κ, v.y + (y 0 * N - v.y) / κ, v.z + (y 2 * N - v.z) / κ)

/-- Mesh coordinates along an axis. -/
theorem pointCoord_latticeCoords {N : ℕ} (q : Plane) (y : Space) :
    pointCoord q (latticeCoords N y) = y (axisIndex q) * N := by
  cases q <;> rfl

/-- The nearest vertex coordinate by coordinate. -/
theorem normalCoord_vertexNear {N : ℕ} (p : Plane) (y : Space) :
    normalCoord p (vertexNear N y) = ⌊y (axisIndex p) * N + 1 / 2⌋ := by
  cases p <;> rfl

/-- A magnified coordinate less that of the vertex. -/
theorem magnified_sub {N : ℕ} {κ : ℝ} (v : Vertex) (p : Plane) (y : Space) :
    pointCoord p (magnified N κ v y) - normalCoord p v =
      (y (axisIndex p) * N - normalCoord p v) / κ := by
  cases p <;> simp [magnified, pointCoord, normalCoord, axisIndex]

/-- The smoothed indicator of a sector in space, with overlap `κ / 4` of the mesh to each side. -/
def sectorValue (sheets : Set Square) (v : Vertex) (o₀ : Octant) (y : Space) : ℝ :=
  sectorFun sheets v o₀ (magnified N κ v y)

/-- A point is in the overlap on the axis normal to a plane: neither share of that axis is zero. -/
def IsInOverlap (y : Space) (p : Plane) : Prop :=
  |pointCoord p (magnified N κ (vertexNear N y) y) - normalCoord p (vertexNear N y)| < 1 / 4

/-- The points of a region whose share of it is at least fifteen sixteenths. -/
def roundedPart (sheets : Set Square) (c₀ : Vertex) : Set Space :=
  {y | SameRegion sheets c₀ (cubeOf N y) ∧
    15 / 16 ≤ sectorValue N κ sheets (vertexNear N y) (octantOf N y) y}

/-- The rounding of a region in the three-sphere. -/
def roundedSide (sheets : Set Square) (c₀ : Vertex) : Set SphereThree :=
  closure (Canon.toSphereThree '' roundedPart N κ sheets c₀)

/-- Every face of the sector near a point has the given negativity. -/
def IsPureAt (L : Layout) (y : Space) (b : Bool) : Prop :=
  ∀ o p, SameSector L.sheets (vertexNear N y) (octantOf N y) o →
    IsExposed L.sheets (vertexNear N y) o p →
    0 < octantWeight (vertexNear N y) o (magnified N κ (vertexNear N y) y) →
    0 < octantWeight (vertexNear N y) (o.flip p) (magnified N κ (vertexNear N y) y) →
    (IsNegFace L.sheets L.neg (vertexNear N y) o p ↔ b = true)

/-- The slope along a vector of the ratio of the sign share to the face share near a point, times
the square of the face share. -/
def balanceSlope (L : Layout) (y w : Space) : ℝ :=
  faceShare L.sheets (vertexNear N y) (octantOf N y) (magnified N κ (vertexNear N y) y) *
      fderiv ℝ (fun z => signShare L.sheets L.neg (vertexNear N y) (octantOf N y)
        (magnified N κ (vertexNear N y) z)) y w -
    signShare L.sheets L.neg (vertexNear N y) (octantOf N y) (magnified N κ (vertexNear N y) y) *
      fderiv ℝ (fun z => faceShare L.sheets (vertexNear N y) (octantOf N y)
        (magnified N κ (vertexNear N y) z)) y w

/-- The diffeomorphism carries the piece to the rounding of the region, with the signs of the
faces. -/
structure IsModel (L : Layout) (c₀ : Vertex) (P : Piece SphereThree)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) : Prop where
  /-- The overlap is positive. -/
  pos : 0 < κ
  /-- The overlap is at most a quarter of the mesh to each side. -/
  le_one : κ ≤ 1
  /-- The side is the rounding. -/
  side : e '' P.side = roundedSide N κ L.sheets c₀
  /-- The edge is the boundary of the rounding. -/
  edge : e '' P.edge = frontier (roundedSide N κ L.sheets c₀)
  /-- Next to negative faces only, the sign is negative. -/
  sign_neg : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → IsPureAt N κ L y true →
    P.sign x < 0
  /-- Next to positive faces only, the sign is positive. -/
  sign_pos : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → IsPureAt N κ L y false →
    0 < P.sign x
  /-- Where both signs are near, the sign grows along a tangent vector supported on the axes of
  the overlap, and the balance of the faces does not fall along it. -/
  transverse : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → ¬IsPureAt N κ L y true →
    ¬IsPureAt N κ L y false → ∃ w : Space, (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) ∧
      fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 ∧
        0 < fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y w ∧
          0 ≤ balanceSlope N κ L y w

/-- The rounding at overlap `κ` is a product relative to either sign: a path connected part of its
boundary, near faces of that sign everywhere and containing the points next to that sign only,
carries all loops of the rounding. -/
def IsProductAt (L : Layout) (c : Vertex) : Prop :=
  ∀ b : Bool, ∃ A : Set SphereThree,
    A ⊆ frontier (roundedSide N κ L.sheets c) ∧ IsPathConnected A ∧
      (∀ y, Canon.toSphereThree y ∈ A → ¬IsPureAt N κ L y !b) ∧
      (∀ y, Canon.toSphereThree y ∈ frontier (roundedSide N κ L.sheets c) →
        IsPureAt N κ L y b → Canon.toSphereThree y ∈ A) ∧
      ∀ a ∈ A, ∀ p : Path a a, range p ⊆ roundedSide N κ L.sheets c →
        ∃ q : Path a a, range q ⊆ A ∧ ∃ F : Path.Homotopy p q,
          range F ⊆ roundedSide N κ L.sheets c

/-- The region is a product relative to its signs at some overlap. -/
def IsProductRegion (L : Layout) (c : Vertex) : Prop :=
  ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ IsProductAt N κ L c

/-- The region of a cube is finished: a ball with one suture or a product relative to its signs. -/
def IsFinishedRegion (L : Layout) (c : Vertex) : Prop :=
  (∃ (P : Piece SphereThree) (κ : ℝ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree),
    P.IsTaut ∧ Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsConnected P.sutures ∧ IsModel N κ L c P e) ∨ IsProductRegion N L c

/-- Every region that models the piece is completed by finer sheets of higher levels to regions
that are finished; if the layout is sampled with the region open, it stays so with the region
closed. -/
def HasCompletion (P : Piece SphereThree) : Prop :=
  ∀ N κ L c₀ e, 0 < N → Layout.IsRegular L → IsModel N κ L c₀ P e →
    ∃ M L', L.IsExtension L' M c₀ ∧ L'.IsRegular ∧ (L.IsBalanced → L'.IsBalanced) ∧
      (∀ K, c₀ ∉ K → L.IsSampled K →
        L'.IsSampled ({c | coarseCube M c ∈ K} ∪ {c | SameRegion L.sheets c₀ (coarseCube M c)})) ∧
      ∀ c, SameRegion L.sheets c₀ (coarseCube M c) → IsFinishedRegion (N * M) L' c

/-- Every region that models the piece is completed by finer sheets of higher levels to regions
that are finished; if the layout is sampled with the region open and collared, it stays sampled
with the region closed. -/
def HasCollaredCompletion (P : Piece SphereThree) : Prop :=
  ∀ N κ L c₀ e, 0 < N → Layout.IsRegular L → IsModel N κ L c₀ P e →
    ∃ M L', L.IsExtension L' M c₀ ∧ L'.IsRegular ∧ (L.IsBalanced → L'.IsBalanced) ∧
      (∀ K S next, c₀ ∉ K → L.IsSampledAt K S next → L.IsCollaredAt S next c₀ →
        L'.IsSampled ({c | coarseCube M c ∈ K} ∪ {c | SameRegion L.sheets c₀ (coarseCube M c)})) ∧
      ∀ c, SameRegion L.sheets c₀ (coarseCube M c) → IsFinishedRegion (N * M) L' c

/-- Being in one region makes the same rounding. -/
theorem roundedSide_eq_of_sameRegion {sheets : Set Square} {c₀ c : Vertex}
    (h : SameRegion sheets c₀ c) : roundedSide N κ sheets c = roundedSide N κ sheets c₀ := by
  have : roundedPart N κ sheets c = roundedPart N κ sheets c₀ :=
    Set.ext fun y => and_congr_left fun _ => ⟨h.trans, h.symm.trans⟩
  rw [roundedSide, roundedSide, this]

variable {N κ}

/-- A model in a region is one in the region of each of its cubes. -/
theorem IsModel.of_sameRegion {L : Layout} {c₀ c : Vertex} {P : Piece SphereThree}
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (h : IsModel N κ L c₀ P e)
    (hc : SameRegion L.sheets c₀ c) : IsModel N κ L c P e :=
  { h with
    side := h.side.trans (roundedSide_eq_of_sameRegion N κ hc).symm
    edge := h.edge.trans (by rw [roundedSide_eq_of_sameRegion N κ hc]) }

/-- A ball with one suture needs no further sheets. -/
theorem hasCompletion_of_ball {P : Piece SphereThree} (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) : HasCompletion P := by
  intro N κ L c₀ e _ hreg hm
  refine ⟨1, L, L.isExtension_self c₀, hreg, id,
    fun K _ hK => ?_, fun c hc => ?_⟩
  · have h1 : ∀ c : Vertex, coarseCube 1 c = c := fun c => by simp [coarseCube]
    simpa only [h1, Set.ofPred_mem_eq] using hK.close_region c₀
  have hc' : SameRegion L.sheets c₀ c := by simpa [coarseCube] using hc
  rw [Nat.mul_one]
  exact .inl ⟨P, κ, e, ht, he, hs, hm.of_sameRegion hc'⟩

/-- Completions of collared regions serve every model too. -/
theorem HasCompletion.collared {P : Piece SphereThree} (h : HasCompletion P) :
    HasCollaredCompletion P := fun N κ L c₀ e hN hreg hm => by
  obtain ⟨M, L', hext, hreg', hbal, hsam, hfin⟩ := h N κ L c₀ e hN hreg hm
  exact ⟨M, L', hext, hreg', hbal, fun K S next hK hs _ => hsam K hK ⟨S, next, hs⟩, hfin⟩

/-- A piece cut along a sheet with a reaching rim has collared completions as soon as its children
of some admissible width have, and a piece has completions as soon as its twins have collared
ones. -/
structure PassesToParents : Prop where
  /-- Collared completions pass along a sheet. -/
  step : ∀ (P : Piece SphereThree) (φ : SphereThree → ℂ) (ε : ℝ), P.IsTaut → P.HasEdgeSutures →
    P.filled = ∅ → P.IsSheet φ → P.MeetsEdge φ → P.HasReachingRim φ →
    P.IsAdmissibleWidth φ ε →
    (∀ P', P.IsChildOfWidth φ ε P' →
      P'.IsTaut ∧ P'.HasEdgeSutures ∧ HasCollaredCompletion P') → HasCollaredCompletion P
  /-- A piece with collared completions of all twins has completions. -/
  collar : ∀ P : Piece SphereThree, P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
    (∀ P₁, IsTwin P P₁ → HasCollaredCompletion P₁) → HasCompletion P

/-- A stage of a piece with connected edge and a suture has a suture on every edge component. -/
theorem hasEdgeSutures_of_isStage {P₀ P : Piece SphereThree} (hP : IsStage P₀ P)
    (hE₀ : IsConnected P₀.edge) (hs₀ : P₀.sutures.Nonempty) : P.HasEdgeSutures := fun _ hx => by
  have : SimplyConnectedSpace SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  obtain ⟨w, hw⟩ := hP.sutures_nonempty hs₀
  exact ⟨w, (hP.isConnected_edge hE₀).isPreconnected.subset_connectedComponentIn hx subset_rfl
    hw.1, hw⟩

/-- **Lattice completions along the hierarchy**, granted that they pass to parents. -/
theorem hasCompletion_of_hierarchy (h : PassesToParents) {P₀ : Piece SphereThree}
    (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge) (hs₀ : P₀.sutures.Nonempty)
    (hf₀ : P₀.filled = ∅) : HasCompletion P₀ := by
  refine h.collar P₀ h₀ (hasEdgeSutures_of_isStage .refl hE₀ hs₀) hf₀ fun P₁ hP₁ => ?_
  have h₁ := hP₁.isTaut h₀
  have hE₁ : IsConnected P₁.edge := by rwa [hP₁.edge_eq]
  have hs₁ : P₁.sutures.Nonempty := by rwa [hP₁.sutures_eq]
  have hf₁ : P₁.filled = ∅ := hP₁.2.1.trans hf₀
  have : SimplyConnectedSpace SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  refine property_of_hierarchy h₁ hE₁ hs₁ hf₁ (fun P φ ε hP ht hg hr hε hC => ?_)
    fun _ _ ht he hs => (hasCompletion_of_ball ht he hs).collared
  have hcut := hg.isCutting ht (hP.isConnected_edge hE₁) (hP.sutures_nonempty hs₁)
  exact h.step P φ ε ht (hasEdgeSutures_of_isStage hP hE₁ hs₁) (hP.filled_eq_empty hf₁) hg.1
    hg.2.1 hr hε fun P' hP' => ⟨hcut.2.2.2.1 P' ⟨ε, hP'⟩, hasEdgeSutures_of_isStage
      (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2.1 ⟨ε, hP'⟩) hE₁ hs₁,
      hC P' hP'⟩

end FloerLinks.Lattice

end
