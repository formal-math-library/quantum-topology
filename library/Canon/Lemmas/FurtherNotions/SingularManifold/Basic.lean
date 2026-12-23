import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.CobordismSingularities.Structured.ConeSpaceTuple
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Manifolds with singularities as spaces with closed strata

The bordisms of a singularity datum are given in cut-open form, by strata with corners and
identifications of their walls with pulled back links (`StructuredShape.IsTuple`).  This file
states Definition 4.3.2 of Lurie as it stands on the page, for codimension zero and with the
induction on the length unwound as in Remark 4.3.6, and says when a member of a tuple is the
cut-open form of such a manifold.

A manifold with singularities of the datum `X` is a space `M` with a closed filtration whose open
strata are smooth manifolds `S_j` with a map `q` to the labels of codimension `j` and an isomorphism
of the tangent bundle with `q* ζ_j`.  For every codimension `i + 1` a map `f` from the product of an
interval with the pullback `q* E` of the links is a quotient map onto an open neighbourhood of
`S_(i+1)`, the projection at the end of the interval and elsewhere an open embedding of manifolds
with singularities.

## Conventions

* The interval is `[0, w)` with the stratum at `0`, in place of `(0, 1]` with the stratum at `1`:
  the structure of `M` is that of the product with unit speed along the interval, so the length of
  the interval is part of the data.  It is a positive continuous function that is constant on the
  cones.
* A point with an empty link is a neighbourhood of itself in `M`: the neighbourhood is the quotient
  of the product and the stratum together.
* The links form a bundle of manifolds over a space of labels.  So `q* E` is smooth along the links,
  and the manifold structure of the product is that of `M`: the distance from the stratum, the point
  of the stratum and the change of the distance are smooth.

## Main definitions

* `GluedSpace P`: the space glued from cut-open strata `P`.
* `StratifiedFrames X M`: clauses (i) to (iv) of the definition, the strata.
* `ConeMaps X M`: with the maps `f` of clause (v).
* `ConeMaps.IsSingularManifold`: the properties of clause (v).
* `ConeMaps.IsCutOpen p β φ`: the member `β` of the tuple `p` is the cut-open form of `M`.
-/

open Bundle HigherBord Set Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

/-- One step of the gluing of cut-open strata: from a point of a wall, where a radial coordinate
vanishes, to the point beneath it in the deeper stratum, which keeps the coordinates of that
stratum. -/
inductive IsBeneath {k : ℕ} {T : Type*} (P : Fin (k + 1) → Set ((ℕ → ℝ) × T)) :
    (Σ j, P j) → (Σ j, P j) → Prop
  | mk {i : Fin k} {j : Fin (k + 1)} (hj : (j : ℕ) ≤ i) (x : P j) (y : P i.succ)
      (h0 : x.1.1 (radialCoord k i) = 0)
      (hy : y.1 = ((stratumCoords k ((i : ℕ) + 1)).indicator x.1.1, x.1.2)) :
      IsBeneath P ⟨j, x⟩ ⟨i.succ, y⟩

/-- The space glued from cut-open strata: every wall is collapsed onto the stratum beneath it. -/
def GluedSpace {k : ℕ} {T : Type*} (P : Fin (k + 1) → Set ((ℕ → ℝ) × T)) : Type _ :=
  Quot (IsBeneath P)

namespace GluedSpace

variable {k : ℕ} {T : Type*} {P : Fin (k + 1) → Set ((ℕ → ℝ) × T)}

/-- The glued space has the quotient topology. -/
instance [TopologicalSpace T] : TopologicalSpace (GluedSpace P) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The point of the glued space given by a point of a cut-open stratum. -/
def mk (j : Fin (k + 1)) (x : P j) : GluedSpace P := Quot.mk _ ⟨j, x⟩

/-- The parameter of a point. -/
def param : GluedSpace P → T :=
  Quot.lift (fun x => x.2.1.2) fun _ _ h => by
    obtain ⟨_, x, y, _, hy⟩ := h
    exact (congrArg Prod.snd hy).symm

end GluedSpace

variable {n k : ℕ}

/-- The stratum `j` of a link of codimension `i + 1`, as a codimension. -/
abbrev linkCodim {i : Fin k} (j : Fin ((i : ℕ) + 1)) : Fin (k + 1) :=
  j.castLE (Nat.succ_le_succ i.isLt.le)

/-- A space with strata in the sense of a singularity datum, clauses (i) to (iv): closed strata,
the open strata smooth manifolds of dimension `n - j` with structures in the bundles of the
datum. -/
structure StratifiedFrames (X : StructuredSingularityDatum n k) (M : Type)
    [TopologicalSpace M] where
  /-- The codimension of the open stratum of a point. -/
  codim : M → Fin (k + 1)
  /-- The strata are closed. -/
  isClosed_le_codim : ∀ j, IsClosed {x | j ≤ codim x}
  /-- The open strata are manifolds, -/
  [charted : ∀ j : Fin (k + 1),
    ChartedSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) {x // codim x = j}]
  /-- and these are smooth. -/
  [isManifold : ∀ j : Fin (k + 1), IsManifold (𝓡 (n - (j : ℕ))) ∞ {x // codim x = j}]
  /-- The structure on the tangent vectors of an open stratum. -/
  frame : ∀ j : Fin (k + 1),
    TangentBundle (𝓡 (n - (j : ℕ))) {x // codim x = j} → (X.bundle j).Total
  /-- The structure is continuous. -/
  continuous_frame : ∀ j, Continuous (frame j)
  /-- At every point it is a linear isomorphism onto a fibre. -/
  frame_linear : ∀ (j : Fin (k + 1)) (x : {x // codim x = j}), ∃ (a : (X.bundle j).Base)
    (e : TangentSpace (𝓡 (n - (j : ℕ))) x ≃ₗ[ℝ] (X.bundle j).Fiber a),
    ∀ v, frame j ⟨x, v⟩ = ⟨a, e v⟩

namespace StratifiedFrames

variable {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  (S : StratifiedFrames X M)

/-- The open stratum of codimension `j`. -/
abbrev Stratum (j : Fin (k + 1)) : Type := {x // S.codim x = j}

/-- The open strata are manifolds. -/
instance (j : Fin (k + 1)) : ChartedSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) (S.Stratum j) :=
  S.charted j

/-- The open strata are smooth. -/
instance (j : Fin (k + 1)) : IsManifold (𝓡 (n - (j : ℕ))) ∞ (S.Stratum j) := S.isManifold j

/-- The map `q` of the open stratum of codimension `j` to the labels. -/
noncomputable def label {j : Fin (k + 1)} (x : S.Stratum j) : (X.bundle j).Base :=
  (S.frame j ⟨x, 0⟩).proj

/-- The points of the cut-open stratum `j` of the links at the labels of the stratum of
codimension `i + 1`. -/
def linkPoints (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set ((ℕ → ℝ) × S.Stratum i.succ) :=
  {p | (S.label p.2, (p.1, 0)) ∈ X.toStructuredShape.linkVectors i j}

/-- The pullback `q* E` of the links to the stratum of codimension `i + 1`. -/
abbrev Links (i : Fin k) : Type := GluedSpace (S.linkPoints i)

/-- The points of a cut-open stratum of the links that are on none of its walls: those of the open
stratum. -/
def openLinkPoints (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set (S.linkPoints i j) :=
  {p | ∀ i' : Fin (i : ℕ), (j : ℕ) ≤ i' → p.1.1 (radialCoord i i') ≠ 0}

end StratifiedFrames

/-- A space with strata and the maps `f` of clause (v), without their properties. -/
structure ConeMaps (X : StructuredSingularityDatum n k) (M : Type) [TopologicalSpace M]
    extends StratifiedFrames X M where
  /-- The length of the interval of the cones. -/
  width : M → ℝ
  /-- The length is continuous. -/
  continuous_width : Continuous width
  /-- The length is positive. -/
  width_pos : ∀ x, 0 < width x
  /-- The map `f` for the stratum of codimension `i + 1`, on the product of the interval with
  `q* E`. -/
  cone : ∀ i : Fin k, ℝ × toStratifiedFrames.Links i → M

namespace ConeMaps

variable {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  (S : ConeMaps X M)

/-- The product of the interval `[0, w)` with `q* E`. -/
def coneSet (i : Fin k) : Set (ℝ × S.Links i) := {p | 0 ≤ p.1 ∧ p.1 < S.width p.2.param}

/-- The neighbourhood `U` of the stratum of codimension `i + 1`. -/
def near (i : Fin k) : Set M := {x | S.codim x = i.succ} ∪ S.cone i '' S.coneSet i

/-- The points of the open stratum `j` near the stratum of codimension `i + 1`. -/
def nearStratum (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set (S.Stratum (linkCodim j)) :=
  {x | x.1 ∈ S.near i}

/-- The maps `f` are quotient maps onto neighbourhoods of the strata, the projections at the
vertex, and elsewhere open embeddings that respect the strata. -/
structure IsConical : Prop where
  /-- At the vertex the map is the projection to the stratum. -/
  cone_zero : ∀ i p, S.cone i (0, p) = p.param
  /-- The length of the interval is constant on the cones. -/
  width_cone : ∀ i, ∀ p ∈ S.coneSet i, S.width (S.cone i p) = S.width p.2.param
  /-- Off the vertex a point of the open stratum `j` of a link goes to the stratum `j`. -/
  codim_cone : ∀ i j x r, x ∈ S.openLinkPoints i j → 0 < r → r < S.width x.1.2 →
    S.codim (S.cone i (r, .mk j x)) = linkCodim j
  /-- The neighbourhood is open. -/
  isOpen_near : ∀ i, IsOpen (S.near i)
  /-- It has the quotient topology. -/
  isQuotientMap_cone : ∀ i : Fin k, IsQuotientMap (Sum.elim
    (fun p : S.coneSet i => (⟨S.cone i p, Or.inr ⟨p, p.2, rfl⟩⟩ : S.near i))
    fun x : S.Stratum i.succ => ⟨x, Or.inl x.2⟩)
  /-- Off the vertex the map is an open embedding. -/
  isOpenEmbedding_cone : ∀ i : Fin k,
    IsOpenEmbedding fun p : ↥(S.coneSet i ∩ {p | 0 < p.1}) => S.cone i p

/-- Off the vertex the map `f` of codimension `i + 1` is, on the open stratum `j`, an embedding of
smooth manifolds with a structure.  The distance `height` from the stratum, the point `foot` of the
stratum, and the map `slide` that puts the distance to a given value, are smooth; the structure
takes the vector with the radial component `b` over the vector `v` of the stratum and the vector
`u` of the link to the value of the link at `u`, `b` and the value of `v`. -/
structure IsSmoothCone (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (height : S.Stratum (linkCodim j) → ℝ) (foot : S.Stratum (linkCodim j) → S.Stratum i.succ)
    (slide : ℝ × S.Stratum (linkCodim j) → S.Stratum (linkCodim j)) : Prop where
  /-- The distance is smooth. -/
  smooth_height : ContMDiffOn (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ) ∞ height (S.nearStratum i j)
  /-- The projection is smooth. -/
  smooth_foot : ContMDiffOn (𝓡 (n - (linkCodim j : ℕ))) (𝓡 (n - (i.succ : ℕ))) ∞ foot
    (S.nearStratum i j)
  /-- Changing the distance is smooth. -/
  smooth_slide : ContMDiffOn (𝓘(ℝ).prod (𝓡 (n - (linkCodim j : ℕ))))
    (𝓡 (n - (linkCodim j : ℕ))) ∞ slide
    {q | q.2 ∈ S.nearStratum i j ∧ 0 < q.1 ∧ q.1 < S.width q.2}
  /-- The three maps are what they are called. -/
  apply_cone : ∀ x ∈ S.openLinkPoints i j, ∀ r, 0 < r → r < S.width x.1.2 →
    ∀ y : S.Stratum (linkCodim j), y.1 = S.cone i (r, .mk j x) →
      height y = r ∧ foot y = x.1.2 ∧ ∀ r', 0 < r' → r' < S.width x.1.2 →
        (slide (r', y)).1 = S.cone i (r', .mk j x)
  /-- A value of the link at `u`, `b` and the value of `v` is that of a vector with the radial
  component `b` over `v`. -/
  frame_cone : ∀ x ∈ S.openLinkPoints i j, ∀ r, 0 < r → r < S.width x.1.2 →
    ∀ y : S.Stratum (linkCodim j), y.1 = S.cone i (r, .mk j x) →
      ∀ (u : ℕ → ℝ) (b : ℝ) (v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2) (z),
        (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), z) ∈ X.link i j →
        ∃ w : TangentSpace (𝓡 (n - (linkCodim j : ℕ))) y,
          S.frame (linkCodim j) ⟨y, w⟩ = z ∧
          mfderiv (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ) height y w = b ∧
          tangentMap (𝓡 (n - (linkCodim j : ℕ))) (𝓡 (n - (i.succ : ℕ))) foot ⟨y, w⟩ = ⟨x.1.2, v⟩
  /-- The structure is that of a product with unit speed along the interval: changing the distance
  keeps the components `u` and `v` of a vector, and gives it the radial component `b`. -/
  frame_slide : ∀ x ∈ S.openLinkPoints i j, ∀ r, 0 < r → r < S.width x.1.2 →
    ∀ y : S.Stratum (linkCodim j), y.1 = S.cone i (r, .mk j x) →
      ∀ (u : ℕ → ℝ) (b b' : ℝ) (v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2) (z z'),
        (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), z) ∈ X.link i j →
        (((x.1.1, u), (b', S.frame i.succ ⟨x.1.2, v⟩)), z') ∈ X.link i j →
        ∀ w : TangentSpace (𝓡 (n - (linkCodim j : ℕ))) y, S.frame (linkCodim j) ⟨y, w⟩ = z' →
          ∀ r', 0 < r' → r' < S.width x.1.2 →
            S.frame (linkCodim j) (tangentMap (𝓘(ℝ).prod (𝓡 (n - (linkCodim j : ℕ))))
              (𝓡 (n - (linkCodim j : ℕ))) slide ⟨(r', y), (b, w)⟩) = z
  /-- Along the links the map is a continuous family of smooth maps, seen through any smooth
  function `g` of the stratum, with derivative given by the structures. -/
  smooth_link : ∀ g : S.Stratum (linkCodim j) → ℝ,
    ContMDiff (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ) ∞ g →
    ∀ x₀ ∈ S.openLinkPoints i j, ∀ r, 0 < r → r < S.width x₀.1.2 →
    ∃ (U : Set (S.Stratum i.succ)) (O : Set (ℕ → ℝ)) (N : ℕ)
      (Ψ : S.Stratum i.succ → (Fin N → ℝ) → (Fin 1 → ℝ)), IsOpen U ∧ x₀.1.2 ∈ U ∧ IsOpen O ∧
      x₀.1.1 ∈ O ∧ IsSmoothFamily U Ψ ∧ ∀ x ∈ S.openLinkPoints i j, x.1.1 ∈ O → x.1.2 ∈ U →
      r < S.width x.1.2 → ∀ y : S.Stratum (linkCodim j), y.1 = S.cone i (r, .mk j x) →
      ∀ u z, (((x.1.1, u), (0, S.frame i.succ ⟨x.1.2, 0⟩)), z) ∈ X.link i j →
        ∃ e' u' : Fin N → ℝ, x.1.1 = extendZero N e' ∧ u = extendZero N u' ∧ g y = Ψ x.1.2 e' 0 ∧
          ∀ w : TangentSpace (𝓡 (n - (linkCodim j : ℕ))) y,
            S.frame (linkCodim j) ⟨y, w⟩ = z →
            mfderiv (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ) g y w = fderiv ℝ (Ψ x.1.2) e' u' 0

/-- Where the neighbourhood of the stratum of codimension `i' + 1` meets that of the deeper stratum
of codimension `i + 1` it consists of the cones over the points there. -/
def IsNestedNear (i : Fin k) (i' : Fin (i : ℕ)) : Prop :=
  ∀ p ∈ S.coneSet (i'.castLE i.isLt.le), S.cone (i'.castLE i.isLt.le) p ∈ S.near i →
    (p.2.param : M) ∈ S.near i

/-- Off the vertex the map of codimension `i + 1` respects the maps of the lower codimension
`i' + 1`: over a point `e` of the stratum `i' + 1` of the link at `s`, the cone on the link of `e`
goes to the one given by the wall inside the link at `s`. -/
def IsNestedCone (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) : Prop :=
  ∀ (s : S.Stratum i.succ) (e e' p : ℕ → ℝ) (hs : (e, s) ∈ S.linkPoints i i'.succ),
    (⟨(e, s), hs⟩ : S.linkPoints i i'.succ) ∈ S.openLinkPoints i i'.succ →
    (((S.label s, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j →
    ∀ r r', 0 < r → r < S.width s → 0 ≤ r' → r' < S.width s →
    ∃ hp : (Pi.single (radialCoord i i') r' + p, s) ∈
        S.linkPoints i (j.castLE (Nat.succ_le_succ i'.isLt.le)),
      ∀ (y : S.Stratum (i'.castLE i.isLt.le).succ), y.1 = S.cone i (r, .mk i'.succ ⟨(e, s), hs⟩) →
        ∃ he' : (e', y) ∈ S.linkPoints (i'.castLE i.isLt.le) j,
          S.cone (i'.castLE i.isLt.le) (r', .mk j ⟨(e', y), he'⟩) = S.cone i (r, .mk _ ⟨_, hp⟩)

/-- The space `M` with its strata and the maps `f` is a manifold with singularities of the datum
`X`, of codimension zero. -/
structure IsSingularManifold : Prop extends S.IsConical where
  /-- The maps are embeddings of smooth manifolds with structures.  There are none when the stratum
  is empty. -/
  smooth : ∀ (i : Fin k) j, Nonempty (S.Stratum i.succ) →
    ∃ height foot slide, S.IsSmoothCone i j height foot slide
  /-- The neighbourhoods of the strata are compatible. -/
  nested_near : ∀ i i', S.IsNestedNear i i'
  /-- The maps of different codimensions are compatible. -/
  nested : ∀ i i' j, S.IsNestedCone i i' j

/-- The member `β` of the tuple `p` is the cut-open form of `M`, by the homeomorphism `φ` with the
space glued from its strata: the open strata are embedded smoothly with their structures, and near
a stratum the maps `f` are the collars of the walls, that is the identifications of the walls moved
by the radial coordinate. -/
structure IsCutOpen {m : ℕ} {K : Fin n → ℕ} (p : X.toStructuredShape.Tuple m K 0) (β : Fin m)
    (φ : M ≃ₜ GluedSpace (p.pointSets β)) : Prop where
  /-- On the open strata the homeomorphism is a smooth embedding `Φ` that takes the tangent vectors
  with their values to the graph of the stratum. -/
  frame : ∀ j, ∃ (r : ℕ) (Φ : S.Stratum j → (Fin r → ℝ) × (Fin n → ℝ)),
    ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ Φ ∧ ∀ x : S.Stratum j,
      (∃ h, φ x.1 = .mk j ⟨(extendZero r (Φ x).1, (Φ x).2, ExtSimplex.vertex 0), h⟩) ∧
      ∀ v : TangentSpace (𝓡 (n - (j : ℕ))) x,
        (((extendZero r (Φ x).1, (Φ x).2, ExtSimplex.vertex 0),
            (extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).1,
              (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).2)),
          S.frame j ⟨x, v⟩) ∈ p.strata j β
  /-- The maps from the cones are the collars. -/
  cone : ∀ i j, ∃ δ : S.Stratum i.succ → ℝ, Continuous δ ∧ (∀ s, 0 < δ s) ∧
    ∀ (x : S.linkPoints i j) (y q : ℕ → ℝ) (t : (Fin n → ℝ) × ExtSimplex 0) (h),
      φ x.1.2 = .mk i.succ ⟨(y, t), h⟩ → ((((y, t), 0), (x.1.1, 0)), (q, 0)) ∈ p.walls i j β →
      ∀ r, 0 ≤ r → r < δ x.1.2 → ∃ h', φ (S.cone i (r, .mk j x)) =
        .mk (linkCodim j) ⟨(Pi.single (radialCoord k i) r + q, t), h'⟩

end ConeMaps

end CobordismSingularities
