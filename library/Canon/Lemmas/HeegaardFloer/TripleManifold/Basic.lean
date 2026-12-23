/-
The four-manifold of a Heegaard triple.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Manifold3.Handlebody

/-!
# The four-manifold of a Heegaard triple

Let `a`, `b`, `c` be three families of attaching circles on the surface `S`, and `U_a`, `U_b`, `U_c`
the handlebodies with boundary `S` in which they bound discs.  Let `Δ` be a triangle in the plane
with the vertices `v_a`, `v_b`, `v_c` in clockwise order, and `e_i` its side opposite to `v_i`.  The
four-manifold `X` of the triple is made from the product `Δ × S` by gluing `e_i × U_i` to it along
`e_i × S`, for the three `i`.  Its boundary lies over the vertices, where it is the union of two of
the handlebodies; its corners there are smoothed, and it has the orientation of `Δ × S`.

## Main definitions

* `FloerAnalysis.TripleManifold.IsHandlebodyOf g ι`: the handlebody of a family of circles.
* `FloerAnalysis.TripleManifold.Space ι`: the glued space, for three handlebodies.
* `FloerAnalysis.IsTripleManifold a b c o h`: by `h` the oriented manifold is that of the triple.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] {d : ℕ}

namespace TripleManifold

/-- The barycentric coordinates of a point of the plane for the triangle with the vertices `0`, `i`
and `1`, which follow one another clockwise. -/
def coord : Fin 3 → ℂ → ℝ :=
  ![fun t => 1 - t.re - t.im, Complex.im, Complex.re]

/-- The triangle `Δ` with the vertices `0`, `i` and `1`. -/
def triangle : Set ℂ := {t | ∀ i, 0 ≤ coord i t}

/-- The side of the triangle opposite to the vertex with the number `i`. -/
def side (i : Fin 3) : Set ℂ := {t ∈ triangle | coord i t = 0}

/-- The three vertices of the triangle. -/
def vertices : Set ℂ := {0, Complex.I, 1}

/-- The interior of the triangle. -/
def openTriangle : TopologicalSpace.Opens ℂ := ⟨interior triangle, isOpen_interior⟩

/-- The standard handlebody of genus `d`, with the surface `S` embedded by `ι` as its boundary, is
the *handlebody of the circles* `g`: each of them bounds a disc embedded in it. -/
structure IsHandlebodyOf (g : Fin d → Circle → S) (ι : S → Manifold3.handlebody d) : Prop where
  /-- The map is an embedding of the surface. -/
  isEmbedding : IsEmbedding ι
  /-- Its image is the boundary of the handlebody. -/
  mem_range_iff : ∀ u, u ∈ range ι ↔ (u : ℂ × ℝ) ∈ frontier (Manifold3.handlebody d)
  /-- Each circle bounds a disc that meets the boundary of the handlebody in the circle only. -/
  bounds : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Manifold3.handlebody d, IsEmbedding F ∧
    (∀ w, F w ∈ range ι ↔ ‖(w : ℂ)‖ = 1) ∧
    ∀ (w : Metric.closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (g i u)

/-- The pieces: the product of the triangle and the surface, and those of the sides and the
handlebodies. -/
abbrev Pieces (S : Type) (d : ℕ) : Type :=
  triangle × S ⊕ Σ i : Fin 3, side i × Manifold3.handlebody d

/-- A point `(t, p)` over a side of the triangle is glued to the point `(t, ι i p)`. -/
inductive Glued (ι : Fin 3 → S → Manifold3.handlebody d) : Pieces S d → Pieces S d → Prop
  | mk (i : Fin 3) (t : side i) (p : S) :
    Glued ι (.inl (⟨t, t.2.1⟩, p)) (.inr ⟨i, t, ι i p⟩)

/-- The identification space of the pieces. -/
def Space (ι : Fin 3 → S → Manifold3.handlebody d) : Type := Quot (Glued ι)

instance (ι : Fin 3 → S → Manifold3.handlebody d) : TopologicalSpace (Space ι) :=
  inferInstanceAs (TopologicalSpace (Quot (Glued ι)))

/-- The projection of the identification space to the triangle. -/
def proj (ι : Fin 3 → S → Manifold3.handlebody d) : Space ι → ℂ :=
  Quot.lift (Sum.elim (fun q => (q.1 : ℂ)) fun q => (q.2.1 : ℂ)) fun _ _ h => by
    cases h
    rfl

end TripleManifold

open TripleManifold

variable [ChartedSpace ℂ S] [RiemannSurface S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]

/-- By the homeomorphism `h` the oriented 4-manifold `X` is the **four-manifold of the triple**
`(a, b, c)`: the space glued from `Δ × S` and the products `e_i × U_i` of the sides of the triangle
with the handlebodies of the three families of circles, with the corners over the vertices smoothed.
The boundary of `X` lies over the vertices, and over the interior of the triangle `X` is oriented as
the product of the plane with the complex curve `S`.  The smooth structure is otherwise arbitrary;
the signature does not depend on it. -/
structure IsTripleManifold (a b c : Fin d → Circle → S) (o : Manifold.Orientation (𝓡∂ 4) X)
    {ι : Fin 3 → S → Manifold3.handlebody d} (h : Space ι ≃ₜ X) : Prop where
  /-- The handlebodies are those of the three families of circles. -/
  isHandlebodyOf : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)
  /-- The boundary of the manifold lies over the vertices of the triangle. -/
  mem_boundary_iff : ∀ x, h x ∈ (𝓡∂ 4).boundary X ↔ proj ι x ∈ vertices
  /-- Over the interior of the triangle the manifold is oriented as a product. -/
  preserves : ∃ oS : Manifold.Orientation 𝓘(ℝ, ℂ) S,
    (∀ p, oS.toFun p = PlanarDomain.complexOrientation) ∧
      ((PlanarDomain.planeOrientation.restrictOpens openTriangle).prod oS).Preserves o fun q =>
        h (Quot.mk _ (.inl (⟨q.1, interior_subset q.1.2⟩, q.2)))

end FloerAnalysis
