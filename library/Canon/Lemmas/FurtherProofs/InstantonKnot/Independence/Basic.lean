/-
Moves of closed 3-manifolds that keep the top summand of instanton homology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradedTriangle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# Moves that keep the top summand

Two closures of a sutured manifold are joined by crosswise gluings with surface bundles, by
crosswise gluings along tori and by changes of the surface inside one manifold.  By the laws of
instanton homology each of these moves keeps the top summand with its gradings.

## Main definitions

* `InstantonKnot.IsNull w τ`: the map `τ` is dual to a torus on which the bundle is odd, or to
  nothing.
* `InstantonKnot.Marked.IsMultiple A B`: another surface in the same manifold.
* `InstantonKnot.Marked.IsBundleSum A B`: a crosswise gluing with a surface bundle.
* `InstantonKnot.Marked.IsTorusSum A B`: a crosswise gluing along a torus.
* `InstantonKnot.Marked.Joined A B`: a chain of moves.
* `InstantonKnot.Marked.operators L d hε`: the instanton homology with its three operators.
* `InstantonKnot.Marked.HasSameSummands A B`: the summands have the same dimensions.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The fibre of the map `τ` to the circle is empty or a torus on which the bundle is odd. -/
structure IsNull {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (w : Set Y) (τ : Y → ℂ) : Prop extends IsCircleMap τ where
  ne_one_or : (∀ y, τ y ≠ 1) ∨ IsOddSurface w τ 1

namespace Marked

variable (A B : Marked)

/-- The manifolds are diffeomorphic, and the surface of `B` has the class of some copies of that of
`A` and a torus. -/
def IsMultiple : Prop :=
  ∃ (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y) (k : ℕ) (τ : A.Y → ℂ), A.orientation.Preserves B.orientation f ∧
    BoundsModTwo (symmDiff (f '' A.curve) B.curve) ∧ 0 < k ∧ IsNull A.curve τ ∧
      B.genus - 1 = k * (A.genus - 1) ∧
        SameClassOn univ (fun y => A.surface y ^ k * τ y) (B.surface ∘ f) ∧
          SameClassOn univ A.grading (B.grading ∘ f)

/-- The manifold `B` is made of `A` and a surface bundle, cut along their surfaces and glued
crosswise.  A second bundle undoes the gluing, and the grading of the bundle is a torus. -/
def IsBundleSum : Prop :=
  ∃ (P P' Q : Marked) (E : Excision A P B) (E' : Excision P P' Q), 0 < E.genus ∧
    A.genus = E.genus ∧ B.genus = E.genus ∧ E'.genus = E.genus ∧ E.dualLeft = A.surface ∧
      E.dual = B.surface ∧ E'.dualLeft = E.dualRight ∧ IsProduct E'.S E'.dual ∧
        E.Fits A.grading P.grading B.grading ∧ IsNull P.curve P.grading

/-- The manifold `B` is made of `A` and the product of a surface of genus `h + 1` with the circle,
cut along a torus each and glued crosswise.  On the product the surface of `B` has the class of the
fibre and a torus. -/
def IsTorusSum : Prop :=
  ∃ (P : Marked) (E : Excision A P B) (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S) (τ θ : P.Y → ℂ)
    (g h : ℕ), E.genus = 1 ∧ A.genus = g ∧ B.genus = g + h ∧ IsOddSurface A.curve A.surface g ∧
      IsOddSurface P.curve P.surface (h + 1) ∧ IsProduct S P.surface ∧ IsNull P.curve τ ∧
        IsCircleMap θ ∧ SameClassOn univ (fun y => P.surface y * τ y) θ ∧
          E.Fits A.surface θ B.surface ∧ E.Fits A.grading P.grading B.grading ∧
            IsNull P.curve P.grading

/-- The manifolds are joined by moves. -/
def Joined : Prop :=
  Relation.EqvGen (fun A B => IsMultiple A B ∨ IsBundleSum A B ∨ IsTorusSum A B) A B

variable {A B}

/-- The instanton homology of a marked manifold with the operators of the surface, of the point and
of the grading. -/
def operators (L : Laws) {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) : GradedOperators d.homology where
  part := d.degreePart ε
  isCompl := L.isCompl_parityPart d hε
  surface := d.muOfMap A.surface
  point := d.muPoint
  grading := d.muOfMap A.grading
  commute_surface_point := L.commute_muPoint d ⟨A.contMDiff_surface, A.norm_surface⟩
  commute_surface_grading :=
    L.commute_mu d ⟨A.contMDiff_surface, A.norm_surface⟩ ⟨A.contMDiff_grading, A.norm_grading⟩
  commute_point_grading := (L.commute_muPoint d ⟨A.contMDiff_grading, A.norm_grading⟩).symm
  surface_mem := L.mu_mem_parityPart d hε ⟨A.contMDiff_surface, A.norm_surface⟩
  point_mem := L.muPoint_mem_parityPart d hε
  grading_mem := L.mu_mem_parityPart d hε ⟨A.contMDiff_grading, A.norm_grading⟩

variable (A B) in
/-- For all data the summands of `A` and `B` have the same dimensions, up to a shift of the grading
modulo two. -/
def HasSameSummands (L : Laws) : Prop :=
  ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε} (hε : d.IsParity ε)
    {b : FloerData B.orientation B.curve} (d' : OrientationData b) {ε'} (hε' : d'.IsParity ε'),
    ∃ s, ∀ i q, finrank ℂ ↥((operators L d hε).summand A.genus i ⊓ d.degreePart ε q) =
      finrank ℂ ↥((operators L d' hε').summand B.genus i ⊓ d'.degreePart ε' (q + s))

end Marked

end FurtherProofs.InstantonKnot
