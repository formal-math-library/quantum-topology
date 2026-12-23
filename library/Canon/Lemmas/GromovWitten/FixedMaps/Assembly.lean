/-
Fixed stable maps put together from stable curves and covers.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap

/-!
# Assembled stable maps

A stable map to the sphere that the circle fixes is put together along a numbered graph.  A vertex
lies over `0` or over `∞`.  It is a stable curve on which the map is constant, or a mere point.  An
edge is a cover `z ↦ z ^ d` of the sphere by a sphere, and its ends lie at vertices.

## Main definitions

* `GromovWitten.FixedMaps.slots`: the ends of covers and the marked points at a vertex.
* `GromovWitten.FixedMaps.IsAssembly`: a stable map is put together from curves and covers.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ}

/-- The point of the sphere over which the vertices of one kind and the ends of covers at them lie:
it is `0` for the kind `false` and `∞` for the kind `true`. -/
def endPoint (s : Bool) : OnePoint ℂ :=
  if s then ∞ else ((0 : ℂ) : OnePoint ℂ)

/-- The vertex at which an end of a cover or a marked point lies.  The first `h` marked points are
those at which discs can be joined to the curve. -/
def slotVertex (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) :
    Fin e × Bool ⊕ Fin (h + n) → Fin a ⊕ Fin b :=
  Sum.elim (fun s => if s.2 then .inr (Γ.ends s.1).2 else .inl (Γ.ends s.1).1)
    (Fin.addCases (fun i => .inl (Γ.leg i)) m)

/-- The ends of covers and the marked points at a vertex, in their order: the places for discs, the
ends of the covers, and the other marked points. -/
def slots (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) (v : Fin a ⊕ Fin b) :
    List (Fin e × Bool ⊕ Fin (h + n)) :=
  ((List.finRange h).map (fun i : Fin h => Sum.inr (i.castAdd n)) ++
      ((List.finRange e).flatMap fun k => [(k, false), (k, true)]).map Sum.inl ++
      (List.finRange n).map fun i : Fin n => Sum.inr (i.natAdd h)).filter fun x =>
    slotVertex Γ m x = v

/-- A vertex is a **point** if no stable curve has its genus and its special points. -/
def IsPoint (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) (v : Fin a ⊕ Fin b) : Prop :=
  2 * (Γ.genus v : ℕ) + (slots Γ m v).length ≤ 2

/-- The stable map `f` is **put together** along the numbered graph `Γ` from the stable curves `C v`
of the vertices that are not points, by the maps `i v`, and from one sphere for every cover, by the
maps `j k`.

These are holomorphic and open, and the parts are disjoint and cover the normalisation.  The map is
constant on the curves `C v`, and `z ↦ z ^ d` on a cover of degree `d`.  A node is one of a curve
`C v`; or it joins an end of a cover to the marked point of `C v` that has its number; or it joins
the two ends of covers that meet at a point.  A marked point of `f` is the one of `C v` that has its
number, or the end of the cover that passes through its point. -/
structure IsAssembly (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)
    {N : Fin a ⊕ Fin b → ℕ} (C : ∀ v, StableNodalCurve (Γ.genus v) (N v))
    (f : StableMap g (h + n) d) (i : ∀ v, (C v).carrier → f.curve.carrier)
    (j : Fin e → OnePoint ℂ → f.curve.carrier) : Prop where
  length_slots : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v
  curve : ∀ v, ¬ IsPoint Γ m v → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ IsOpenEmbedding (i v) ∧
    ∀ x, f.toFun (i v x) = endPoint v.isRight
  cover : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k) ∧ IsOpenEmbedding (j k) ∧
    ∀ z, f.toFun (j k z) = OnePoint.map (· ^ (Γ.degree k : ℕ)) z
  bijective : Bijective (Sum.elim
    (fun p : Σ v : {v // ¬ IsPoint Γ m v}, (C v).carrier => i p.1 p.2)
    fun p : Fin e × OnePoint ℂ => j p.1 p.2)
  mem_nodePairs : ∀ z, z ∈ f.curve.nodePairs ↔
    (∃ v, ¬ IsPoint Γ m v ∧ z ∈ Sym2.map (i v) '' (C v).nodePairs) ∨
    (∃ v, ∃ x : Fin (N v), ∃ s, ¬ IsPoint Γ m v ∧ (slots Γ m v)[(x : ℕ)]? = some (Sum.inl s) ∧
      z = s(i v ((C v).mark x), j s.1 (endPoint s.2))) ∨
    ∃ s t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t) ∧
      IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
      z = s(j s.1 (endPoint s.2), j t.1 (endPoint t.2))
  mark_curve : ∀ v (x : Fin (N v)) y, ¬ IsPoint Γ m v →
    (slots Γ m v)[(x : ℕ)]? = some (Sum.inr y) → f.curve.mark y = i v ((C v).mark x)
  mark_cover : ∀ y s, slotVertex Γ m (.inr y) = slotVertex Γ m (.inl s) →
    IsPoint Γ m (slotVertex Γ m (.inl s)) → f.curve.mark y = j s.1 (endPoint s.2)

end GromovWitten.FixedMaps
