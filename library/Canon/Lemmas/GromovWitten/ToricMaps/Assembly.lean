/-
Maps to a toric threefold that are put together from constant maps and covers of invariant curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Uniqueness
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedMap
import Canon.Lemmas.GromovWitten.ToricSpace.InvariantCurves

/-!
# Assembled maps to a toric threefold

A map to the toric threefold of a triangulation is assembled along a graph.  On the curve of a
vertex it is constant, and on the sphere of an edge it covers an invariant curve.  Every curve that
is put together along the graph has one such map, and the torus fixes it.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly`: a map is assembled along a graph.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.isAssembly_toMap`: every joined curve has such a map.
* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.exists_isIso`: maps with isomorphic curves at
  the vertices are isomorphic, and the isomorphisms can turn the spheres.
* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.exists_smul`: the torus fixes the map.
-/

open Function Set Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open FixedMaps (turn)

variable {X : ToricTriangulation} {V E : Type} {n : ℕ}

section

variable (Γ : X.MapGraph V E n) (k : E)

/-- The character by which the torus turns the invariant curve of an edge. -/
def edgeCharacter : (X.Vertex → Circle) →* Circle :=
  chartCharacter (Γ.place (Γ.ends k false)) (Γ.axis k false + 2)

variable {Γ k}

/-- The torus turns the sphere of an edge by the roots of its character. -/
theorem smul_coverMap {s : X.Vertex → Circle} {r : Circle}
    (hr : r ^ Γ.degree k = Γ.edgeCharacter k s) (z : OnePoint ℂ) :
    s • Γ.coverMap k z = Γ.coverMap k (turn r z) := by
  refine ((Γ.side k).smul_line s _).trans (congrArg (Γ.side k).line ?_)
  change turn (Γ.edgeCharacter k s) _ = _
  rw [← hr]
  induction z using OnePoint.rec with
  | infty => simp
  | coe z => simp [mul_pow]

end

variable [DecidableEq V]

/-- The map `F` on the curve `D` is **put together** along the graph `Γ`: the curve is put together
from stable curves and spheres, the map is constant on the stable curves, with the fixed point of
the vertex as its value, and covers the invariant curve of an edge on its sphere. -/
structure IsAssembly (Γ : X.MapGraph V E n)
    (C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)) (D : NodalCurve n)
    (F : D.carrier → X.ComplexPoints) (i : ∀ v, (C v).carrier → D.carrier)
    (j : E → OnePoint ℂ → D.carrier) : Prop extends Γ.toCurveGraph.IsJoined C D i j where
  apply_curve : ∀ v, ¬ Γ.IsPoint v → ∀ x, F (i v x) = X.fixedPoint (Γ.place v)
  apply_cover : ∀ k z, F (j k z) = Γ.coverMap k z

variable {Γ : X.MapGraph V E n}

/-- The map of a joined curve is put together along the graph. -/
theorem isAssembly_toMap (A : CurveGraph.JoinedCurve Γ.toCurveGraph) :
    Γ.IsAssembly A.part A.domain (Γ.toMap A) A.curve A.cover :=
  ⟨A.isJoined, fun _ hv => toMap_curve A hv, toMap_cover A⟩

variable {C C' : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D D' : NodalCurve n}
  {F : D.carrier → X.ComplexPoints} {F' : D'.carrier → X.ComplexPoints}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  {i' : ∀ v, (C' v).carrier → D'.carrier} {j' : E → OnePoint ℂ → D'.carrier}

namespace IsAssembly

/-- A point lies on the curve of a vertex or on the sphere of an edge. -/
theorem exists_apply_eq (hA : Γ.IsAssembly C D F i j) (x : D.carrier) :
    (∃ v, ¬ Γ.IsPoint v ∧ ∃ y, i v y = x) ∨ ∃ k z, j k z = x := by
  obtain ⟨⟨v, y⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 x
  exacts [.inl ⟨v, v.2, y, rfl⟩, .inr ⟨k, z, rfl⟩]

/-- There is only one map. -/
theorem eq_toMap (hA : Γ.IsAssembly C D F i j) : F = Γ.toMap ⟨C, D, i, j, hA.toIsJoined⟩ := by
  have hA' := isAssembly_toMap (Γ := Γ) ⟨C, D, i, j, hA.toIsJoined⟩
  funext x
  obtain ⟨v, hv, y, rfl⟩ | ⟨k, z, rfl⟩ := hA.exists_apply_eq x
  · exact (hA.apply_curve v hv y).trans (hA'.apply_curve v hv y).symm
  · exact (hA.apply_cover k z).trans (hA'.apply_cover k z).symm

/-- An assembled map is holomorphic. -/
theorem mdifferentiable (hA : Γ.IsAssembly C D F i j) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) F :=
  hA.eq_toMap ▸ Γ.mdifferentiable_toMap _

/-- An assembled map has the same value on the two branches of a node. -/
theorem apply_node (hA : Γ.IsAssembly C D F i j) (k : Fin D.nodes) :
    F (D.node k).1 = F (D.node k).2 := by
  rw [hA.eq_toMap]
  exact Γ.toMap_node ⟨C, D, i, j, hA.toIsJoined⟩ k

/-- **Maps with isomorphic parts are isomorphic**, up to an element `s` of the torus: there is an
isomorphism of the curves that is the given one on the curves of the vertices, and turns the spheres
by roots of the characters of `s`. -/
theorem exists_isIso (hA : Γ.IsAssembly C D F i j) (hA' : Γ.IsAssembly C' D' F' i' j')
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {φ : ∀ v, (C v).carrier → (C' v).carrier}
    (hφ : ∀ v, ¬ Γ.IsPoint v → ∃ e, IsNodalIso (C v) (C' v) e ∧ ⇑e.toEquiv = φ v)
    {s : X.Vertex → Circle} {r : E → Circle} (hr : ∀ k, r k ^ Γ.degree k = Γ.edgeCharacter k s) :
    ∃ H : RiemannSurface.Biholomorph D.carrier D'.carrier,
      Sym2.map H.toEquiv '' D.nodePairs = D'.nodePairs ∧
      (∀ y, H.toEquiv (D.mark y) = D'.mark y) ∧
      (∀ v, ¬ Γ.IsPoint v → ∀ x, H.toEquiv (i v x) = i' v (φ v x)) ∧
      (∀ k z, H.toEquiv (j k z) = j' k (turn (r k) z)) ∧
      ∀ x, F' (H.toEquiv x) = s • F x := by
  obtain ⟨H, h1, h2, h3, h4⟩ := hA.toIsJoined.exists_isIso hA'.toIsJoined hp hφ
    (fun k => ⟨⟨turn (r k), turn (r k)⁻¹, FixedMaps.turn_inv_turn _, FixedMaps.turn_turn_inv _⟩,
      FixedMaps.mdifferentiable_turn _, FixedMaps.mdifferentiable_turn _⟩)
    fun k s => FixedMaps.turn_endPoint _ _
  refine ⟨H, h1, h2, h3, h4, fun x => ?_⟩
  obtain ⟨v, hv, y, rfl⟩ | ⟨k, z, rfl⟩ := hA.exists_apply_eq x
  · rw [h3 v hv, hA'.apply_curve v hv, hA.apply_curve v hv, smul_fixedPoint]
  · rw [h4, hA.apply_cover, smul_coverMap (hr k)]
    exact hA'.apply_cover k _

/-- **The torus fixes an assembled map.** -/
theorem exists_smul (hA : Γ.IsAssembly C D F i j)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (s : X.Vertex → Circle) :
    ∃ H : RiemannSurface.Biholomorph D.carrier D.carrier,
      Sym2.map H.toEquiv '' D.nodePairs = D.nodePairs ∧
      (∀ y, H.toEquiv (D.mark y) = D.mark y) ∧ ∀ x, F (H.toEquiv x) = s • F x := by
  have hroot (k) : ∃ r : Circle, r ^ Γ.degree k = Γ.edgeCharacter k s := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (Γ.edgeCharacter k s : ℂ) (Γ.degree_pos k)
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg z)
      (Γ.degree_pos k).ne').1 ?_)⟩, Subtype.ext hz⟩
    rw [← norm_pow, hz, Circle.norm_coe]
  choose r hr using hroot
  obtain ⟨H, h1, h2, -, -, h3⟩ := hA.exists_isIso hA hp (φ := fun v => id)
    (fun v _ => ⟨biholRefl _, isNodalIso_refl _, rfl⟩) hr
  exact ⟨H, h1, h2, h3⟩

end IsAssembly

end GromovWitten.ToricTriangulation.MapGraph
