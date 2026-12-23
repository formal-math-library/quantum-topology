import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# The algebra of paths of a graph of algebras

A finite graph with algebras at vertices and edges and a map from each end of an edge has an
algebra of paths: a function at each vertex and a polynomial on each edge whose values at `0` and
`1` are the functions at the ends.  The bumps, one at a vertex and linear along the edges, add up
to one, and near a bump an element is determined by the function at its vertex.  Its spectrum is
affine and joins the spectra of the vertices by lines, so it detects what is glued from them.

See more: Swan, *On seminormality*, J. Algebra 67 (1980), 210–229, for the algebra of a loop.

## Main definitions

* `LanglandsSpectral.AlgGraph`, `LanglandsSpectral.AlgGraph.pathAlgebra`.
* `LanglandsSpectral.AlgGraph.bump`, `LanglandsSpectral.AlgGraph.bumpHom`.
-/

universe u

open CategoryTheory Polynomial

noncomputable section

namespace LanglandsSpectral

/-- A finite graph of algebras. -/
structure AlgGraph (k : Type u) [CommRing k] where
  /-- The vertices. -/
  vertices : Type u
  [fintypeVertices : Fintype vertices]
  [decidableEqVertices : DecidableEq vertices]
  /-- The edges. -/
  edges : Type u
  /-- The source of an edge. -/
  src : edges → vertices
  /-- The target of an edge. -/
  tgt : edges → vertices
  src_ne_tgt : ∀ e, src e ≠ tgt e
  /-- The algebra of a vertex. -/
  vertexAlg : vertices → CommAlgCat.{u} k
  /-- The algebra of an edge. -/
  edgeAlg : edges → CommAlgCat.{u} k
  /-- The map from the source. -/
  srcHom : ∀ e, vertexAlg (src e) ⟶ edgeAlg e
  /-- The map from the target. -/
  tgtHom : ∀ e, vertexAlg (tgt e) ⟶ edgeAlg e

namespace AlgGraph

variable {k : Type u} [CommRing k] (G : AlgGraph k)

instance : Fintype G.vertices := G.fintypeVertices

instance : DecidableEq G.vertices := G.decidableEqVertices

/-- The value of a polynomial at a point. -/
abbrev valueAt {B : Type u} [CommRing B] [Algebra k B] (b : B) : B[X] →ₐ[k] B :=
  (Polynomial.aeval b).restrictScalars k

/-- The functions at the vertices and along the edges. -/
abbrev Families : Type u :=
  (∀ v, G.vertexAlg v) × (∀ e, (G.edgeAlg e)[X])

/-- A function at each vertex and a polynomial on each edge with those values at its ends. -/
def pathAlgebra : Subalgebra k G.Families :=
  ⨅ e : G.edges,
    AlgHom.equalizer
        ((valueAt (k := k) (0 : G.edgeAlg e)).comp
          ((Pi.evalAlgHom k _ e).comp (AlgHom.snd k (∀ v, G.vertexAlg v) _)))
        ((G.srcHom e).hom.comp
          ((Pi.evalAlgHom k _ (G.src e)).comp (AlgHom.fst k (∀ v, G.vertexAlg v) _))) ⊓
      AlgHom.equalizer
        ((valueAt (k := k) (1 : G.edgeAlg e)).comp
          ((Pi.evalAlgHom k _ e).comp (AlgHom.snd k (∀ v, G.vertexAlg v) _)))
        ((G.tgtHom e).hom.comp
          ((Pi.evalAlgHom k _ (G.tgt e)).comp (AlgHom.fst k (∀ v, G.vertexAlg v) _)))

/-- Membership in the algebra of paths. -/
theorem mem_pathAlgebra {x : G.Families} : x ∈ G.pathAlgebra ↔
    ∀ e, (x.2 e).eval 0 = (G.srcHom e).hom (x.1 (G.src e)) ∧
      (x.2 e).eval 1 = (G.tgtHom e).hom (x.1 (G.tgt e)) := by
  simp [pathAlgebra, Algebra.mem_iInf, Algebra.mem_inf, AlgHom.mem_equalizer,
    Polynomial.coe_aeval_eq_eval]

/-- The value at a vertex. -/
def vertexProj (v : G.vertices) : G.pathAlgebra →ₐ[k] G.vertexAlg v :=
  (Pi.evalAlgHom k _ v).comp ((AlgHom.fst k (∀ v, G.vertexAlg v) _).comp G.pathAlgebra.val)

/-- The polynomial along an edge. -/
def edgeProj (e : G.edges) : G.pathAlgebra →ₐ[k] (G.edgeAlg e)[X] :=
  (Pi.evalAlgHom k _ e).comp ((AlgHom.snd k (∀ v, G.vertexAlg v) _).comp G.pathAlgebra.val)

/-- The values determine an element. -/
theorem ext_proj {x y : G.pathAlgebra} (h : ∀ v, G.vertexProj v x = G.vertexProj v y)
    (h' : ∀ e, G.edgeProj e x = G.edgeProj e y) : x = y :=
  Subtype.ext (Prod.ext (funext h) (funext h'))

/-- Along an edge the value at zero is that at the source. -/
theorem valueAt_zero_edgeProj (e : G.edges) (x : G.pathAlgebra) :
    valueAt (k := k) (0 : G.edgeAlg e) (G.edgeProj e x) =
      (G.srcHom e).hom (G.vertexProj (G.src e) x) := by
  simpa [Polynomial.coe_aeval_eq_eval, edgeProj, vertexProj] using
    (G.mem_pathAlgebra.1 x.2 e).1

/-- Along an edge the value at one is that at the target. -/
theorem valueAt_one_edgeProj (e : G.edges) (x : G.pathAlgebra) :
    valueAt (k := k) (1 : G.edgeAlg e) (G.edgeProj e x) =
      (G.tgtHom e).hom (G.vertexProj (G.tgt e) x) := by
  simpa [Polynomial.coe_aeval_eq_eval, edgeProj, vertexProj] using
    (G.mem_pathAlgebra.1 x.2 e).2

/-- A graph of reduced algebras has a reduced algebra of paths. -/
theorem isReduced_pathAlgebra (hA : ∀ v, IsReduced (G.vertexAlg v))
    (hE : ∀ e, IsReduced (G.edgeAlg e)) : IsReduced G.pathAlgebra := by
  refine ⟨fun x hx => G.ext_proj (fun v => ?_) fun e => Polynomial.ext fun n => ?_⟩
  · rw [map_zero]
    exact (hA v).eq_zero _ (hx.map (G.vertexProj v))
  · rw [map_zero, Polynomial.coeff_zero]
    exact (hE e).eq_zero _ (Polynomial.isNilpotent_iff.1 (hx.map (G.edgeProj e)) n)

/-- An element at a vertex, zero at the others. -/
abbrev atVertex (v : G.vertices) (x : G.vertexAlg v) : ∀ w, G.vertexAlg w :=
  Pi.single v x

/-- The bump of an element at a vertex: linear along every edge. -/
def bump (v : G.vertices) (x : G.vertexAlg v) : G.pathAlgebra :=
  ⟨(G.atVertex v x, fun e =>
      (1 - X) * C ((G.srcHom e).hom (G.atVertex v x (G.src e))) +
        X * C ((G.tgtHom e).hom (G.atVertex v x (G.tgt e)))),
    G.mem_pathAlgebra.2 fun e => by constructor <;> simp⟩

/-- The values of a bump at the vertices. -/
@[simp]
theorem vertexProj_bump (w v : G.vertices) (x : G.vertexAlg v) :
    G.vertexProj w (G.bump v x) = G.atVertex v x w :=
  rfl

/-- A bump along an edge. -/
theorem edgeProj_bump (v : G.vertices) (e : G.edges) (x : G.vertexAlg v) :
    G.edgeProj e (G.bump v x) =
      (1 - X) * C ((G.srcHom e).hom (G.atVertex v x (G.src e))) +
        X * C ((G.tgtHom e).hom (G.atVertex v x (G.tgt e))) :=
  rfl

/-- The bumps of the units add up to one. -/
theorem sum_bump : ∑ v, G.bump v 1 = 1 := by
  refine G.ext_proj (fun w => ?_) fun e => ?_
  · rw [map_sum, map_one, Finset.sum_eq_single w (fun v _ h => ?_) (by simp)]
    · simp
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  · have h : ∀ (w : G.vertices) {B : CommAlgCat.{u} k} (f : G.vertexAlg w ⟶ B),
        ∑ v, C (f.hom (G.atVertex v 1 w)) = 1 := fun w B f => by
      rw [Finset.sum_eq_single w (fun v _ h => by simp [Pi.single_eq_of_ne (Ne.symm h)]) (by simp)]
      simp
    simp_rw [map_sum, map_one, edgeProj_bump, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h (G.src e) (G.srcHom e), h (G.tgt e) (G.tgtHom e)]
    ring

/-- Bumps at one vertex multiply up to the bump of one. -/
theorem bump_mul (v : G.vertices) (x y : G.vertexAlg v) :
    G.bump v x * G.bump v y = G.bump v (x * y) * G.bump v 1 := by
  refine G.ext_proj (fun w => ?_) fun e => ?_
  · obtain rfl | h := eq_or_ne w v
    · simp
    · simp [h]
  · simp only [map_mul, edgeProj_bump]
    obtain h | h := eq_or_ne (G.src e) v
    · subst h
      simp [(G.src_ne_tgt e).symm]
      ring
    obtain h' | h' := eq_or_ne (G.tgt e) v
    · subst h'
      simp [G.src_ne_tgt e]
      ring
    simp [h, h']

/-- Bumps at one vertex add. -/
theorem bump_add (v : G.vertices) (x y : G.vertexAlg v) :
    G.bump v (x + y) = G.bump v x + G.bump v y := by
  refine G.ext_proj (fun w => ?_) fun e => ?_
  · rw [map_add]
    exact congrFun (Pi.single_add (f := fun w => (G.vertexAlg w : Type u)) v x y) w
  · simp [edgeProj_bump, atVertex, Pi.single_add]
    ring

/-- The bump of a scalar. -/
theorem bump_algebraMap (v : G.vertices) (c : k) :
    G.bump v (algebraMap k _ c) = algebraMap k G.pathAlgebra c * G.bump v 1 := by
  refine G.ext_proj (fun w => ?_) fun e => ?_
  · rw [map_mul, AlgHom.commutes]
    obtain rfl | h := eq_or_ne w v <;> simp [*]
  · rw [map_mul, AlgHom.commutes, edgeProj_bump, edgeProj_bump]
    have hc : algebraMap k (G.edgeAlg e)[X] c = C (algebraMap k (G.edgeAlg e) c) := rfl
    obtain h | h := eq_or_ne (G.src e) v
    · subst h
      simp [(G.src_ne_tgt e).symm, hc]
      ring
    obtain h' | h' := eq_or_ne (G.tgt e) v
    · subst h'
      simp [G.src_ne_tgt e, hc]
    simp [h, h']

/-- The functions near a vertex receive its algebra. -/
def bumpHom (v : G.vertices) : G.vertexAlg v →ₐ[k] Localization.Away (G.bump v 1) :=
  let a := algebraMap G.pathAlgebra (Localization.Away (G.bump v 1))
  let i : Localization.Away (G.bump v 1) := IsLocalization.Away.invSelf (G.bump v 1)
  have hi : a (G.bump v 1) * i = 1 := IsLocalization.Away.mul_invSelf (G.bump v 1)
  { toFun x := a (G.bump v x) * i
    map_one' := hi
    map_mul' x y := by
      have h : a (G.bump v x) * a (G.bump v y) = a (G.bump v (x * y)) * a (G.bump v 1) := by
        rw [← map_mul, ← map_mul, bump_mul]
      linear_combination (-(i * i)) * h - a (G.bump v (x * y)) * i * hi
    map_zero' := by
      have h : G.bump v 0 = 0 := by
        have := G.bump_add v 0 0
        rwa [add_zero, left_eq_add] at this
      simp [h]
    map_add' x y := by simp [bump_add, map_add, add_mul]
    commutes' c := by
      rw [bump_algebraMap, map_mul, mul_assoc, hi, mul_one]
      exact (IsScalarTower.algebraMap_apply k G.pathAlgebra _ c).symm }

end AlgGraph

end LanglandsSpectral

end
