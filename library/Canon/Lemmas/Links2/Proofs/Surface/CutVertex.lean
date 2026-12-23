/-
The graph of maximal cut systems of smooth curves and the complex of Hatcher and Thurston.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.SimplyConnected
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Cut systems of smooth curves and the complex of Hatcher and Thurston

`Canon.CutVertex n F` consists of the maximal systems of `n` numbered smooth curves on a surface
`F`, with two kinds of steps between them: neutral steps, isotopies and replacements of a curve by
a disjoint one, and simple steps, replacements by a curve crossing it once.  The official complex
of Hatcher and Thurston has the isotopy classes `Surface.CutSystem F n` as vertices, the simple
moves `Surface.CutSystem.IsSimpleMove` as edges and `Surface.CutSystem.cells` as cells.  Here `F` is
a smooth closed connected oriented surface, and the cut system of a vertex is the set of classes of
its curves.

## Main results

* `Published2.Links.CutVertex.isSimpleMove_iff`: the simple moves are the simple steps, up to
  isotopy.
* `Published2.Links.CutVertex.adj_iff_exists_isStep`: the edges of the complex are the steps that
  are not neutral, up to isotopy.
* `Published2.Links.CutVertex.isTriangle_of_isSimpleStepAt`,
  `Published2.Links.CutVertex.isSquare_of_isSimpleStepAt`,
  `Published2.Links.CutVertex.walkHomotopic_of_face`: the faces made of simple steps are triangles
  and squares of the complex, and the other faces follow from its cells.
* `Published2.Links.CutVertex.isHomotopic_iff_walkHomotopic`: homotopy of paths across faces is
  homotopy of walks across cells.
-/

noncomputable section

open Set Function Surface SimpleGraph Canon.CutVertex
open scoped Manifold ContDiff

namespace Published2.Links.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

/-- A smooth closed oriented surface of genus `n` has a maximal cut system of `n` smooth curves. -/
theorem nonempty_cutVertex (o : Canon.ManifoldOrientation (𝓡 2) F) (hF : IsOfType F n 0 0) :
    Nonempty (Canon.CutVertex n F) := by
  obtain ⟨a, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface
    { carrier := F, orientation := o }
  obtain ⟨x⟩ := Canon.StandardSurface.nonempty_cutVertex a
  have y : Canon.CutVertex a F := x.map e.symm
  obtain rfl : a = n := (y.isOfType_of_cutVertex o).genus_eq hF
  exact ⟨y⟩

/-- **Simple moves.**  Two cut systems differ by a simple move exactly when they are the classes of
two vertices one curve of which is replaced by a curve crossing it once. -/
theorem isSimpleMove_iff (o : Canon.ManifoldOrientation (𝓡 2) F) {S T : CutSystem F n} :
    S.IsSimpleMove T ↔ ∃ (x y : Canon.CutVertex n F) (i : Fin n), IsSimpleStepAt i x y ∧
      x.toCutSystem o = S ∧ y.toCutSystem o = T := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := nonempty_cutVertex o S.isOfType
    obtain ⟨x, y, ⟨i, hi⟩, hx, hy⟩ := exists_isSimpleStep_of_adj o x₀ h
    exact ⟨x, y, i, hi, hx, hy⟩
  · rintro ⟨x, y, i, hi, rfl, rfl⟩
    exact adj_of_isSimpleStepAt o hi

/-- Replacing a curve by a disjoint one is no simple move. -/
theorem not_isSimpleMove_of_isDisjointStepAt (o : Canon.ManifoldOrientation (𝓡 2) F)
    {x y : Canon.CutVertex n F} {i : Fin n} (h : IsDisjointStepAt i x y) :
    ¬ (x.toCutSystem o).IsSimpleMove (y.toCutSystem o) := by
  intro hm
  have hne : (x.toCutSystem o).curves ≠ (y.toCutSystem o).curves := fun e =>
    (CutSystem.not_isSimpleMove_self (y.toCutSystem o)) (CutSystem.ext e ▸ hm)
  obtain ⟨A, a, b, ha, -, -, hS, hT, h1⟩ := hm
  obtain ⟨rfl, rfl, -⟩ := eq_of_insert_eq (x.range_curveClass i)
    ((y.range_curveClass i).trans (by rw [classesOff_congr h.2])) hne
    (x.notMem_classesOff o i) (classesOff_congr h.2 ▸ y.notMem_classesOff o i) hS hT ha
  rw [Canon.intersection_curveClass_eq_zero h.1] at h1
  exact zero_ne_one h1

/-- **Neighbours.**  Two cut systems are joined by an edge of the complex exactly when they are the
classes of two vertices that differ by a step which is not neutral. -/
theorem adj_iff_exists_isStep (o : Canon.ManifoldOrientation (𝓡 2) F) {S T : CutSystem F n} :
    (CutSystem.moveGraph F n).Adj S T ↔ ∃ x y : Canon.CutVertex n F, x.IsStep y ∧
      ¬ x.IsNeutralStep y ∧ x.toCutSystem o = S ∧ y.toCutSystem o = T := by
  constructor
  · intro h
    obtain ⟨x, y, i, hi, rfl, rfl⟩ := (isSimpleMove_iff o).1 h
    refine ⟨x, y, .inr ⟨i, hi⟩, fun hn => ?_, rfl, rfl⟩
    rcases hn.eq_or_exists_disjointStep o with e | ⟨y', j, e, -, h'⟩
    · exact CutSystem.not_isSimpleMove_self _ (e ▸ h)
    · exact not_isSimpleMove_of_isDisjointStepAt o h' (e ▸ h)
  · rintro ⟨x, y, h, hn, rfl, rfl⟩
    obtain ⟨i, hi⟩ := h.resolve_left hn
    exact adj_of_isSimpleStepAt o hi

/-! ### Faces and cells -/

/-- Three curves in one place that cross each other once give a triangle of the complex. -/
theorem isTriangle_of_isSimpleStepAt (o : Canon.ManifoldOrientation (𝓡 2) F)
    {x y z : Canon.CutVertex n F} {i : Fin n} (hxy : IsSimpleStepAt i x y)
    (hyz : IsSimpleStepAt i y z) (hxz : IsSimpleStepAt i x z) :
    CutSystem.IsTriangle (x.toCutSystem o) (y.toCutSystem o) (z.toCutSystem o) :=
  ⟨x.classesOff i, (x.curve i).curveClass, (y.curve i).curveClass, (z.curve i).curveClass,
    x.ncard_classesOff o i, x.range_curveClass i,
    (y.range_curveClass i).trans (by rw [classesOff_congr hxy.2]),
    (z.range_curveClass i).trans (by rw [classesOff_congr hxz.2]),
    Canon.intersection_curveClass_eq_one o hxy.1.1 hxy.1.2 (x.isPreconnected_compl_curve i),
    Canon.intersection_curveClass_eq_one o hyz.1.1 hyz.1.2 (y.isPreconnected_compl_curve i),
    Canon.intersection_curveClass_eq_one o hxz.1.symm.1 hxz.1.symm.2
      (z.isPreconnected_compl_curve i)⟩

/-- Simple moves in two different places give a square of the complex. -/
theorem isSquare_of_isSimpleStepAt (o : Canon.ManifoldOrientation (𝓡 2) F)
    {x y z y' : Canon.CutVertex n F} {i j : Fin n} (hij : i ≠ j) (hxy : IsSimpleStepAt i x y)
    (hyz : IsSimpleStepAt j y z) (hxy' : IsSimpleStepAt j x y') (hy'z : IsSimpleStepAt i y' z) :
    CutSystem.IsSquare (x.toCutSystem o) (y.toCutSystem o) (z.toCutSystem o)
      (y'.toCutSystem o) := by
  have hX : IsPair o x i j (x.curve i) (x.curve j) (x.toCutSystem o) :=
    ⟨x, rfl, rfl, fun _ _ _ => rfl, rfl⟩
  have hY : IsPair o x i j (y.curve i) (x.curve j) (y.toCutSystem o) :=
    ⟨y, rfl, (hxy.2 j hij.symm).symm, fun k hk _ => (hxy.2 k hk).symm, rfl⟩
  have hZ : IsPair o x i j (y.curve i) (y'.curve j) (z.toCutSystem o) :=
    ⟨z, (hyz.2 i hij).symm, (hy'z.2 j hij.symm).symm,
      fun k hki hkj => (hyz.2 k hkj).symm.trans (hxy.2 k hki).symm, rfl⟩
  have hY' : IsPair o x i j (x.curve i) (y'.curve j) (y'.toCutSystem o) :=
    ⟨y', (hxy'.2 i hij).symm, rfl, fun k _ hkj => (hxy'.2 k hkj).symm, rfl⟩
  obtain ⟨hpq, hnp, hnq, hn⟩ := hX.spec hij
  exact ⟨x.classesPair i j, (x.curve i).curveClass, (y.curve i).curveClass, (x.curve j).curveClass,
    (y'.curve j).curveClass, hn, hX.curves_eq, hY.curves_eq, hZ.curves_eq, hY'.curves_eq,
    Canon.intersection_curveClass_eq_one o hxy.1.1 hxy.1.2 hnp,
    Canon.intersection_curveClass_eq_one o hxy'.1.1 hxy'.1.2 hnq, hpq, (hY'.spec hij).1,
    (hY.spec hij).1, (hZ.spec hij).1⟩

/-- **Faces.**  The two sides of a face are traced by walks of cut systems that are homotopic across
the triangles, squares and pentagons of the complex. -/
theorem walkHomotopic_of_face (o : Canon.ManifoldOrientation (𝓡 2) F)
    {s t : List (Canon.CutVertex n F)} (h : Face s t) {S T : CutSystem F n}
    {p q : (CutSystem.moveGraph F n).Walk S T} (hp : Trace o s p) (hq : Trace o t q) :
    WalkHomotopic (CutSystem.cells F n) p q :=
  h.sameTrace o p q hp hq

/-- **Homotopy of paths.**  Two paths of vertices with the same ends are homotopic across faces
exactly when the walks of cut systems that they trace are homotopic across the cells of the
complex. -/
theorem isHomotopic_iff_walkHomotopic (o : Canon.ManifoldOrientation (𝓡 2) F)
    {s t : List (Canon.CutVertex n F)} (hs : IsPath s) (ht : IsPath t) (hhead : s.head? = t.head?)
    (hlast : s.getLast? = t.getLast?) {S T : CutSystem F n}
    {p q : (CutSystem.moveGraph F n).Walk S T} (hp : Trace o s p) (hq : Trace o t q) :
    IsHomotopic s t ↔ WalkHomotopic (CutSystem.cells F n) p q :=
  ⟨fun h => hp.homotopic_of_isHomotopic h hs hq, fun _ => isHomotopic o hs ht hhead hlast⟩

end Published2.Links.CutVertex
