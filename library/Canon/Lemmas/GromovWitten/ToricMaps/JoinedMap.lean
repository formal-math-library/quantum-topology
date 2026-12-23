/-
The map of a joined curve to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.JoinedCurve
import Canon.Lemmas.GromovWitten.ToricMaps.Graph

/-!
# The map of a joined curve

The graph of a map to a toric threefold determines the map on every curve that is put together along
the graph.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.toMap`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open FixedMaps (endPoint)

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} (L : X.MapGraph V E n)
  (A : CurveGraph.JoinedCurve L.toCurveGraph)

/-- **The map of a joined curve** to the toric threefold: it maps the curve of a vertex to the fixed
point there, and is `coverMap k` on the sphere of the edge `k`. -/
def toMap (y : A.domain.carrier) : X.ComplexPoints :=
  Sum.elim (fun p => X.fixedPoint (L.place p.1)) (fun p => L.coverMap p.1 p.2)
    ((Equiv.ofBijective _ A.isJoined.bijective).symm y)

variable {L}

theorem toMap_curve {v : V} (hv : ¬ L.IsPoint v) (x : (A.part v).carrier) :
    L.toMap A (A.curve v x) = X.fixedPoint (L.place v) :=
  congrArg (Sum.elim _ _) ((Equiv.ofBijective _ A.isJoined.bijective).symm_apply_apply
    (.inl ⟨⟨v, hv⟩, x⟩))

@[simp]
theorem toMap_cover (k : E) (z : OnePoint ℂ) : L.toMap A (A.cover k z) = L.coverMap k z :=
  congrArg (Sum.elim _ _) ((Equiv.ofBijective _ A.isJoined.bijective).symm_apply_apply
    (.inr (k, z)))

variable (L)

theorem mdifferentiable_toMap : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (L.toMap A) := by
  intro y
  obtain ⟨⟨⟨v, hv⟩, x⟩ | ⟨k, z⟩, rfl⟩ := A.isJoined.bijective.2 y
  · refine (mdifferentiableAt_const (c := X.fixedPoint (L.place v))).congr_of_eventuallyEq ?_
    filter_upwards [(A.isJoined.curve v hv).2.isOpen_range.mem_nhds (mem_range_self x)]
    rintro _ ⟨x, rfl⟩
    exact toMap_curve A hv x
  · obtain ⟨h1, h2⟩ := A.isJoined.cover k
    have hz := leftInverse_invFun h2.injective z
    refine (MDifferentiableAt.comp (g := L.coverMap k) (A.cover k z) (mdifferentiable_coverMap k _)
      ((mdifferentiableOn_invFun h1 h2).mdifferentiableAt
        (h2.isOpen_range.mem_nhds (mem_range_self z)))).congr_of_eventuallyEq ?_
    filter_upwards [h2.isOpen_range.mem_nhds (mem_range_self z)]
    rintro _ ⟨z, rfl⟩
    rw [comp_apply, leftInverse_invFun h2.injective z]
    exact toMap_cover A k z

/-- The map is defined on the curve with its nodes. -/
theorem toMap_node (k : Fin A.domain.nodes) :
    L.toMap A (A.domain.node k).1 = L.toMap A (A.domain.node k).2 := by
  have h {x y : A.domain.carrier} (h : s(x, y) ∈ A.domain.nodePairs) :
      L.toMap A x = L.toMap A y := by
    obtain ⟨v, hv, w, -, hw⟩ | ⟨v, x', s, hv, hs, hw⟩ | ⟨s, t, -, hst, -, hw⟩ :=
      (A.isJoined.mem_nodePairs _).1 h
    · obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_left x y)
      obtain ⟨b, -, rfl⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_right _ y)
      rw [toMap_curve A hv, toMap_curve A hv]
    · have h1 : L.toMap A (A.curve v ((A.part v).mark x')) =
          L.toMap A (A.cover s.1 (endPoint s.2)) := by
        rw [toMap_curve A hv, toMap_cover, coverMap_endPoint,
          ← CurveGraph.slotVertex_of_getElem? hs, CurveGraph.slotVertex_inl]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hw
      exacts [h1, h1.symm]
    · have h1 : L.toMap A (A.cover s.1 (endPoint s.2)) =
          L.toMap A (A.cover t.1 (endPoint t.2)) := by
        rw [toMap_cover, toMap_cover, coverMap_endPoint, coverMap_endPoint]
        exact congrArg (fun v => X.fixedPoint (L.place v)) hst
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hw
      exacts [h1, h1.symm]
  exact h ⟨k, rfl⟩

end GromovWitten.ToricTriangulation.MapGraph
