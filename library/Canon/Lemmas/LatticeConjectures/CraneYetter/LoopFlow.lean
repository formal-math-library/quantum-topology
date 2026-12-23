/-
The flow of the loops of the dual cellulation across the triangles.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualWords

/-!
# The flow of the loops across the triangles

The edge of the dual graph across a triangle carries three points below, one for each edge of
the triangle. The curves leave at these points, up to one sign for each curve, as the edges lie
in the boundary of the triangle. So at a vertex of a triangulation the two loops through a
triangle at it are, after the bends of the vertical coupons, points of one direction each: that
of the curve at the lower end of its edge, the opposite one at the upper end.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.trianglePoint`: the points on a triangle.
* `LatticeConjectures.DualCellulation.Gluing.loopPoint`: a loop seen from an end of its edge.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.edgeWord_triangle`: the words of a triangle.
* `LatticeConjectures.bundleWord_triangle_low`, `LatticeConjectures.bundleWord_triangle_mid`,
  `LatticeConjectures.bundleWord_triangle_high`: the loops at the three vertices.
-/

universe u v w

namespace LatticeConjectures

namespace DualCellulation

open CombinatorialMapB Equiv LatticeConjectures.Modular

/-- The table number of a point on an outgoing leg gives the other face of its edge. -/
theorem facePair_outgoing : ∀ (pos : Bool) (k : Fin 3), k ≠ 0 → ∀ i : Fin 3,
    facePair pos true ⟨k, false, false, i⟩ =
      sortPair (legFace pos true k) ((legFace pos true k).succAbove i) := by
  decide

/-- An outgoing leg lies at the upper vertex. -/
theorem exists_upper_leg : ∀ (pos : Bool) (j : Fin 4), isOut pos j = true →
    ∃ k : Fin 3, k ≠ 0 ∧ legFace pos true k = j := by
  decide

noncomputable section

namespace Gluing

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q)

section Points

variable [Finite Tet]

/-- The point of a triangle at the end where its edge starts, by the vertex opposite to the edge
of the point. -/
def trianglePoint (t : Tri) (r : Fin 3) : G.Point :=
  ⟨G.dualDir (.inr t), false, false, Fin.cast (by
    simp [sidePoints, edgeCount, dualMap, dualDir]) r⟩

omit [Finite Tet] in
/-- A triangle starts on the leg of an upper vertex. -/
theorem exists_tail_leg (t : Tri) : ∃ σ k, k ≠ 0 ∧ G.face σ (legFace (G.pos σ) true k) = t ∧
    G.dualDir (.inr t) = ((σ, true), k) := by
  obtain ⟨⟨σ, j⟩, h⟩ := G.bijective_face.2 (t, true)
  obtain ⟨k, hk, hj⟩ := exists_upper_leg _ _ (congrArg Prod.snd h)
  have ht : G.face σ (legFace (G.pos σ) true k) = t := hj ▸ congrArg Prod.fst h
  refine ⟨σ, k, hk, ht, ?_⟩
  rw [dualDir, Equiv.symm_apply_eq, G.dartEquiv_leg σ true hk, ht]

/-- A point of a triangle in the coordinates of the tables. -/
theorem trianglePoint_eq_localPoint {t : Tri} {σ : Tet} {k : Fin 3}
    (h : G.dualDir (.inr t) = ((σ, true), k)) (r : Fin 3) :
    G.trianglePoint t r = G.localPoint σ true ⟨k, false, false, r⟩ := by
  have key : ∀ d, d = ((σ, true), k) →
      ∀ i : Fin (G.dualMap.sidePoints edgeCount cornerCount d false false), (i : ℕ) = r →
        G.pointEquiv ⟨d, false, false, i⟩ = ((σ, true), ⟨k, false, false, r⟩) := by
    rintro d rfl i hi
    exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl
      (heq_of_eq (Fin.ext hi)))))))
  rw [localPoint, Equiv.eq_symm_apply]
  exact key _ h _ rfl

end Points

variable [Fintype Tet] [DecidableEq Tet]

/-- **The words on a triangle.** -/
theorem edgeWord_triangle (t : Tri) :
    edgeWord (ofSystem G.dualSystem) G.dualDir (.inr t) false =
        [G.trianglePoint t 2, G.trianglePoint t 1, G.trianglePoint t 0] ∧
      edgeWord (ofSystem G.dualSystem) G.dualDir (.inr t) true = [] := by
  obtain ⟨σ, k, hk, -, hd⟩ := G.exists_tail_leg t
  simp only [edgeWord, hd, G.sideWord_eq, G.trianglePoint_eq_localPoint hd]
  have h : localSide k false false false =
      [⟨k, false, false, (2 : Fin 3)⟩, ⟨k, false, false, (1 : Fin 3)⟩,
        ⟨k, false, false, (0 : Fin 3)⟩] ∧
      localSide k false true false = [] :=
    (by decide : ∀ k : Fin 3, k ≠ 0 → localSide k false false false =
      [⟨k, false, false, (2 : Fin 3)⟩, ⟨k, false, false, (1 : Fin 3)⟩,
        ⟨k, false, false, (0 : Fin 3)⟩] ∧ localSide k false true false = []) k hk
  rw [h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- The plaquette through a point of a triangle is dual to the edge opposite to its vertex. -/
theorem plaquetteEdge_trianglePoint {σ : Tet} {j : Fin 4} {t : Tri} (h : G.face σ j = t)
    (r : Fin 3) :
    G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t r)) =
      G.edgeAt σ (sortPair j (j.succAbove r)).1 (sortPair j (j.succAbove r)).2 := by
  obtain ⟨σ', k, hk, ht, hd⟩ := G.exists_tail_leg t
  rw [G.plaquetteEdge_pointCurve, G.trianglePoint_eq_localPoint hd, G.pointLabel_localPoint,
    facePair_outgoing _ _ hk]
  exact G.edgeAt_glue _ _ _ _ _ (ht.trans h.symm)

end Gluing

end

end DualCellulation

open CombinatorialMapB DualCellulation LatticeConjectures.Modular PreAbstractSimplicialComplex

noncomputable section

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y} {M : Type v}
  {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}

/-- The loop of a plaquette seen from the vertex `v` of its edge: it runs along the direction
`ω` of the curve at the upper end and against it at the lower one. -/
def loopPoint [Finite (Tet.{u} τ)] (lab : G.Plaquette → M) (ω : G.Plaquette → Bool)
    (v : Fin τ.numVertices) (p : G.Plaquette) : M × Bool :=
  (lab p, ω p == decide ((G.plaquetteEdge p).1.2 = v))

variable [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] {oτ : τ.Orientation 3}
  (hG : IsGluingOf τ oτ G)

include hG

/-- The edge of a point of a triangle. -/
theorem plaquetteEdge_trianglePoint_val (t : Tri τ) (r : Fin 3) :
    (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t r))).1 =
      ![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r := by
  obtain ⟨σ, k, -, h, -⟩ := G.exists_tail_leg t
  set j := legFace (G.pos σ) true k
  rw [G.plaquetteEdge_trianglePoint h r]
  rw [hG.1] at h
  subst h
  generalize j = j'
  fin_cases j' <;> fin_cases r <;>
    first
    | exact hG.2.2 σ _ _ 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact hG.2.2 σ _ _ 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact hG.2.2 σ _ _ 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact hG.2.2 σ _ _ 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact hG.2.2 σ _ _ 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact hG.2.2 σ _ _ 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

variable {v : Fin τ.numVertices} {act : G.Plaquette → Bool}
  (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)
  {ω : G.Plaquette → Bool}
  (hω : ∀ t r, isExit (ofSystem G.dualSystem) (G.trianglePoint t r) =
    (ω (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t r)) != decide (r.val % 2 = 1)))
  (lab : G.Plaquette → M) (t : Tri τ)

include hact

omit hω in
/-- The strings on a triangle are those of its edges at the vertex. -/
theorem bundleWord_triangle (top : Bool) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) top =
      bif top then [] else ([2, 1, 0] : List (Fin 3)).filterMap fun r =>
        if (![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r).1 = v ∨
            (![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r).2 = v then
          some (G.trianglePoint t r) else none := by
  obtain ⟨hb, ht⟩ := G.edgeWord_triangle t
  cases top
  · have h : ∀ r, act (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t r)) = true ↔
        (![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r).1 = v ∨
          (![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r).2 = v := fun r => by
      rw [hact, plaquetteEdge_trianglePoint_val hG]
    have hl : ∀ l : List (Fin 3),
        (l.map (G.trianglePoint t)).filter
            (fun x => act (pointCurve (ofSystem G.dualSystem) x)) =
          l.filterMap fun r =>
            if (![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r).1 = v ∨
                (![(t.1.2.1, t.1.2.2), (t.1.1, t.1.2.2), (t.1.1, t.1.2.1)] r).2 = v then
              some (G.trianglePoint t r) else none := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.filterMap_cons]
        by_cases ha : act (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t a)) = true
        · rw [if_pos ((h a).1 ha)]
          exact (List.filter_cons_of_pos (p := fun x : G.Point =>
            act (pointCurve (ofSystem G.dualSystem) x)) ha).trans (congrArg _ ih)
        · rw [if_neg (mt (h a).2 ha)]
          exact (List.filter_cons_of_neg (p := fun x : G.Point =>
            act (pointCurve (ofSystem G.dualSystem) x)) ha).trans ih
    rw [cond_false, ← hl, bundleWord, selectPoints, hb]
    rfl
  · rw [cond_true, bundleWord, selectPoints, ht]
    rfl

include hω

/-- **The loops at the first vertex of a triangle.** -/
theorem bundleWord_triangle_low (h : t.1.1 = v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) false =
        [G.trianglePoint t 2, G.trianglePoint t 1] ∧
      pointLabel (ofSystem G.dualSystem) lab (G.trianglePoint t 2) =
        opposite (loopPoint lab ω v
          (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t 2))) ∧
      pointLabel (ofSystem G.dualSystem) lab (G.trianglePoint t 1) =
        loopPoint lab ω v (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t 1)) := by
  subst h
  have h01 := t.2.1.ne
  have h02 := (t.2.1.trans t.2.2.1).ne
  refine ⟨?_, ?_, ?_⟩
  · simp [bundleWord_triangle hG hact, h01.symm, h02.symm]
    rfl
  all_goals
    simp [pointLabel, loopPoint, opposite, hω, plaquetteEdge_trianglePoint_val hG, h01.symm,
      h02.symm]

/-- **The loops at the middle vertex of a triangle.** -/
theorem bundleWord_triangle_mid (h : t.1.2.1 = v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) false =
        [G.trianglePoint t 2, G.trianglePoint t 0] ∧
      pointLabel (ofSystem G.dualSystem) lab (G.trianglePoint t 2) =
        loopPoint lab ω v (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t 2)) ∧
      pointLabel (ofSystem G.dualSystem) lab (G.trianglePoint t 0) =
        opposite (loopPoint lab ω v
          (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t 0))) := by
  subst h
  have h01 := t.2.1.ne
  have h12 := t.2.2.1.ne
  refine ⟨?_, ?_, ?_⟩
  · simp [bundleWord_triangle hG hact, h01, h12.symm]
    rfl
  all_goals
    simp [pointLabel, loopPoint, opposite, hω, plaquetteEdge_trianglePoint_val hG, h12.symm]

/-- **The loops at the last vertex of a triangle.** -/
theorem bundleWord_triangle_high (h : t.1.2.2 = v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) false =
        [G.trianglePoint t 1, G.trianglePoint t 0] ∧
      pointLabel (ofSystem G.dualSystem) lab (G.trianglePoint t 1) =
        opposite (loopPoint lab ω v
          (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t 1))) ∧
      pointLabel (ofSystem G.dualSystem) lab (G.trianglePoint t 0) =
        loopPoint lab ω v (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t 0)) := by
  subst h
  have h02 := (t.2.1.trans t.2.2.1).ne
  have h12 := t.2.2.1.ne
  refine ⟨?_, ?_, ?_⟩
  · simp [bundleWord_triangle hG hact, h02, h12]
    rfl
  all_goals
    simp [pointLabel, loopPoint, opposite, hω, plaquetteEdge_trianglePoint_val hG]

end

end LatticeConjectures
