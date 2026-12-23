/-
Ideal tetrahedra with paired faces: the points that the proofs glue and those glued by the official
gluing of tetrahedra.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Basic
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Gluing the faces of ideal tetrahedra

The data `Canon.IdealGluing` pair the faces of ideal tetrahedra; when they are matched, the pairing
is an official gluing of tetrahedra. `Canon.IdealGluing.Glue` then relates the same points as the
official `TetrahedralGluing.Glued`, the vertices being left out because they lie at infinity.

## Main definitions

* `Published2.Links.IdealGluing.pairing`: the official gluing.
* `Published2.Links.IdealGluing.point`: the points of the tetrahedra in official coordinates.

## Main results

* `Published2.Links.IdealGluing.glue_iff_glued`: the glued points agree.
* `Published2.Links.IdealGluing.range_point`: only the vertices are left out.
-/

noncomputable section

namespace Published2.Links.IdealGluing

variable {ι : Type*} (D : Canon.IdealGluing ι)

/-- The official gluing of tetrahedra with the face pairing of matched ideal tetrahedra. -/
@[reducible]
def pairing (h : D.IsMatched) : TetrahedralGluing ι where
  partner f := (D.neighbour f.1 f.2, D.perm f.1 f.2 f.2)
  vertexMap f := D.perm f.1 f.2
  partner_partner f := Prod.ext (h.neighbour_neighbour f.1 f.2) <| by
    change D.perm _ _ _ = f.2
    rw [h.perm_neighbour, Equiv.symm_apply_apply]
  partner_ne f e := h.ne_self f.1 f.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  vertexMap_self _ := rfl
  vertexMap_partner f := h.perm_neighbour f.1 f.2

/-- A point of an ideal tetrahedron, given by its weights, in official coordinates. -/
def point (q : Canon.IdealGluing.WeightedPoint ι) : Σ _ : ι, stdSimplex ℝ (Fin 4) :=
  ⟨q.1.1, q.1.2, q.2.1⟩

/-- Different points have different official coordinates. -/
theorem point_injective : Function.Injective (point : Canon.IdealGluing.WeightedPoint ι → _) := by
  rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : x = y := congrArg Subtype.val (eq_of_heq h)
  rfl

/-- The points of the ideal tetrahedra are the official points other than the vertices. -/
theorem range_point : Set.range (point : Canon.IdealGluing.WeightedPoint ι → _) =
    {x | ∀ a, (x.2 : Fin 4 → ℝ) ≠ Pi.single a 1} := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨q, rfl⟩ a ha
    exact q.2.2 a ((congrFun ha a).trans (Pi.single_eq_same a 1))
  · obtain ⟨i, x, h⟩ := x
    refine ⟨⟨(i, x), h, fun a ha => hx a (funext fun b => ?_)⟩, rfl⟩
    change x b = _
    change x a = 1 at ha
    by_cases hb : b = a
    · rw [hb, Pi.single_eq_same, ha]
    · rw [Pi.single_eq_of_ne hb]
      have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {b, a}) h.1
      rw [Finset.sum_pair hb, h.2, ha] at h1
      exact le_antisymm (by linarith) (h.1 b)

/-- **The points glued by `Canon.IdealGluing.Glue` are those glued by the official
`TetrahedralGluing.Glued`**, for all matched ideal tetrahedra and all points but the vertices. -/
theorem glue_iff_glued (h : D.IsMatched) (q q' : Canon.IdealGluing.WeightedPoint ι) :
    D.Glue q q' ↔ (pairing D h).Glued (point q) (point q') := by
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · intro e
    exact ⟨(congrArg Prod.fst e).symm, fun c => (congrFun (congrArg Prod.snd e) _).trans
      (congrArg q.1.2 ((D.perm q.1.1 a).symm_apply_apply c))⟩
  · rintro ⟨h1, h2⟩
    refine Prod.ext h1.symm (funext fun c => ?_)
    exact (congrArg q'.1.2 ((D.perm q.1.1 a).apply_symm_apply c)).symm.trans
      (h2 ((D.perm q.1.1 a).symm c))

end Published2.Links.IdealGluing

end
