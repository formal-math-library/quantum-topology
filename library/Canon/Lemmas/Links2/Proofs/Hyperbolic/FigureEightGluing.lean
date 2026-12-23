/-
The two glued tetrahedra of the figure-eight knot of the proofs and the official ones.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.GluingTable

/-!
# The two tetrahedra of the figure-eight knot

The proofs glue two ideal tetrahedra by the data `Canon.UpperHalfSpace3.FigureEight.idealGluing`,
and the relation `Canon.UpperHalfSpace3.FigureEight.Glue` says which points of their faces are
glued. The official gluing `FigureEightKnot.gluing` is the same up to the names of the vertices.

## Main definitions

* `Published2.Links.FigureEight.gluing`: the face pairing and the vertex maps of the data of the
  proofs.
* `Published2.Links.FigureEight.relabel`: the official names of the vertices.
* `Published2.Links.FigureEight.point`: the points of the two tetrahedra in official coordinates.

## Main results

* `Published2.Links.FigureEight.isIso_gluing`: the two gluings are isomorphic.
* `Published2.Links.FigureEight.range_point`: the points of the proofs are the official points that
  are no vertices.
* `Published2.Links.FigureEight.glued_point_iff`: the same points of the faces are glued.
-/

noncomputable section

namespace Published2.Links.FigureEight

open Canon.UpperHalfSpace3.FigureEight

/-! ### The face pairings -/

/-- The vertex maps of the four face pairings of the proofs, from the first tetrahedron to the
second. -/
def pairing : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
    ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩]

/-- The vertex maps are those of the proofs. -/
theorem pairingEquiv_eq (m : Fin 4) : pairingEquiv m = pairing m := by
  refine Equiv.ext fun a => ?_
  rw [pairingEquiv_apply]
  revert m a
  decide

/-- The permutations of the ideal gluing of the proofs. -/
theorem perm_eq (i : Fin 2) (a : Fin 4) :
    idealGluing.perm i a = if i = 0 then pairing a else (pairing (a - 1))⁻¹ := by
  fin_cases i
  · exact pairingEquiv_eq a
  · exact congrArg Equiv.symm (pairingEquiv_eq (a - 1))

/-- The tetrahedron across each face is the other one. -/
theorem neighbour_eq (i : Fin 2) (a : Fin 4) : idealGluing.neighbour i a = i.rev :=
  rfl

/-- The gluing of two tetrahedra that the data `Canon.UpperHalfSpace3.FigureEight.idealGluing`
describe: the tetrahedron across each face and the vertex maps are those of the data. -/
def gluing : TetrahedralGluing (Fin 2) where
  partner f := (idealGluing.neighbour f.1 f.2, idealGluing.perm f.1 f.2 f.2)
  vertexMap f := idealGluing.perm f.1 f.2
  partner_partner := by
    simp only [perm_eq, neighbour_eq]
    decide
  partner_ne := by
    simp only [perm_eq, neighbour_eq]
    decide
  vertexMap_self _ := rfl
  vertexMap_partner := by
    simp only [perm_eq, neighbour_eq]
    decide

/-- The official names of the vertices of the two tetrahedra. -/
def relabel : Fin 2 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩]

/-- After the renaming of the vertices the faces are glued as in the official gluing. -/
theorem partner_relabel (i : Fin 2) (a : Fin 4) :
    FigureEightKnot.gluing.partner (i, relabel i a) =
      ((gluing.partner (i, a)).1, relabel (gluing.partner (i, a)).1 (gluing.partner (i, a)).2) := by
  simp only [gluing, perm_eq, neighbour_eq]
  revert i a
  decide

/-- After the renaming of the vertices the vertex maps are the official ones. -/
theorem vertexMap_relabel (i : Fin 2) (a : Fin 4) :
    FigureEightKnot.gluing.vertexMap (i, relabel i a) =
      relabel (gluing.partner (i, a)).1 * gluing.vertexMap (i, a) * (relabel i)⁻¹ := by
  simp only [gluing, perm_eq, neighbour_eq]
  revert i a
  decide

/-- **The gluings agree**: the gluing of the proofs is isomorphic to the official gluing of the
figure-eight knot, by renaming the vertices of the two tetrahedra. -/
theorem isIso_gluing : gluing.IsIso FigureEightKnot.gluing :=
  ⟨Equiv.refl _, relabel, fun f => ⟨partner_relabel f.1 f.2, vertexMap_relabel f.1 f.2⟩⟩

/-! ### The glued points -/

/-- A point of one of the two tetrahedra of the proofs, given by its barycentric coordinates, as a
point of the official tetrahedra. -/
def point (p : WeightedPoint) : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) :=
  ⟨p.1.1, p.1.2 ∘ (relabel p.1.1).symm, fun _ => p.2.nonneg _,
    (Equiv.sum_comp (relabel p.1.1).symm p.1.2).trans p.2.sum_eq_one⟩

/-- The official coordinate at a renamed vertex is the coordinate at the vertex. -/
theorem point_relabel (p : WeightedPoint) (a : Fin 4) :
    ((point p).2 : Fin 4 → ℝ) (relabel p.1.1 a) = p.1.2 a :=
  congrArg p.1.2 ((relabel p.1.1).symm_apply_apply a)

/-- Different points of the tetrahedra have different official coordinates. -/
theorem point_injective : Function.Injective point := by
  rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, v⟩, hv⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
  have h' := eq_of_heq (Sigma.mk.inj h).2
  rw [← point_relabel ⟨(i, u), hu⟩ a, ← point_relabel ⟨(i, v), hv⟩ a, h]

/-- The points of the tetrahedra of the proofs are the official points that are no vertices. -/
theorem range_point :
    Set.range point = {x | ∀ a, x.2 ≠ ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩} := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩ a ha
    refine p.2.ne_one ((relabel p.1.1).symm a) ?_
    exact (congrFun (congrArg Subtype.val ha) a).trans (Pi.single_eq_same a 1)
  · obtain ⟨i, v, hv⟩ := x
    have hw : IsWeight (v ∘ relabel i) := by
      refine ⟨fun k => hv.1 _, (Equiv.sum_comp (relabel i) v).trans hv.2, fun k hk => ?_⟩
      refine hx (relabel i k) (Subtype.ext (funext fun b => ?_))
      change v b = (Pi.single (relabel i k) 1 : Fin 4 → ℝ) b
      by_cases hb : b = relabel i k
      · rw [hb, Pi.single_eq_same]
        exact hk
      · rw [Pi.single_eq_of_ne hb]
        have h := Finset.sum_le_univ_sum_of_nonneg (s := {b, relabel i k}) hv.1
        rw [Finset.sum_pair hb, hv.2] at h
        have h0 := hv.1 b
        have hk' : v (relabel i k) = 1 := hk
        linarith
    refine ⟨⟨(i, v ∘ relabel i), hw⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun b => ?_)))⟩
    exact congrArg v ((relabel i).apply_symm_apply b)

/-- The official vertex map across a face, on a renamed vertex. -/
theorem vertexMap_relabel_apply (i : Fin 2) (a b : Fin 4) :
    FigureEightKnot.gluing.vertexMap (i, relabel i a) (relabel i b) =
      relabel i.rev (idealGluing.perm i a b) := by
  rw [vertexMap_relabel]
  exact congrArg (fun c => relabel i.rev (idealGluing.perm i a c)) ((relabel i).symm_apply_apply b)

/-- Two points are glued in the official sense exactly when the data of the proofs glue them. -/
theorem glued_point_iff_glue (p q : WeightedPoint) :
    FigureEightKnot.gluing.Glued (point p) (point q) ↔
      idealGluing.Glue (weightHomeomorph.symm p) (weightHomeomorph.symm q) := by
  obtain ⟨⟨⟨i, u⟩, hu⟩, ⟨⟨j, w⟩, hw⟩⟩ := p, q
  constructor
  · rintro ⟨a, ha, hi, hc⟩
    obtain ⟨a, rfl⟩ := (relabel i).surjective a
    obtain rfl : i.rev = j := (congrArg Prod.fst (partner_relabel i a)).symm.trans hi
    refine ⟨a, (point_relabel ⟨(i, u), hu⟩ a).symm.trans ha, Prod.ext rfl (funext fun c => ?_)⟩
    obtain ⟨b, rfl⟩ := (idealGluing.perm i a).surjective c
    have h := hc (relabel i b)
    rw [point_relabel ⟨(i, u), hu⟩ b] at h
    refine Eq.trans ?_ (h.trans (congrArg u ((idealGluing.perm i a).symm_apply_apply b).symm))
    exact (point_relabel ⟨(i.rev, w), hw⟩ _).symm.trans
      (congrArg _ (vertexMap_relabel_apply i a b).symm)
  · rintro ⟨a, ha, hq⟩
    obtain ⟨rfl, rfl⟩ : j = i.rev ∧ w = u ∘ (idealGluing.perm i a).symm :=
      ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩
    refine ⟨relabel i a, (point_relabel ⟨(i, u), hu⟩ a).trans ha,
      congrArg Prod.fst (partner_relabel i a), fun c => ?_⟩
    obtain ⟨b, rfl⟩ := (relabel i).surjective c
    rw [point_relabel ⟨(i, u), hu⟩ b]
    refine (congrArg _ (vertexMap_relabel_apply i a b)).trans ?_
    rw [point_relabel ⟨(i.rev, _), hw⟩]
    exact congrArg u ((idealGluing.perm i a).symm_apply_apply b)

/-- The official gluing glues points back. -/
theorem glued_symm {x y : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)}
    (h : FigureEightKnot.gluing.Glued x y) : FigureEightKnot.gluing.Glued y x := by
  obtain ⟨a, ha, hi, hc⟩ := h
  have e : FigureEightKnot.gluing.partner (x.1, a) =
      (y.1, FigureEightKnot.gluing.vertexMap (x.1, a) a) :=
    Prod.ext hi (FigureEightKnot.gluing.vertexMap_self (x.1, a)).symm
  refine ⟨_, (hc a).trans ha, ?_, fun c => ?_⟩
  · rw [← e, FigureEightKnot.gluing.partner_partner]
  · rw [← e, FigureEightKnot.gluing.vertexMap_partner, ← hc]
    exact congrArg _ ((FigureEightKnot.gluing.vertexMap (x.1, a)).apply_symm_apply c)

/-- **The glued points agree**: two points of the tetrahedra are glued in the official gluing
exactly when the relation `Canon.UpperHalfSpace3.FigureEight.Glue` of the proofs holds for them in
one of the two orders. -/
theorem glued_point_iff (p q : WeightedPoint) :
    FigureEightKnot.gluing.Glued (point p) (point q) ↔ Glue p.1 q.1 ∨ Glue q.1 p.1 := by
  constructor
  · intro h
    exact glueRel_or_glueRel ((glued_point_iff_glue p q).1 h)
  · rintro (h | h)
    · exact (glued_point_iff_glue p q).2 (glue_of_glueRel h)
    · exact glued_symm ((glued_point_iff_glue q p).2 (glue_of_glueRel h))

end Published2.Links.FigureEight

end
