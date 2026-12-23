/-
The homeomorphism from the glued ideal tetrahedra to the orbit space and the official map.
-/
import Canon.Lemmas.Links2.Proofs.IdealGluing.EdgeCycle
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Uniformization

/-!
# The orbit space of glued ideal tetrahedra

Matched ideal tetrahedra form an official gluing `Published2.Links.IdealGluing.gluing`. The proofs
describe the points of the tetrahedra by weights and show that the glued space is homeomorphic to
the orbit space of the group of the pairings. The homeomorphism is the official map
`Published2.HyperbolicGluing.toOrbitSpace`.

## Main definitions

* `Published2.Links.IdealGluing.spaceHomeomorph`: the glued spaces are the same.
* `Published2.Links.IdealGluing.orbitHomeomorph`: the orbit spaces are the same.

## Main results

* `Published2.Links.IdealGluing.gluedHomeomorph_eq`: the maps are the same.
-/

noncomputable section

open Canon (UpperHalfSpace3)
open Canon.IdealGluing (WeightedPoint)
open Canon.IdealTetrahedron (IsIndependent nullForm pointCoord cellPoint cellWeight weightSimplex)
open Hyperbolic (idealSimplex moebius)
open Hyperbolic.UpperHalfSpace (toOther)
open Published2.IdealTetrahedron (face)
open scoped MatrixGroups

namespace Published2.Links.IdealGluing

section

variable {v w : Fin 4 → Fin 2 → ℂ} {g : SL(2, ℂ)} {m : Equiv.Perm (Fin 4)} {a : Fin 4}

open Matrix in
/-- The point of a face with given weights goes to the point of the partner with the corresponding
weights. -/
theorem smul_cellPoint_eq_iff (hv : IsIndependent v) (hw : IsIndependent w)
    (hg : ∀ b, b ≠ a → nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v b) = nullForm (w (m b)))
    {u u' : Fin 4 → ℝ} (hu : u ∈ weightSimplex) (hu' : u' ∈ weightSimplex) (ha : u a = 0) :
    g • cellPoint v u = cellPoint w u' ↔ u' = u ∘ m.symm := by
  have h1 (b : Fin 4) :
      pointCoord w (g • cellPoint v u) (m b) = pointCoord v (cellPoint v u) b := by
    have h0 : pointCoord v (cellPoint v u) a = 0 := by
      rw [Canon.IdealTetrahedron.pointCoord_cellPoint hv hu, Pi.smul_apply, ha, smul_zero]
    rw [pointCoord_smul hv hw hg, h0, zero_mul, add_zero]
    split_ifs with hb
    · rw [hb, h0]
    · rfl
  have h2 : g • cellPoint v u ∈ Canon.IdealTetrahedron.closedCell w := fun l => by
    obtain ⟨b, rfl⟩ := m.surjective l
    exact h1 b ▸ Canon.IdealTetrahedron.cellPoint_mem hv hu b
  have h3 : cellWeight w (g • cellPoint v u) = u ∘ m.symm := by
    funext l
    obtain ⟨b, rfl⟩ := m.surjective l
    rw [Function.comp_apply, m.symm_apply_apply, cellWeight, Pi.smul_apply, h1, ← Equiv.sum_comp m]
    simp only [h1]
    exact congrFun (Canon.IdealTetrahedron.cellWeight_cellPoint hv hu) b
  constructor
  · intro e
    rw [← h3, e, Canon.IdealTetrahedron.cellWeight_cellPoint hw hu']
  · rintro rfl
    rw [← h3, Canon.IdealTetrahedron.cellPoint_cellWeight hw h2]

end

variable {ι : Type*} {D : Canon.IdealGluing ι} (h : D.IsMatched)

/-- A point of an ideal tetrahedron given by weights as a point of the official tetrahedron. -/
def place (q : WeightedPoint ι) : Σ i, idealSimplex ((gluing D h).idealVertex i) :=
  ⟨q.1.1, toOther.symm (cellPoint (D.vertex q.1.1) q.1.2), (mem_idealSimplex_iff
    (h.independent q.1.1)).2 (by
      rw [toOther.apply_symm_apply]
      exact Canon.IdealTetrahedron.cellPoint_mem (h.independent _) q.2)⟩

/-- The weights of a point of an official tetrahedron. -/
def weight (x : Σ i, idealSimplex ((gluing D h).idealVertex i)) : WeightedPoint ι :=
  ⟨(x.1, cellWeight (D.vertex x.1) (toOther x.2.1)), Canon.IdealTetrahedron.cellWeight_mem
    (h.independent _) ((mem_idealSimplex_iff (h.independent _)).1 x.2.2)⟩

/-- The weights of the point with given weights. -/
theorem weight_place (q : WeightedPoint ι) : weight h (place h q) = q :=
  Subtype.ext (Prod.ext rfl ((congrArg (cellWeight (D.vertex q.1.1))
    (toOther.apply_symm_apply _)).trans
      (Canon.IdealTetrahedron.cellWeight_cellPoint (h.independent _) q.2)))

/-- The point with the weights of a given point. -/
theorem place_weight (x : Σ i, idealSimplex ((gluing D h).idealVertex i)) :
    place h (weight h x) = x :=
  congrArg (Sigma.mk x.1) (Subtype.ext ((congrArg toOther.symm
    (Canon.IdealTetrahedron.cellPoint_cellWeight (h.independent _)
      ((mem_idealSimplex_iff (h.independent _)).1 x.2.2))).trans (toOther.symm_apply_apply _)))

/-- The point of given weights lies on a face exactly when the weight of the opposite vertex is
zero. -/
theorem place_mem_face_iff (q : WeightedPoint ι) (a : Fin 4) :
    (place h q).2.1 ∈ face ((gluing D h).idealVertex (place h q).1) a ↔ q.1.2 a = 0 := by
  have hs := Canon.IdealTetrahedron.nullSum_pos_of_mem (h.independent q.1.1) q.2
  refine (mem_face_iff (h.independent q.1.1)).trans ((and_iff_right
    ((mem_idealSimplex_iff (h.independent q.1.1)).1 (place h q).2.2)).trans ?_)
  change pointCoord _ (toOther (toOther.symm _)) a = 0 ↔ _
  rw [toOther.apply_symm_apply, Canon.IdealTetrahedron.pointCoord_cellPoint (h.independent _) q.2,
    Pi.smul_apply, smul_eq_zero, or_iff_right (inv_ne_zero (Real.sqrt_pos.2 hs.2).ne')]

/-- The points glued by the proofs are those glued officially. -/
theorem glue_iff_glued_place (q q' : WeightedPoint ι) :
    D.Glue q q' ↔ (gluing D h).Glued (place h q) (place h q') := by
  refine exists_congr fun a => ?_
  rw [place_mem_face_iff]
  refine and_congr_right fun ha => ?_
  obtain ⟨⟨i, u⟩, hu⟩ := q
  obtain ⟨⟨j, u'⟩, hu'⟩ := q'
  have key (hj : D.neighbour i a = j) :
      moebius (D.pairing i a) (toOther.symm (cellPoint (D.vertex i) u)) =
        toOther.symm (cellPoint (D.vertex j) u') ↔ u' = u ∘ (D.perm i a).symm := by
    subst hj
    rw [← smul_cellPoint_eq_iff (h.independent _) (h.independent _) (h.nullForm_pairing i a)
      hu hu' ha, ← toOther.injective.eq_iff, toOther.apply_symm_apply]
    change toOther (D.pairing i a • toOther.symm _) = _ ↔ _
    rw [Hyperbolic.UpperHalfSpace.toOther_smul, toOther.apply_symm_apply]
  constructor
  · intro e
    have h1 : D.neighbour i a = j := (congrArg Prod.fst e).symm
    exact ⟨h1, (key h1).2 (congrArg Prod.snd e)⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1.symm ((key h1).1 h2)

section

variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem continuous_place : Continuous (place h) := by
  have hF : Continuous fun x : ι × weightSimplex => place h ⟨(x.1, x.2.1), x.2.2⟩ := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    have h1 : Continuous fun u : weightSimplex => toOther.symm (cellPoint (D.vertex i) u.1) :=
      toOther.symm.continuous.comp
        (Canon.IdealTetrahedron.continuousOn_cellPoint (h.independent i)).domRestrict
    have h2 : Continuous fun u : weightSimplex =>
        (⟨_, (place h ⟨(i, u.1), u.2⟩).2.2⟩ : idealSimplex ((gluing D h).idealVertex i)) :=
      h1.subtype_mk _
    exact continuous_sigmaMk.comp h2
  have he : Continuous fun q : WeightedPoint ι => ((q.1.1, ⟨q.1.2, q.2⟩) : ι × weightSimplex) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact hF.comp he

omit [DiscreteTopology ι] in
theorem continuous_weight : Continuous (weight h) := by
  refine continuous_sigma fun i => ?_
  have h1 : Continuous fun x : idealSimplex ((gluing D h).idealVertex i) =>
      cellWeight (D.vertex i) (toOther x.1) :=
    (Canon.IdealTetrahedron.continuousOn_cellWeight (h.independent i)).comp_continuous
      (toOther.continuous.comp continuous_subtype_val)
      fun x => (mem_idealSimplex_iff (h.independent i)).1 x.2
  exact (continuous_const.prodMk h1).subtype_mk fun x => (weight h ⟨i, x⟩).2

/-- The glued space of the proofs is the official one: points given by weights go to the same points
of the official tetrahedra. -/
def spaceHomeomorph : Quot D.Glue ≃ₜ (gluing D h).Space where
  toFun := Quot.map (place h) fun q q' => (glue_iff_glued_place h q q').1
  invFun := Quot.map (weight h) fun x x' hx => (glue_iff_glued_place h _ _).2 (by
    rwa [place_weight, place_weight])
  left_inv := by
    rintro ⟨q⟩
    exact congrArg _ (weight_place h q)
  right_inv := by
    rintro ⟨x⟩
    exact congrArg _ (place_weight h x)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_place h))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_weight h))

end

/-- Two points are in one orbit of the official group exactly when they are in one orbit of the
group of the proofs. -/
theorem orbitRel_toOther_iff (x y : Hyperbolic.UpperHalfSpace) :
    MulAction.orbitRel D.group UpperHalfSpace3 (toOther x) (toOther y) ↔
      MulAction.orbitRel (gluing D h).group Hyperbolic.UpperHalfSpace x y := by
  rw [← group_eq h, ← Quotient.eq, ← Quotient.eq, ← Hyperbolic.otherQuotientHomeomorph_mk,
    ← Hyperbolic.otherQuotientHomeomorph_mk, EmbeddingLike.apply_eq_iff_eq]

/-- The orbit space of the official group is that of the group of the proofs. -/
def orbitHomeomorph : MulAction.orbitRel.Quotient (gluing D h).group Hyperbolic.UpperHalfSpace ≃ₜ
    MulAction.orbitRel.Quotient D.group UpperHalfSpace3 where
  toFun := Quotient.map toOther fun x y => (orbitRel_toOther_iff h x y).2
  invFun := Quotient.map toOther.symm fun x y hxy => (orbitRel_toOther_iff h _ _).1 (by
    rwa [toOther.apply_symm_apply, toOther.apply_symm_apply])
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (toOther.symm_apply_apply x)
  right_inv := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (toOther.apply_symm_apply x)
  continuous_toFun := toOther.continuous.quotient_map' _
  continuous_invFun := toOther.symm.continuous.quotient_map' _

/-- **Poincaré's theorem of the proofs is about the official map**: under the homeomorphisms of the
glued spaces and of the orbit spaces, the homeomorphism `Canon.IdealGluing.gluedHomeomorph` is the
official map from the glued space to the orbit space. -/
theorem gluedHomeomorph_eq [Finite ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (hp : D.IsGauge D.pairingIsometry) (x : Quot D.Glue) :
    D.gluedHomeomorph h hp x =
      orbitHomeomorph h ((gluing D h).toOrbitSpace (spaceHomeomorph h x)) := by
  obtain ⟨q⟩ := x
  exact congrArg (Quotient.mk _) (toOther.apply_symm_apply _).symm

end Published2.Links.IdealGluing

end
