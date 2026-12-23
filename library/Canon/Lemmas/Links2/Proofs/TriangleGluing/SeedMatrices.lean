/-
The matrices of the seed of a triangulation agree with the official ones.
-/
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Canon.Surface.IdealTriangulation.ExchangeMatrix

/-!
# The exchange matrix and the orientation matrix of a triangulation

A `Canon.TriangleGluing` records which edge is each side of each face of an ideal triangulation.
Its orientation matrix and its exchange matrix are the official ones of the triangulation.

## Main results

* `Published2.Links.SeedMatrices.orientationMatrix_eq`
* `Published2.Links.SeedMatrices.clusterExchangeMatrix_eq`
* `Published2.Links.SeedMatrices.exists_side_eq`: all gluings with finitely many faces occur.
-/

open Relation

namespace Published2.Links.SeedMatrices

variable {E F : Type*} (G : Canon.TriangleGluing E F)

/-- Every gluing with finitely many faces is that of an official ideal triangulation, of the surface
obtained by the gluing. -/
theorem exists_side_eq [Finite F] :
    ∃ T : Surface.IdealTriangulation (Surface.IdealRealization G.side) F E, T.side = G.side := by
  refine ⟨⟨G.side, inferInstance, fun e => ?_, fun p q r hpq hqr => ?_, .refl _⟩, rfl⟩
  · have h : {p : F × Fin 3 | G.side p.1 p.2 = e}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by have := G.ncard_incidences e; omega)
    exact ⟨_, _, h.choose_spec⟩
  · by_contra! h
    have h3 : ({p, q, r} : Set (F × Fin 3)).ncard = 3 := by
      rw [Set.ncard_eq_three]
      exact ⟨p, q, r, h.1, h.2.2, h.2.1, rfl⟩
    have hle : ({p, q, r} : Set (F × Fin 3)).ncard ≤
        {x : F × Fin 3 | G.side x.1 x.2 = G.side r.1 r.2}.ncard :=
      Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl); exacts [hpq.trans hqr, hqr, rfl])
        (Set.toFinite _)
    have := G.ncard_incidences (G.side r.1 r.2)
    omega

/-- The next corner of the same face. -/
def nextSide (F : Type*) : F × Fin 3 ≃ F × Fin 3 :=
  (Equiv.refl F).prodCongr (Equiv.addRight 1)

/-- The corners of a gluing follow each other as the official ones do. -/
theorem reflTransGen_nextCorner_iff (c c' : F × Fin 3) :
    ReflTransGen G.NextCorner c c' ↔
      ReflTransGen (fun p q => Surface.CornerGlued G.side q p) (nextSide F c) (nextSide F c') := by
  have hstep : ∀ c c', G.NextCorner c c' ↔
      Surface.CornerGlued G.side (nextSide F c') (nextSide F c) := fun c c' => by
    have h : c.2 + 1 + 2 = c.2 := by rw [add_assoc]; exact add_zero _
    simp only [Canon.TriangleGluing.NextCorner, Surface.CornerGlued, nextSide,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight, h]
    exact and_comm
  constructor
  · exact ReflTransGen.lift (nextSide F) (fun a b => (hstep a b).1) c c'
  · intro h
    have := ReflTransGen.lift (p := G.NextCorner) (nextSide F).symm
      (fun a b hab => (hstep _ _).2 (by simpa using hab)) _ _ h
    simpa [Function.onFun] using this

open Classical in
/-- The number of pairs of ends by the official corners. -/
theorem fanCount_eq [Fintype F] (i j : E) :
    (G.fanCount i j : ℤ) = ∑ c : F × Fin 3, ∑ c' : F × Fin 3,
      if ReflTransGen (fun p q => Surface.CornerGlued G.side q p) c c' then
        (if G.side c.1 c.2 = i ∧ G.side c'.1 (c'.2 + 2) = j then 1 else 0) else 0 := by
  rw [Canon.TriangleGluing.fanCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans ((nextSide F).sum_comp _)
  refine (Finset.sum_congr rfl fun c' _ => ?_).trans ((nextSide F).sum_comp _)
  have h : c'.2 + 1 + 2 = c'.2 := by rw [add_assoc]; exact add_zero _
  simp only [reflTransGen_nextCorner_iff]
  simp only [nextSide, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight, h]
  split_ifs <;> simp_all

variable {S : Type*} [TopologicalSpace S] [Fintype F] {G}

/-- **The orientation matrix of a gluing is the official orientation matrix** of every ideal
triangulation with the same sides. -/
theorem orientationMatrix_eq (T : Surface.IdealTriangulation S F E) (h : T.side = G.side) :
    G.orientationMatrix = T.orientationMatrix := by
  ext i j
  rw [Canon.TriangleGluing.orientationMatrix, Surface.IdealTriangulation.orientationMatrix, h,
    Surface.orientationMatrix, Matrix.of_apply, Matrix.of_apply, fanCount_eq, fanCount_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c' _ => ?_
  split_ifs <;> simp

omit [Fintype F] in
/-- The mutable variables are indexed by the edges that are not boundary edges. -/
theorem mem_interiorEdges_iff [Fintype E] (T : Surface.IdealTriangulation S F E)
    (h : T.side = G.side) (e : E) : e ∈ G.interiorEdges ↔ ¬ T.IsBoundaryEdge e := by
  have hb : T.IsBoundaryEdge e ↔ {p : F × Fin 3 | G.side p.1 p.2 = e}.ncard = 1 := by
    rw [Surface.IdealTriangulation.IsBoundaryEdge, h, Set.ncard_eq_one]
    exact ⟨fun ⟨p, hp, hu⟩ => ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, hu⟩⟩,
      fun ⟨p, hp⟩ => ⟨p, Set.eq_singleton_iff_unique_mem.1 hp⟩⟩
  have h2 := G.ncard_incidences e
  rw [hb, Canon.TriangleGluing.interiorEdges, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Canon.TriangleGluing.IsInteriorEdge, Canon.TriangleGluing.incidences]
  omega

/-- The skew adjacency matrices have opposite signs. -/
theorem skewAdjacency_eq [DecidableEq E] (T : Surface.IdealTriangulation S F E)
    (h : T.side = G.side) (i j : E) : T.skewAdjacency i j = -G.skewAdjacency i j := by
  have hc : ∀ i j, (G.cornerCount i j : ℤ) =
      ∑ f, ∑ k : Fin 3, if G.side f k = j ∧ G.side f (k + 1) = i then 1 else 0 := fun i j => by
    rw [Canon.TriangleGluing.cornerCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
      Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, and_comm]
  rw [Surface.IdealTriangulation.skewAdjacency, h, Surface.skewAdjacency, Matrix.of_apply,
    Canon.TriangleGluing.skewAdjacency, Matrix.of_apply, hc, hc]
  simp only [Finset.sum_sub_distrib, neg_sub]

/-- **The exchange matrix of the seed of a gluing is the official exchange matrix** of every ideal
triangulation with the same sides: its columns are indexed by the same edges. -/
theorem clusterExchangeMatrix_eq [Fintype E] [DecidableEq E] (T : Surface.IdealTriangulation S F E)
    (h : T.side = G.side) :
    G.clusterExchangeMatrix =
      T.exchangeMatrix.submatrix id (Equiv.subtypeEquivRight (mem_interiorEdges_iff T h)) := by
  ext i j
  exact (skewAdjacency_eq T h i j).symm

end Published2.Links.SeedMatrices
