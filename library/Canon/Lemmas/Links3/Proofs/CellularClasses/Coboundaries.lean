import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Lemmas.Burnside.CubeCochain
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CubicalComplex

/-!
# Cochains of a functor on the cube

The official cochains modulo two of a functor from the cube to the Burnside category are the
homomorphisms on the complex of its span data, and the differentials agree.
-/

noncomputable section

open Burnside CategoryTheory
open Canon.ElementComplex
open Canon.LinkHomology (vertexState mem_vertexState)
open Canon.LinkHomology.RealizationCohomology

namespace Published3.Links.CellularClasses

variable {n k m : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}

/-- An element at a vertex of weight `m`, as an index of the complex of the span data. -/
def cellIndex {v : Cube n} (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier) :
    VertexIndex (toCubeFunctor F) k (k + m) :=
  ⟨⟨v.vertex, x⟩, (congrArg (· + k) hv).trans (add_comm m k)⟩

/-- The number of ones at the vertex of an index. -/
theorem weight_vertexIndex (y : VertexIndex (toCubeFunctor F) k (k + m)) :
    (Cube.mk y.1.1).weight = m :=
  Nat.add_right_cancel (y.2.trans (add_comm k m))

/-- The cochains modulo two of the functor as homomorphisms on the complex of the span data. -/
def cochainEquiv (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0})
    (k m : ℕ) : CubeCochain.Cochain F (ZMod 2) m ≃+
      ((VertexIndex (toCubeFunctor F) k (k + m) →₀ ℤ) →+ ZMod 2) where
  toFun c := ofValues fun y => c ⟨⟨y.1.1⟩, weight_vertexIndex y⟩ y.1.2
  invFun f v x := f (Finsupp.single (cellIndex v.2 x) 1)
  left_inv _ := funext fun _ => funext fun _ => (ofValues_single _ _ 1).trans (one_smul ℤ _)
  right_inv _ := Finsupp.addHom_ext' fun _ => AddMonoidHom.ext_int
    ((ofValues_single _ _ 1).trans (one_smul ℤ _))
  map_add' _ _ := (congrArg Finsupp.liftAddHom (funext fun _ =>
    map_add (zmultiplesAddHom (ZMod 2)) _ _)).trans (map_add Finsupp.liftAddHom _ _)

/-- The values of a function on the image of an element along an edge are its pull-back. -/
theorem ofValues_edgeImage {u w : Fin n → Bool} (h : w < u) (φ : (F.obj ⟨⟨w⟩⟩).carrier → ZMod 2)
    (x : (F.obj ⟨⟨u⟩⟩).carrier) :
    ofValues (ι := (toCubeFunctor F).obj w) φ (edgeImage (F := toCubeFunctor F) h x) =
      (F.map (cubeArrow h.le).toLoc).pullback (ZMod 2) (ZMod 2) φ x := by
  have := (F.obj ⟨⟨w⟩⟩).finite
  have : Fintype (F.obj ⟨⟨w⟩⟩).carrier := Fintype.ofFinite _
  refine Eq.trans ?_ (Correspondence.pullback_apply_eq_sum _ _ _ _ _).symm
  refine (Finsupp.sum_fintype _ (fun y c => c • φ y) fun _ => zero_smul ℤ _).trans ?_
  exact Finset.sum_congr rfl fun y _ => natCast_zsmul _ _

/-- The values on the image of a combination under a map of the basis vectors. -/
theorem ofValues_mapDomain {ι κ : Type} (v : κ → ZMod 2) (f : ι → κ) (p : ι →₀ ℤ) :
    ofValues v (Finsupp.mapDomain f p) = ofValues (fun i => v (f i)) p :=
  Finsupp.sum_mapDomain_index (h := fun y c => c • v y) (fun _ => zero_smul _ _)
    fun _ _ _ => add_smul _ _ _

/-- A sign does not change an element of the field of two elements. -/
theorem sign_smul {s : ℤ} (hs : s * s = 1) (a : ZMod 2) : s • a = a := by
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one s hs) with rfl | rfl
  · exact one_smul ℤ a
  · exact (neg_one_smul ℤ a).trans (ZMod.neg_eq_self_mod_two a)

/-- **The differentials.** The differential of the cochains is dual to the boundary. -/
theorem cochainEquiv_differential (b : CubeCochain.Cochain F (ZMod 2) m) :
    cochainEquiv F k (m + 1) (CubeCochain.differential F (ZMod 2) (ZMod 2)
        KhovanovB.CubeCommutes.edgeSign m b) =
      (cochainEquiv F k m b).comp (vertexBoundary (toCubeFunctor F) k (k + m)) := by
  refine Finsupp.addHom_ext' fun ⟨⟨u, x⟩, hu⟩ => AddMonoidHom.ext_int ?_
  have hv : (Cube.mk u).weight = m + 1 := weight_vertexIndex (m := m + 1) ⟨⟨u, x⟩, hu⟩
  let T (i : Fin n) : ZMod 2 := if h : u i = true then
    (F.map (CubeCochain.edge ⟨u⟩ i)).pullback (ZMod 2) (ZMod 2)
      (b ⟨⟨Function.update u i false⟩, CubeCochain.weight_update_false hv h⟩) x else 0
  have hT {i : Fin n} (h : u i = true) : T i =
    (F.map (CubeCochain.edge ⟨u⟩ i)).pullback (ZMod 2) (ZMod 2)
      (b ⟨⟨Function.update u i false⟩, CubeCochain.weight_update_false hv h⟩) x := dif_pos h
  have hl : cochainEquiv F k m b (vertexBoundary (toCubeFunctor F) k (k + m)
      (Finsupp.single ⟨⟨u, x⟩, hu⟩ 1)) = ∑ i : {i // i ∈ vertexState u}, T i := by
    rw [vertexBoundary, ofValues_single, one_smul, vertexBoundaryValue, map_neg,
      ZMod.neg_eq_self_mod_two, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, sign_smul (edgeSign_mul_self u i)]
    refine (ofValues_mapDomain _ _ _).trans ((ofValues_edgeImage (clearBit_lt i.2) _ x).trans ?_)
    exact (hT (mem_vertexState.1 i.2)).symm
  have hr : cochainEquiv F k (m + 1) (CubeCochain.differential F (ZMod 2) (ZMod 2)
      KhovanovB.CubeCommutes.edgeSign m b) (Finsupp.single ⟨⟨u, x⟩, hu⟩ 1) = ∑ i, T i := by
    refine ((ofValues_single _ _ 1).trans (one_smul ℤ _)).trans ((congrFun
      (CubeCochain.differential_apply F (ZMod 2) (ZMod 2) _ m b ⟨⟨u⟩, hv⟩) x).trans ?_)
    refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    by_cases h : u i = true
    · refine (congrFun (dif_pos h) x).trans (Eq.trans (sign_smul ?_ _) (hT h).symm)
      rw [KhovanovB.CubeCommutes.edgeSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    · exact (congrFun (dif_neg h) x).trans (show T i = 0 from dif_neg h).symm
  refine hr.trans (Eq.trans ?_ hl.symm)
  exact (((Finset.sum_coe_sort (vertexState u) T).trans (Finset.sum_subset (Finset.subset_univ _)
    fun i _ hi => dif_neg fun h => hi (mem_vertexState.2 h)))).symm

end Published3.Links.CellularClasses
