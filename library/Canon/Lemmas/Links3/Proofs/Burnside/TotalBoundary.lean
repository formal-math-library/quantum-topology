import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Lemmas.Links3.Burnside.TotalBoundary
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CubicalComplex
import Mathlib.Data.ZMod.Basic

/-!
# The complex of a functor on the cube

Some proofs take the chain complex of a functor from the cube to the Burnside category on span data,
with one generator for every element of the functor. For the span data of a lax functor this is the
official total complex with a certain sign assignment.

## Main results

* `Published3.Links.TotalBoundary.edgeImage_eq`: the image of an element under a span is given by
  the linearisation of the span.
* `Published3.Links.TotalBoundary.isCubeSignAssignment_vertexSign`: the signs of the proofs are a
  sign assignment.
* `Published3.Links.TotalBoundary.boundary_chainEquiv`: the boundaries agree.
-/

noncomputable section

open CategoryTheory Burnside Published3.BurnsideFunctor
open Canon.LinkHomology (BurnsideCubeFunctor CubeVertex vertexState)
open Canon.LinkHomology.RealizationCohomology

namespace Published3.Links.TotalBoundary

variable {n : ℕ}

/-- The correspondence of an inequality of vertices. -/
abbrev span (F : BurnsideCubeFunctor n) {u w : CubeVertex n} (h : w < u) :
    Correspondence ⟨F.obj u, F.finite_obj u⟩ ⟨F.obj w, F.finite_obj w⟩ :=
  ⟨F.hom u w h, F.finite_hom u w h, F.src, F.tgt⟩

/-- The image of an element under a span is its image under the linearisation. -/
theorem edgeImage_eq (F : BurnsideCubeFunctor n) {u w : CubeVertex n} (h : w < u) (x : F.obj u) :
    edgeImage h x = linearization (span F h) (Finsupp.single x 1) := by
  classical
  have := Fintype.ofFinite (F.hom u w h)
  ext y
  rw [edgeImage_apply, linearization_single, Finsupp.finsetSum_apply]
  have h1 (a : F.hom u w h) : (if F.src a = x then Finsupp.single (F.tgt a) (1 : ℤ) else 0) y =
      if F.src a = x ∧ F.tgt a = y then 1 else 0 := by
    by_cases ha : F.src a = x <;> simp [ha, Finsupp.single_apply]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_boole]
  exact congrArg Nat.cast (Nat.subtype_card _ fun a => Finset.mem_filter_univ a)

/-- The signs of the proofs: for an edge from `u` to `v` in the direction `i` one plus the number of
ones of `u` after `i`. -/
def vertexSign (u v : Fin n → Bool) : ZMod 2 :=
  1 + (Finset.univ.filter fun b => u b = true ∧ ∃ i < b, u i ≠ v i).card

/-- The sign of the edge in the direction `i` to a vertex `v`. -/
theorem vertexSign_update {v : Fin n → Bool} {i : Fin n} (hi : v i = false) :
    vertexSign (Function.update v i true) v =
      1 + (Finset.univ.filter fun b => v b = true ∧ i < b).card := by
  refine congrArg (fun s : Finset (Fin n) => 1 + (s.card : ZMod 2))
    (Finset.filter_congr fun b _ => ?_)
  have h (l : Fin n) : Function.update v i true l ≠ v l ↔ l = i := by
    by_cases hl : l = i
    · subst hl
      simp [hi]
    · simp [hl]
  simp only [h, exists_eq_right]
  refine and_congr_left fun hb => ?_
  rw [Function.update_of_ne hb.ne']

/-- The signs of a square of the cube. -/
theorem vertexSign_square {w : Fin n → Bool} {i j : Fin n} (hij : i < j) (hi : w i = false)
    (hj : w j = false) :
    vertexSign (Function.update (Function.update w i true) j true) (Function.update w i true) +
        vertexSign (Function.update w i true) w +
      (vertexSign (Function.update (Function.update w i true) j true) (Function.update w j true) +
        vertexSign (Function.update w j true) w) = 1 := by
  have h1 : (Finset.univ.filter fun b => Function.update w i true b = true ∧ j < b) =
      Finset.univ.filter fun b => w b = true ∧ j < b :=
    Finset.filter_congr fun b _ => and_congr_left fun hb => by
      rw [Function.update_of_ne (hij.trans hb).ne']
  have h2 : (Finset.univ.filter fun b => Function.update w j true b = true ∧ i < b) =
      insert j (Finset.univ.filter fun b => w b = true ∧ i < b) := by
    ext b
    by_cases hb : b = j
    · subst hb
      simp [hij]
    · simp [hb]
  rw [vertexSign_update (by rw [Function.update_of_ne hij.ne', hj]), vertexSign_update hi,
    vertexSign_update hj, Function.update_comm hij.ne,
    vertexSign_update (by rw [Function.update_of_ne hij.ne, hi]), h1, h2,
    Finset.card_insert_of_notMem (by simp [hj]), Nat.cast_add, Nat.cast_one]
  generalize ((Finset.univ.filter fun b => w b = true ∧ i < b).card : ZMod 2) = a
  generalize ((Finset.univ.filter fun b => w b = true ∧ j < b).card : ZMod 2) = b
  revert a b
  decide

/-- The signs are a sign assignment. -/
theorem isCubeSignAssignment_vertexSign : IsCubeSignAssignment (vertexSign (n := n)) := by
  intro u w h hw
  obtain ⟨i, j, hij, hi, hj, rfl⟩ := exists_eq_update_update h.le hw
  have hne : Function.update w i true ≠ Function.update w j true := fun he => by
    have := congrFun he i
    rw [Function.update_self, Function.update_of_ne hij, hi] at this
    exact absurd this (by simp)
  rw [Ioo_update_update hij hi hj, finsum_mem_pair hne]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact vertexSign_square hlt hi hj
  · rw [add_comm, Function.update_comm hij]
    exact vertexSign_square hlt hj hi

section

variable (L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}) (k q : ℕ)

attribute [local instance] FiniteSet.finite

/-- A chain of the proofs as an official one: for every vertex, the combination of the elements over
it. -/
def chainEquiv :
    (VertexIndex (toCubeFunctor L) k q →₀ ℤ) ≃ₗ[ℤ] BurnsideFunctor.Chain L k q where
  toFun c v := Finsupp.equivFunOnFinite.symm fun x => c ⟨⟨v.1.vertex, x⟩, v.2⟩
  invFun d := Finsupp.equivFunOnFinite.symm fun z => d ⟨⟨z.1.1⟩, z.2⟩ z.1.2
  map_add' _ _ := funext fun _ => Finsupp.ext fun _ => rfl
  map_smul' _ _ := funext fun _ => Finsupp.ext fun _ => rfl
  left_inv _ := Finsupp.ext fun _ => rfl
  right_inv _ := funext fun _ => Finsupp.ext fun _ => rfl

theorem chainEquiv_apply (c : VertexIndex (toCubeFunctor L) k q →₀ ℤ) (v) (x) :
    chainEquiv L k q c v x = c ⟨⟨v.1.vertex, x⟩, v.2⟩ := by
  rfl

/-- The sign of an edge. -/
theorem neg_one_pow_vertexSign {u : CubeVertex n} {i : Fin n} (hi : i ∈ vertexState u) :
    (-1 : ℤ) ^ (vertexSign u (clearBit u i)).val = -edgeSign u i := by
  have h1 : vertexSign u (clearBit u i) =
      1 + (((vertexState u).filter fun b => i < b).card : ZMod 2) := by
    have h := vertexSign_update (v := clearBit u i) (i := i) (by simp [clearBit])
    rw [show Function.update (clearBit u i) i true = u from setBit_clearBit_self hi] at h
    rw [h]
    congr 3
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Canon.LinkHomology.mem_vertexState]
    exact and_congr_left fun hb => by rw [clearBit, Function.update_of_ne hb.ne']
  rw [h1, edgeSign]
  rcases Nat.even_or_odd ((vertexState u).filter fun b => i < b).card with h | h
  · rw [h.natCast_zmod_two, h.neg_one_pow]
    rfl
  · rw [h.natCast_zmod_two, h.neg_one_pow]
    rfl

/-- A vertex below another one of the next weight differs from it in one coordinate. -/
theorem exists_eq_clearBit {u v : CubeVertex n} (h : v ≤ u)
    (hw : (Cube.mk u).weight = (Cube.mk v).weight + 1) :
    ∃ i ∈ vertexState u, v = clearBit u i := by
  have hs : vertexState v ⊆ vertexState u := fun b hb => by
    rw [Canon.LinkHomology.mem_vertexState] at hb ⊢
    exact top_le_iff.1 (hb.symm.trans_le (h b))
  obtain ⟨i, hi, he⟩ := Finset.exists_eq_insert_iff.2 ⟨hs, hw.symm⟩
  refine ⟨i, he ▸ Finset.mem_insert_self _ _, Canon.LinkHomology.vertexState_injective ?_⟩
  rw [vertexState_clearBit, ← he, Finset.erase_insert hi]

/-- The chain of an element has one component. -/
theorem chainEquiv_single {u : CubeVertex n} (x : (toCubeFunctor L).obj u)
    (hz : (vertexState u).card + k = q) :
    chainEquiv L k q (Finsupp.single ⟨⟨u, x⟩, hz⟩ 1) ⟨⟨u⟩, hz⟩ = Finsupp.single x 1 := by
  classical
  ext x'
  exact Finsupp.single_apply_left (f := fun x => (⟨⟨u, x⟩, hz⟩ : VertexIndex (toCubeFunctor L) k q))
    (fun a b h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2) x x' 1

/-- At other vertices the chain of an element is zero. -/
theorem chainEquiv_single_of_ne {u u' : CubeVertex n} (x : (toCubeFunctor L).obj u)
    (hz : (vertexState u).card + k = q) (h : u' ≠ u) (hz' : (Cube.mk u').weight + k = q) :
    chainEquiv L k q (Finsupp.single ⟨⟨u, x⟩, hz⟩ 1) ⟨⟨u'⟩, hz'⟩ = 0 := by
  classical
  ext x'
  exact Finsupp.single_eq_of_ne fun e => h (congrArg (fun z => z.1.1) e)

/-- The boundary of an element at a vertex below. -/
theorem vertexBoundaryValue_clearBit {F : BurnsideCubeFunctor n} {u : CubeVertex n} (x : F.obj u)
    (hz : (vertexState u).card + k = q + 1) {i : Fin n} (hi : i ∈ vertexState u)
    (y : F.obj (clearBit u i)) (hv : (vertexState (clearBit u i)).card + k = q) :
    vertexBoundaryValue (F := F) q ⟨⟨u, x⟩, hz⟩ ⟨⟨clearBit u i, y⟩, hv⟩ =
      -edgeSign u i * edgeImage (clearBit_lt hi) x y := by
  classical
  rw [vertexBoundaryValue, Finsupp.neg_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ⟨i, hi⟩, neg_mul]
  · refine congrArg (fun a => -(edgeSign u i * a)) ?_
    exact Finsupp.mapDomain_apply
      (f := fun y => (⟨⟨clearBit u i, y⟩, hv⟩ : VertexIndex F k q))
      (fun a b h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2) _ y
  · intro j _ hj
    refine (congrArg (edgeSign u j * ·) (Finsupp.mapDomain_of_notMem_range _ _ ?_)).trans
      (mul_zero _)
    rintro ⟨y', h⟩
    have h1 : clearBit u j = clearBit u i := congrArg (fun z => z.1.1) h
    refine hj (Subtype.ext ?_)
    by_contra hji
    have h2 := congrFun h1 i
    rw [clearBit, clearBit, Function.update_self, Function.update_of_ne (Ne.symm hji),
      Canon.LinkHomology.mem_vertexState.1 hi] at h2
    exact absurd h2 (by simp)
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The boundary of an element has no component at a vertex that is not below. -/
theorem vertexBoundaryValue_of_not_le {F : BurnsideCubeFunctor n} {u v : CubeVertex n} (x : F.obj u)
    (hz : (vertexState u).card + k = q + 1) (h : ¬ v ≤ u) (y : F.obj v)
    (hv : (vertexState v).card + k = q) :
    vertexBoundaryValue (F := F) q ⟨⟨u, x⟩, hz⟩ ⟨⟨v, y⟩, hv⟩ = 0 := by
  rw [vertexBoundaryValue, Finsupp.neg_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, neg_zero]
  intro i _
  refine (congrArg (edgeSign u i * ·) (Finsupp.mapDomain_of_notMem_range _ _ ?_)).trans (mul_zero _)
  rintro ⟨y', h'⟩
  exact h ((congrArg (fun z => z.1.1) h').symm.trans_le (clearBit_lt i.2).le)

/-- **The boundary** of the complex of the proofs is the official one. -/
theorem boundary_chainEquiv (c : VertexIndex (toCubeFunctor L) k (q + 1) →₀ ℤ) :
    boundary L vertexSign k q (chainEquiv L k (q + 1) c) =
      chainEquiv L k q (vertexBoundary (toCubeFunctor L) k q c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, map_add, hc, hd]
  | single z a =>
    rw [vertexBoundary, Canon.ElementComplex.ofValues_single, map_zsmul, ← Finsupp.smul_single_one,
      map_smul, map_smul]
    refine congrArg (a • ·) ?_
    obtain ⟨⟨u, x⟩, hz⟩ := z
    refine funext fun ⟨⟨v⟩, hv⟩ => Finsupp.ext fun y => ?_
    rw [boundary_apply, chainEquiv_apply, Finset.sum_eq_single u]
    · by_cases h : v ≤ u
      · obtain ⟨i, hi, rfl⟩ := exists_eq_clearBit h
          (Nat.add_right_cancel (m := k) (hz.trans ((congrArg (· + 1) hv).symm.trans
            (Nat.add_right_comm _ _ _))))
        rw [dif_pos ⟨h, hz⟩, chainEquiv_single]
        refine Eq.trans ?_ (vertexBoundaryValue_clearBit k q x hz hi y hv).symm
        exact congrArg₂ (· * ·) (neg_one_pow_vertexSign hi)
          (DFunLike.congr_fun (edgeImage_eq (toCubeFunctor L) (clearBit_lt hi) x).symm y)
      · rw [dif_neg fun hh => h hh.1]
        exact (vertexBoundaryValue_of_not_le k q x hz h y hv).symm
    · intro u' _ hu'
      by_cases h : v ≤ u' ∧ (Cube.mk u').weight + k = q + 1
      · rw [dif_pos h, chainEquiv_single_of_ne _ _ _ _ _ hu', map_zero, smul_zero]
      · exact dif_neg h
    · exact fun h => (h (Finset.mem_univ u)).elim

end

end Published3.Links.TotalBoundary
