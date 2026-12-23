import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SlotInjective

/-!
# Associativity on classes

Two bracketings of one edge of the family of modules have one value on classes, and the value at a
position with one input is the image of that input.

## Main results

* `LanglandsTheory.sigma_classValue_bracketings`: associativity on classes;
* `LanglandsTheory.sigma_classValue_unary`: values of a position with one input.
-/

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- **The value at a position with one input** is the image of that input. -/
theorem sigma_classValue_unary {A B : ModuleTuple.{u} k} (G : A ⟶ B) {j : Fin B.index.card}
    {i : Fin A.index.card} (hi : fibre G.indexHom j = {i}) {e : Fin A.index.card → ℤ}
    (ξ : ∀ c, (A.obj c).homology (e c)) :
    (⟨_, classValue G j ξ⟩ : Σ n, (B.obj j).homology n) =
      ⟨_, unaryClass G j hi _ (ξ i)⟩ := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (e c), (fun c => QuotientAddGroup.mk (x c)) = ξ :=
    ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
  rw [classValue_mk, unaryClass_mk]
  refine apply_mk_congr (fun n z => (⟨n, z⟩ : Σ n, (B.obj j).homology n))
    (by rw [hi, Finset.sum_singleton]) ((G.maps j).congr' fun c hc => ?_) _ _
  obtain rfl : c = i := Finset.mem_singleton.1 (hi ▸ hc)
  simp [cycleTuple, singleCycle]

variable [Algebra ℚ k] {a b b' c : (moduleFamily k) _⦋0⦌}

/-- **Two bracketings have one value on classes.** -/
theorem sigma_classValue_bracketings {f : SSet.Edge a b} {g : SSet.Edge b c}
    {f' : SSet.Edge a b'} {g' : SSet.Edge b' c} {h : SSet.Edge a c}
    (T : SSet.Edge.CompStruct f g h) (T' : SSet.Edge.CompStruct f' g' h)
    (j : Fin (vertexTuple c).index.card) {e : Fin (vertexTuple a).index.card → ℤ}
    (hf : crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g).indexHom j) e = 0)
    (hf' : crossing (levelEdgeMap f').indexHom
      (fibre (levelEdgeMap f' ≫ levelEdgeMap g').indexHom j) e = 0)
    (ξ : ∀ p, ((vertexTuple a).obj p).homology (e p)) :
    (⟨_, classValue (levelEdgeMap g) j fun i => classValue (levelEdgeMap f) i ξ⟩ :
        Σ n, ((vertexTuple c).obj j).homology n) =
      ⟨_, classValue (levelEdgeMap g') j fun i => classValue (levelEdgeMap f') i ξ⟩ := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ p, ((vertexTuple a).obj p).cycles (e p),
      (fun p => QuotientAddGroup.mk (x p)) = ξ :=
    ⟨fun p => (ξ p).out, funext fun p => QuotientAddGroup.out_eq' _⟩
  have hs := sum_values (levelEdgeMap_comp_indexHom T) e j
  have hs' := sum_values (levelEdgeMap_comp_indexHom T') e j
  simp only [classValue_mk]
  have hmem := (congrArg (fun m => _ ∈ ((vertexTuple c).obj j).cycles m) hs).mp
    (toFun_mem_cycles (levelEdgeMap g) j (valueCycles (levelEdgeMap f) x))
  have hmem' := (congrArg (fun m => _ ∈ ((vertexTuple c).obj j).cycles m) hs').mp
    (toFun_mem_cycles (levelEdgeMap g') j (valueCycles (levelEdgeMap f') x))
  let F : ∀ n, ((vertexTuple c).obj j).homology n → Σ n, ((vertexTuple c).obj j).homology n :=
    fun n z => ⟨n, z⟩
  refine ((apply_mk_congr F hs rfl _ hmem).trans (congrArg (F _) (sub_eq_zero.1 ?_))).trans
    (apply_mk_congr F hs' rfl _ hmem').symm
  rw [← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.mem_addSubgroupOf.2 (values_sub_mem_boundaries T T' j hf hf' x))

end LanglandsTheory

end
