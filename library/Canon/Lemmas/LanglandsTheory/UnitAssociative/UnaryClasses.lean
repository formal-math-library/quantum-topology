import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.InertEdges

/-!
# Maps with one input on homology

The map on homology of a map with one input is the class of its unary part, it is bijective at a
quasi-isomorphism, and along a triangle of edges it is the composite.

## Main results

* `LanglandsTheory.unaryClass_mk_positionHom`;
* `LanglandsTheory.bijective_unaryClass_of_isQuasiIsoAt`;
* `LanglandsTheory.unaryClass_comp`, `LanglandsTheory.injective_unaryClass_of_comp`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat Simplicial InfinityCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k} (G : A ⟶ B)
  {i : Fin A.index.card} {j : Fin B.index.card} (hi : fibre G.indexHom j = {i})

/-- On classes of cycles it is the class of the unary part. -/
theorem unaryClass_mk_positionHom {n : ℤ} (x : (A.obj i).cycles n) :
    unaryClass G j hi n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨_, positionHom_mem_cycles G hi x.2⟩ := by
  rw [unaryClass_mk]
  exact congrArg QuotientAddGroup.mk (Subtype.ext ((positionHom_spec G hi _).trans
    (congrArg (positionHom G hi) (by simp [singleCycle]))))

include hi in
/-- At a quasi-isomorphism it is bijective. -/
theorem bijective_unaryClass_of_isQuasiIsoAt (h : (G.maps j).IsQuasiIsoAt i) (n : ℤ) :
    Function.Bijective (unaryClass G j hi n) := by
  have hs : ∀ x hx, (G.maps j).single i n x hx = positionHom G hi x := fun x hx =>
    (positionHom_spec G hi _).trans (congrArg (positionHom G hi) (by simp))
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [unaryClass_mk_positionHom, QuotientAddGroup.eq_zero_iff] at hu
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      ((h n).2 x.1 x.2 ((congrArg (· ∈ _) (hs x.1 x.2.1)).mpr (AddSubgroup.mem_addSubgroupOf.1 hu))))
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨x, hx, hxy⟩ := (h n).1 y.1 y.2
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, (unaryClass_mk_positionHom G hi _).trans
      (sub_eq_zero.1 ?_)⟩
    rw [← QuotientAddGroup.mk_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ((congrArg (· - _ ∈ _) (hs x hx.1)).mp hxy))

variable [Algebra ℚ k] {a b c : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
  {h : SSet.Edge a c} (T : SSet.Edge.CompStruct f g h)
  {p : Fin (vertexTuple a).index.card} {q : Fin (vertexTuple b).index.card}
  {r : Fin (vertexTuple c).index.card} (hf : fibre (levelEdgeMap f).indexHom q = {p})
  (hg : fibre (levelEdgeMap g).indexHom r = {q}) (hh : fibre (levelEdgeMap h).indexHom r = {p})

include T in
/-- Along a triangle it is the composite. -/
theorem unaryClass_comp (n : ℤ) (u : ((vertexTuple a).obj p).homology n) :
    unaryClass (levelEdgeMap g) r hg n (unaryClass (levelEdgeMap f) q hf n u) =
      unaryClass (levelEdgeMap h) r hh n u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [unaryClass_mk_positionHom, unaryClass_mk_positionHom, unaryClass_mk_positionHom]
  refine sub_eq_zero.1 ?_
  rw [← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
    (unaryPart_sub_mem_boundaries T hf hg hh x.2))

include T hf hh in
/-- The second edge is injective if the first is surjective and the composite is injective. -/
theorem injective_unaryClass_of_comp (n : ℤ)
    (hs : Function.Surjective (unaryClass (levelEdgeMap f) q hf n))
    (hj : Function.Injective (unaryClass (levelEdgeMap h) r hh n)) :
    Function.Injective (unaryClass (levelEdgeMap g) r hg n) := fun u u' e => by
  obtain ⟨x, rfl⟩ := hs u
  obtain ⟨x', rfl⟩ := hs u'
  rw [unaryClass_comp T hf hg hh, unaryClass_comp T hf hg hh] at e
  exact congrArg _ (hj e)

end LanglandsTheory

end
