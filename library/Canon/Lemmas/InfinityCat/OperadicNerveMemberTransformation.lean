/-
The transformation from the families with a given number of members to their members, on the
operadic nerve.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSimplex
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The transformation from a family to its members

On the fibre of the operadic nerve of a topological category over the pointed set `⟨m⟩`, the
morphisms from the families to the one-member families of their members of index `i` form a
map from the fibre times `Δ[1]` to the operadic nerve: it starts at the inclusion of the fibre
and ends at the map that takes the member of index `i`.

* `OperadicNerve.memberTransformation U hC m i`: this map.
* `OperadicNerve.ι₀_comp_memberTransformation`,
  `OperadicNerve.ι₁_comp_memberTransformation_app`: its two ends.
* `OperadicNerve.memberSubcomplex U hC P`: the full simplicial subset of the operadic nerve on
  the families all of whose members satisfy `P`; the transformation preserves it
  (`OperadicNerve.memberTransformation_app_mem`).
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

open MonoidalCategory CartesianMonoidalCategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The monotone map to `{0, 1}` that a simplex of `Δ[1]` is, on the copy of its set of vertices
in the universe of the objects. -/
def coord {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u + 1}).obj d) :
    ULift.{u} (Fin (d.unop.len + 1)) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv t).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩

/-- The transformation from the inclusion of the fibre of the operadic nerve over `⟨m⟩` to the
functor that takes the member of index `i`: on a simplex of the fibre and a simplex of `Δ[1]`
it is the simplicial functor that is the given one on the vertices over `0` and the simplicial
functor of the members of index `i` on the vertices over `1`. -/
noncomputable def memberTransformation (m : ℕ) (i : Fin m) :
    (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1] ⟶ OperadicNerve U hC where
  app d := ↾fun x => (cylData (isOver_of_mem_ofSimplex x.1.2) i (coord x.2)).functor
  naturality d d' θ := by
    ext x
    exact (CoherentNerve.RetractData.functor_comap
      (cylData (isOver_of_mem_ofSimplex x.1.2) i (coord x.2)) θ.unop.toOrderHom.uliftMap).symm

/-- The transformation to the members of index `i` starts at the inclusion of the fibre. -/
theorem ι₀_comp_memberTransformation (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformation U hC m i = (fibre (proj U hC) (NFin.pt.{u + 1} m)).ι := by
  ext d x
  exact cylData_functor_zero (isOver_of_mem_ofSimplex x.2) i

/-- The transformation to the members of index `i` ends at the simplicial functors of the
members of index `i`. -/
theorem ι₁_comp_memberTransformation_app (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (x : (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}).obj d) :
    (SSet.ι₁ ≫ memberTransformation U hC m i).app d x =
      memberSimplex (isOver_of_mem_ofSimplex x.2) i :=
  rfl

/-- The full simplicial subset of the operadic nerve on the families all of whose members
satisfy `P`. -/
noncomputable def memberSubcomplex (P : C → Prop) : (OperadicNerve U hC).Subcomplex :=
  fullSubcomplex (OperadicNerve U hC) {S | ∀ i, P ((family S).2 i)}

variable {U hC} in
/-- If all members of a family satisfy `P`, then so do all members of the family itself and of
the one-member family of any of its members. -/
theorem Fam.forall_cylObj (P : C → Prop) (ε : Fin 2) (y : Fam U hC) (jy : Fin y.1)
    (hy : ∀ j, P (y.2 j)) (j : Fin (Fam.cylObj ε y jy).1) : P ((Fam.cylObj ε y jy).2 j) := by
  fin_cases ε
  · exact hy j
  · exact hy jy

/-- The transformation to the members of index `i` preserves the simplicial subset of the
families all of whose members satisfy `P`. -/
theorem memberTransformation_app_mem (P : C → Prop) (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (x : ((fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1]).obj d)
    (hx : x.1.1 ∈ (memberSubcomplex U hC P).obj d) :
    (memberTransformation U hC m i).app d x ∈ (memberSubcomplex U hC P).obj d :=
  fun v j => Fam.forall_cylObj P _ _ _ (hx v) j

end OperadicNerve

end InfinityCat
