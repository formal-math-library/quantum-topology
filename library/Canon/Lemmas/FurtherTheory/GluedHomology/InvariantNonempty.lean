import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Being non-empty is a symmetric monoidal functor

## Main results

* `FurtherTheory.GluedHomology.isSymMonFunctor_ι_comp_ofInvariant_nonempty`: being non-empty is a
  symmetric monoidal functor to truth values on the families of the objects of a topological
  category with some property, if an empty object has the property.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

namespace FurtherTheory.GluedHomology

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Being non-empty is a symmetric monoidal functor to truth values on the families of the objects
with a property `R`, if an object `E` without points, which all such objects map to, has the
property. -/
theorem isSymMonFunctor_ι_comp_ofInvariant_nonempty {R : C → Prop} {E : C} (hE : R E)
    (hE₀ : IsEmpty (U.obj E)) (hE₁ : ∀ Z, IsEmpty (U.obj Z) → Nonempty (Z ⟶ E)) :
    IsSymMonFunctor ((memberSubcomplex U hC R).ι ≫ proj U hC) PropFam.proj.{u + 1}
      ((memberSubcomplex U hC R).ι ≫
        ofInvariant (fun M => Nonempty (U.obj M)) fun _ _ g h => h.map (U.map g)) := by
  refine ⟨(Category.assoc _ _ _).trans (congrArg _ (ofInvariant_comp_proj _ _)), fun e he => ?_⟩
  obtain ⟨X, Y, F, hF⟩ := exists_edge_eq e.1
  obtain ⟨e, he'⟩ := e
  obtain rfl : e = edge F := hF
  change IsCoCartesianEdge _ ((ofInvariant _ _).app _ (edge F))
  rw [ofInvariant_app_edge]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  by_contra h
  classical
  let β : Fin Y.1 → Option (Fin 1) := fun k => if k = j then some 0 else none
  have h' (i : Fin X.1) (hi : Fam.Hom.index F i = some j) : Nonempty (X.2 i ⟶ E) :=
    hE₁ _ (not_nonempty_iff.1 fun hX => h ⟨i, hi, hX⟩)
  let G₀ (i : Fin X.1) : Fam.Component X (Fam.singleObj U hC E) i :=
    if h : Fam.Hom.index F i = some j then Sum.inr ⟨0, (h' i h).some⟩ else Sum.inl PUnit.unit
  have hG₀ {i : Fin X.1} {k : Fin 1} (f : X.2 i ⟶ (Fam.singleObj U hC E).2 k) :
      IsEmpty (U.obj (X.2 i)) := ⟨fun x => hE₀.false (U.map f x)⟩
  let G : X ⟶ Fam.singleObj U hC E :=
    ⟨G₀, fun i _ f _ x => ((hG₀ f).false x).elim, fun i _ _ f _ _ _ _ =>
      Set.disjoint_left.2 fun _ ⟨x, _⟩ => ((hG₀ f).false x).elim⟩
  have hG (i : Fin X.1) : Fam.Hom.index G i = (Fam.Hom.index F i).bind β := by
    by_cases hi : Fam.Hom.index F i = some j
    · rw [hi, Fam.Hom.index_of_eq_inr G (dif_pos hi)]
      exact (if_pos rfl).symm
    · rw [Fam.Hom.index_of_eq_inl G (dif_neg hi)]
      cases hk : Fam.Hom.index F i with
      | none => rfl
      | some k => exact (if_neg fun hkj => hi (hk.trans (congrArg some hkj))).symm
  have hX : vertex X ∈ (memberSubcomplex U hC R).obj (op ⦋0⦌) :=
    δ_one_edge F ▸ (memberSubcomplex U hC R).map (SimplexCategory.δ 1).op he'
  obtain ⟨H, hH⟩ := exists_hom_of_isCoCartesianEdge (memberSubcomplex U hC R) F G β he'
    (mem_fullSubcomplex_of_edge (.mk _ (δ_one_edge G) (δ_zero_edge G))
      ((vertex_mem_fullSubcomplex_iff _).1 hX) fun _ => hE) he hG
  obtain ⟨f, -⟩ := Fam.Hom.exists_of_index_eq_some H (a := j) (b := 0)
    ((congrFun hH j).trans (if_pos rfl))
  exact hj.elim fun y => hE₀.false (U.map f y)

end FurtherTheory.GluedHomology
