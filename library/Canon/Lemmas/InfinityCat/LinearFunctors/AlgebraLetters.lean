import Canon.Lemmas.InfinityCat.CoherentStrictCoconeElements
import Canon.Lemmas.InfinityCat.CosieveNerve
import Canon.Lemmas.InfinityCat.LinearFunctors.LeftModuleOperad
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# The algebra letters

The operad of algebras `Assoc^⊗` is the part of `LM^⊗` without module letters.  No morphism leaves
it, and its part over `N(Δᵒᵖ) × Δ¹` is the end `1`.

## Main results

* `InfinityCat.LinearFunctors.isDiscreteLeftFibration_assToLM`
* `InfinityCat.LinearFunctors.isPullback_deltaOpArrowEnd`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.LinearFunctors

instance full_toLM : Ass.toLM.Full where
  map_surjective f := ⟨LM.Hom.toAss f, LM.Hom.ext rfl⟩

instance faithful_toLM : Ass.toLM.Faithful where
  map_injective h := congrArg LM.Hom.toAss h

/-- A morphism out of a family of algebra letters has no module letters in its target. -/
theorem exists_toLM_obj_eq {n : Assoc} {y : LM} (f : Ass.toLM.obj n ⟶ y) :
    ∃ m, Ass.toLM.obj m = y := by
  obtain ⟨m, c⟩ := y
  refine ⟨m, congrArg (LM.mk m) (funext fun j => ?_)⟩
  obtain ⟨k, hk⟩ := LM.Hom.coloring f j
  by_contra hj
  have hm : c j = .m := by
    cases h : c j
    · exact absurd h.symm hj
    · rfl
  have h : LM.Color.m ∈ List.map (Ass.toLM.obj n).col ((LM.Hom.toAss f).fibre j) := by
    rw [hk, if_pos hm]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  obtain ⟨i, -, hi⟩ := List.mem_map.1 h
  exact absurd (show LM.Color.a = .m from hi) (by decide)

/-- The operad of algebras is the part of `LM^⊗` without module letters, and morphisms do not
leave it. -/
theorem isDiscreteLeftFibration_assToLM : IsDiscreteLeftFibration assToLM.{u} :=
  (isDiscreteLeftFibration_nerveMap_of_cosieve Ass.toLM
    (fun _ _ h => congrArg LM.n h) fun _ _ f => exists_toLM_obj_eq f).uliftFunctor_map

/-- The end `1` of `N(Δᵒᵖ) × Δ¹` is not left by morphisms. -/
theorem isDiscreteLeftFibration_deltaOpArrowEnd :
    IsDiscreteLeftFibration (deltaOpArrowEnd.{u} 1) := by
  let F : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2) :=
    AsSmall.down ⋙ (𝟭 _).prod' ((Functor.const _).obj 1) ⋙ AsSmall.up
  have : F.Full := ⟨fun {a b} f => ⟨AsSmall.up.map (AsSmall.down.map f).1,
    ULift.ext _ _ (Prod.ext rfl (Subsingleton.elim _ _))⟩⟩
  have : F.Faithful := ⟨fun {a b f g} h => ULift.ext _ _
    (congrArg (fun k : F.obj a ⟶ F.obj b => (AsSmall.down.map k).1) h)⟩
  refine isDiscreteLeftFibration_nerveMap_of_cosieve F
    (fun a b h => ?_) fun a d f => ?_
  · exact ULift.ext _ _ (congrArg (fun k => (AsSmall.down.obj k).1) h)
  · refine ⟨AsSmall.up.obj (AsSmall.down.obj d).1, ULift.ext _ _ (Prod.ext rfl ?_)⟩
    exact le_antisymm (leOfHom (AsSmall.down.map f).2) (Fin.le_last _)

/-- The end `1` is the part of `N(Δᵒᵖ) × Δ¹` over the algebra letters. -/
theorem isPullback_deltaOpArrowEnd : IsPullback (deltaOpArrowEnd.{u} 1)
    (asSmallDown ≫ cutNerve) lcutGammaNerve assToLM := by
  have w : deltaOpArrowEnd.{u} 1 ≫ lcutGammaNerve = (asSmallDown ≫ cutNerve) ≫ assToLM := by
    ext n x
    exact ULift.ext _ _ (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.comp_id _))
  have hi {Δ} {x y : assNerve.{u}.obj Δ} (h : assToLM.app _ x = assToLM.app _ y) : x = y :=
    congrArg (lmToAss.{u}.app _) h
  have hj {Δ} {x y : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)).obj Δ}
      (h : (deltaOpArrowEnd 1).app _ x = (deltaOpArrowEnd 1).app _ y) : x = y :=
    congrArg ((nerveMap (AsSmall.down ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up)).app _) h
  refine IsPullback.of_forall_isPullback_app fun Δ => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w Δ, fun x y h => hj h.1, fun x y h => ?_⟩
  obtain ⟨⟨n⟩⟩ := Δ
  have h0 : (AsSmall.down.obj (x.obj 0)).2 = 1 := by
    by_contra h1
    have h2 : (AsSmall.down.obj (x.obj 0)).2 = 0 := by omega
    have h3 : lcutGammaFunctor.obj (AsSmall.down.obj (x.obj 0)) = Ass.toLM.obj (y.down.obj 0) :=
      congrArg (fun z : lmNerve.{u} _⦋n⦌ => z.down.obj 0) h
    have key : ∀ (z : SimplexCategoryᵒᵖ × Fin 2) (k : Assoc), z.2 = 0 →
        lcutGammaFunctor.obj z = Ass.toLM.obj k → False := by
      rintro ⟨a, i⟩ k rfl hz
      have h4 : ∀ (l : LM), l = Ass.toLM.obj k → ∀ j, l.col j = .a := by
        rintro _ rfl j
        rfl
      have h5 := h4 _ hz (Fin.last a.unop.len)
      exact absurd ((if_pos rfl).symm.trans h5) (by decide : LM.Color.m ≠ .a)
    exact key _ _ h2 h3
  obtain ⟨z, ⟨hz, -⟩, -⟩ := isDiscreteLeftFibration_deltaOpArrowEnd n x
    (ComposableArrows.mk₀ (AsSmall.up.obj (AsSmall.down.obj (x.obj 0)).1))
    (ComposableArrows.ext₀ (ULift.ext _ _ (Prod.ext rfl h0.symm)))
  exact ⟨z, hz, hi ((ConcreteCategory.congr_hom (NatTrans.congr_app w _) z).symm.trans
    ((congrArg (lcutGammaNerve.app _) hz).trans h))⟩

end InfinityCat.LinearFunctors
