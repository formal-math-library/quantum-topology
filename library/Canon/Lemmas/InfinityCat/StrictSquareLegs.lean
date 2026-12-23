import Canon.Lemmas.FurtherTheory.InfinityCat.StrictSpans
import Canon.Lemmas.InfinityCat.Stable.SpanCells

/-!
# Moving the legs of a strict square

The span of a commutative square of a simplicial category is naturally equivalent, in the coherent
nerve, to every span whose legs are those of the square followed by morphisms that the coherent
nerve inverts.  The new span need not be part of a commutative square.

See more: Lurie, *Higher topos theory*, §4.2.4.

## Main results

* `CoherentNerve.areNaturallyEquivalent_of_legs`.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat FoundationalLemmas.SigmaInfinity Limits

noncomputable section

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The square that moves the target of a morphism along another one. -/
abbrev legSquare {X Y Z : C} (g : X ⟶ Y) (r : Y ⟶ Z) : Fin 2 × Fin 2 ⥤ C :=
  squareOfMaps g (𝟙 X) r (g ≫ r) (Category.id_comp _)

/-- The square that moves a morphism along an invertible one gives invertible edges. -/
theorem isInvertibleEdge_legSquare {X Y Z : C} (g : X ⟶ Y) {r : Y ⟶ Z}
    (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r)) (t : (Δ[1] : SSet.{max u v}) _⦋0⦌) :
    InfinityCat.IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const t) (𝟙 (Δ[1] : SSet.{max u v})) ≫ strictSquare (legSquare g r)))) := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases j
  · rw [yonedaEquiv_comp_strictSquare _ _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl,
      squareOfMaps_left]
    exact FurtherTheory.StrictSpans.invertsEdge_id X
  · rw [yonedaEquiv_comp_strictSquare _ _ (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl,
      squareOfMaps_right]
    exact hr

/-- **Moving the legs of a span** along morphisms that the coherent nerve inverts. -/
theorem areNaturallyEquivalent_of_legs {A B B' D Y Z : C} {f : A ⟶ B} {f' : A ⟶ B'} {g : B ⟶ D}
    {g' : B' ⟶ D} (w : f' ≫ g' = f ≫ g) {r : B ⟶ Y} {r' : B' ⟶ Z}
    (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r))
    (hr' : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r'))
    {q : (squareSpan.{max u v} : SSet.{max u v}) ⟶ SimplicialNerve C}
    (h₁ : q.app _ spanEdge₁ = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ r)))
    (h₂ : q.app _ spanEdge₂ = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (f' ≫ r'))) :
    AreNaturallyEquivalent (squareSpan.ι ≫ strictSquare (squareOfMaps f f' g g' w)) q := by
  let e := squareSpanIsoHorn.{max u v}
  have hH : IsPushout intervalZero.{max u v} intervalZero.{max u v} horn₂₀.ι₀₁ horn₂₀.ι₀₂ := by
    have h : intervalZero.{max u v} = SSet.stdSimplex.δ (1 : Fin 2) :=
      SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
    rw [h]
    exact horn₂₀.isPushout
  -- the homotopy moves each leg by its square
  have sq := hH.map (tensorRight (Δ[1] : SSet.{max u v}))
  let W : ((Λ[2, 0] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C :=
    sq.desc (strictSquare (legSquare f r)) (strictSquare (legSquare f' r')) (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      exact congrArg ((ofNerve C).app d) (CategoryTheory.Functor.hext (fun _ => rfl)
        fun l l' e => HEq.rfl))
  have hW₁ : horn₂₀.ι₀₁ ▷ Δ[1] ≫ W = strictSquare (legSquare f r) := sq.inl_desc _ _ _
  have hW₂ : horn₂₀.ι₀₂ ▷ Δ[1] ≫ W = strictSquare (legSquare f' r') := sq.inr_desc _ _ _
  refine ⟨e.hom ▷ Δ[1] ≫ W, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_comp_assoc, ← cancel_epi e.inv, e.inv_hom_id_assoc]
    refine hH.hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hW₁]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare _ ι₀
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans ?_)
      rw [squareOfMaps_top]
      refine Eq.trans ?_ (yonedaEquiv_comp_strictSquare _ (horn₂₀.ι₀₁ ≫ e.inv ≫ squareSpan.ι)
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).symm
      rw [squareOfMaps_top]
      rfl
    · rw [← ι₀_comp_assoc, hW₂]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare _ ι₀
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans ?_)
      rw [squareOfMaps_top]
      refine Eq.trans ?_ (yonedaEquiv_comp_strictSquare _ (horn₂₀.ι₀₂ ≫ e.inv ≫ squareSpan.ι)
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl).symm
      rw [squareOfMaps_left]
      rfl
  · rw [ι₁_comp_assoc, ← cancel_epi e.inv, e.inv_hom_id_assoc]
    refine hH.hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hW₁]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare _ ι₁
        (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans ?_)
      rw [squareOfMaps_bottom]
      refine h₁.symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp (horn₂₀.ι₀₁ ≫ e.inv) q).symm)
      exact congrArg (q.app _) (squareSpan_ext fun l => by fin_cases l <;> exact ⟨rfl, rfl⟩)
    · rw [← ι₁_comp_assoc, hW₂]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare _ ι₁
        (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans ?_)
      rw [squareOfMaps_bottom]
      refine h₂.symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp (horn₂₀.ι₀₂ ≫ e.inv) q).symm)
      exact congrArg (q.app _) (squareSpan_ext fun l => by fin_cases l <;> exact ⟨rfl, rfl⟩)
  · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    generalize e.hom.app _ k = l
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ : (∃ t, horn₂₀.ι₀₁.app _ t = l) ∨ ∃ t, horn₂₀.ι₀₂.app _ t = l := by
      have hl := hH.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
      obtain ⟨(_ | _ | _), t, ht⟩ := Types.jointly_surjective_of_isColimit hl.isColimit l
      exacts [Or.inl ⟨intervalZero.app _ t, ht⟩, Or.inl ⟨t, ht⟩, Or.inr ⟨t, ht⟩]
    · have h := isInvertibleEdge_legSquare f hr t
      rwa [← hW₁, lift_whiskerRight_assoc, const_comp] at h
    · have h := isInvertibleEdge_legSquare f' hr' t
      rwa [← hW₂, lift_whiskerRight_assoc, const_comp] at h

end CoherentNerve
