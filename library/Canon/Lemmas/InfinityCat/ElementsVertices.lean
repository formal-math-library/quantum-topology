import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Vertices of elements over a simplicial set

The elements of a functor `F` over a vertex are the elements of its value there.  For a natural
transformation `t : G ⟶ F` and a property `P` of the elements of `G`, the elements of `G` with the
property form a full simplicial subset of all elements of `G`, here over those of `F`.  Its vertices
over an element of `F` are the elements with the property that `t` maps to it.

## Main definitions and results

* `InfinityCat.nonempty_nerveElements_equiv`: the elements over a vertex.
* `InfinityCat.elementsWith r t P`: the elements of `G` with the property, over those of `F`.
* `InfinityCat.nonempty_elementsWith_equiv`: its vertices over an element.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} (r : S ⟶ nerve B)
  {F G : B ⥤ Type (u + 1)} (t : G ⟶ F) (P : ObjectProperty G.Elements)

/-- The elements over a vertex are those of the value of the functor. -/
theorem nonempty_nerveElements_equiv (F : B ⥤ Type (u + 1)) (σ : S _⦋0⦌) :
    Nonempty (F.obj ((r.app (op ⦋0⦌) σ).obj 0) ≃
      {P : (nerveElements r F).left _⦋0⦌ // (nerveElements r F).hom.app _ P = σ}) := by
  refine ⟨Equiv.ofBijective (fun a => ⟨elementsOverMk r F σ a, fst_elementsOverMk r σ a⟩)
    ⟨fun a a' h => elementsOverMk_injective r (congrArg Subtype.val h), ?_⟩⟩
  rintro ⟨P, hP⟩
  obtain ⟨σ', a, rfl⟩ := exists_elementsOverMk r P
  obtain rfl : σ' = σ := (fst_elementsOverMk r σ' a).symm.trans hP
  exact ⟨a, rfl⟩

/-- The elements of `G` with the property `P`, over the elements of `F`. -/
abbrev elementsWith : Over (nerveElements r F).left :=
  Over.mk (Y := pullback r (nerveMap (P.ι ⋙ CategoryOfElements.π G)))
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (P.ι ⋙ NatTrans.mapElements t))
      (by rw [pullback.condition, Category.assoc]; rfl))

/-- Simplices of a fibre product with the same projections are equal. -/
theorem pullback_simplex_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : SimplexCategory}
    {a b : (pullback f g).obj (op n)}
    (h₁ : (pullback.fst f g).app _ a = (pullback.fst f g).app _ b)
    (h₂ : (pullback.snd f g).app _ a = (pullback.snd f g).app _ b) : a = b :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₁]))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₂])))

/-- Simplices with the same image are the projections of one of the fibre product. -/
theorem exists_pullback_simplex {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : SimplexCategory}
    {a : X.obj (op n)} {b : Y.obj (op n)} (h : f.app _ a = g.app _ b) :
    ∃ c : (pullback f g).obj (op n), (pullback.fst f g).app _ c = a ∧
      (pullback.snd f g).app _ c = b := by
  let l : SSet.stdSimplex.obj n ⟶ pullback f g :=
    pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) (SSet.yonedaEquiv.injective
      (by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h]))
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- **The vertices over an element** are the elements with the property that map to it. -/
theorem nonempty_elementsWith_equiv (σ : S _⦋0⦌)
    (a : F.obj ((r.app (op ⦋0⦌) σ).obj 0)) :
    Nonempty ({b : G.obj ((r.app (op ⦋0⦌) σ).obj 0) // P ⟨_, b⟩ ∧ t.app _ b = a} ≃
      {Q : (elementsWith r t P).left _⦋0⦌ //
        (elementsWith r t P).hom.app _ Q = elementsOverMk r F σ a}) := by
  let c := r.app (op ⦋0⦌) σ
  let q : pullback r (nerveMap (P.ι ⋙ CategoryOfElements.π G)) ⟶ nerve P.FullSubcategory :=
    pullback.snd _ _
  have h₁ : (elementsWith r t P).hom ≫ pullback.fst r (nerveMap (CategoryOfElements.π F)) =
      pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : (elementsWith r t P).hom ≫ pullback.snd r (nerveMap (CategoryOfElements.π F)) =
      q ≫ nerveMap (P.ι ⋙ NatTrans.mapElements t) := pullback.lift_snd _ _ _
  choose Q hQ₁ hQ₂ using fun b : {b : G.obj (c.obj 0) // P ⟨_, b⟩ ∧ t.app _ b = a} =>
    exists_pullback_simplex (f := r) (g := nerveMap (P.ι ⋙ CategoryOfElements.π G)) (a := σ)
      (b := ComposableArrows.mk₀ (⟨⟨_, b.1⟩, b.2.1⟩ : P.FullSubcategory)) (ComposableArrows.ext₀ rfl)
  refine ⟨Equiv.ofBijective (fun b => ⟨Q b, elementsOver_ext r ?_ ?_⟩) ⟨fun b b' h => ?_, ?_⟩⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) (Q b)).trans
      ((hQ₁ b).trans (fst_elementsOverMk r σ a).symm)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) (Q b)).trans
      ((congrArg ((nerveMap (P.ι ⋙ NatTrans.mapElements t)).app (op ⦋0⦌)) (hQ₂ b)).trans
        (Eq.trans ?_ (snd_elementsOverMk r σ a).symm))
    refine ComposableArrows.ext₀ (Eq.trans ?_ (liftElements_obj_zero F c a).symm)
    exact congrArg (Sigma.mk _) b.2.2
  · have e := (hQ₂ b).symm.trans ((congrArg (q.app (op ⦋0⦌)) (congrArg Subtype.val h)).trans
      (hQ₂ b'))
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg
      (fun d : ComposableArrows P.FullSubcategory 0 => (d.obj 0).1) e)).2)
  · rintro ⟨Q', hQ'⟩
    let d : ComposableArrows P.FullSubcategory 0 := q.app (op ⦋0⦌) Q'
    have e₁ : (pullback.fst r (nerveMap (P.ι ⋙ CategoryOfElements.π G))).app (op ⦋0⦌) Q' = σ :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) Q').symm.trans
        ((congrArg _ hQ').trans (fst_elementsOverMk r σ a))
    have e₂ : (NatTrans.mapElements t).obj (d.obj 0).1 = ⟨c.obj 0, a⟩ :=
      (congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) Q').symm.trans
          ((congrArg _ hQ').trans (snd_elementsOverMk r σ a)))).trans (liftElements_obj_zero F c a)
    obtain ⟨b, hb⟩ := exists_eq_elements (F := G) (y := (d.obj 0).1) (b := c.obj 0)
      (congrArg Sigma.fst e₂)
    have hP : P ⟨c.obj 0, b⟩ := hb ▸ (d.obj 0).2
    rw [hb] at e₂
    refine ⟨⟨b, hP, eq_of_heq (Sigma.mk.inj e₂).2⟩, Subtype.ext (pullback_simplex_ext
      ((hQ₁ _).trans e₁.symm) ((hQ₂ _).trans (ComposableArrows.ext₀ ?_)))⟩
    exact (ObjectProperty.FullSubcategory.ext hb).symm

end InfinityCat

end
