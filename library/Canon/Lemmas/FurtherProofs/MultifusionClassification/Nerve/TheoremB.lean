/-
Projections of Grothendieck constructions are sharp on nerves.
-/
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Grothendieck

/-!
# Theorem B

Let `F` be a functor to categories that carries all morphisms to weak equivalences of nerves. Then
the projection of its Grothendieck construction is sharp on nerves, so its strict fibre products are
homotopy fibre products: the base change to a simplex is the nerve of a Grothendieck construction
over a string, whose last fibre is a reflective subcategory.

## Main results

* `FurtherProofs.MultifusionClassification.isSharp_nerveMap_forget`: **Theorem B**.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat Limits
open Published2.SharpMap (IsSharp)

namespace FurtherProofs.MultifusionClassification

/-! ### Functors to a Grothendieck construction -/

section

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ Cat.{v, u}) {J : Type*} [Category* J]

/-- Every functor to a Grothendieck construction factors through the one over its source. -/
theorem exists_comp_pre_eq {x : J ⥤ Grothendieck F} {z : J ⥤ C}
    (h : x ⋙ Grothendieck.forget F = z) : ∃ t : J ⥤ Grothendieck (z ⋙ F),
      t ⋙ Grothendieck.pre F z = x ∧ t ⋙ Grothendieck.forget _ = 𝟭 J := by
  subst h
  refine ⟨{ obj := fun j => ⟨j, (x.obj j).fiber⟩
            map := fun f => ⟨f, (x.map f).fiber⟩
            map_id := fun j => ?_
            map_comp := fun f g => ?_ }, rfl, rfl⟩
  · exact Grothendieck.ext _ _ rfl ((Category.id_comp _).trans
      ((Grothendieck.congr (x.map_id j)).trans (eqToHom_trans _ (by simp))))
  · exact Grothendieck.ext _ _ rfl ((Category.id_comp _).trans
      ((Grothendieck.congr (x.map_comp f g)).trans (eqToHom_trans_assoc _ _ _)))

/-- Functors to the Grothendieck construction of a restriction agree if their two parts do. -/
theorem functor_ext_pre {G : D ⥤ C} {x y : J ⥤ Grothendieck (G ⋙ F)}
    (h : x ⋙ Grothendieck.pre F G = y ⋙ Grothendieck.pre F G)
    (h' : x ⋙ Grothendieck.forget (G ⋙ F) = y ⋙ Grothendieck.forget (G ⋙ F)) : x = y := by
  have ho {a b : Grothendieck (G ⋙ F)} (h : (Grothendieck.pre F G).obj a =
      (Grothendieck.pre F G).obj b) (h' : a.base = b.base) : a = b := by
    obtain ⟨a, s⟩ := a
    obtain ⟨b, t⟩ := b
    obtain rfl : a = b := h'
    exact congrArg _ (eq_of_heq (Grothendieck.mk.inj h).2)
  have hm {a b a' b' : Grothendieck (G ⋙ F)} {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a')
      (hb : b = b') (h : HEq ((Grothendieck.pre F G).map f) ((Grothendieck.pre F G).map f'))
      (h' : HEq f.base f'.base) : HEq f f' := by
    subst ha hb
    obtain ⟨f, α⟩ := f
    obtain ⟨f', α'⟩ := f'
    obtain rfl : f = f' := eq_of_heq h'
    exact heq_of_eq (congrArg _ ((Grothendieck.congr (eq_of_heq h)).trans (Category.id_comp _)))
  have ho' (j : J) : x.obj j = y.obj j := ho (Functor.congr_obj h j) (Functor.congr_obj h' j)
  exact Functor.hext ho' fun i j f => hm (ho' i) (ho' j) (Functor.hcongr_hom h f)
    (Functor.hcongr_hom h' f)

end

/-! ### The fibres over a string -/

section

variable {B : Type} [SmallCategory B] (F : B ⥤ Cat.{v, u})

/-- A morphism to a fibre is a transport followed by a morphism of the fibre. -/
theorem toTransport_comp_ι {X : Grothendieck F} {t : B} (f : X.base ⟶ t) {y : F.obj t}
    (u : (F.map f).toFunctor.obj X.fiber ⟶ y) :
    X.toTransport f ≫ (Grothendieck.ι F t).map u = ⟨f, u⟩ := by
  refine Grothendieck.ext _ _ (Category.comp_id f) ?_
  have h : (F.map (𝟙 t)).toFunctor.map (𝟙 ((F.map f).toFunctor.obj X.fiber)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  refine (congrArg (fun a => eqToHom _ ≫ eqToHom _ ≫ a ≫ eqToHom _ ≫ u) h).trans ?_
  exact (eqToHom_trans_assoc _ _ _).trans ((congrArg _ (Category.id_comp _)).trans
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp u)))

/-- Morphisms from an object of a Grothendieck construction to the fibre over a terminal object. -/
def toTerminalFibre {t : B} (ht : IsTerminal t) (X : Grothendieck F) (y : F.obj t) :
    ((F.map (ht.from X.base)).toFunctor.obj X.fiber ⟶ y) ≃ (X ⟶ (Grothendieck.ι F t).obj y) where
  toFun u := X.toTransport (ht.from X.base) ≫ (Grothendieck.ι F t).map u
  invFun f := eqToHom (by rw [ht.hom_ext (ht.from X.base) f.base]; rfl) ≫ f.fiber
  left_inv u := (congrArg (eqToHom _ ≫ ·) (Grothendieck.congr (toTransport_comp_ι F _ u))).trans
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp u))
  right_inv f := by
    refine (toTransport_comp_ι F _ _).trans (Grothendieck.ext _ _ (ht.hom_ext _ _) ?_)
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

/-- The inclusion of the fibre over a terminal object is a weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_ι_terminal {t : B} (ht : IsTerminal t) :
    IsWeakEquivalence (nerveMap (Grothendieck.ι F t)) :=
  isWeakEquivalence_nerveMap_of_rightAdjoint
    (Adjunction.adjunctionOfEquivLeft (toTerminalFibre F ht) fun X _ _ g h =>
      (congrArg (X.toTransport (ht.from X.base) ≫ ·)
        ((Grothendieck.ι F t).map_comp h g)).trans (Category.assoc _ _ _).symm)

/-- If all functors between the fibres are weak equivalences of nerves and the base has a terminal
object, then the inclusions of the fibres are weak equivalences of nerves. -/
theorem isWeakEquivalence_nerveMap_ι {t : B} (ht : IsTerminal t)
    (h : ∀ ⦃b c : B⦄ (f : b ⟶ c), IsWeakEquivalence (nerveMap (F.map f).toFunctor)) (b : B) :
    IsWeakEquivalence (nerveMap (Grothendieck.ι F b)) :=
  ((h (ht.from b)).comp (isWeakEquivalence_nerveMap_ι_terminal F ht)).of_homotopyClass_eq
    (homotopyClass_nerveMap_eq (Grothendieck.ιNatTrans (ht.from b))).symm

end

/-! ### Base changes to simplices -/

/-- The value of a simplex of a nerve at a simplex of its source. -/
theorem app_eq_comp {C : Type u} [Category.{v} C] {n : ℕ} (σ : Δ[n] ⟶ nerve C)
    (l : SimplexCategoryᵒᵖ) (φ : (Δ[n] : SSet.{max u v}).obj l) : σ.app l φ =
      (SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ (SSet.yonedaEquiv σ : Fin (n + 1) ⥤ C) := by
  have h : φ = (Δ[n] : SSet.{max u v}).map (SSet.stdSimplex.objEquiv φ).op
      (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{max u v}))) :=
    SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
  exact (congrArg (σ.app l) h).trans
    (NatTrans.naturality_apply σ (SSet.stdSimplex.objEquiv φ).op _)

/-- The simplex below a string of objects of a Grothendieck construction over a string. -/
def simplexBelow {n : ℕ} (G : Fin (n + 1) ⥤ Cat.{v, max u v}) :
    nerve (Grothendieck G) ⟶ (Δ[n] : SSet.{max u v}) where
  app _ := ↾fun x => SSet.stdSimplex.objMk
    ⟨(x ⋙ Grothendieck.forget G).obj, (x ⋙ Grothendieck.forget G).monotone⟩
  naturality _ _ _ := rfl

section

variable {C : Type max u v w} [Category.{max v w} C] (F : C ⥤ Cat.{v, max u v w}) {n : ℕ}
  {σ : Δ[n] ⟶ nerve C} {s : Fin (n + 1) ⥤ C}

variable (s) in
/-- Strings of objects over a string of objects. -/
def ofString : nerve (Grothendieck (s ⋙ F)) ⟶ (nerve (Grothendieck F) : SSet.{max u v w}) where
  app _ := ↾fun x => x ⋙ Grothendieck.pre F s
  naturality _ _ _ := rfl

/-- The Grothendieck construction over a string of objects is a base change. -/
theorem isPullback_pre (h : ∀ (l : SimplexCategoryᵒᵖ) (φ : (Δ[n] : SSet.{max u v w}).obj l),
    σ.app l φ = (SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ s) :
    IsPullback (ofString.{w, v, u} F s) (simplexBelow.{v, max u w} (s ⋙ F))
      (nerveMap (Grothendieck.forget F)) σ := by
  have key {m : ℕ} {x y : Fin (m + 1) ⥤ Fin (n + 1)} (e : x.obj = y.obj) : x = y :=
    CategoryTheory.Functor.ext (congrFun e) fun _ _ _ => Subsingleton.elim _ _
  refine IsPullback.of_forall_isPullback_app fun l => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y e => ?_, fun y φ hy => ?_⟩
  · ext x
    refine Eq.trans ?_ (h l ((simplexBelow.{v, max u w} (s ⋙ F)).app l x)).symm
    rfl
  · exact functor_ext_pre F e.1
      (key (congrArg (fun φ => (SSet.stdSimplex.asOrderHom φ : _ → _)) e.2))
  · obtain ⟨t, rfl, ht⟩ := exists_comp_pre_eq F (hy.trans (h l φ))
    refine ⟨t ⋙ Grothendieck.pre (s ⋙ F) (SSet.stdSimplex.asOrderHom φ).monotone.functor, rfl, ?_⟩
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
    refine OrderHom.ext _ _ (funext fun i => ?_)
    exact congrArg (SSet.stdSimplex.asOrderHom φ) (Functor.congr_obj ht i)

end

/-- **Theorem B.** The projection of a Grothendieck construction is sharp on nerves if all functors
between the fibres are weak equivalences of nerves. -/
theorem isSharp_nerveMap_forget {C : Type max u v w} [Category.{max v w} C]
    (F : C ⥤ Cat.{v, max u v w})
    (hF : ∀ ⦃b c : C⦄ (f : b ⟶ c), IsWeakEquivalence (nerveMap (F.map f).toFunctor)) :
    IsSharp (nerveMap (Grothendieck.forget F)) := by
  refine AdditionalLemmas.PBordSegal.isSharp_of_vertex fun n σ v P T t ρ k r sq sq' => ?_
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective v
  have h₀ := app_eq_comp σ
  generalize (SSet.yonedaEquiv σ : Fin (n + 1) ⥤ C) = s at h₀
  let φ : Fin (0 + 1) ⥤ Fin (n + 1) := θ.toOrderHom.monotone.functor
  have h₁ (l : SimplexCategoryᵒᵖ) (ψ : (Δ[0] : SSet.{max u v w}).obj l) :
      (SSet.stdSimplex.map θ ≫ σ).app l ψ =
        (SSet.stdSimplex.asOrderHom ψ).monotone.functor ⋙ φ ⋙ s :=
    h₀ l ((SSet.stdSimplex.map θ).app l ψ)
  have hs (m : ℕ) (r : Fin (m + 1) ⥤ C) := isWeakEquivalence_nerveMap_ι (r ⋙ F)
    (isTerminalTop (α := Fin (m + 1))) fun _ _ f => hF (r.map f)
  have key : IsWeakEquivalence (nerveMap (Grothendieck.pre (s ⋙ F) φ)) :=
    (hs 0 (φ ⋙ s) 0).of_comp_left (hs n s (φ.obj 0))
  let e₀ := (isPullback_pre.{w, v, u} F h₀).isoIsPullback _ _ sq
  let e₁ := (isPullback_pre.{w, v, u} F h₁).isoIsPullback _ _ (sq'.paste_horiz sq)
  have he : e₁.hom ≫ k = nerveMap (Grothendieck.pre (s ⋙ F) φ) ≫ e₀.hom := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_fst,
        IsPullback.isoIsPullback_hom_fst]
      rfl
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_snd, sq'.w,
        IsPullback.isoIsPullback_hom_snd_assoc]
      rfl
  exact (isWeakEquivalence_of_isIso e₁.hom).of_comp_left
    (he ▸ key.comp (isWeakEquivalence_of_isIso e₀.hom))

end FurtherProofs.MultifusionClassification
