import Canon.InfinityCat.MarkedFinSet
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Categories of elements over finite sets with a marked point

A functor `A` on finite sets with a marked point with a natural map `α` to a functor `F` on
pointed finite sets gives a map of the nerves of the categories of elements over forgetting the
marked point.  The map to the fibre product of the bases is an isofibration, and the fibre over
`{1, …, n}` is the product of that of `F` and of the one over the empty set as soon as this
holds for the values of `A`.

## Main results

* `InfinityCat.ElementsModule.isIsofibration_lift_toElements`.
* `InfinityCat.ElementsModule.isIso_lift_fibres`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace ElementsModule

/-- The functor of pointed maps out of `{*, 1}`, with values in sets. -/
abbrev pointMaps : FinPtd.{u} ⥤ Type u :=
  coyoneda.obj (op (FinPtd.of.{u} 1)) ⋙ uliftFunctor.{u, 0}

/-- The one map to the functor with one element. -/
abbrev toPoint (A : MarkedFin.{u} Unit ⥤ Type u) :
    A ⟶ MarkedFin.collapse ⋙ (Functor.const FinPtd.{u}).obj PUnit.{u + 1} where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

/-- The components of a simplex sent to a fibre product. -/
theorem pullback_lift_app {W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) {Δ : SimplexCategoryᵒᵖ} (w : W.obj Δ) :
    (pullback.fst f g).app Δ ((pullback.lift a b h).app Δ w) = a.app Δ w ∧
      (pullback.snd f g).app Δ ((pullback.lift a b h).app Δ w) = b.app Δ w :=
  ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst a b h) Δ) w,
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd a b h) Δ) w⟩

/-- A commutative square of simplicial sets on a simplex. -/
theorem app_eq_of_comp {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    (h : a ≫ b = c ≫ d) {Δ : SimplexCategoryᵒᵖ} (w : W.obj Δ) :
    b.app Δ (a.app Δ w) = d.app Δ (c.app Δ w) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) w

variable {F : FinPtd.{u} ⥤ Type u} {A : MarkedFin.{u} Unit ⥤ Type u}
  (α : A ⟶ MarkedFin.collapse ⋙ F)

/-- The functor of the categories of elements given by `α`. -/
def toElements : A.Elements ⥤ F.Elements where
  obj x := ⟨MarkedFin.collapse.obj x.1, α.app x.1 x.2⟩
  map {x y} f := ⟨MarkedFin.collapse.map f.1,
    (ConcreteCategory.congr_hom (α.naturality f.1) x.2).symm.trans (congrArg (α.app y.1) f.2)⟩
  map_id x := Subtype.ext (MarkedFin.collapse.map_id x.1)
  map_comp f g := Subtype.ext (MarkedFin.collapse.map_comp f.1 g.1)

/-- The map of nerves lies over forgetting the marked point. -/
theorem nerveMap_toElements_comp :
    nerveMap (toElements α) ≫ nerveMap (CategoryOfElements.π F) =
      nerveMap (CategoryOfElements.π A) ≫ NMarked.collapse :=
  rfl

/-- The map to the fibre product of the bases is an isofibration. -/
theorem isIsofibration_lift_toElements :
    IsIsofibration (pullback.lift (nerveMap (toElements α)) (nerveMap (CategoryOfElements.π A))
        (nerveMap_toElements_comp α) :
      _ ⟶ pullback (nerveMap (CategoryOfElements.π F)) NMarked.collapse) := by
  have : (NMarked.{u} Unit).IsStrictSegal :=
    inferInstanceAs (nerve (MarkedFin.{u} Unit)).IsStrictSegal
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  have : InnerFibration (pullback.snd (nerveMap (CategoryOfElements.π F))
      (NMarked.collapse.{u} (ι := Unit))) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_nerveMap_π F).1
  have hQ : Quasicategory (pullback (nerveMap (CategoryOfElements.π F))
      (NMarked.collapse.{u} (ι := Unit))) :=
    quasicategory_of_innerFibration
      (pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse.{u})
  refine ⟨inferInstance, hQ, ?_, fun x y f hf => ?_⟩
  · rw [innerFibration_iff]
    intro A' B' ι hι
    obtain ⟨i, h0, hn⟩ := hι
    constructor
    intro σ₀ τ sq
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' σ₀ h0 hn
    refine ⟨⟨⟨σ, hσ.symm, ?_⟩⟩⟩
    have hw₁ := congrArg (· ≫ pullback.fst _ _) sq.w
    have hw₂ := congrArg (· ≫ pullback.snd _ _) sq.w
    simp only [Category.assoc] at hw₁
    simp only [Category.assoc] at hw₂
    refine pullback.hom_ext ?_ ?_ <;>
      refine hom_ext_of_subcomplex _ (horn.spineId i h0 hn) rfl ?_
    · simp only [Category.assoc]
      rw [← Category.assoc, ← hσ, hw₁]
    · simp only [Category.assoc]
      rw [← Category.assoc, ← hσ, hw₂]
  · obtain ⟨I⟩ := hf
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨Y, hY⟩ := nerveEquiv.symm.surjective
      ((pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse.{u}).app _ y)
    obtain ⟨φ, hφ⟩ := exists_eq_mk₁ (a := X.1) (b := Y)
      (f.map (pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse)).edge
      ((f.map (pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse)).src_eq.trans
        ((pullback_lift_app _ _ (nerveMap_toElements_comp α) _).2.trans
          (ComposableArrows.ext₀ rfl)))
      ((f.map (pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse)).tgt_eq.trans
        hY.symm)
    have hiso : IsIso φ := SSet.isIso_of_isInvertibleEdge_nerve_mk₁ φ
      ⟨(I.map (pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse)).ofEq hφ⟩
    let ψ : X ⟶ A.elementsMk Y (A.map φ X.2) := ⟨φ, rfl⟩
    have : IsIso ψ := ⟨⟨⟨inv φ, by
      change A.map (inv φ) (A.map φ X.2) = X.2
      rw [← Functor.map_comp_apply, IsIso.hom_inv_id, Functor.map_id_apply]⟩,
      CategoryOfElements.ext _ _ _ (IsIso.hom_inv_id φ),
      CategoryOfElements.ext _ _ _ (IsIso.inv_hom_id φ)⟩⟩
    obtain ⟨J⟩ := SSet.isInvertibleEdge_nerve_mk₁ ψ
    refine ⟨_, nerve.edgeMk ψ, ⟨J.ofEq rfl⟩, ?_⟩
    have hπ : (nerveMap (CategoryOfElements.π A)).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) =
        (pullback.snd (nerveMap (CategoryOfElements.π F)) NMarked.collapse).app _ f.edge :=
      (nerveMap_app_mk₁ _ ψ).trans hφ.symm
    obtain ⟨h₁, h₂⟩ := pullback_lift_app (Δ := op ⦋1⦌) _ _ (nerveMap_toElements_comp α)
      (ComposableArrows.mk₁ ψ)
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (h₁.trans ?_) (h₂.trans hπ)
    refine elements_simplex_ext F _ _ ?_ ?_
    · exact (congrArg (fun a => NMarked.collapse.app _ a) hπ).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := nerveMap (CategoryOfElements.π F))
          (g := NMarked.collapse.{u} (ι := Unit))) (op ⦋1⦌)) f.edge).symm
    · have h := ((f.map (pullback.fst (nerveMap (CategoryOfElements.π F)) NMarked.collapse.{u})
        ).src_eq).trans
        (pullback_lift_app (Δ := op ⦋0⦌) _ _ (nerveMap_toElements_comp α)
          (ComposableArrows.mk₀ X)).1
      exact (congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) h).symm

/-- If an element over `{1, …, n}` is the same as its image under `α` and its image over the
empty set, the fibre over `{1, …, n}` is the product of the two fibres. -/
theorem isIso_lift_fibres (n : ℕ)
    (f : (fibre (nerveMap (CategoryOfElements.π A)) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (nerveMap (CategoryOfElements.π F)) (NFin.pt n))
    (hf : f ≫ (fibre (nerveMap (CategoryOfElements.π F)) (NFin.pt n)).ι =
      (fibre (nerveMap (CategoryOfElements.π A)) (NMarked.pt n)).ι ≫ nerveMap (toElements α))
    (hbij : Function.Bijective fun a : A.obj (MarkedFin.of n) => (α.app (MarkedFin.of n) a,
      A.map (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) a)) :
    IsIso (lift f (fibreElementsMap A
      (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  rw [isIso_iff_bijective]
  let eA := fibreElementsEquiv A (MarkedFin.of n) Δ
  let e₀ := fibreElementsEquiv A (MarkedFin.of 0) Δ
  let eF := fibreElementsEquiv F (FinPtd.of n) Δ
  have hval : ∀ a, eF (f.app Δ (eA.symm a)) = α.app (MarkedFin.of n) a := fun a => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf Δ) (eA.symm a)
    refine (congrArg eF (Subtype.ext ?_)).trans (eF.apply_symm_apply (α.app (MarkedFin.of n) a))
    refine h.trans (elements_simplex_ext F _ _ rfl ?_)
    rfl
  refine ⟨fun z z' h => ?_, fun p => ?_⟩
  · obtain ⟨a, rfl⟩ := eA.symm.surjective z
    obtain ⟨a', rfl⟩ := eA.symm.surjective z'
    refine congrArg eA.symm (hbij.1 (Prod.ext ?_ ?_))
    · exact (hval a).symm.trans ((congrArg eF (congrArg Prod.fst h)).trans (hval a'))
    · exact e₀.symm.injective ((fibreElementsMap_app_symm _ _ Δ a).symm.trans
        ((congrArg Prod.snd h).trans (fibreElementsMap_app_symm _ _ Δ a')))
  · obtain ⟨a, ha⟩ := hbij.2 (eF p.1, e₀ p.2)
    refine ⟨eA.symm a, Prod.ext (eF.injective ?_) ?_⟩
    · exact (hval a).trans (congrArg Prod.fst ha)
    · exact (fibreElementsMap_app_symm _ _ Δ a).trans
        ((congrArg e₀.symm (congrArg Prod.snd ha)).trans (e₀.symm_apply_apply _))

end ElementsModule

end InfinityCat
