import Canon.InfinityCat.MarkedFinSet
import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OrderedAction
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Ordered elements over finite sets with a marked point

A functor `A` to partial orders on the finite sets with a marked point, with a natural map to a
functor `F` on pointed finite sets, gives a map of the nerves of ordered elements.  This is the
form of a symmetric monoidal poset acting on a poset.

## Main results

* `InfinityCat.OrderedElementsModule.isSymmetricMonoidal`: the Segal condition for `F` gives a
  symmetric monoidal infinity-category.
* `InfinityCat.OrderedElementsModule.isIsofibration_lift`.
* `InfinityCat.OrderedElementsModule.isIso_lift_fibres`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace OrderedElementsModule

/-- A functor on pointed finite sets whose values are, along the `ρ^i`, the powers of the value
at `{*, 1}` gives a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal (F : FinPtd.{u} ⥤ PartOrd.{u})
    (hle : ∀ (n : ℕ) (a a' : F.obj (FinPtd.of n)),
      (∀ i, F.map (FinPtd.rho n i) a ≤ F.map (FinPtd.rho n i) a') → a ≤ a')
    (hsurj : ∀ (n : ℕ) (y : Fin n → F.obj (FinPtd.of 1)),
      ∃ a : F.obj (FinPtd.of n), ∀ i, F.map (FinPtd.rho n i) a = y i) :
    IsSymmetricMonoidal (C := nerve (OrderedElements F)) (nerveMap (OrderedElements.π F)) where
  isCoCartesianFibration := OrderedElements.isCoCartesianFibration_nerveMap_π F
  segal n :=
    ⟨fun i => OrderedElements.pushMap F (FinPtd.rho n i),
      fun _ => OrderedElements.isAssociatedFunctor_pushMap F _,
      @isEquivalence_of_isIso _ _ _
        (OrderedElements.isIso_pi_lift_pushMap F (FinPtd.rho n) (hle n) (hsurj n))
        (@quasicategory_fibre _ _ _ (OrderedElements.isCoCartesianFibration_nerveMap_π F).1 _)⟩

variable {F : FinPtd.{u} ⥤ PartOrd.{u}} {A : MarkedFin.{u} Unit ⥤ PartOrd.{u}}
  (α : A ⟶ MarkedFin.collapse ⋙ F)

/-- The functor of ordered elements given by `α`. -/
def toOrdered : OrderedElements A ⥤ OrderedElements F where
  obj x := ⟨MarkedFin.collapse.obj x.base, α.app x.base x.val⟩
  map {x y} f := ⟨MarkedFin.collapse.map f.1,
    le_trans (le_of_eq (ConcreteCategory.congr_hom (α.naturality f.1) x.val).symm)
      ((α.app y.base).hom.monotone f.2)⟩
  map_id x := Subtype.ext (MarkedFin.collapse.map_id x.base)
  map_comp f g := Subtype.ext (MarkedFin.collapse.map_comp f.1 g.1)

/-- The map of nerves lies over forgetting the marked point. -/
theorem nerveMap_toOrdered_comp :
    nerveMap (toOrdered α) ≫ nerveMap (OrderedElements.π F) =
      nerveMap (OrderedElements.π A) ≫ NMarked.collapse :=
  rfl

/-- The map to the fibre product of the bases is an isofibration. -/
theorem isIsofibration_lift :
    IsIsofibration (pullback.lift (nerveMap (toOrdered α)) (nerveMap (OrderedElements.π A))
        (nerveMap_toOrdered_comp α) :
      _ ⟶ pullback (nerveMap (OrderedElements.π F)) NMarked.collapse) := by
  let P := pullback (nerveMap (OrderedElements.π F)) (NMarked.collapse.{u} (ι := Unit))
  let pf : P ⟶ nerve (OrderedElements F) := pullback.fst _ _
  let ps : P ⟶ NMarked.{u} Unit := pullback.snd _ _
  have : (NMarked.{u} Unit).IsStrictSegal :=
    inferInstanceAs (nerve (MarkedFin.{u} Unit)).IsStrictSegal
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  have hps : InnerFibration ps :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (OrderedElements.isCoCartesianFibration_nerveMap_π F).1
  have hQ : Quasicategory P := SSet.quasicategory_of_innerFibration ps
  have hlf : ∀ {Δ} (w), pf.app Δ ((pullback.lift (nerveMap (toOrdered α))
      (nerveMap (OrderedElements.π A)) (nerveMap_toOrdered_comp α)).app Δ w) =
        (nerveMap (toOrdered α)).app Δ w := fun w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (nerveMap (toOrdered α))
      (nerveMap (OrderedElements.π A)) (nerveMap_toOrdered_comp α)) _) w
  have hls : ∀ {Δ} (w), ps.app Δ ((pullback.lift (nerveMap (toOrdered α))
      (nerveMap (OrderedElements.π A)) (nerveMap_toOrdered_comp α)).app Δ w) =
        (nerveMap (OrderedElements.π A)).app Δ w := fun w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (nerveMap (toOrdered α))
      (nerveMap (OrderedElements.π A)) (nerveMap_toOrdered_comp α)) _) w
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
    obtain ⟨⟨b, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨b', hY⟩ := nerveEquiv.symm.surjective (ps.app _ y)
    obtain ⟨Z, hZ⟩ := nerveEquiv.symm.surjective (pf.app _ y)
    obtain ⟨φ, hφ⟩ := exists_eq_mk₁ (a := b) (b := b') (f.map ps).edge
      ((f.map ps).src_eq.trans ((hls _).trans (ComposableArrows.ext₀ rfl)))
      ((f.map ps).tgt_eq.trans hY.symm)
    obtain ⟨w, hw⟩ := exists_eq_mk₁ (a := (toOrdered α).obj ⟨b, a⟩) (b := Z) (f.map pf).edge
      ((f.map pf).src_eq.trans ((hlf _).trans (ComposableArrows.ext₀ rfl)))
      ((f.map pf).tgt_eq.trans hZ.symm)
    have hφi : IsIso φ := SSet.isIso_of_isInvertibleEdge_nerve_mk₁ φ ⟨(I.map ps).ofEq hφ⟩
    have hwi : IsIso w := SSet.isIso_of_isInvertibleEdge_nerve_mk₁ w ⟨(I.map pf).ofEq hw⟩
    let ψ : (⟨b, a⟩ : OrderedElements A) ⟶ ⟨b', A.map φ a⟩ := ⟨φ, le_rfl⟩
    have : IsIso ψ := ⟨⟨⟨inv φ, by
      change A.map (inv φ) (A.map φ a) ≤ a
      rw [OrderedElements.map_map_apply, IsIso.hom_inv_id, A.map_id]
      rfl⟩, Subtype.ext (IsIso.hom_inv_id φ), Subtype.ext (IsIso.inv_hom_id φ)⟩⟩
    obtain ⟨J⟩ := SSet.isInvertibleEdge_nerve_mk₁ ψ
    refine ⟨_, nerve.edgeMk ψ, ⟨J.ofEq rfl⟩, ?_⟩
    have hπ : (nerveMap (OrderedElements.π A)).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) =
        ps.app _ f.edge :=
      (nerveMap_app_mk₁ _ ψ).trans hφ.symm
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_
      ((hls (Δ := op ⦋1⦌) (ComposableArrows.mk₁ ψ)).trans hπ)
    refine (hlf (Δ := op ⦋1⦌) (ComposableArrows.mk₁ ψ)).trans ?_
    refine Eq.trans ?_ hw.symm
    refine (nerveMap_app_mk₁ _ ψ).trans ?_
    have hbase : ComposableArrows.mk₁ ((OrderedElements.π F).map w) =
        ComposableArrows.mk₁ (MarkedFin.collapse.map φ) := by
      refine ((nerveMap_app_mk₁ _ w).symm.trans ?_).trans (nerveMap_app_mk₁ _ φ)
      refine Eq.trans ?_ (congrArg (fun a => NMarked.collapse.app (op ⦋1⦌) a) hφ)
      refine (congrArg _ hw.symm).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap (OrderedElements.π F))
          (g := NMarked.collapse.{u} (ι := Unit))) (op ⦋1⦌)) f.edge
    obtain ⟨zb, zv⟩ := Z
    obtain rfl : MarkedFin.collapse.obj b' = zb :=
      (congrArg (fun s : ComposableArrows FinPtd.{u} 1 => s.obj 1) hbase).symm
    obtain ⟨u, hu⟩ := w
    obtain rfl : u = MarkedFin.collapse.map φ :=
      eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{u} 1 => s.hom) hbase)
    obtain rfl : α.app b' (A.map φ a) = zv :=
      (ConcreteCategory.congr_hom (α.naturality φ) a).trans
        (OrderedAction.map_eq_of_isIso (⟨_, hu⟩ :
          (toOrdered α).obj ⟨b, a⟩ ⟶ ⟨MarkedFin.collapse.obj b', zv⟩))
    rfl

/-- The forgetting of all ordinary points. -/
abbrev forgetAll (n : ℕ) : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0 :=
  fun _ => MarkedPos.base

/-- The image under `α` and the image over the empty set, of an object over `{1, …, n}`. -/
def splitFunctor (n : ℕ) : OrderedElements.Fibre A (MarkedFin.of n) ⥤
    OrderedElements.Fibre F (FinPtd.of n) × OrderedElements.Fibre A (MarkedFin.of.{u} 0) :=
  Functor.prod'
    { obj := fun x => ⟨α.app (MarkedFin.of n) x.val⟩
      map := fun h => ⟨(α.app (MarkedFin.of n)).hom.monotone h.down⟩ }
    (OrderedElements.pushFunctor A (forgetAll.{u} n))

/-- If an element over `{1, …, n}` is, with its order, the same as its image under `α` and its
image over the empty set, the fibre over `{1, …, n}` is the product of the two fibres. -/
theorem isIso_lift_fibres (n : ℕ)
    (f : (fibre (nerveMap (OrderedElements.π A)) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (nerveMap (OrderedElements.π F)) (NFin.pt n))
    (hf : f ≫ (fibre (nerveMap (OrderedElements.π F)) (NFin.pt n)).ι =
      (fibre (nerveMap (OrderedElements.π A)) (NMarked.pt n)).ι ≫ nerveMap (toOrdered α))
    (hle : ∀ a a' : A.obj (MarkedFin.of n), α.app (MarkedFin.of n) a ≤ α.app (MarkedFin.of n) a' →
      A.map (forgetAll n) a ≤ A.map (forgetAll n) a' → a ≤ a')
    (hsurj : ∀ c y, ∃ a : A.obj (MarkedFin.of n),
      α.app (MarkedFin.of n) a = c ∧ A.map (forgetAll n) a = y) :
    IsIso (lift f (OrderedElements.pushMap A (forgetAll.{u} n))) := by
  have : Quiver.IsThin (OrderedElements.Fibre F (FinPtd.of n) ×
      OrderedElements.Fibre A (MarkedFin.of.{u} 0)) := fun _ _ =>
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  choose g hg₁ hg₂ using hsurj
  let G : OrderedElements.Fibre F (FinPtd.of n) × OrderedElements.Fibre A (MarkedFin.of.{u} 0) ⥤
      OrderedElements.Fibre A (MarkedFin.of n) :=
    { obj := fun x => ⟨g x.1.val x.2.val⟩
      map := fun h => ⟨hle _ _ ((hg₁ _ _).le.trans (h.1.down.trans (hg₁ _ _).ge))
        ((hg₂ _ _).le.trans (h.2.down.trans (hg₂ _ _).ge))⟩ }
  have h1 : IsIso (nerveMap (splitFunctor α n)) := by
    refine ⟨nerveMap G, nerve_hom_ext_of_isThin fun v => ?_,
      nerve_hom_ext_of_isThin fun v => ?_⟩
    · refine ComposableArrows.ext₀ (OrderedElements.Fibre.ext ?_)
      exact le_antisymm (hle _ _ (hg₁ _ _).le (hg₂ _ _).le) (hle _ _ (hg₁ _ _).ge (hg₂ _ _).ge)
    · exact ComposableArrows.ext₀ (Prod.ext (OrderedElements.Fibre.ext (hg₁ _ _))
        (OrderedElements.Fibre.ext (hg₂ _ _)))
  have key : (OrderedElements.fibreIso A (MarkedFin.of n)).hom ≫
      lift f (OrderedElements.pushMap A (forgetAll.{u} n)) =
      nerveMap (splitFunctor α n) ≫ (nerveProdIso _ _).hom ≫
        ((OrderedElements.fibreIso F (FinPtd.of n)).hom ⊗ₘ
          (OrderedElements.fibreIso A (MarkedFin.of.{u} 0)).hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (Subcomplex.ι _)).1 ?_
      simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) hf).trans ?_
      rfl
    · simp only [Category.assoc, OrderedElements.pushMap]
      erw [lift_snd, Iso.hom_inv_id_assoc]
      rfl
  have h3 : IsIso ((OrderedElements.fibreIso A (MarkedFin.of n)).hom ≫
      lift f (OrderedElements.pushMap A (forgetAll.{u} n))) :=
    key ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      ((tensorIso (OrderedElements.fibreIso F (FinPtd.of n))
        (OrderedElements.fibreIso A (MarkedFin.of.{u} 0))).isIso_hom))
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (OrderedElements.fibreIso A (MarkedFin.of n)).hom _
    inferInstance h3

end OrderedElementsModule

end InfinityCat
