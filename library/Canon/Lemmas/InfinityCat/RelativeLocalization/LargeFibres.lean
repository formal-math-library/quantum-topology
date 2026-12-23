import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.InfinityCat.RelativeLocalization.OpfibrationFibres

/-!
# The fibres of the localization of an opfibration between large categories

For categories whose morphisms lie in the universe below that of their objects, the localization
of an opfibration at vertical morphisms sends strongly cocartesian morphisms to coCartesian edges
and restricts to the localization of each fibre.

## Main results

* `InfinityCat.RelativeLocalization.exists_localization_over_large_baseChange`, and its part
  `InfinityCat.RelativeLocalization.exists_localization_over_large_fibres`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}

/-- The fibre of a functor, with lifted morphisms, in the fibre of the lifted functor. -/
def fibreUp (p : D ⥤ I) (i : I) :
    ULiftHom.{u + 1} (p.Fiber i) ⥤ (liftFunctor p).Fiber (ULiftHom.objUp i) where
  obj a := ⟨ULiftHom.objUp (ULiftHom.objDown a).1, congrArg ULiftHom.objUp (ULiftHom.objDown a).2⟩
  map f := ⟨⟨f.down.1⟩, (isHomLift_liftFunctor_iff _ _).2 f.down.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre of the lifted functor, in the fibre with lifted morphisms. -/
def fibreDown (p : D ⥤ I) (i : I) :
    (liftFunctor p).Fiber (ULiftHom.objUp i) ⥤ ULiftHom.{u + 1} (p.Fiber i) where
  obj a := ULiftHom.objUp ⟨ULiftHom.objDown a.1, congrArg ULiftHom.objDown a.2⟩
  map f := ⟨⟨f.1.down, (isHomLift_liftFunctor_iff _ _).1 f.2⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of a fibre is the nerve of the fibre after lifting the morphisms. -/
def nerveFibreIso (p : D ⥤ I) (i : I) :
    nerve (p.Fiber i) ≅ nerve ((liftFunctor p).Fiber (ULiftHom.objUp i)) :=
  (nerveDownIso (p.Fiber i)).symm ≪≫
    { hom := nerveMap (fibreUp p i)
      inv := nerveMap (fibreDown p i)
      hom_inv_id := rfl
      inv_hom_id := rfl }

section StrictPullback

variable {J : Type (u + 1)} [Category.{u} J] (p) (a : J ⥤ I)

/-- The pullback of two functors, in the pullback of the lifted functors. -/
def strictUp : ULiftHom.{u + 1} (strictPullback p a).FullSubcategory ⥤
    (strictPullback (liftFunctor p) (liftFunctor a)).FullSubcategory where
  obj x := ⟨⟨ULiftHom.objUp (ULiftHom.objDown x).obj.left,
      ULiftHom.objUp (ULiftHom.objDown x).obj.right, ⟨(ULiftHom.objDown x).obj.hom⟩⟩,
    ⟨congrArg ULiftHom.objUp (ULiftHom.objDown x).2.choose,
      ULift.ext _ _ ((ULiftHom.objDown x).2.choose_spec.trans
        (eqToHom_map ULiftHom.down _).symm)⟩⟩
  map θ := ObjectProperty.homMk
    { left := ⟨θ.down.hom.left⟩, right := ⟨θ.down.hom.right⟩, w := ULift.ext _ _ θ.down.hom.w }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pullback of the lifted functors, in the pullback of the functors. -/
def strictDown : (strictPullback (liftFunctor p) (liftFunctor a)).FullSubcategory ⥤
    ULiftHom.{u + 1} (strictPullback p a).FullSubcategory where
  obj x := ULiftHom.objUp ⟨⟨ULiftHom.objDown x.obj.left, ULiftHom.objDown x.obj.right,
      x.obj.hom.down⟩,
    ⟨congrArg ULiftHom.objDown x.2.choose,
      (congrArg ULift.down x.2.choose_spec).trans (eqToHom_map ULiftHom.down x.2.choose)⟩⟩
  map θ := ⟨ObjectProperty.homMk
    { left := θ.hom.left.down, right := θ.hom.right.down, w := congrArg ULift.down θ.hom.w }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of the pullback of two functors is that of the pullback of the lifted functors. -/
def nerveStrictIso : nerve (strictPullback p a).FullSubcategory ≅
    nerve (strictPullback (liftFunctor p) (liftFunctor a)).FullSubcategory :=
  (nerveDownIso _).symm ≪≫
    { hom := nerveMap (strictUp p a)
      inv := nerveMap (strictDown p a)
      hom_inv_id := rfl
      inv_hom_id := rfl }

variable {p}

/-- The lifted class of the pullback. -/
theorem strictClass_lift_iff (W : MorphismProperty D)
    (e : (nerve (strictPullback p a).FullSubcategory) _⦋1⦌) :
    nerveEdges (strictClass a W) e ↔ nerveEdges (strictClass (liftFunctor a)
      (W.inverseImage ULiftHom.down)) ((nerveStrictIso p a).hom.app _ e) :=
  and_congr_left' ⟨fun ⟨h, hθ⟩ => ⟨congrArg ULiftHom.objUp h, ULift.ext _ _ (hθ.trans
      (eqToHom_map ULiftHom.down (congrArg ULiftHom.objUp h)).symm)⟩,
    fun ⟨h, hθ⟩ => ⟨congrArg ULiftHom.objDown h,
      (congrArg ULift.down hθ).trans (eqToHom_map ULiftHom.down h)⟩⟩

end StrictPullback

/-- **Localization of an opfibration at vertical morphisms with its fibres and base changes**, for
categories whose morphisms lie in the universe below that of their objects. -/
theorem exists_localization_over_large_baseChange (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
    [IsIso e] :
    ∃ (E : SSet.{u + 1}) (L : nerve D ⟶ E) (q : E ⟶ S), Quasicategory E ∧
      IsCoCartesianFibration q ∧ L ≫ q = nerveMap p ≫ e ∧
        IsLocalizationAt (nerveEdges W) L ∧
        (∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
          IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))) ∧
        (∀ i : I, ∃ l : nerve (p.Fiber i) ⟶ (fibre q (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}),
          l ≫ (fibre q (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i))).ι =
              nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l) ∧
        ∀ {J : Type (u + 1)} [Category.{u} J] (a : J ⥤ I) {E' : SSet.{u + 1}} (π : E' ⟶ E)
          (q' : E' ⟶ nerve J), IsPullback π q' q (nerveMap a ≫ e) →
          ∀ L' : nerve (strictPullback p a).FullSubcategory ⟶ E',
            L' ≫ π = nerveMap ((strictPullback p a).ι ⋙ Comma.fst p a) ≫ L →
            L' ≫ q' = nerveMap ((strictPullback p a).ι ⋙ Comma.snd p a) →
            IsLocalizationAt (nerveEdges (strictClass a W)) L' := by
  have hp' : ∀ (d : ULiftHom.{u + 1} D) {i : ULiftHom.{u + 1} I}
      (f : (liftFunctor p).obj d ⟶ i),
      ∃ (d' : ULiftHom.{u + 1} D) (φ : d ⟶ d'),
        (liftFunctor p).IsStronglyCocartesian f φ := fun d i f => by
    obtain ⟨d', φ, h⟩ := hp d f.down
    exact ⟨d', ⟨φ⟩, (isStronglyCocartesian_liftFunctor_iff f ⟨φ⟩).2 h⟩
  obtain ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib, hbc⟩ :=
    exists_localization_over_fibres_baseChange hp' hW.liftFunctor ((nerveDownIso I).hom ≫ e)
  refine ⟨E, (nerveDownIso D).inv ≫ L, q, hE, hq, ?_,
    isLocalizationAt_iso_comp (nerveDownIso D).symm (fun _ => Iff.rfl) hL, ?_, fun i => ?_, ?_⟩
  · rw [Category.assoc, hLq]
    rfl
  · intro a b φ hφ
    have := hcc (a := ULiftHom.objUp a) (b := ULiftHom.objUp b) ⟨φ⟩
      ((isStronglyCocartesian_liftFunctor_iff (D := D) (I := I) ⟨p.map φ⟩ ⟨φ⟩).2 hφ)
    rwa [show ((nerveDownIso D).inv ≫ L).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      L.app (op ⦋1⦌) (ComposableArrows.mk₁ (ULift.up φ : ULiftHom.objUp.{u + 1} a ⟶
        ULiftHom.objUp b)) from congrArg (L.app (op ⦋1⦌))
          (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm))]
  · obtain ⟨l, hl, hloc⟩ := hfib (ULiftHom.objUp i)
    refine ⟨(nerveFibreIso p i).hom ≫ l, ?_,
      isLocalizationAt_iso_comp (nerveFibreIso p i) (fun _ => Iff.rfl) hloc⟩
    exact (Category.assoc _ _ _).trans ((congrArg ((nerveFibreIso p i).hom ≫ ·) hl).trans rfl)
  · intro J _ a E' π q' sq L' hπ hq'
    have sq' : IsPullback π (q' ≫ (nerveDownIso J).inv) q
        (nerveMap (liftFunctor a) ≫ (nerveDownIso I).hom ≫ e) :=
      sq.of_iso (Iso.refl _) (Iso.refl _) (nerveDownIso J).symm (Iso.refl _) (by simp) (by simp)
        (by simp) (by simp only [Iso.refl_hom, Category.comp_id]; rfl)
    have h := hbc (liftFunctor a) π (q' ≫ (nerveDownIso J).inv) sq'
      ((nerveStrictIso p a).inv ≫ L')
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hπ).trans rfl))
      ((congrArg (fun m => (nerveStrictIso p a).inv ≫ m ≫ (nerveDownIso J).inv) hq').trans rfl)
    have h' := isLocalizationAt_iso_comp (nerveStrictIso p a) (fun x => (strictClass_lift_iff a W x).symm) h
    rwa [Iso.hom_inv_id_assoc] at h'

/-- **Localization of an opfibration at vertical morphisms with its fibres**, for categories
whose morphisms lie in the universe below that of their objects. -/
theorem exists_localization_over_large_fibres (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
    [IsIso e] :
    ∃ (E : SSet.{u + 1}) (L : nerve D ⟶ E) (q : E ⟶ S), Quasicategory E ∧
      IsCoCartesianFibration q ∧ L ≫ q = nerveMap p ≫ e ∧
        IsLocalizationAt (nerveEdges W) L ∧
        (∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
          IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))) ∧
        ∀ i : I, ∃ l : nerve (p.Fiber i) ⟶ (fibre q (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}),
          l ≫ (fibre q (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i))).ι =
              nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := by
  obtain ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib, -⟩ :=
    exists_localization_over_large_baseChange hp hW e
  exact ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib⟩

end InfinityCat.RelativeLocalization
