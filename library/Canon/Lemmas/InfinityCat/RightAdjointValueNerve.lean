import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.OverSliceNerve
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.SSet.ConeSpaceInitial
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Order.GaloisConnection.Basic

/-!
# Values of right adjoints of maps of nerves of preorders

For a monotone map `f` the objects over `d` of the map of nerves are the elements `p` with
`f p ≤ d`, so the values at `d` of a right adjoint are the greatest of these.  Values at one
object are carried along isomorphisms of source and target.

## Main results

* `InfinityCat.isRightAdjointValueAt_nerveMap_iff_isGreatest`
* `InfinityCat.isRightAdjointValueAt_iff_of_iso`
-/

namespace InfinityCat

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory

namespace NerveOverObjects

noncomputable section

variable {P Q : Type u} [Preorder P] [Preorder Q] {f : P → Q} (hf : Monotone f) (d : Q)

/-- The elements `p` with `f p ≤ d`, as objects over `d`. -/
def toOver : {p : P // f p ≤ d} ⥤ Over d where
  obj p := Over.mk (homOfLE p.2)
  map h := Over.homMk (homOfLE (hf (leOfHom h))) (Subsingleton.elim _ _)
  map_id _ := Over.OverMorphism.ext (Subsingleton.elim _ _)
  map_comp _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The nerve of the elements `p` with `f p ≤ d`, mapped to the objects of the nerve over `d`. -/
def toOverObjects : nerve {p : P // f p ≤ d} ⟶
    overObjects (nerveMap hf.functor) (nerveEquiv.symm d : (nerve Q) _⦋0⦌) :=
  pullback.lift (nerveMap (Subtype.mono_coe fun p : P => f p ≤ d).functor)
    (nerveMap (toOver hf d) ≫ overToSlice d)
    (by rw [Category.assoc, overToSlice_comp_forget]; rfl)

/-- The element of an object over `d` given by an element `p` with `f p ≤ d`. -/
theorem toOverObjects_fst (n : SimplexCategoryᵒᵖ) (a : (nerve {p : P // f p ≤ d}).obj n) :
    (pullback.fst (nerveMap hf.functor)
        (altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm d : (nerve Q) _⦋0⦌)))).app n
          ((toOverObjects hf d).app n a) =
      (nerveMap (Subtype.mono_coe fun p : P => f p ≤ d).functor).app n a :=
  have h : toOverObjects hf d ≫ pullback.fst _ _ =
      nerveMap (Subtype.mono_coe fun p : P => f p ≤ d).functor := pullback.lift_fst _ _ _
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) a

/-- The arrow of an object over `d` given by an element `p` with `f p ≤ d`. -/
theorem toOverObjects_snd (n : SimplexCategoryᵒᵖ) (a : (nerve {p : P // f p ≤ d}).obj n) :
    (pullback.snd (nerveMap hf.functor)
        (altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm d : (nerve Q) _⦋0⦌)))).app n
          ((toOverObjects hf d).app n a) =
      (overToSlice d).app n ((nerveMap (toOver hf d)).app n a) :=
  have h : toOverObjects hf d ≫ pullback.snd _ _ = nerveMap (toOver hf d) ≫ overToSlice d :=
    pullback.lift_snd _ _ _
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) a

/-- A simplex of a pullback is determined by its two images. -/
theorem pullback_app_ext {X Y Z : SSet.{u}} {g : X ⟶ Z} {g' : Y ⟶ Z} {m : SimplexCategory}
    {a b : (pullback g g').obj (op m)}
    (h₁ : (pullback.fst g g').app _ a = (pullback.fst g g').app _ b)
    (h₂ : (pullback.snd g g').app _ a = (pullback.snd g g').app _ b) : a = b :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (SSet.yonedaEquiv.injective (by
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]))
    (SSet.yonedaEquiv.injective (by
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])))

/-- The objects over `d` are the elements `p` with `f p ≤ d`. -/
instance isIso_toOverObjects : IsIso (toOverObjects hf d) := by
  have := isIso_overToSlice (D := Q) d
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  constructor
  · intro a b h
    have h' : (nerveMap (Subtype.mono_coe fun p : P => f p ≤ d).functor).app (op n) a =
        (nerveMap (Subtype.mono_coe fun p : P => f p ≤ d).functor).app (op n) b := by
      exact (toOverObjects_fst hf d _ a).symm.trans
        ((congrArg ((pullback.fst (nerveMap hf.functor) _).app (op n)) h).trans
          (toOverObjects_fst hf d _ b))
    exact CategoryTheory.Functor.ext (fun i => Subtype.ext (Functor.congr_obj h' i))
      (fun _ _ _ => Subsingleton.elim _ _)
  · intro w
    let σ : ComposableArrows P n.len := (pullback.fst (nerveMap hf.functor) _).app (op n) w
    let τ : ComposableArrows (Over d) n.len :=
      (inv (overToSlice d)).app (op n) ((pullback.snd (nerveMap hf.functor) _).app (op n) w)
    have hστ : (nerveMap hf.functor).app (op n) σ = (nerveMap (Over.forget d)).app (op n) τ := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap hf.functor)
          (g := altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm d : (nerve Q) _⦋0⦌))))
        (op n)) w
      have hi := NatTrans.congr_app ((IsIso.inv_hom_id_assoc (overToSlice d)
        (altSliceOver.forget _)).symm.trans
          (congrArg (inv (overToSlice d) ≫ ·) (overToSlice_comp_forget d))) (op n)
      exact hc.trans (ConcreteCategory.congr_hom hi _)
    have hle : ∀ i, f (σ.obj i) ≤ d := fun i =>
      (le_of_eq (Functor.congr_obj hστ i)).trans (leOfHom (τ.obj i).hom)
    let ρ : ComposableArrows {p : P // f p ≤ d} n.len :=
      { obj := fun i => ⟨σ.obj i, hle i⟩
        map := fun g => homOfLE (show σ.obj _ ≤ σ.obj _ from leOfHom (σ.map g))
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨ρ, pullback_app_ext ?_ ?_⟩
    · refine (toOverObjects_fst hf d _ ρ).trans ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
    · refine (toOverObjects_snd hf d _ ρ).trans ?_
      have hρ : (nerveMap (toOver hf d)).app (op n) ρ = τ := by
        have ho : ∀ o : Over d, ∀ q : Q, ∀ h : q ≤ d, q = o.left → Over.mk (homOfLE h) = o := by
          rintro ⟨a, ⟨⟨⟩⟩, g⟩ q h rfl
          rfl
        have : Quiver.IsThin (Over d) := fun a b =>
          ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩
        exact CategoryTheory.Functor.ext
          (fun i => ho (τ.obj i) _ (hle i) (Functor.congr_obj hστ i))
          (fun _ _ _ => Subsingleton.elim _ _)
      refine (congrArg ((overToSlice d).app (op n)) hρ).trans ?_
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (IsIso.inv_hom_id (overToSlice d)) (op n)) _

end

end NerveOverObjects

open NerveOverObjects in
/-- For a monotone map the values at `d` of a right adjoint are the greatest elements among the
`p` with `f p ≤ d`. -/
theorem isRightAdjointValueAt_nerveMap_iff_isGreatest {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} (hf : Monotone f) (d : Q) (c : P) :
    IsRightAdjointValueAt (nerveMap hf.functor) (nerveEquiv.symm d) (nerveEquiv.symm c) ↔
      IsGreatest {p | f p ≤ d} c := by
  let e := asIso (toOverObjects hf d)
  have hbase : ∀ s : {p : P // f p ≤ d}, (overObjects.base (nerveMap hf.functor) _).app (op ⦋0⦌)
      ((toOverObjects hf d).app (op ⦋0⦌) (nerveEquiv.symm s)) =
        (nerveEquiv.symm s.1 : (nerve P) _⦋0⦌) := fun s =>
    (toOverObjects_fst hf d _ _).trans (ComposableArrows.ext₀ rfl)
  have hterm : ∀ s : {p : P // f p ≤ d}, SSet.IsHomTerminal
      (overObjects (nerveMap hf.functor) (nerveEquiv.symm d : (nerve Q) _⦋0⦌))
      ((toOverObjects hf d).app (op ⦋0⦌) (nerveEquiv.symm s)) ↔ ∀ q : {p : P // f p ≤ d}, q ≤ s :=
    fun s => (SSet.isHomTerminal_iff_of_iso e _).trans
      (SSet.NerveLimit.isHomTerminal_nerve_iff s)
  constructor
  · rintro ⟨v, hv, hc⟩
    obtain ⟨w, rfl⟩ : ∃ w, e.hom.app _ w = v := ⟨e.inv.app _ v, by simp⟩
    obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective w
    have hs : s.1 = c := nerveEquiv.symm.injective ((hbase s).symm.trans hc)
    exact ⟨hs ▸ s.2, fun p hp => hs ▸ (hterm s).1 hv ⟨p, hp⟩⟩
  · rintro ⟨hc, hmax⟩
    exact ⟨(toOverObjects hf d).app (op ⦋0⦌) (nerveEquiv.symm ⟨c, hc⟩),
      (hterm ⟨c, hc⟩).2 (fun q => hmax q.2), hbase ⟨c, hc⟩⟩


section

variable {C C' D D' : SSet.{u}} (e : C ≅ C') (g : D ≅ D') {F : C ⟶ D} {F' : C' ⟶ D'}
  (h : F ≫ g.hom = e.hom ≫ F') (d : D _⦋0⦌)

/-- The objects over `d`, mapped along a map of the target and one of the source. -/
noncomputable def overObjectsMap : overObjects F d ⟶ overObjects F' (g.hom.app _ d) :=
  overObjects.mk (overObjects.base F d ≫ e.hom) (overObjects.homotopy (𝟙 _) ≫ g.hom)
    (by rw [← Category.assoc, overObjects.ι₀_homotopy, Category.id_comp, Category.assoc, h,
      Category.assoc])
    (by rw [← Category.assoc, overObjects.ι₁_homotopy, SSet.const_comp])

/-- The objects over the image of `d`, mapped back. -/
noncomputable def overObjectsInv : overObjects F' (g.hom.app _ d) ⟶ overObjects F d :=
  overObjects.mk (overObjects.base F' _ ≫ e.inv) (overObjects.homotopy (𝟙 _) ≫ g.inv)
    (by
      have h' : F' ≫ g.inv = e.inv ≫ F := by
        rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, overObjects.ι₀_homotopy, Category.id_comp, Category.assoc, h',
        Category.assoc])
    (by
      rw [← Category.assoc, overObjects.ι₁_homotopy, SSet.const_comp]
      exact congrArg SSet.const (Iso.hom_inv_id_app_apply g (op ⦋0⦌) d))

theorem overObjectsMap_base :
    overObjectsMap e g h d ≫ overObjects.base F' _ = overObjects.base F d ≫ e.hom :=
  overObjects.mk_base _ _ _ _

theorem overObjectsInv_base :
    overObjectsInv e g h d ≫ overObjects.base F d = overObjects.base F' _ ≫ e.inv :=
  overObjects.mk_base _ _ _ _

/-- The objects over an object, carried along isomorphisms of source and target. -/
noncomputable def overObjectsIso : overObjects F d ≅ overObjects F' (g.hom.app _ d) where
  hom := overObjectsMap e g h d
  inv := overObjectsInv e g h d
  hom_inv_id := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjectsInv_base, ← Category.assoc, overObjectsMap_base,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [overObjects.homotopy_comp, overObjectsInv, overObjects.homotopy_mk, ← Category.assoc,
        ← overObjects.homotopy_comp, Category.comp_id, overObjectsMap, overObjects.homotopy_mk,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjectsMap_base, ← Category.assoc, overObjectsInv_base,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [overObjects.homotopy_comp, overObjectsMap, overObjects.homotopy_mk, ← Category.assoc,
        ← overObjects.homotopy_comp, Category.comp_id, overObjectsInv, overObjects.homotopy_mk,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]

include h in
/-- The value at one object of a right adjoint is carried along isomorphisms of source and
target. -/
theorem isRightAdjointValueAt_iff_of_iso (c : C _⦋0⦌) :
    IsRightAdjointValueAt F d c ↔ IsRightAdjointValueAt F' (g.hom.app _ d) (e.hom.app _ c) := by
  let Φ := overObjectsIso e g h d
  have hb : ∀ v, (overObjects.base F' (g.hom.app _ d)).app _ (Φ.hom.app _ v) =
      e.hom.app _ ((overObjects.base F d).app (op ⦋0⦌) v) := fun v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (overObjectsMap_base e g h d) (op ⦋0⦌)) v
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Φ.hom.app _ v, (SSet.isHomTerminal_iff_of_iso Φ v).2 hv, hb v⟩
  · rintro ⟨w, hw, hc⟩
    obtain ⟨v, rfl⟩ : ∃ v, Φ.hom.app _ v = w :=
      ⟨Φ.inv.app _ w, Iso.inv_hom_id_app_apply Φ (op ⦋0⦌) w⟩
    refine ⟨v, (SSet.isHomTerminal_iff_of_iso Φ v).1 hw, ?_⟩
    exact (((e.app (op ⦋0⦌))).toEquiv.injective ((hb v).symm.trans hc))

end

end InfinityCat
