import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.JoinFamiliesRightValues
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# A monotone map of join-semilattices as a monoidal functor over the simplex category

A partial order with finite joins is a monoidal infinity-category over `N(Δᵒᵖ)`, and a monotone
map gives a map of them over that base, whose map of underlying infinity-categories is the nerve
of the monotone map.  So its values of right adjoints at an element are the greatest elements
below it, and a least one is initial among the objects over it.

## Main results

* `FurtherTheory.ChainModel.monotoneMap`: the map of a monotone map.
* `FurtherTheory.ChainModel.isRightAdjointValueAt_iff`: its values of right adjoints.
* `FurtherTheory.ChainModel.exists_isHomInitial_slice`: a least element is initial in the slice.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat InfinityCat.JoinFam

noncomputable section

namespace FurtherTheory.ChainModel

variable {L L' : Type} [SemilatticeSup L] [SemilatticeSup L']

/-- A join-semilattice as a monoidal infinity-category over `N(Δᵒᵖ)`. -/
abbrev model (L : Type) [SemilatticeSup L] :
    associativeMonoidalTotal (proj L) ⟶ NDelta.{0} 1 :=
  associativeMonoidal (proj L)

/-- The map of monoidal infinity-categories of a monotone map. -/
def monotoneMap (φ : L →o L') :
    associativeMonoidalTotal (proj L) ⟶ associativeMonoidalTotal (proj L') :=
  pullback.map _ _ _ _ (nerveMap (mapMonotone φ)) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (nerveMap_mapMonotone_comp_proj φ).symm) (by simp)

/-- It lies over the base. -/
theorem monotoneMap_comp (φ : L →o L') : monotoneMap φ ≫ model L' = model L :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The underlying infinity-category is that of the families, by the first projection. -/
theorem exists_underlying_iso (L : Type) [SemilatticeSup L] :
    ∃ d : (fibre (model L) (NDelta.corolla 1) : SSet.{0}) ≅ underlying (proj L),
      d.hom ≫ (underlying (proj L)).ι =
        (fibre (model L) (NDelta.corolla 1)).ι ≫ pullback.fst (proj L) (NDelta.cut 1) :=
  exists_deltaUnderlying_iso_of_isPullback_cut
    (IsPullback.of_hasPullback (proj L) (NDelta.cut.{0} 1))

/-- The vertex `c` carries the element `a`. -/
def Carries (c : (fibre (model L) (NDelta.corolla 1) : SSet.{0}) _⦋0⦌) (a : L) : Prop :=
  (pullback.fst (proj L) (NDelta.cut 1)).app _ c.1 =
    (ComposableArrows.mk₀ (point a) : (nerve (JoinFam L)) _⦋0⦌)

/-- Every element is carried by an object. -/
theorem exists_carries (a : L) : ∃ c, Carries c a := by
  obtain ⟨d, hd⟩ := exists_underlying_iso L
  refine ⟨d.inv.app _ (objectOf a), ?_⟩
  refine Eq.trans ?_ ((coe_eq_point _).trans (congrArg (fun x => ComposableArrows.mk₀ (point x))
    (val_objectOf a)))
  have h := congrArg (fun m => m.app (op ⦋0⦌) (d.inv.app _ (objectOf a))) hd
  refine h.symm.trans ?_
  exact congrArg Subtype.val (Iso.inv_hom_id_app_apply d (op ⦋0⦌) _)

/-- The underlying infinity-categories are the nerves, compatibly with the map. -/
theorem exists_comparison (φ : L →o L') :
    ∃ (d : (fibre (model L) (NDelta.corolla 1) : SSet.{0}) ≅ nerve L)
      (d' : (fibre (model L') (NDelta.corolla 1) : SSet.{0}) ≅ nerve L'),
      fibreMap (monotoneMap φ) (monotoneMap_comp φ) (NDelta.corolla 1) ≫ d'.hom =
          d.hom ≫ nerveMap φ.monotone.functor ∧
        (∀ c a, Carries c a → d.hom.app _ c = nerveEquiv.symm a) ∧
        ∀ c a, Carries c a → d'.hom.app _ c = nerveEquiv.symm a := by
  obtain ⟨d, hd⟩ := exists_underlying_iso L
  obtain ⟨d', hd'⟩ := exists_underlying_iso L'
  have key : ∀ {M : Type} [SemilatticeSup M]
      (d : (fibre (model M) (NDelta.corolla 1) : SSet.{0}) ≅ underlying (proj M)),
      d.hom ≫ (underlying (proj M)).ι =
        (fibre (model M) (NDelta.corolla 1)).ι ≫ pullback.fst _ _ →
      ∀ c a, Carries c a →
        (d ≪≫ underlyingIso (L := M)).hom.app _ c = nerveEquiv.symm a := by
    intro M _ d hd c a hca
    refine nerveEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    refine (nerveEquiv_underlyingIso_hom (d.hom.app _ c)).trans ?_
    have h₀ : (d.hom ≫ (underlying (proj M)).ι).app (op ⦋0⦌) c =
        ((fibre (model M) (NDelta.corolla 1)).ι ≫ pullback.fst _ _).app (op ⦋0⦌) c :=
      congrArg (fun m : (fibre (model M) (NDelta.corolla 1) : SSet.{0}) ⟶ nerve (JoinFam M) =>
        m.app (op ⦋0⦌) c) hd
    have h : (d.hom.app _ c).1 = (ComposableArrows.mk₀ (point a) : (nerve (JoinFam M)) _⦋0⦌) :=
      h₀.trans hca
    exact mk₀_point_eq_iff.1 ((coe_eq_point _).symm.trans h)
  refine ⟨d ≪≫ underlyingIso, d' ≪≫ underlyingIso, ?_, key d hd, key d' hd'⟩
  have hsq : fibreMap (monotoneMap φ) (monotoneMap_comp φ) (NDelta.corolla 1) ≫ d'.hom =
      d.hom ≫ fibreMap (nerveMap (mapMonotone φ)) (nerveMap_mapMonotone_comp_proj φ) (NFin.pt 1) := by
    rw [← cancel_mono (underlying (proj L')).ι]
    have e₁ : fibreMap (monotoneMap φ) (monotoneMap_comp φ) (NDelta.corolla 1) ≫
        (fibre (model L') (NDelta.corolla 1)).ι =
          (fibre (model L) (NDelta.corolla 1)).ι ≫ monotoneMap φ := Subcomplex.lift_ι _ _
    have e₂ : fibreMap (nerveMap (mapMonotone φ)) (nerveMap_mapMonotone_comp_proj φ) (NFin.pt 1) ≫
        (underlying (proj L')).ι = (underlying (proj L)).ι ≫ nerveMap (mapMonotone φ) :=
      Subcomplex.lift_ι _ _
    rw [Category.assoc, Category.assoc, hd', e₂, reassoc_of% e₁, reassoc_of% hd]
    exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
  have hn := (cancel_epi (underlyingIso (L := L)).hom).2
    (fibreMap_nerveMap_mapMonotone φ (nerveMap_mapMonotone_comp_proj φ))
  rw [Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.symm_hom] at hn
  rw [Iso.trans_hom, reassoc_of% hsq, hn]
  simp

/-- The values of a right adjoint of the map of a monotone map are the greatest elements below
the given one. -/
theorem isRightAdjointValueAt_iff (φ : L →o L')
    {y : (deltaUnderlying 1 (model L') : SSet.{0}) _⦋0⦌} {b : L'} (hy : Carries y b)
    {c : (fibre (model L) (NDelta.corolla 1) : SSet.{0}) _⦋0⦌} {a : L} (hc : Carries c a) :
    IsRightAdjointValueAt (fibreMap (monotoneMap φ) (monotoneMap_comp φ) (NDelta.corolla 1)) y c ↔
      IsGreatest {x | φ x ≤ b} a := by
  obtain ⟨d, d', hsq, hd, hd'⟩ := exists_comparison φ
  refine (isRightAdjointValueAt_iff_of_iso d d' hsq y c).trans ?_
  rw [hd c a hc, hd' y b hy]
  exact isRightAdjointValueAt_nerveMap_iff_isGreatest φ.monotone b a

/-- A least element below the given one is initial in the slice over it. -/
theorem exists_isHomInitial_slice (φ : L →o L')
    {y : (deltaUnderlying 1 (model L') : SSet.{0}) _⦋0⦌} {b : L'} (hy : Carries y b)
    {c : (fibre (model L) (NDelta.corolla 1) : SSet.{0}) _⦋0⦌} {a : L} (hc : Carries c a)
    (ha : IsLeast {x | φ x ≤ b} a) :
    ∃ z : (pullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
        (fibreMap (monotoneMap φ) (monotoneMap_comp φ) (NDelta.corolla 1)) : SSet.{0}) _⦋0⦌,
      IsHomInitial _ z ∧ (pullback.snd (altSliceOver.forget _) _).app _ z = c := by
  obtain ⟨d, d', hsq, hd, hd'⟩ := exists_comparison φ
  rw [show (SSet.const y : Δ[0] ⟶ _) = SSet.yonedaEquiv.symm y from
    (SSet.yonedaEquiv_symm_zero y).symm]
  let F := fibreMap (monotoneMap φ) (monotoneMap_comp φ) (NDelta.corolla 1)
  let i := NerveOverObjects.toOverObjects φ.monotone b
  let Φ := overObjectsIso d d' hsq y
  let s : {p // φ p ≤ b} := ⟨a, ha.1⟩
  have hinit : Nonempty (IsInitial s) := ⟨IsInitial.ofUniqueHom
    (fun p => homOfLE (ha.2 p.2)) fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨u, hu, hub⟩ : ∃ u : (overObjects (nerveMap φ.monotone.functor)
      (d'.hom.app _ y)) _⦋0⦌, IsHomInitial _ u ∧
        (overObjects.base _ _).app _ u = (nerveEquiv.symm a : (nerve L) _⦋0⦌) := by
    rw [hd' y b hy]
    exact ⟨_, (isHomInitial_iff_of_iso (asIso i) _).2
        ((isHomInitial_nerve_iff_isInitial s).2 hinit),
      (NerveOverObjects.toOverObjects_fst φ.monotone b _ _).trans (ComposableArrows.ext₀ rfl)⟩
  let w : (overObjects F y) _⦋0⦌ := Φ.inv.app _ u
  let e := pullbackSymmetry F (altSliceOver.forget (SSet.yonedaEquiv.symm y))
  have hΦ : Φ.hom.app (op ⦋0⦌) w = u := Iso.inv_hom_id_app_apply Φ (op ⦋0⦌) u
  have hw : IsHomInitial (overObjects F y) w ∧ d.hom.app _ ((overObjects.base F y).app _ w) =
      nerveEquiv.symm a :=
    ⟨(isHomInitial_iff_of_iso Φ w).1 (by rw [hΦ]; exact hu),
      (congrArg (fun m => m.app (op ⦋0⦌) w) (overObjectsMap_base d d' hsq y)).symm.trans
        ((congrArg ((overObjects.base _ _).app (op ⦋0⦌)) hΦ).trans hub)⟩
  refine ⟨e.hom.app _ w, (isHomInitial_iff_of_iso e w).2 hw.1, ?_⟩
  refine (d.app (op ⦋0⦌)).toEquiv.injective ?_
  refine Eq.trans ?_ (hw.2.trans (hd c a hc).symm)
  exact congrArg (d.hom.app _) (congrArg (fun m => m.app (op ⦋0⦌) w)
    (pullbackSymmetry_hom_comp_snd F (altSliceOver.forget (SSet.yonedaEquiv.symm y))))

end FurtherTheory.ChainModel
