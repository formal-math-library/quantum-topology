import Canon.Lemmas.InfinityCat.LimitsAlong.Values
import Canon.Lemmas.InfinityCat.MarkedDescent.Legs
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues

/-!
# The Segal condition for limits along a Cartesian fibration

Functors associated to edges of the base preserve the values of the sections over a vertex, up to
transport.  So the fibres of the family are products if the values at suitable points are jointly an
equivalence.

## Main results

* `InfinityCat.limitsAlong.areNaturallyEquivalent_comp_valueAt`: associated functors and values.
* `InfinityCat.limitsAlong.splitsFibreOver_proj`: edges of the base split the fibre of the family
  of limits if the values at points above their ends do.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.limitsAlong

open SatakeTheory

variable {S T E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T}

/-- Values after a map. -/
theorem comp_valueMap {K L : SSet.{u}} (g : L ⟶ K) {f : K ⟶ sectionFamily t p} {y : K ⟶ T}
    (h : f ≫ SectionFamily.proj t p = y ≫ t) {f' : L ⟶ sectionFamily t p} {y' : L ⟶ T}
    (hf : g ≫ f = f') (hy : g ≫ y = y') (h' : f' ≫ SectionFamily.proj t p = y' ≫ t) :
    g ≫ SectionFamily.valueMap f y h = SectionFamily.valueMap f' y' h' := by
  subst hf hy
  rfl

/-- **Associated functors preserve the values**, up to transport along an edge above. -/
theorem areNaturallyEquivalent_comp_valueAt [Quasicategory S] [Quasicategory T]
    (ht : IsCartesianFibration t) (hp : IsCoCartesianFibration p) {s s' : S _⦋0⦌} {f : Edge s s'}
    {F : (fibre (proj t p) s : SSet.{u}) ⟶ fibre (proj t p) s'}
    (hF : IsAssociatedFunctor (proj t p) f F) {a : (fibre t s : SSet.{u}) _⦋0⦌}
    {a' : (fibre t s' : SSet.{u}) _⦋0⦌} {y : Edge ((fibre t s).ι.app _ a) ((fibre t s').ι.app _ a')}
    (hy : t.app _ y.edge = f.edge) {H : (fibre p _ : SSet.{u}) ⟶ fibre p _}
    (hH : IsAssociatedFunctor p y H) :
    AreNaturallyEquivalent (valueAt p a ≫ H) (F ≫ valueAt p a') := by
  obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF
  have w : (h ≫ (limitsAlong t p).ι) ≫ SectionFamily.proj t p =
      (snd _ _ ≫ yonedaEquiv.symm y.edge) ≫ t := by
    rw [Category.assoc, hh, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) (yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hy]))
  refine hH.areNaturallyEquivalent_comp_of_transformation hp
    (h := SectionFamily.valueMap _ _ w) ⟨SectionFamily.valueMap_comp _ _ _, fun k =>
      isCoCartesianEdge_eval ht hp (hc k) _ (SectionFamily.app_eq_of_comp_eq w _)⟩ ?_ ?_
  · refine (comp_valueMap _ w ?_ ?_ _).trans (valueAt_ι a).symm
    · rw [reassoc_of% h₀]
    · rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, y.src_eq]
  · refine (comp_valueMap _ w (f' := F ≫ (fibre (proj t p) s').ι ≫ (limitsAlong t p).ι)
      (y' := F ≫ SSet.const ((fibre t s').ι.app _ a')) ?_ ?_ ?_).trans ((Category.assoc _ _ _).trans
        ((congrArg (F ≫ ·) (valueAt_ι a')).trans (comp_valueMap F _ rfl rfl _))).symm
    · rw [reassoc_of% h₁]
    · rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, y.tgt_eq, comp_const]
    · rw [Category.assoc, ι_comp_eq, Category.assoc]

/-- **The Segal condition for limits.** Edges from `s` split the fibre of the family of limits over
`s` if the values at points above `s` are jointly an equivalence, as is the value at one point above
each end, and transport along edges between these points is an equivalence. -/
theorem splitsFibreOver_proj [Quasicategory S] [Quasicategory T] (ht : IsCartesianFibration t)
    (hp : IsCoCartesianFibration p) {I : Type} [Fintype I] {s : S _⦋0⦌} {s' : I → S _⦋0⦌}
    {f : ∀ i, Edge s (s' i)} {a : I → (fibre t s : SSet.{u}) _⦋0⦌}
    {a' : ∀ i, (fibre t (s' i) : SSet.{u}) _⦋0⦌}
    (y : ∀ i, Edge ((fibre t s).ι.app _ (a i)) ((fibre t (s' i)).ι.app _ (a' i)))
    (hy : ∀ i, t.app _ (y i).edge = (f i).edge)
    (hH : ∀ i, ∃ H, IsAssociatedFunctor p (y i) H ∧ IsEquivalence H)
    (hs : IsEquivalence (Pi.lift fun i => valueAt p (a i)))
    (hs' : ∀ i, IsEquivalence (valueAt p (a' i))) : SplitsFibreOver (proj t p) f := by
  choose F hF using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration
    (isCoCartesianFibration_proj ht hp) (f i)
  choose H hH hHe using hH
  refine ⟨F, hF, IsEquivalence.of_comp_right
    (isEquivalence_pi_map (fun i => valueAt p (a' i)) hs') ?_⟩
  have e {X : SSet.{u}} {Y Z : I → SSet.{u}} (f : ∀ i, X ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
      Pi.lift f ≫ (Pi.lift fun i => Pi.π Y i ≫ g i) = Pi.lift fun i => f i ≫ g i :=
    Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π_assoc]
  have h := hs.comp (isEquivalence_pi_map H hHe)
  rw [e] at h ⊢
  exact h.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
    areNaturallyEquivalent_comp_valueAt ht hp (hF i) (hy i) (hH i))

end InfinityCat.limitsAlong
