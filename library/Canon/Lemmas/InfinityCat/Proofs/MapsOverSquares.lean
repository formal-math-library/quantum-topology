import Canon.Lemmas.InfinityCat.Proofs.MapsOverEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.WhiskerEquivalence

/-!
# Restriction of maps over a base along equivalent maps

Restrictions along maps that are equivalent over the base are naturally equivalent functors between
infinity-categories of maps over the base.  So a square that commutes up to equivalence over the
base gives such a square of restrictions.

## Main results

* `InfinityCat.areNaturallyEquivalent_mapsOverMap`
* `InfinityCat.isEquivalence_mapsOverMap_of_square`,
  `InfinityCat.isEquivalence_mapsOverMap_of_comm`: if three of the restrictions in a square are
  equivalences, so is the fourth one.
* `InfinityCat.isEquivalence_mapsOverMap_of_inverse`: restriction along an isomorphism is an
  equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O O' V S : SSet.{u}} {p : O ⟶ S} {p' : O' ⟶ S} {q : V ⟶ S} {A : Set (O ⟶ V)}
  {A' : Set (O' ⟶ V)} {F F' : O' ⟶ O}

/-- The family of all restrictions of maps. -/
theorem uncurry_mapsOverMap_ι {hF : F ≫ p = p'} {h : ∀ a ∈ A, F ≫ a ≫ 𝟙 V ∈ A'} :
    MonoidalClosed.uncurry (mapsOverMap F (𝟙 V) hF (Category.id_comp q) h ≫ Subcomplex.ι _) =
      F ▷ _ ≫ MonoidalClosed.uncurry (mapsOver p q A).ι := by
  rw [mapsOverMap_ι, ihomMap, CategoryTheory.Functor.map_id, Category.comp_id,
    MonoidalClosed.uncurry_pre_app]

/-- **Restrictions along maps that are equivalent over the base are naturally equivalent.** -/
theorem areNaturallyEquivalent_mapsOverMap [Quasicategory V] [InnerFibration q]
    (e : AreNaturallyEquivalentOver p F F') {hF : F ≫ p = p'} {hF' : F' ≫ p = p'}
    {h : ∀ a ∈ A, F ≫ a ≫ 𝟙 V ∈ A'} {h' : ∀ a ∈ A, F' ≫ a ≫ 𝟙 V ∈ A'} :
    AreNaturallyEquivalent (mapsOverMap F (𝟙 V) hF (Category.id_comp q) h)
      (mapsOverMap F' (𝟙 V) hF' (Category.id_comp q) h') := by
  refine areNaturallyEquivalent_of_uncurry ?_
  change AreNaturallyEquivalentOver q (MonoidalClosed.uncurry (_ ≫ (mapsOver p' q A').ι))
    (MonoidalClosed.uncurry (_ ≫ (mapsOver p' q A').ι))
  rw [uncurry_mapsOverMap_ι, uncurry_mapsOverMap_ι]
  refine e.whiskerRight_comp _ (fst _ _) ?_
  rw [← MonoidalClosed.uncurry_natural_right, mapsOver_ι_comp, uncurry_const_eq_fst_comp,
    Equiv.symm_apply_apply, whiskerRight_fst]

/-- **Restriction along the maps of a square** that commutes up to equivalence over the base: if
restriction along three of the maps is an equivalence of infinity-categories of maps over the base,
then so is restriction along the fourth one. -/
theorem isEquivalence_mapsOverMap_of_square [Quasicategory V] [InnerFibration q] {X Y : SSet.{u}}
    {r : X ⟶ S} {r' : Y ⟶ S} {B : Set (X ⟶ V)} {B' : Set (Y ⟶ V)} {L : O ⟶ X} {G : O' ⟶ Y}
    {M : Y ⟶ X} (e : AreNaturallyEquivalentOver r (F ≫ L) (G ≫ M)) {hF : F ≫ p = p'}
    {hL : L ≫ r = p} {hG : G ≫ r' = p'} {hM : M ≫ r = r'} {h : ∀ a ∈ A, F ≫ a ≫ 𝟙 V ∈ A'}
    {k : ∀ a ∈ B, L ≫ a ≫ 𝟙 V ∈ A} {h' : ∀ a ∈ B', G ≫ a ≫ 𝟙 V ∈ A'}
    {k' : ∀ a ∈ B, M ≫ a ≫ 𝟙 V ∈ B'}
    (hLe : IsEquivalence (mapsOverMap L (𝟙 V) hL (Category.id_comp q) k))
    (hMe : IsEquivalence (mapsOverMap M (𝟙 V) hM (Category.id_comp q) k'))
    (hGe : IsEquivalence (mapsOverMap G (𝟙 V) hG (Category.id_comp q) h')) :
    IsEquivalence (mapsOverMap F (𝟙 V) hF (Category.id_comp q) h) :=
  hLe.of_comp_left ((hMe.comp hGe).of_areNaturallyEquivalent
    (areNaturallyEquivalent_mapsOverMap e (hF := by rw [Category.assoc, hL, hF])
      (hF' := by rw [Category.assoc, hM, hG]) (h := fun a ha => h _ (k a ha))
      (h' := fun a ha => h' _ (k' a ha))).symm)

/-- Restriction along the maps of a commutative square: if restriction along the second map of one
way and along both maps of the other way is an equivalence, then so is restriction along the first
map. -/
theorem isEquivalence_mapsOverMap_of_comm {X Y : SSet.{u}} {r : X ⟶ S} {r' : Y ⟶ S}
    {B : Set (X ⟶ V)} {B' : Set (Y ⟶ V)} {L : O ⟶ X} {G : O' ⟶ Y} {M : Y ⟶ X}
    (e : F ≫ L = G ≫ M) {hF : F ≫ p = p'} {hL : L ≫ r = p} {hG : G ≫ r' = p'} {hM : M ≫ r = r'}
    {h : ∀ a ∈ A, F ≫ a ≫ 𝟙 V ∈ A'} {k : ∀ a ∈ B, L ≫ a ≫ 𝟙 V ∈ A}
    {h' : ∀ a ∈ B', G ≫ a ≫ 𝟙 V ∈ A'} {k' : ∀ a ∈ B, M ≫ a ≫ 𝟙 V ∈ B'}
    (hFe : IsEquivalence (mapsOverMap F (𝟙 V) hF (Category.id_comp q) h))
    (hMe : IsEquivalence (mapsOverMap M (𝟙 V) hM (Category.id_comp q) k'))
    (hGe : IsEquivalence (mapsOverMap G (𝟙 V) hG (Category.id_comp q) h')) :
    IsEquivalence (mapsOverMap L (𝟙 V) hL (Category.id_comp q) k) :=
  hFe.of_comp_right ((congrArg IsEquivalence ((cancel_mono (mapsOver p' q A').ι).1
    (congrArg (fun F => (mapsOver r q B).ι ≫ ihomMap F (𝟙 V ≫ 𝟙 V)) e.symm))).mp (hMe.comp hGe))

/-- Restriction along an isomorphism is an equivalence of infinity-categories of maps over the
base. -/
theorem isEquivalence_mapsOverMap_of_inverse [Quasicategory V] [InnerFibration q] {F' : O ⟶ O'}
    (e : F ≫ F' = 𝟙 O') (e' : F' ≫ F = 𝟙 O) {hF : F ≫ p = p'} {h : ∀ a ∈ A, F ≫ a ≫ 𝟙 V ∈ A'}
    (h' : ∀ a ∈ A', F' ≫ a ∈ A) :
    IsEquivalence (mapsOverMap F (𝟙 V) hF (Category.id_comp q) h) := by
  have : Quasicategory (mapsOver p q A : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have : IsIso (mapsOverMap F (𝟙 V) hF (Category.id_comp q) h) := by
    refine ⟨mapsOverMap F' (𝟙 V) (by rw [← hF, reassoc_of% e']) (Category.id_comp q) fun a ha => by
      rw [Category.comp_id]
      exact h' a ha, ?_, ?_⟩
    · rw [← cancel_mono (mapsOver p q A).ι]
      change (mapsOver p q A).ι ≫ ihomMap (F' ≫ F) (𝟙 V ≫ 𝟙 V) = _
      rw [e', Category.comp_id, ihomMap_id]
      rfl
    · rw [← cancel_mono (mapsOver p' q A').ι]
      change (mapsOver p' q A').ι ≫ ihomMap (F ≫ F') (𝟙 V ≫ 𝟙 V) = _
      rw [e, Category.comp_id, ihomMap_id]
      rfl
  exact isEquivalence_of_isIso _

end InfinityCat
