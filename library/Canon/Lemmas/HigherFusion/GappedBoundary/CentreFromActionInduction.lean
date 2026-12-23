/-
An action with an induction exhibits the Drinfeld centre.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAssociativeAction
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromInduction
import Canon.Lemmas.HigherFusion.GappedBoundary.InductionFromAdjunction

/-!
# The centre from an action and an adjunction

A functor with universal morphisms is additive, and a monoidal additive functor is linear once it
preserves the scalars at the unit. So a unital associative action of a non-degenerate braided
fusion category `B` on a nonzero multifusion category `Φ` exhibits `B` as the centre of `Φ` when
it keeps the scalars of the unit and restricts at the unit to composition with a morphism `ε`
whose right adjoint gives the induction.

* `HigherFusion.additive_of_universal`: universal morphisms give additivity.
* `HigherFusion.linear_of_unit`: linearity from the scalars at the unit.
* `HigherFusion.isCentreOf_of_induction`: the criterion.
-/

universe w₁ w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace HigherFusion

/-- A functor to which every object has a universal morphism is additive. -/
theorem additive_of_universal {B : Type u} [Category.{v} B] [Preadditive B] [HasZeroObject B]
    [HasFiniteProducts B] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasZeroObject D]
    (U : B ⥤ D) (L : D → B) (η : ∀ Y, Y ⟶ U.obj (L Y))
    (hη : ∀ Y b, Function.Bijective fun f : L Y ⟶ b => η Y ≫ U.map f) : U.Additive := by
  have := (Adjunction.adjunctionOfEquivLeft (F_obj := L) (G := U)
    (fun Y b => Equiv.ofBijective _ (hη Y b)) (fun Y b b' g h => by simp)).isRightAdjoint
  exact U.additive_of_preserves_binary_products

/-- A monoidal additive functor that preserves the scalars at the unit is linear. -/
theorem linear_of_unit {k : Type w} [CommRing k] {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
    {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] (F : B ⥤ D) [F.Monoidal] [F.Additive]
    (h : ∀ z : k, F.map (z • 𝟙 (𝟙_ B)) = z • 𝟙 (F.obj (𝟙_ B))) : F.Linear k where
  map_smul {X Y} f z := by
    have e : z • f = (λ_ X).inv ≫ (z • 𝟙 (𝟙_ B)) ▷ X ≫ (λ_ X).hom ≫ f := by
      simp [MonoidalLinear.smul_whiskerRight]
    rw [e, F.map_comp, F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight, h]
    simp [MonoidalLinear.smul_whiskerRight]

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B] {Φ : FinTensorCat.{0, 0, 1} ℂ}
  {ι : Type w} [Fintype ι] (t t' : ι → Φ.carrier) [∀ i, ExactPairing (t' i) (t i)]
  [HasFiniteBiproducts Φ.carrier] [RigidCategory Φ.carrier]

/-- **The centre from an action.** The action at the unit is composition with `ε`, read in `Φ`,
and the data at the source of `ε` are those of the induction. -/
theorem isCentreOf_of_induction (hΦ : IsFusionCat Φ) (hB : HasTrivialMugerCenter B)
    (N : Φ.carrier × B ⥤ Φ.carrier) [N.Monoidal] (A : ActionAssociator N)
    (hN : ∀ z : ℂ, N.map (Prod.mkHom (𝟙 (𝟙_ Φ.carrier)) (z • 𝟙 (𝟙_ B))) =
      z • 𝟙 (N.obj (𝟙_ Φ.carrier, 𝟙_ B)))
    (ht : CenterInduction.IsSplitSemisimple ℂ t')
    {K : Type u₂} [Bicategory.{w₁, v₂} K] {o p : K} {ε : p ⟶ o} {r : o ⟶ p}
    (adj : Bicategory.Adjunction ε r) (Tq : (p ⟶ o) ⥤ Φ.carrier)
    (Te : (p ⟶ p) ⥤ (ι → Φ.carrier)) [Te.Full] [Te.Faithful] [Tq.IsEquivalence]
    (hTe : ∀ (i : ι) (x : Φ.carrier), ∃ a, Nonempty ((Te.obj a) i ≅ x) ∧
      ∀ j, j ≠ i → IsZero ((Te.obj a) j))
    (hε : Tq.obj ε ≅ 𝟙_ Φ.carrier)
    (act : ∀ h : p ⟶ o,
      (Bicategory.postcomposing p p o).obj h ⋙ Tq ≅ Te ⋙ (actionSum t).obj (Tq.obj h))
    (Bq : (o ⟶ o) ⥤ B) [Bq.IsEquivalence]
    (hU : Bq ⋙ ((Functor.const B).obj (𝟙_ Φ.carrier)).prod' (𝟭 B) ⋙ N ≅
      Bicategory.precomp o ε ⋙ Tq) :
    IsCentreOf B Φ := by
  have := hΦ.1
  obtain ⟨abB, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
  have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have : MonoidalLinear ℂ B := IsMultitensor.monoidalLinear
  let F := A.centre
  let _ : F.Monoidal := A.centreMonoidal
  let _ : F.Braided := A.centreBraided
  obtain ⟨L, η, hη, hind⟩ := exists_universal_induction t t' adj Tq Te hε act hTe
    (F ⋙ DrinfeldCenter.forget Φ.carrier) Bq hU
  have hadd : (F ⋙ DrinfeldCenter.forget Φ.carrier).Additive :=
    additive_of_universal _ L η hη
  have : F.Additive :=
    ⟨fun {X Y f g} => DrinfeldCenter.hom_ext (hadd.map_add (f := f) (g := g))⟩
  have : F.Linear ℂ := linear_of_unit F fun z => DrinfeldCenter.hom_ext (hN z)
  have hunit : 𝟙 (𝟙_ Φ.carrier) ≠ 0 := fun h => hΦ.2 ((IsZero.iff_id_eq_zero _).2 h)
  obtain ⟨hT, hE⟩ := isBraidedEquivalence_of_induction (k := ℂ) F t ht hunit hB L η hη hind
  exact ⟨F, A.centreBraided, hT, hE⟩

end HigherFusion
