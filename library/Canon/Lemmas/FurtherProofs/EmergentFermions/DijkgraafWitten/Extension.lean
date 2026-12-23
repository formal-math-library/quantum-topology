import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.CoverImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.Homomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationComponents
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# Graded 2-vector spaces in presented fusion 2-categories

The monoidal homomorphism from twisted graded 2-vector spaces with one summand to the delooping of a
datum extends to all graded 2-vector spaces and to the fusion 2-categories that the datum presents.
If the homomorphism of the groups is injective up to the involution, then there are no 1-morphisms
between the images of objects in different degrees.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.exists_gradedTwoVect`
-/

universe w w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions

/-- A nonzero 1-morphism between the images of two covered objects is nonzero between some of the
objects that cover them. -/
theorem ObjectCover.exists_not_isZero {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)]
    (k : Type w) [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {ι : Type*} {R : ι → M}
    {X Y : M} (c : ObjectCover R X) (hc : ∑ i, c.part i = 𝟙 (𝟙 X)) (d : ObjectCover R Y)
    (hd : ∑ i, d.part i = 𝟙 (𝟙 Y)) (L : M ⥤ᵖ D) [∀ a b : M, (L.mapFunctor a b).Additive]
    {f : L.obj X ⟶ L.obj Y} (hf : ¬ IsZero f) :
    ∃ i j, ¬ IsZero ((L.map (c.point i) ≫ f) ≫ L.map (d.back j)) := by
  by_contra! h
  have hs {Z : M} (e : ObjectCover R Z) (he : ∑ i, e.part i = 𝟙 (𝟙 Z)) : e.Splits L := by
    have h₁ := congrArg (L.mapFunctor Z Z).map he
    rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h₁
    exact h₁
  refine hf ((IsZero.iff_id_eq_zero _).2 (c.hom_ext k (hs c hc) fun i => ?_))
  exact (d.map L).hom_ext_back k (d.sum_map_part (hs d hd)) fun j => (h i j).eq_of_src _ _

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [HasFiniteBiproducts M]
  {F : FermionLines M} {P : LineCrossing F} {d : FermionDatum} {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} [Group G] [Finite G] {a : (Fin 4 → G) → ℂˣ} (ha : IsNormalizedCocycle a)

open OneSummand

/-- **Twisted graded 2-vector spaces map to the fusion 2-categories that a datum presents.** -/
theorem FermionDatum.Presentation.exists_gradedTwoVect (hD : IsFusionTwoCategory ℂ MD)
    (p : d.Presentation P MD) (h₀ : ¬ IsZero (MonoidalCategory.tensorUnit M)) (s : G →* d.group)
    (hx : ∀ g h k : G, d.cochain.charge (s g) (s h) (s k) = 0)
    (hL : ∀ g h k l : G, d.scalar (s g) (s h) (s k) (s l) = a ![g, h, k, l])
    (hs : ∀ g h e, s h = d.involution.shift e (s g) → h = g) :
    ∃ L : MonoidalHomomorphism (GradedTwoVect.monoidal a ha) MD, L.toPseudofunctor.IsLinear ℂ ∧
      ∀ x y, (∃ f : L.obj x ⟶ L.obj y, ¬ IsZero f) → ∃ f : x ⟶ y, ¬ IsZero f := by
  have hG := GradedTwoVect.isFusionTwoCategory a ha
  have := hG.isLinear.toLocallyLinear
  have := hD.isLinear.toLocallyLinear
  let K := FurtherNotions.compHomomorphism (OneSummand.homomorphism P ha h₀ hx hL) p.homomorphism
  have hK : K.toPseudofunctor.LocallyLinear ℂ :=
    ⟨fun η θ => (congrArg p.functor.map₂ (copiesMap_add d.ne_one s η θ)).trans
        (p.locallyLinear.map₂_add _ _),
      fun r η => (congrArg p.functor.map₂ (copiesMap_smul d.ne_one s r η)).trans
        (p.locallyLinear.map₂_smul r _)⟩
  obtain ⟨L, hL, e⟩ := exists_homomorphism_of_simples hG hD (oneSummand a ha).inclusion
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ K hK OneSummand.exists_equivalence
  refine ⟨L, hL, fun x y ⟨f, hf⟩ => ?_⟩
  have := hL.additive
  obtain ⟨c₁, h₁⟩ := exists_cover_of_simple hG.isFiniteSemisimpleTwoCategory
    (OneSummand.exists_equivalence (ha := ha)) x
  obtain ⟨c₂, h₂⟩ := exists_cover_of_simple hG.isFiniteSemisimpleTwoCategory
    (OneSummand.exists_equivalence (ha := ha)) y
  obtain ⟨i, j, hij⟩ := c₁.exists_not_isZero ℂ h₁ c₂ h₂ L.toPseudofunctor hf
  -- the objects of the covers have a degree in common with `x` and `y`
  obtain ⟨v⟩ : Nonempty (GradedTwoVect.Hom.basis (c₁.point i)) := by
    by_contra h
    exact hij (isZero_comp_left ℂ (isZero_comp_left ℂ ((L.toPseudofunctor.mapFunctor _ _).map_isZero
      (GradedTwoVect.isZero_of_isEmpty (not_nonempty_iff.1 h))) _) _)
  obtain ⟨w⟩ : Nonempty (GradedTwoVect.Hom.basis (c₂.back j)) := by
    by_contra h
    exact hij (isZero_comp_right ℂ _ ((L.toPseudofunctor.mapFunctor _ _).map_isZero
      (GradedTwoVect.isZero_of_isEmpty (not_nonempty_iff.1 h))))
  -- and these degrees agree
  obtain ⟨e₁, he₁⟩ := e (c₁.obj i)
  obtain ⟨e₂, e₂', h₂, h₂'⟩ := e (c₂.obj j)
  have h : deg (c₂.obj j) = deg (c₁.obj i) := by
    let A : FermionDelooping F d.involution := point s _ F (c₁.obj i)
    let B : FermionDelooping F d.involution := point s _ F (c₂.obj j)
    let g : p.functor.obj A ⟶ p.functor.obj B :=
      (e₁ ≫ (L.map (c₁.point i) ≫ f) ≫ L.map (c₂.back j)) ≫ e₂'
    have := p.isEquivalence_mapFunctor A B
    obtain h | ⟨z, -, h⟩ := ((p.functor.mapFunctor A B).objPreimage g).isStep
    · have hg : IsZero g := ((p.functor.mapFunctor A B).map_isZero
        ((StepDelooping.isZero_iff _).2 h)).of_iso ((p.functor.mapFunctor A B).objObjPreimageIso
          g).symm
      exact absurd (isZero_of_isEquivalence_comp ℂ he₁ (isZero_of_comp_isEquivalence ℂ
        ⟨e₂, h₂'.map Iso.symm, h₂.map Iso.symm⟩ hg)) hij
    · exact hs _ _ z h
  have h' : y.deg (GradedTwoVect.Hom.src (c₂.back j) w) =
      x.deg (GradedTwoVect.Hom.tgt (c₁.point i) v) :=
    (GradedTwoVect.Hom.deg_tgt (c₂.back j) w).symm.trans ((deg_apply _ _).trans (h.trans
      ((deg_apply _ _).symm.trans (GradedTwoVect.Hom.deg_tgt (c₁.point i) v).symm)))
  exact ⟨GradedTwoVect.single ⟨(_, _), h'⟩, fun h => GradedTwoVect.single_id_ne_zero _
    ((IsZero.iff_id_eq_zero _).1 h)⟩

end FurtherProofs.EmergentFermions
