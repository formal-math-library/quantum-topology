import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Transformations and adjunctions in the first variable of the bilinear domain

A family of maps of the first modules over the marked sets and the algebra gives a family of maps
of bilinear domains, compatibly with composition on either side and with maps of the parameters.
Hence an adjunction of first modules over those bases gives an adjunction of bilinear domains
over the sets with two marked points and the algebra.

## Main definitions

* `InfinityCat.bilinearDomain.mapFstFamily`: the family of maps of domains.
* `InfinityCat.bilinearDomain.mapFstAdjunction`: the adjunction of domains.

## Main results

* `InfinityCat.bilinearDomain.isOver_mapFstAdjunction`: it is over both bases.
* `InfinityCat.bilinearDomain.isOver_mapFstAdjunction_keepBoth`: it is over merging the two
  marked points, the base of the bilinear functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- An adjunction over a base is one over every further base. -/
theorem Adjunction.IsOver.comp_base {B B' : SSet.{u}} {C D : SSet.QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} {adj : Adjunction F G} {m : C.obj ⟶ B} {n : D.obj ⟶ B}
    (h : adj.IsOver m n) (g : B ⟶ B') : adj.IsOver (m ≫ g) (n ≫ g) := by
  obtain ⟨hF, hG, hu, hc, ⟨σ, hσ, hσf⟩, τ, hτ, hτf⟩ := h
  exact ⟨by rw [reassoc_of% hF], by rw [reassoc_of% hG], by rw [reassoc_of% hu],
    by rw [reassoc_of% hc], ⟨σ, by rw [reassoc_of% hσ], hσf⟩, τ, by rw [reassoc_of% hτ], hτf⟩

namespace bilinearDomain

variable {V N N' N'' M S S' : SSet.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V}
  {sN'' : N'' ⟶ NMarked.{u} Unit} {rN'' : N'' ⟶ V}

variable (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)

section Family

variable (h : N ⊗ S ⟶ N') (hs : h ≫ sN' = fst N S ≫ sN) (hr : h ≫ rN' = fst N S ≫ rN)

/-- The family of maps of domains given by a family of maps of the first modules. -/
noncomputable def mapFstFamily :
    modulePairs sN rN sM rM ⊗ S ⟶ modulePairs sN' rN' sM rM :=
  pair ((fstVar sN rN sM rM ▷ S) ≫ h) (fst _ _ ≫ sndVar sN rN sM rM)
    (fst _ _ ≫ toBase sN rN sM rM)
    (by rw [Category.assoc, hs, whiskerRight_fst_assoc, fstVar_comp, Category.assoc])
    (by rw [Category.assoc, sndVar_comp, Category.assoc])
    (by rw [Category.assoc, hr, whiskerRight_fst_assoc, Category.assoc, sndVar_comp_algebra,
      toAlgebra])

/-- The first variable of the family. -/
@[reassoc (attr := simp)]
theorem mapFstFamily_fstVar :
    mapFstFamily sM rM h hs hr ≫ fstVar sN' rN' sM rM = (fstVar sN rN sM rM ▷ S) ≫ h :=
  pair_fstVar

/-- The second variable of the family is constant. -/
@[reassoc (attr := simp)]
theorem mapFstFamily_sndVar :
    mapFstFamily sM rM h hs hr ≫ sndVar sN' rN' sM rM = fst _ _ ≫ sndVar sN rN sM rM :=
  pair_sndVar

/-- The set of the family is constant. -/
@[reassoc (attr := simp)]
theorem mapFstFamily_toBase :
    mapFstFamily sM rM h hs hr ≫ toBase sN' rN' sM rM = fst _ _ ≫ toBase sN rN sM rM :=
  pair_toBase

/-- The image in the algebra of the family is constant. -/
@[reassoc (attr := simp)]
theorem mapFstFamily_toAlgebra :
    mapFstFamily sM rM h hs hr ≫ toAlgebra sN' rN' sM rM = fst _ _ ≫ toAlgebra sN rN sM rM := by
  rw [toAlgebra, mapFstFamily_fstVar_assoc, hr, whiskerRight_fst_assoc, toAlgebra]

/-- The member of the family at a parameter is the map of the member there. -/
theorem lift_const_mapFstFamily (v : S _⦋0⦌) :
    lift (𝟙 _) (SSet.const v) ≫ mapFstFamily sM rM h hs hr =
      mapFst sM rM (lift (𝟙 N) (SSet.const v) ≫ h)
        (by rw [Category.assoc, hs, lift_fst_assoc, Category.id_comp])
        (by rw [Category.assoc, hr, lift_fst_assoc, Category.id_comp]) := by
  refine hom_ext ?_ (by simp) (by simp)
  rw [Category.assoc, mapFstFamily_fstVar, mapFst_fstVar, lift_whiskerRight_assoc,
    comp_lift_assoc, Category.id_comp, Category.comp_id, comp_const]

/-- A map of parameters gives the restricted family. -/
theorem whiskerLeft_mapFstFamily (g : S' ⟶ S) :
    (modulePairs sN rN sM rM ◁ g) ≫ mapFstFamily sM rM h hs hr =
      mapFstFamily sM rM ((N ◁ g) ≫ h) (by rw [Category.assoc, hs, whiskerLeft_fst_assoc])
        (by rw [Category.assoc, hr, whiskerLeft_fst_assoc]) := by
  refine hom_ext ?_ (by simp) (by simp)
  rw [Category.assoc, mapFstFamily_fstVar, mapFstFamily_fstVar, whisker_exchange_assoc]

/-- The family after a map of the first modules. -/
theorem mapFstFamily_mapFst (G : N' ⟶ N'') (hs' : G ≫ sN'' = sN') (hr' : G ≫ rN'' = rN') :
    mapFstFamily sM rM h hs hr ≫ mapFst sM rM G hs' hr' =
      mapFstFamily sM rM (h ≫ G) (by rw [Category.assoc, hs', hs])
        (by rw [Category.assoc, hr', hr]) :=
  hom_ext (by simp) (by simp) (by simp)

/-- A map of the first modules before the family. -/
theorem whiskerRight_mapFstFamily (F : N'' ⟶ N) (hs' : F ≫ sN = sN'') (hr' : F ≫ rN = rN'') :
    (mapFst sM rM F hs' hr' ▷ S) ≫ mapFstFamily sM rM h hs hr =
      mapFstFamily sM rM ((F ▷ S) ≫ h)
        (by rw [Category.assoc, hs, whiskerRight_fst_assoc, hs'])
        (by rw [Category.assoc, hr, whiskerRight_fst_assoc, hr']) := by
  refine hom_ext ?_ (by simp) (by simp)
  rw [Category.assoc, mapFstFamily_fstVar, mapFstFamily_fstVar, ← comp_whiskerRight_assoc,
    mapFst_fstVar, comp_whiskerRight_assoc]

/-- The constant family. -/
theorem mapFstFamily_fst (F : N ⟶ N') (hs' : F ≫ sN' = sN) (hr' : F ≫ rN' = rN) :
    mapFstFamily (S := S) sM rM (fst N S ≫ F) (by rw [Category.assoc, hs'])
        (by rw [Category.assoc, hr']) =
      fst _ _ ≫ mapFst sM rM F hs' hr' :=
  hom_ext (by simp) (by simp) (by simp)

end Family

/-- The two components of an equation of maps into a product of bases. -/
theorem components_of_comp_lift {Z : SSet.{u}} {φ : Z ⟶ N'} {a : Z ⟶ N}
    (e : φ ≫ lift sN' rN' = a ≫ lift sN rN) : φ ≫ sN' = a ≫ sN ∧ φ ≫ rN' = a ≫ rN :=
  ⟨by simpa using congrArg (· ≫ fst _ _) e, by simpa using congrArg (· ≫ snd _ _) e⟩

/-- The components of a map over a product of bases. -/
theorem components_of_over {φ : N ⟶ N'} (e : φ ≫ lift sN' rN' = lift sN rN) :
    φ ≫ sN' = sN ∧ φ ≫ rN' = rN :=
  ⟨by simpa using congrArg (· ≫ fst _ _) e, by simpa using congrArg (· ≫ snd _ _) e⟩

section Adjunction

variable {A B : SSet.QCat.{u}} {F : A ⟶ B} {G : B ⟶ A}
  {sA : A.obj ⟶ NMarked.{u} Unit} {rA : A.obj ⟶ V} {sB : B.obj ⟶ NMarked.{u} Unit}
  {rB : B.obj ⟶ V} {adj : Adjunction F G} (hadj : adj.IsOver (lift sA rA) (lift sB rB))
  [hA : Quasicategory (modulePairs sA rA sM rM)]
  [hB : Quasicategory (modulePairs sB rB sM rM)]

/-- The domain as an infinity-category. -/
noncomputable abbrev qcat (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
    [hN : Quasicategory (modulePairs sN rN sM rM)] : SSet.QCat.{u} :=
  ⟨modulePairs sN rN sM rM, hN⟩

/-- The adjunction of bilinear domains given by one of first modules over the marked sets and the
algebra. -/
noncomputable def mapFstAdjunction :
    Adjunction (C := qcat sM rM sA rA) (D := qcat sM rM sB rB)
      (ObjectProperty.homMk
        (mapFst sM rM F.hom (components_of_over hadj.1).1 (components_of_over hadj.1).2))
      (ObjectProperty.homMk
        (mapFst sM rM G.hom (components_of_over hadj.2.1).1 (components_of_over hadj.2.1).2)) where
  unit := mapFstFamily sM rM adj.unit (components_of_comp_lift hadj.2.2.1).1
    (components_of_comp_lift hadj.2.2.1).2
  counit := mapFstFamily sM rM adj.counit (components_of_comp_lift hadj.2.2.2.1).1
    (components_of_comp_lift hadj.2.2.2.1).2
  ι₀_unit := by
    refine (lift_const_mapFstFamily sM rM _ _ _ _).trans (Eq.trans ?_ (mapFst_id (sM := sM)
      (rM := rM) (sN := sA) (rN := rA)))
    congr 1
    exact adj.ι₀_unit
  ι₁_unit := by
    refine (lift_const_mapFstFamily sM rM _ _ _ _).trans (Eq.trans ?_ (mapFst_comp sM rM _
      (components_of_over hadj.1).1 (components_of_over hadj.1).2 _
      (components_of_over hadj.2.1).1 (components_of_over hadj.2.1).2))
    congr 1
    exact adj.ι₁_unit
  ι₀_counit := by
    refine (lift_const_mapFstFamily sM rM _ _ _ _).trans (Eq.trans ?_ (mapFst_comp sM rM _
      (components_of_over hadj.2.1).1 (components_of_over hadj.2.1).2 _
      (components_of_over hadj.1).1 (components_of_over hadj.1).2))
    congr 1
    exact adj.ι₀_counit
  ι₁_counit := by
    refine (lift_const_mapFstFamily sM rM _ _ _ _).trans (Eq.trans ?_ (mapFst_id (sM := sM)
      (rM := rM) (sN := sB) (rN := rB)))
    congr 1
    exact adj.ι₁_counit
  left_triangle := by
    obtain ⟨σ, hσ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.1
    refine ⟨mapFstFamily sM rM σ (components_of_comp_lift hσ).1 (components_of_comp_lift hσ).2,
      ?_, ?_, ?_⟩
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, mapFstFamily_mapFst, h₂]
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, whiskerRight_mapFstFamily, h₀]
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, h₁]
      exact mapFstFamily_fst sM rM _ _ _
  right_triangle := by
    obtain ⟨τ, hτ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.2
    refine ⟨mapFstFamily sM rM τ (components_of_comp_lift hτ).1 (components_of_comp_lift hτ).2,
      ?_, ?_, ?_⟩
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, whiskerRight_mapFstFamily, h₂]
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, mapFstFamily_mapFst, h₀]
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, h₁]
      exact mapFstFamily_fst sM rM _ _ _

/-- **The adjunction of domains is over the sets with two marked points and the algebra.** -/
theorem isOver_mapFstAdjunction :
    (mapFstAdjunction sM rM hadj).IsOver
      (lift (toBase sA rA sM rM) (toAlgebra sA rA sM rM))
      (lift (toBase sB rB sM rM) (toAlgebra sB rB sM rM)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [comp_lift]
  · simp [comp_lift]
  · simp [mapFstAdjunction, comp_lift]
  · simp [mapFstAdjunction, comp_lift]
  · obtain ⟨σ, hσ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.1
    refine ⟨mapFstFamily sM rM σ (components_of_comp_lift hσ).1 (components_of_comp_lift hσ).2,
      by simp [comp_lift], ?_, ?_, ?_⟩
    · simp only [mapFstAdjunction, ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily,
        mapFstFamily_mapFst, h₂]
    · simp only [mapFstAdjunction, ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily,
        whiskerRight_mapFstFamily, h₀]
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, h₁]
      exact mapFstFamily_fst sM rM _ _ _
  · obtain ⟨τ, hτ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.2
    refine ⟨mapFstFamily sM rM τ (components_of_comp_lift hτ).1 (components_of_comp_lift hτ).2,
      by simp [comp_lift], ?_, ?_, ?_⟩
    · simp only [mapFstAdjunction, ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily,
        whiskerRight_mapFstFamily, h₂]
    · simp only [mapFstAdjunction, ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily,
        mapFstFamily_mapFst, h₀]
    · simp only [ObjectProperty.homMk_hom, whiskerLeft_mapFstFamily, h₁]
      exact mapFstFamily_fst sM rM _ _ _

/-- The adjunction of domains is over merging the two marked points and over the algebra. -/
theorem isOver_mapFstAdjunction_keepBoth :
    (mapFstAdjunction sM rM hadj).IsOver
      (lift (toBase sA rA sM rM ≫ NMarked.relabel NMarked.keepBoth) (toAlgebra sA rA sM rM))
      (lift (toBase sB rB sM rM ≫ NMarked.relabel NMarked.keepBoth) (toAlgebra sB rB sM rM)) := by
  have h := (isOver_mapFstAdjunction sM rM hadj).comp_base
    ((NMarked.relabel NMarked.keepBoth) ▷ V)
  simpa only [lift_whiskerRight] using h

end Adjunction

end bilinearDomain

end InfinityCat
