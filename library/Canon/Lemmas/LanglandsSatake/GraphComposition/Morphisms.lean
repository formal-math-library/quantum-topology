/-
The morphisms with the images and the composites of graphs as values.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.Images
import Canon.Lemmas.LanglandsSatake.GraphComposition.LocalPoints

/-!
# Morphisms of images and composites of graphs

There is exactly one morphism taking a graph and a subspace to the image of the subspace, and
exactly one taking two composable graphs to their composite.

## Main results

* `LanglandsSatake.existsUnique_imageHom`, `LanglandsSatake.existsUnique_compHom`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

universe u

namespace LanglandsSatake

variable {K : Type u} [CommRing K] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]

omit [Fintype ι] in
/-- A map over the base does not change the structure map of a point. -/
theorem comp_left_comp_hom {X Y : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y) {T : Scheme.{u}}
    (x : T ⟶ X.left) : (x ≫ f.left) ≫ Y.hom = x ≫ X.hom :=
  (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (Over.w f))

/-- Two algebra structures with one structure map are equal. -/
theorem algebra_eq_of_specMap_eq {A : CommRingCat.{u}} {i j : Algebra K A}
    (h : Spec.map (CommRingCat.ofHom (@algebraMap K A _ _ i)) =
      Spec.map (CommRingCat.ofHom (@algebraMap K A _ _ j))) : i = j :=
  Algebra.algebra_ext _ _ fun r =>
    congrArg (fun f : CommRingCat.of K ⟶ A => f.hom r) (Spec.map_injective h)

/-- A point of a submodule determines its algebra structure. -/
theorem algebra_eq_of_isPointOf {A : CommRingCat.{u}} {i j : Algebra K A}
    {z : Spec A ⟶ (latticeFactor K ι).left} {N N' : Submodule A (ι → A)}
    (h : @IsPointOf K _ ι _ A _ i z N) (h' : @IsPointOf K _ ι _ A _ j z N') : i = j :=
  algebra_eq_of_specMap_eq ((@IsPointOf.comp_hom K _ ι _ A _ i z N h).symm.trans
    (@IsPointOf.comp_hom K _ ι _ A _ j z N' h'))

/-- Every point has an affine neighbourhood on which two maps to Grassmannians are points of
submodules. -/
theorem exists_nhd_isPointOf {X : Over (Spec (CommRingCat.of K))} (f : X ⟶ latticeFactor K ι)
    (f' : X ⟶ latticeFactor K κ) (y : X.left) :
    ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left), IsOpenImmersion x ∧ y ∈ Set.range x ∧
      ∃ (_ : Algebra K A) (N : Submodule A (ι → A)) (N' : Submodule A (κ → A)),
        IsPointOf (x ≫ f.left) N ∧ IsPointOf (x ≫ f'.left) N' := by
  obtain ⟨A, t, ht', hy⟩ : ∃ (A : CommRingCat.{u}) (t : Spec A ⟶ X.left),
      IsOpenImmersion t ∧ y ∈ Set.range t :=
    ⟨_, X.left.affineCover.f (X.left.affineCover.idx y), X.left.affineCover.map_prop _, X.left.affineCover.covers y⟩
  obtain ⟨p, hp⟩ := hy
  let alg : Algebra K A := (Spec.preimage (t ≫ X.hom)).hom.toAlgebra
  have ht : t ≫ X.hom = Spec.map (CommRingCat.ofHom (@algebraMap K A _ _ alg)) :=
    (Spec.map_preimage _).symm
  obtain ⟨g, hg, d, M, J, hJ, -, h⟩ :=
    exists_away_isPointOf (t ≫ f.left) ((comp_left_comp_hom f t).trans ht) p
  obtain ⟨g', hg', d', M', J', hJ', -, h'⟩ :=
    exists_away_isPointOf (t ≫ f'.left) ((comp_left_comp_hom f' t).trans ht) p
  obtain ⟨e, he, ⟨α⟩, ⟨β⟩⟩ := exists_away_mul p hg hg'
  obtain ⟨q, hq⟩ := exists_comap_eq p he
  let x : Spec (CommRingCat.of (Localization.Away e)) ⟶ X.left :=
    Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away e))) ≫ t
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away e)))) :=
    IsOpenImmersion.of_isLocalization e
  refine ⟨.of (Localization.Away e), x, inferInstance, ⟨q, ?_⟩, inferInstance, ?_⟩
  · show t (PrimeSpectrum.comap _ q) = y
    exact (congrArg t hq).trans hp
  let _ : Algebra (Localization.Away g) (Localization.Away e) := α.toRingHom.toAlgebra
  have : IsScalarTower K (Localization.Away g) (Localization.Away e) :=
    IsScalarTower.of_algebraMap_eq fun a => ((α.restrictScalars K).commutes a).symm
  let _ : Algebra (Localization.Away g') (Localization.Away e) := β.toRingHom.toAlgebra
  have : IsScalarTower K (Localization.Away g') (Localization.Away e) :=
    IsScalarTower.of_algebraMap_eq fun a => ((β.restrictScalars K).commutes a).symm
  refine ⟨extendSubmodule (Localization.Away e) (LinearMap.ker M.mulVecLin),
    extendSubmodule (Localization.Away e) (LinearMap.ker M'.mulVecLin), ?_, ?_⟩
  · have := h.map (Localization.Away e)
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp] at this
    convert this using 1
    refine (Category.assoc _ _ _).trans ?_
    congr 3
    exact RingHom.ext fun a => (α.commutes a).symm
  · have := h'.map (Localization.Away e)
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp] at this
    convert this using 1
    refine (Category.assoc _ _ _).trans ?_
    congr 3
    exact RingHom.ext fun a => (β.commutes a).symm

variable (K ι κ) in
/-- There is exactly one morphism sending a graph and a subspace to the image of the subspace. -/
theorem existsUnique_imageHom :
    ∃! f : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ latticeFactor K κ,
      ∀ (A : Type u) [CommRing A] [Algebra K A]
        (x : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ ⨯ latticeFactor K ι).left)
        (N : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)),
        IsPointOf (x ≫ (prod.fst ≫ graphFactorι K ι κ).left) N →
        IsPointOf (x ≫ (prod.snd : _ ⟶ latticeFactor K ι).left) V →
        IsPointOf (x ≫ f.left) (relationImage N V) := by
  let X := graphFactor K ι κ ⨯ latticeFactor K ι
  let R : ∀ A : CommRingCat.{u}, (Spec A ⟶ X.left) → (Spec A ⟶ (latticeFactor K κ).left) → Prop :=
    fun A x z => ∃ (_ : Algebra K A) (N : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)),
      IsPointOf (x ≫ (prod.fst ≫ graphFactorι K ι κ).left) N ∧
      IsPointOf (x ≫ (prod.snd : X ⟶ latticeFactor K ι).left) V ∧
      IsPointOf z (relationImage N V)
  have hfst : ∀ {T : Scheme.{u}} (x : T ⟶ X.left),
      (x ≫ (prod.fst : X ⟶ graphFactor K ι κ).left) ≫ (graphFactorι K ι κ).left =
        x ≫ (prod.fst ≫ graphFactorι K ι κ).left := fun x => Category.assoc _ _ _
  have natural : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) x z, R A x z →
      R B (Spec.map φ ≫ x) (Spec.map φ ≫ z) := by
    rintro A B φ x z ⟨i, N, V, hN, hV, hz⟩
    let _ : Algebra A B := φ.hom.toAlgebra
    let _ : Algebra K B := (φ.hom.comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨inferInstance, extendSubmodule B N, extendSubmodule B V, ?_, ?_, ?_⟩
    · rw [Category.assoc]
      exact hN.map B
    · rw [Category.assoc]
      exact hV.map B
    · rw [← extendSubmodule_relationImage_of_isPointOf ((hfst x).symm ▸ hN) hV B]
      exact hz.map B
  have unique : ∀ (A : CommRingCat.{u}) x z z', R A x z → R A x z' → z = z' := by
    rintro A x z z' ⟨i, N, V, hN, hV, hz⟩ ⟨j, N', V', hN', hV', hz'⟩
    obtain rfl : j = i := algebra_eq_of_isPointOf hN' hN
    rw [hN.submodule_unique hN', hV.submodule_unique hV'] at hz
    exact hz.unique hz'
  have loc : ∀ y : X.left, ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left),
      IsOpenImmersion x ∧ y ∈ Set.range x ∧ ∃ z, R A x z := by
    intro y
    obtain ⟨A, x, hx, hy, i, N, V, hN, hV⟩ :=
      exists_nhd_isPointOf (prod.fst ≫ graphFactorι K ι κ) (prod.snd : X ⟶ latticeFactor K ι) y
    obtain ⟨z, hz⟩ := exists_isPointOf_relationImage ((hfst x).symm ▸ hN) hV
    exact ⟨A, x, hx, hy, z, i, N, V, hN, hV, hz⟩
  obtain ⟨f, hf, huniq⟩ := existsUnique_hom_of_points R natural unique
    (fun A x z ⟨i, N, V, hN, hV, hz⟩ =>
      hz.comp_hom.trans (hN.comp_hom.symm.trans (comp_left_comp_hom _ x))) loc
  refine ⟨f, fun A _ _ x N V hN hV => ?_, fun g hg => huniq g ?_⟩
  · obtain ⟨z, hz⟩ := exists_isPointOf_relationImage ((hfst x).symm ▸ hN) hV
    rwa [hf (.of A) x z ⟨inferInstance, N, V, hN, hV, hz⟩]
  · rintro A x z ⟨i, N, V, hN, hV, hz⟩
    exact (hg A x N V hN hV).unique hz

variable (K ι κ ν) in
/-- There is exactly one morphism sending two composable graphs to their composite. -/
theorem existsUnique_compHom :
    ∃! f : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ graphFactor K ι ν,
      ∀ (A : Type u) [CommRing A] [Algebra K A]
        (x : Spec (CommRingCat.of A) ⟶ (graphFactor K κ ν ⨯ graphFactor K ι κ).left)
        (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A)),
        IsPointOf (x ≫ (prod.fst ≫ graphFactorι K κ ν).left) N' →
        IsPointOf (x ≫ (prod.snd ≫ graphFactorι K ι κ).left) N →
        IsPointOf (x ≫ (f ≫ graphFactorι K ι ν).left) (relationComp N' N) := by
  let X := graphFactor K κ ν ⨯ graphFactor K ι κ
  let R : ∀ A : CommRingCat.{u}, (Spec A ⟶ X.left) → (Spec A ⟶ (graphFactor K ι ν).left) → Prop :=
    fun A x z => ∃ (_ : Algebra K A) (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A)),
      IsPointOf (x ≫ (prod.fst ≫ graphFactorι K κ ν).left) N' ∧
      IsPointOf (x ≫ (prod.snd ≫ graphFactorι K ι κ).left) N ∧
      IsPointOf (z ≫ (graphFactorι K ι ν).left) (relationComp N' N)
  have hfst : ∀ {T : Scheme.{u}} (x : T ⟶ X.left),
      (x ≫ (prod.fst : X ⟶ graphFactor K κ ν).left) ≫ (graphFactorι K κ ν).left =
        x ≫ (prod.fst ≫ graphFactorι K κ ν).left := fun x => Category.assoc _ _ _
  have hsnd : ∀ {T : Scheme.{u}} (x : T ⟶ X.left),
      (x ≫ (prod.snd : X ⟶ graphFactor K ι κ).left) ≫ (graphFactorι K ι κ).left =
        x ≫ (prod.snd ≫ graphFactorι K ι κ).left := fun x => Category.assoc _ _ _
  have natural : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) x z, R A x z →
      R B (Spec.map φ ≫ x) (Spec.map φ ≫ z) := by
    rintro A B φ x z ⟨i, N', N, hN', hN, hz⟩
    let _ : Algebra A B := φ.hom.toAlgebra
    let _ : Algebra K B := (φ.hom.comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨inferInstance, extendSubmodule B N', extendSubmodule B N, ?_, ?_, ?_⟩
    · rw [Category.assoc]
      exact hN'.map B
    · rw [Category.assoc]
      exact hN.map B
    · rw [← extendSubmodule_relationComp_of_isPointOf ((hfst x).symm ▸ hN')
        ((hsnd x).symm ▸ hN) B, Category.assoc]
      exact hz.map B
  have unique : ∀ (A : CommRingCat.{u}) x z z', R A x z → R A x z' → z = z' := by
    rintro A x z z' ⟨i, N', N, hN', hN, hz⟩ ⟨j, N₁', N₁, hN₁', hN₁, hz'⟩
    obtain rfl : j = i := algebra_eq_of_isPointOf hN₁' hN'
    rw [hN'.submodule_unique hN₁', hN.submodule_unique hN₁] at hz
    have := isOpenImmersion_graphFactorι K ι ν
    exact (cancel_mono _).1 (hz.unique hz')
  have loc : ∀ y : X.left, ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left),
      IsOpenImmersion x ∧ y ∈ Set.range x ∧ ∃ z, R A x z := by
    intro y
    obtain ⟨A, x, hx, hy, i, N', N, hN', hN⟩ :=
      exists_nhd_isPointOf (prod.fst ≫ graphFactorι K κ ν) (prod.snd ≫ graphFactorι K ι κ) y
    obtain ⟨z, hz⟩ := exists_isPointOf_relationComp ((hfst x).symm ▸ hN') ((hsnd x).symm ▸ hN)
    exact ⟨A, x, hx, hy, z, i, N', N, hN', hN, hz⟩
  obtain ⟨f, hf, huniq⟩ := existsUnique_hom_of_points R natural unique
    (fun A x z ⟨i, N', N, hN', hN, hz⟩ =>
      ((comp_left_comp_hom (graphFactorι K ι ν) z).symm.trans hz.comp_hom).trans
        (hN'.comp_hom.symm.trans (comp_left_comp_hom _ x))) loc
  refine ⟨f, fun A _ _ x N' N hN' hN => ?_, fun g hg => huniq g ?_⟩
  · obtain ⟨z, hz⟩ := exists_isPointOf_relationComp ((hfst x).symm ▸ hN') ((hsnd x).symm ▸ hN)
    rw [Over.comp_left, ← Category.assoc, hf (.of A) x z ⟨inferInstance, N', N, hN', hN, hz⟩]
    exact hz
  · rintro A x z ⟨i, N', N, hN', hN, hz⟩
    have := isOpenImmersion_graphFactorι K ι ν
    refine (cancel_mono (graphFactorι K ι ν).left).1 ?_
    rw [Category.assoc]
    exact (hg A x N' N hN' hN).unique hz

end LanglandsSatake
