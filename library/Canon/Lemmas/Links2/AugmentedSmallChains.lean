import Canon.Lemmas.Links2.AugmentedComplex
import Canon.Lemmas.Links2.SmallChains
import Canon.Lemmas.SingularHomology.Reduced

/-!
# Augmented small chains

For two subsets `A` and `B` of a space `X`, the singular chains of `X` that are sums of a chain in
`A` and a chain in `B` form the complex `TopCat.smallChainComplexPair R X A B`.  This file extends
it by the augmentation `C₀(A + B) → R`.

* `Published2.SmallChains.augmented`: the augmented complex.
* `Published2.SmallChains.augmentedShortComplex`: the sequence
  `0 → C̃(A ∩ B) → C̃(A) ⊕ C̃(B) → C̃(A + B) → 0` of augmented complexes, which is exact by
  `Published2.SmallChains.augmentedShortComplex_shortExact`.
* `Published2.SmallChains.augmentedHomotopyEquiv`: if the interiors of `A` and `B` cover `X`, the
  inclusion in the augmented singular chain complex of `X` is a homotopy equivalence.
-/

universe u

open CategoryTheory Limits Simplicial Opposite Set SingularHomology

namespace Published2.SmallChains

variable (R : Type u) [CommRing R] {X : TopCat.{u}} (A B : Set X)

/-- The inclusion of the chains of `A` in the chains of `X`, through the sums of a chain in `A` and
a chain in `B`. -/
theorem inl_comp_ι :
    TopCat.smallChainComplexPairInl R X A B ≫ TopCat.smallChainComplexι R X ![A, B] =
      (TopCat.singularChainComplex R).map (subspaceι A) := by
  simp only [TopCat.smallChainComplexPairInl, TopCat.smallChainComplexι, SSet.chainComplexMap,
    ← Functor.map_comp]
  rfl

/-- The inclusion of the chains of `B` in the chains of `X`, through the sums of a chain in `A` and
a chain in `B`. -/
theorem inr_comp_ι :
    TopCat.smallChainComplexPairInr R X A B ≫ TopCat.smallChainComplexι R X ![A, B] =
      (TopCat.singularChainComplex R).map (subspaceι B) := by
  simp only [TopCat.smallChainComplexPairInr, TopCat.smallChainComplexι, SSet.chainComplexMap,
    ← Functor.map_comp]
  rfl

/-- A continuous map respects the augmentations of the singular chain complexes. -/
theorem map_augmentation {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    ((TopCat.singularChainComplex R).map f).f 0 ≫ TopCat.singularAugmentation R Z =
      TopCat.singularAugmentation R Y :=
  ((TopCat.augmentedSingularChainMap (R := R) f).comm 1 0).trans (Category.comp_id _)

/-- The augmentation of the chains that are sums of a chain in `A` and a chain in `B`. -/
noncomputable def augmentation : (TopCat.smallChainComplexPair R X A B).X 0 ⟶ ModuleCat.of R R :=
  (TopCat.smallChainComplexι R X ![A, B]).f 0 ≫ TopCat.singularAugmentation R X

/-- The augmentation of a boundary is zero. -/
theorem d_augmentation :
    (TopCat.smallChainComplexPair R X A B).d 1 0 ≫ augmentation R A B = 0 := by
  rw [augmentation, ← Category.assoc, ← (TopCat.smallChainComplexι R X ![A, B]).comm 1 0,
    Category.assoc]
  exact (congrArg (_ ≫ ·) ((TopCat.augmentedSingularChainComplex R X).d_comp_d 2 1 0)).trans
    comp_zero

/-- The inclusion of the chains of `A` respects the augmentations. -/
theorem inl_augmentation : (TopCat.smallChainComplexPairInl R X A B).f 0 ≫ augmentation R A B =
    TopCat.singularAugmentation R (TopCat.of A) := by
  rw [augmentation, ← Category.assoc, ← HomologicalComplex.comp_f, inl_comp_ι]
  exact map_augmentation R (subspaceι A)

/-- The inclusion of the chains of `B` respects the augmentations. -/
theorem inr_augmentation : (TopCat.smallChainComplexPairInr R X A B).f 0 ≫ augmentation R A B =
    TopCat.singularAugmentation R (TopCat.of B) := by
  rw [augmentation, ← Category.assoc, ← HomologicalComplex.comp_f, inr_comp_ι]
  exact map_augmentation R (subspaceι B)

/-- The augmented complex of the chains that are sums of a chain in `A` and a chain in `B`. -/
noncomputable def augmented : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.augment (TopCat.smallChainComplexPair R X A B) (augmentation R A B)
    (d_augmentation R A B)

/-- The inclusion of the augmented complex of `A`. -/
noncomputable def augmentedInl :
    TopCat.augmentedSingularChainComplex R (TopCat.of A) ⟶ augmented R A B :=
  AugmentedComplex.map _ (d_augmentation R A B) (TopCat.smallChainComplexPairInl R X A B)
    (inl_augmentation R A B)

/-- The inclusion of the augmented complex of `B`. -/
noncomputable def augmentedInr :
    TopCat.augmentedSingularChainComplex R (TopCat.of B) ⟶ augmented R A B :=
  AugmentedComplex.map _ (d_augmentation R A B) (TopCat.smallChainComplexPairInr R X A B)
    (inr_augmentation R A B)

/-- The composite `C̃(A ∩ B) → C̃(A) ⊕ C̃(B) → C̃(A + B)` is zero. -/
theorem augmented_lift_desc : biprod.lift
      (TopCat.augmentedSingularChainMap (R := R)
        (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
      (-TopCat.augmentedSingularChainMap (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B))) ≫
    biprod.desc (augmentedInl R A B) (augmentedInr R A B) = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero]
  ext n : 1
  cases n with
  | zero => rfl
  | succ n =>
    let C := (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
    exact congrArg (fun φ => φ.f n) ((C.map_comp _ _).symm.trans
      ((congrArg C.map (isUnionSquare A B).comm).trans (C.map_comp _ _)))

/-- In each degree the square of augmented complexes is split. -/
noncomputable def augmentedSplitting (n : ℕ) : SplitSquare.Splitting
    (TopCat.augmentedSingularChainMap (R := R) (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A)))
    (TopCat.augmentedSingularChainMap (R := R) (subspaceInclusion (inter_subset_right : A ∩ B ⊆ B)))
    (augmentedInl R A B) (augmentedInr R A B) n :=
  match n with
  | 0 =>
    { ρ := 𝟙 (ModuleCat.of R R)
      σ := 𝟙 (ModuleCat.of R R)
      τ := 0
      b_ρ := Category.id_comp _
      d_σ := rfl
      c_σ := Category.id_comp _
      c_τ := comp_zero
      d_τ := comp_zero.trans (sub_eq_zero.2 (Category.id_comp (𝟙 (ModuleCat.of R R))).symm).symm
      total := (congrArg₂ (· + ·) (Category.id_comp _) zero_comp).trans (add_zero _) }
  | n + 1 =>
    { ρ := (splitting A B R n).ρ
      σ := (splitting A B R n).σ
      τ := (splitting A B R n).τ
      b_ρ := (splitting A B R n).b_ρ
      d_σ := (splitting A B R n).d_σ
      c_σ := (splitting A B R n).c_σ
      c_τ := (splitting A B R n).c_τ
      d_τ := (splitting A B R n).d_τ
      total := (splitting A B R n).total }

/-- The sequence `0 → C̃(A ∩ B) → C̃(A) ⊕ C̃(B) → C̃(A + B) → 0` of augmented complexes.  The first
map sends `x` to `(x, -x)`, and the second one sends `(x, y)` to `x + y`. -/
noncomputable def augmentedShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk _ _ (augmented_lift_desc R A B)

/-- The sequence `0 → C̃(A ∩ B) → C̃(A) ⊕ C̃(B) → C̃(A + B) → 0` is exact. -/
theorem augmentedShortComplex_shortExact : (augmentedShortComplex R A B).ShortExact :=
  SplitSquare.shortExact _ (augmentedSplitting R A B)

/-- If the interiors of `A` and `B` cover the space, the augmented complex of the sums of a chain in
`A` and a chain in `B` is homotopy equivalent to that of all chains, by the inclusion. -/
noncomputable def augmentedHomotopyEquiv (h : interior A ∪ interior B = univ) :
    HomotopyEquiv (augmented R A B) (TopCat.augmentedSingularChainComplex R X) :=
  AugmentedComplex.homotopyEquiv _ _ (homotopyEquiv R X ![A, B] (iUnion_interior_pair A B h)) rfl

/-- The inclusion of the augmented complex of `A` in that of the space, through the sums of a chain
in `A` and a chain in `B`. -/
theorem augmentedInl_comp (h : interior A ∪ interior B = univ) :
    augmentedInl R A B ≫ (augmentedHomotopyEquiv R A B h).hom =
      TopCat.augmentedSingularChainMap (subspaceι A) := by
  ext n : 1
  cases n with
  | zero => exact Category.comp_id _
  | succ n => exact congrArg (fun φ => φ.f n) (inl_comp_ι R A B)

/-- The inclusion of the augmented complex of `B` in that of the space, through the sums of a chain
in `A` and a chain in `B`. -/
theorem augmentedInr_comp (h : interior A ∪ interior B = univ) :
    augmentedInr R A B ≫ (augmentedHomotopyEquiv R A B h).hom =
      TopCat.augmentedSingularChainMap (subspaceι B) := by
  ext n : 1
  cases n with
  | zero => exact Category.comp_id _
  | succ n => exact congrArg (fun φ => φ.f n) (inr_comp_ι R A B)

end Published2.SmallChains
