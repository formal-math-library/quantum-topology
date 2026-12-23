/-
The sector of an object of a unitary fusion category: the proofs' and the official version.
-/
import Canon.Lemmas.Links2.Proofs.TensorPowerTower.Limit
import Canon.Published2.TensorPowerTower.Sector

/-!
# The sector of an object

The proofs represent the sector of an object `c` of a unitary fusion category by the homomorphism
that a frame of `c` over the unit object in their limit category gives. The official homomorphism
uses a frame of the sequence `A^{⊗n} ⊗ c` over the powers `A^{⊗n}`. The frames correspond
(`homEquiv`, `isFrame_iff`), and the homomorphisms agree (`frameHom_eq`).
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Published2.TensorPowerTower

namespace Published2.Links.TensorPowerTower

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c : C}

/-- The morphisms from the unit object to `c` in the proofs' limit category are those from the
powers of `A` to their tensor product with `c`. -/
noncomputable def homEquiv :
    ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) ≃ (powers A ⟶ (Limit.tensorRight c).obj (powers A)) :=
  (Functor.FullyFaithful.ofFullyFaithful (functor A)).homEquiv.trans
    (unitorIso A).symm.homFromEquiv

/-- The adjoint of the corresponding morphism. -/
theorem dagger_homEquiv (f : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩) :
    dagger (homEquiv f) = (functor A).map (dagger f) ≫ (unitorIso A).inv :=
  (dagger_comp _ _).trans (congrArg (· ≫ _) (functor_map_dagger f).symm)

/-- **The frames agree**: a family of morphisms from the unit object to `c` is a frame in the
proofs' limit category if and only if the corresponding family of morphisms from the powers of `A`
is one in the official limit category. -/
theorem isFrame_iff {ι : Type*} [Fintype ι] (f : ι → ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩)) :
    Published2.DaggerFrame.IsFrame (homEquiv ∘ f) ↔ Published2.DaggerFrame.IsFrame f := by
  have h : ∑ i, dagger (homEquiv (f i)) ≫ homEquiv (f i) =
      (functor A).map (∑ i, dagger (f i) ≫ f i) := by
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dagger_homEquiv, Functor.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))
  exact (h.congr_left.trans ((functor A).map_id _).symm.congr_right).trans
    (functor A).map_injective.eq_iff

/-- The endomorphism `x ⊗ 1_c` of `c` in the two limit categories. -/
theorem functor_map_unitWhiskerHom (x : towerAlg A) :
    (functor A).map (TowerLimit.unitWhiskerHom c x) =
      (Limit.tensorRight c).map (algEquiv A x) := by
  obtain ⟨n, x, rfl⟩ := TowerLimit.exists_homMk x
  rw [TowerLimit.unitWhiskerHom_def, TowerLimit.whiskerRight_homMk, TowerLimit.ofHom_eq_homMk _ n,
    TowerLimit.ofHom_eq_homMk _ n, TowerLimit.homMk_comp_homMk, TowerLimit.homMk_comp_homMk,
    algEquiv_homMk]
  refine Eq.trans (congrArg (Limit.ofLevel (obj A c) (obj A c) n) ?_)
    (Limit.tensorRight_map_ofLevel (X := powers A) (Y := powers A) n.zero_le n.zero_le _ c).symm
  rw [conj_apply, conj_apply]
  monoidal

/-- **The homomorphisms agree**: the official homomorphism, for the corresponding frame, takes the
corresponding element of the limit algebra to the matrix with the corresponding entries. -/
theorem frameHom_eq (F : TowerFrame A c) (x : towerAlg A) :
    frameHom (homEquiv ∘ F.f) ((isFrame_iff F.f).2 F.sum_dagger_comp) (algEquiv A x) =
      (F.sector x).map (algEquiv A) := by
  ext a b
  change homEquiv (F.f b) ≫ (Limit.tensorRight c).map (algEquiv A x) ≫ dagger (homEquiv (F.f a)) =
    (unitorIso A).hom ≫ (functor A).map (F.f b ≫ TowerLimit.unitWhiskerHom c x ≫ dagger (F.f a)) ≫
      (unitorIso A).inv
  rw [← functor_map_unitWhiskerHom, dagger_homEquiv, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  exact Category.assoc _ _ _

end Published2.Links.TensorPowerTower
