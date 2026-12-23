/-
The limit category of a tower in a unitary fusion category: the proofs' and the official version.
-/
import Canon.Lemmas.Links2.TensorPowerTower.DirectLimit
import Canon.Lemmas.TensorCat.FusionTower.Sector
import Mathlib.CategoryTheory.Conj

/-!
# The limit category of a tower

For an object `A` of a unitary fusion category `C` the proofs use a limit category `TowerLimit A`
with the objects of `C`, in which a morphism from `c` to `d` is the class of a morphism
`A^{⊗n} ⊗ c ⟶ A^{⊗n} ⊗ d`, and the algebra `towerAlg A` of the endomorphisms of its unit object.
Officially the limit category has sequences of objects, and the limit algebra consists of the
endomorphisms of the sequence of the powers of `A`.

* `functor`: the sequences `A^{⊗n} ⊗ c` are a full subcategory of the official limit category,
  which is that of the proofs, with the same adjoints (`functor_map_dagger`).
* `algEquiv`: the two limit algebras are isomorphic as star algebras; `algEquiv_homMk` says what the
  isomorphism does to an endomorphism of `A^{⊗n}`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Published2.TensorPowerTower

namespace Published2.Links.TensorPowerTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c d e : C}

/-- The two notations for the powers of an object. -/
def powIso (A : C) : ∀ n, towerObj A n ≅ BraidRep.tensorPow A n
  | 0 => .refl _
  | n + 1 => whiskerLeftIso A (powIso A n)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The isomorphism of the two notations is unitary. -/
theorem dagger_powIso_hom (A : C) : ∀ n, dagger (powIso A n).hom = (powIso A n).inv
  | 0 => dagger_id _
  | n + 1 => (IsUnitaryFusion.dagger_whiskerLeft A _).trans
      (congrArg (A ◁ ·) (dagger_powIso_hom A n))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The inverse of the isomorphism of the two notations is unitary. -/
theorem dagger_powIso_inv (A : C) (n : ℕ) : dagger (powIso A n).inv = (powIso A n).hom := by
  rw [← dagger_powIso_hom, dagger_dagger]

/-- The morphisms of level `n` are the morphisms `A^{⊗n} ⊗ c ⟶ A^{⊗n} ⊗ d`. -/
def conj (n : ℕ) :
    TowerHom A n c d ≃ₗ[ℂ] (BraidRep.tensorPow A n ⊗ c ⟶ BraidRep.tensorPow A n ⊗ d) :=
  Linear.homCongr ℂ (whiskerRightIso (powIso A n) c) (whiskerRightIso (powIso A n) d)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] in
/-- A morphism of level `n` changes by the isomorphism of the notations for the powers. -/
theorem conj_apply (n : ℕ) (f : TowerHom A n c d) :
    conj n f = ((powIso A n).inv ▷ c ≫ f) ≫ (powIso A n).hom ▷ d :=
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] in
/-- The change of notation respects composition. -/
theorem conj_comp (n : ℕ) (f : TowerHom A n c d) (g : TowerHom A n d e) :
    conj n (f ≫ g) = conj n f ≫ conj n g := by
  simp [conj_apply]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] in
/-- The change of notation respects identities. -/
theorem conj_id (n : ℕ) : conj n (𝟙 (towerObj A n ⊗ c)) = 𝟙 _ := by
  simp [conj_apply]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The change of notation respects adjoints. -/
theorem conj_dagger (n : ℕ) (f : TowerHom A n c d) : conj n (dagger f) = dagger (conj n f) := by
  simp [conj_apply, dagger_comp, IsUnitaryFusion.dagger_whiskerRight, dagger_powIso_hom,
    dagger_powIso_inv]

omit [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] in
/-- The next level: the tensor product with `A`. -/
theorem conj_towerAmp (n : ℕ) (f : TowerHom A n c d) :
    conj (n + 1) (towerAmp A n c d f) = (α_ A _ c).hom ≫ A ◁ conj n f ≫ (α_ A _ d).inv := by
  change ((A ◁ (powIso A n).inv) ▷ c ≫ ((α_ A (towerObj A n) c).hom ≫ A ◁ f ≫
    (α_ A (towerObj A n) d).inv)) ≫ (A ◁ (powIso A n).hom) ▷ d = _
  simp [conj_apply]

/-- The object of the official limit category that belongs to `c`: the sequence `A^{⊗n} ⊗ c`. -/
abbrev obj (A c : C) : Limit A :=
  (Limit.tensorRight c).obj (powers A)

/-- The structure isomorphisms of the sequence `A^{⊗n} ⊗ c` are the associators. -/
theorem iso_hom (n : ℕ) : ((obj A c).obj.iso n n.zero_le).hom = (α_ A _ c).inv := by
  refine (congrArg ((α_ A _ c).inv ≫ ·) (id_whiskerRight _ c)).trans (Category.comp_id _)

/-- The inverses of the structure isomorphisms of the sequence `A^{⊗n} ⊗ c`. -/
theorem iso_inv (n : ℕ) : ((obj A c).obj.iso n n.zero_le).inv = (α_ A _ c).hom := by
  refine (congrArg (· ≫ (α_ A _ c).hom) (id_whiskerRight _ c)).trans (Category.id_comp _)

/-- The sequence that a morphism of level `m` gives. -/
theorem spread_conj {m n : ℕ} (h : m ≤ n) (f : TowerHom A m c d) :
    Limit.spread (obj A c) (obj A d) m (conj m f) n = conj n (towerAmpLE A c d h f) := by
  induction h with
  | refl => exact (Limit.spread_self _ _ m _).trans (congrArg _ (towerAmpLE_refl ..)).symm
  | step h ih =>
    rw [towerAmpLE_succ A c d h, conj_towerAmp, ← ih]
    refine (Limit.spread_succ _ _ _ h (Nat.zero_le _) (Nat.zero_le _)).trans ?_
    rw [iso_hom, iso_inv]
    rfl

/-- The class of a morphism of level `n` in the official limit category. -/
def homLevel (n : ℕ) (f : TowerHom A n c d) : obj A c ⟶ obj A d :=
  Limit.ofLevel (obj A c) (obj A d) n (conj n f)

/-- A morphism and its tensor product with `A` have one class. -/
theorem homLevel_towerAmp (n : ℕ) (f : TowerHom A n c d) :
    homLevel (n + 1) (towerAmp A n c d f) = homLevel n f := by
  refine Eq.trans (congrArg (Limit.ofLevel (obj A c) (obj A d) (n + 1)) ?_)
    (Limit.ofLevel_succ (X := obj A c) (Y := obj A d) n.zero_le n.zero_le _)
  rw [iso_hom, iso_inv]
  exact conj_towerAmp n f

/-- A morphism and what it gives on a later level have one class. -/
theorem homLevel_towerAmpLE {m n : ℕ} (h : m ≤ n) (f : TowerHom A m c d) :
    homLevel n (towerAmpLE A c d h f) = homLevel m f := by
  induction h with
  | refl => rw [towerAmpLE_refl]
  | step h ih => rw [towerAmpLE_succ A c d h, homLevel_towerAmp, ih]

/-- The classes respect composition. -/
theorem homLevel_comp (n : ℕ) (f : TowerHom A n c d) (g : TowerHom A n d e) :
    homLevel n (f ≫ g) = homLevel n f ≫ homLevel n g :=
  (congrArg (Limit.ofLevel (obj A c) (obj A e) n) (conj_comp n f g)).trans
    (Limit.ofLevel_comp (X := obj A c) (Y := obj A d) (Z := obj A e) n.zero_le n.zero_le n.zero_le
      _ _)

variable (A) in
/-- **The limit categories agree**: the functor from the proofs' limit category to the official one
that sends `c` to the sequence `A^{⊗n} ⊗ c`. It is full and faithful. -/
noncomputable def functor : TowerLimit A ⥤ Limit A where
  obj p := obj A p.obj
  map {p q} := DirectLimit.lift (fun _ _ h => towerAmpLE A p.obj q.obj h) (fun n => homLevel n)
    fun _ _ h f => (homLevel_towerAmpLE h f).symm
  map_id p := (congrArg (Limit.ofLevel (obj A p.obj) (obj A p.obj) 0) (conj_id 0)).trans
    (Limit.ofLevel_id (X := obj A p.obj) le_rfl)
  map_comp f g := by
    obtain ⟨n, f, g, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f g
    rw [TowerLimit.homMk_comp_homMk]
    exact homLevel_comp n f g

/-- The functor sends classes to classes. -/
theorem functor_map_homMk {p q : TowerLimit A} (n : ℕ) (f : TowerHom A n p.obj q.obj) :
    (functor A).map (TowerLimit.homMk n f) = homLevel n f :=
  rfl

instance : (functor A).Full where
  map_surjective {p q} f := by
    obtain ⟨n, hn⟩ := Limit.exists_ofLevel f
    obtain ⟨g, rfl⟩ := hn n le_rfl
    exact ⟨TowerLimit.homMk n ((conj n).symm g), (functor_map_homMk n _).trans (congrArg
      (Limit.ofLevel (obj A p.obj) (obj A q.obj) n) ((conj n).apply_symm_apply g))⟩

instance : (functor A).Faithful where
  map_injective {p q} f g h := by
    obtain ⟨n, f, g, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f g
    obtain ⟨m, hm⟩ := (Limit.ofLevel_eq_iff (X := obj A p.obj) (Y := obj A q.obj)).1 h
    have h' := hm (max m n) (le_max_left m n)
    rw [spread_conj (le_max_right m n), spread_conj (le_max_right m n)] at h'
    exact (TowerLimit.homMk_eq_homMk_iff _ _).2 ⟨_, _, _, (conj _).injective h'⟩

/-- The classes respect sums. -/
theorem homLevel_add (n : ℕ) (f g : TowerHom A n c d) :
    homLevel n (f + g) = homLevel n f + homLevel n g :=
  (congrArg (Limit.ofLevel (obj A c) (obj A d) n) (map_add (conj n) f g)).trans
    (Limit.ofLevel_add (X := obj A c) (Y := obj A d) n.zero_le n.zero_le _ _)

/-- The classes respect multiples. -/
theorem homLevel_smul (n : ℕ) (r : ℂ) (f : TowerHom A n c d) :
    homLevel n (r • f) = r • homLevel n f :=
  (congrArg (Limit.ofLevel (obj A c) (obj A d) n) (map_smul (conj n) r f)).trans
    (Limit.ofLevel_smul (X := obj A c) (Y := obj A d) n.zero_le n.zero_le r _)

instance : (functor A).Additive where
  map_add {p q f g} := by
    obtain ⟨n, f, g, rfl, rfl⟩ := TowerLimit.exists_homMk₂ f g
    rw [← TowerLimit.homMk_add]
    exact homLevel_add n f g

instance : (functor A).Linear ℂ where
  map_smul {p q} f r := by
    obtain ⟨n, f, rfl⟩ := TowerLimit.exists_homMk f
    rw [← TowerLimit.homMk_smul]
    exact homLevel_smul n r f

/-- The adjoints in the two limit categories agree. -/
theorem functor_map_dagger {p q : TowerLimit A} (f : p ⟶ q) :
    (functor A).map (dagger f) = dagger ((functor A).map f) := by
  obtain ⟨n, f, rfl⟩ := TowerLimit.exists_homMk f
  rw [TowerLimit.dagger_homMk]
  exact (congrArg (Limit.ofLevel (obj A q.obj) (obj A p.obj) n) (conj_dagger n f)).trans
    (Limit.dagger_ofLevel (X := obj A p.obj) (Y := obj A q.obj) n.zero_le n.zero_le _).symm

variable (A) in
/-- The unitor between the powers of `A` and their tensor product with the unit object, as the class
of the unitor of `A^{⊗n}`. -/
def unitor (n : ℕ) : powers A ⟶ obj A (𝟙_ C) :=
  Limit.ofLevel (powers A) (obj A (𝟙_ C)) n (ρ_ (BraidRep.tensorPow A n)).inv

/-- The unitors of all powers have one class. -/
theorem unitor_eq (n : ℕ) : unitor A n = unitor A 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    refine Eq.trans (congrArg (Limit.ofLevel (powers A) (obj A (𝟙_ C)) (n + 1)) ?_)
      (Limit.ofLevel_succ (X := powers A) (Y := obj A (𝟙_ C)) n.zero_le n.zero_le _)
    rw [iso_hom]
    exact (rightUnitor_tensor_inv _ _).trans (Category.id_comp _).symm

/-- The adjoint of the unitor is its inverse on every level. -/
theorem dagger_unitor (n : ℕ) : dagger (unitor A n) =
    Limit.ofLevel (obj A (𝟙_ C)) (powers A) n (ρ_ (BraidRep.tensorPow A n)).hom :=
  (Limit.dagger_ofLevel (X := powers A) (Y := obj A (𝟙_ C)) n.zero_le n.zero_le _).trans
    (congrArg (Limit.ofLevel (obj A (𝟙_ C)) (powers A) n)
      (IsUnitaryFusion.dagger_rightUnitor_inv _))

variable (A) in
/-- The unitor between the powers of `A` and their tensor product with the unit object is a unitary
isomorphism. -/
noncomputable def unitorIso : powers A ≅ (functor A).obj ⟨𝟙_ C⟩ where
  hom := unitor A 0
  inv := dagger (unitor A 0)
  hom_inv_id := (congrArg (unitor A 0 ≫ ·) (dagger_unitor 0)).trans <|
    (Limit.ofLevel_comp (X := powers A) (Y := obj A (𝟙_ C)) (Z := powers A) le_rfl le_rfl le_rfl
      _ _).symm.trans <| (congrArg (Limit.ofLevel (powers A) (powers A) 0) (Iso.inv_hom_id _)).trans
        (Limit.ofLevel_id (X := powers A) le_rfl)
  inv_hom_id := (congrArg (· ≫ unitor A 0) (dagger_unitor 0)).trans <|
    (Limit.ofLevel_comp (X := obj A (𝟙_ C)) (Y := powers A) (Z := obj A (𝟙_ C)) le_rfl le_rfl le_rfl
      _ _).symm.trans <| (congrArg (Limit.ofLevel (obj A (𝟙_ C)) (obj A (𝟙_ C)) 0)
        (Iso.hom_inv_id _)).trans (Limit.ofLevel_id (X := obj A (𝟙_ C)) le_rfl)

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable (A) in
/-- **The limit algebras agree**: the endomorphisms of the unit object in the proofs' limit category
are the official limit algebra, with its involution. -/
noncomputable def algEquiv : towerAlg A ≃⋆ₐ[ℂ] LimitAlgebra A where
  __ := ((Functor.FullyFaithful.ofFullyFaithful (functor A)).mulEquivEnd ⟨𝟙_ C⟩).trans
    (unitorIso A).symm.conj
  map_add' x y := by
    refine (congrArg ((unitorIso A).hom ≫ · ≫ (unitorIso A).inv)
      ((functor A).map_add (f := x) (g := y))).trans ?_
    rw [Preadditive.add_comp, Preadditive.comp_add]
    rfl
  map_smul' r x := by
    refine (congrArg ((unitorIso A).hom ≫ · ≫ (unitorIso A).inv)
      ((functor A).map_smul r x)).trans ?_
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl
  map_star' x := by
    refine (congrArg ((unitorIso A).hom ≫ · ≫ (unitorIso A).inv)
      (functor_map_dagger x)).trans ?_
    change _ = dagger ((unitorIso A).hom ≫ (functor A).map x ≫ dagger (unitorIso A).hom)
    rw [dagger_comp, dagger_comp, dagger_dagger, Category.assoc]
    rfl

/-- The isomorphism of the limit algebras sends the class of an endomorphism `x` of `A^{⊗n} ⊗ 𝟙` to
the class of the endomorphism of `A^{⊗n}` that `x` is. -/
theorem algEquiv_homMk (n : ℕ) (x : TowerHom A n (𝟙_ C) (𝟙_ C)) :
    algEquiv A (TowerLimit.homMk (c := ⟨𝟙_ C⟩) (d := ⟨𝟙_ C⟩) n x) =
      LimitAlgebra.ofLevel n ((ρ_ _).inv ≫ conj n x ≫ (ρ_ _).hom) := by
  change unitor A 0 ≫ homLevel n x ≫ dagger (unitor A 0) = _
  rw [← unitor_eq n, dagger_unitor]
  refine (congrArg (unitor A n ≫ ·) (Limit.ofLevel_comp (X := obj A (𝟙_ C)) (Y := obj A (𝟙_ C))
    (Z := powers A) n.zero_le n.zero_le n.zero_le _ _).symm).trans ?_
  exact (Limit.ofLevel_comp (X := powers A) (Y := obj A (𝟙_ C))
    (Z := powers A) n.zero_le n.zero_le n.zero_le _ _).symm

end Published2.Links.TensorPowerTower
