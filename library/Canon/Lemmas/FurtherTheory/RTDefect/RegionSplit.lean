/-
Splitting a region off a family.
-/
import Canon.DefectTQFT.RTDefect.RegionCategory
import Canon.Lemmas.DeligneProduct.LinearProductMap

/-!
# Splitting a region off the linear product of the categories of regions

For a region `i` outside a finite set `S`, the linear product of the categories of the regions in
`S` and `i` is the linear product of `C i` and the one of `S`.
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k]

section Modules

variable {J T : Type} (M : J → Type v) [∀ l, AddCommGroup (M l)] [∀ l, Module k (M l)]
  (e : Unit ⊕ T ≃ J)

variable (k) in
/-- One factor of a tensor product of a family, split off. -/
def splitTensor : (⨂[k] l, M l) ≃ₗ[k] M (e (.inl ())) ⊗[k] (⨂[k] l, M (e (.inr l))) :=
  ((reindex k M e.symm).trans (tmulEquivDep k fun x => M (e x)).symm).trans
    (TensorProduct.congr (subsingletonEquiv ()) (LinearEquiv.refl k _))

/-- A pure tensor splits into one member and the tensor of the others. -/
theorem splitTensor_tprod (f : ∀ l, M l) :
    splitTensor k M e (tprod k f) = f (e (.inl ())) ⊗ₜ tprod k fun l => f (e (.inr l)) := by
  rw [splitTensor, LinearEquiv.trans_apply, LinearEquiv.trans_apply, reindex_tprod]
  refine (congrArg _ (tmulEquivDep_symm_apply k (fun x => M (e x)) fun x => f (e x))).trans ?_
  rw [TensorProduct.congr_tmul, subsingletonEquiv_apply_tprod]
  rfl

end Modules

variable {ι : Type} [DecidableEq ι] {i : ι} {S : Finset ι}

/-- The place `i` of `S` and `i`. -/
abbrev newPlace (i : ι) (S : Finset ι) : ↥(insert i S) :=
  ⟨i, Finset.mem_insert_self i S⟩

/-- A place of `S` as a place of `S` and `i`. -/
abbrev oldPlace (i : ι) {S : Finset ι} (l : S) : ↥(insert i S) :=
  ⟨l, Finset.mem_insert_of_mem l.2⟩

/-- The places of `S` and `i` are `i` and those of `S`. -/
def insertPlaces (hi : i ∉ S) : Unit ⊕ S ≃ ↥(insert i S) :=
  .ofBijective (Sum.elim (fun _ => newPlace i S) (oldPlace i))
    ⟨Function.Injective.sumElim (fun _ _ _ => rfl)
      (fun _ _ h => Subtype.ext (Subtype.ext_iff.1 h :))
      fun _ l h => hi (Eq.mpr (congrArg (· ∈ S) (Subtype.ext_iff.1 h)) l.2), fun l =>
      (Finset.mem_insert.1 l.2).elim (fun h => ⟨.inl (), Subtype.ext h.symm⟩)
        fun h => ⟨.inr ⟨l, h⟩, rfl⟩⟩

section InsertModules

variable (M : ↥(insert i S) → Type v) [∀ l, AddCommGroup (M l)] [∀ l, Module k (M l)]

variable (k) in
/-- A tensor product over `S` and `i` is the one over `S` tensored with the factor at `i`. -/
def insertTensor (hi : i ∉ S) :
    (⨂[k] l, M l) ≃ₗ[k] M (newPlace i S) ⊗[k] (⨂[k] l : S, M (oldPlace i l)) :=
  splitTensor k M (insertPlaces hi)

/-- A pure tensor splits into its member at `i` and the tensor of the others. -/
theorem insertTensor_tprod (hi : i ∉ S) (f : ∀ l, M l) :
    insertTensor k M hi (tprod k f) = f (newPlace i S) ⊗ₜ tprod k fun l => f (oldPlace i l) :=
  splitTensor_tprod M (insertPlaces hi) f

end InsertModules

variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)]

/-- The object of the linear product over the regions of `S`. -/
abbrev restrict (p : FamilyProduct k fun l : ↥(insert i S) => C l) :
    FamilyProduct k fun l : S => C l :=
  .mk fun l => p.obj (oldPlace i l)

/-- A family over `S` and `i` as a pair of its member at `i` and a family over `S`. -/
abbrev splitObj (p : FamilyProduct k fun l : ↥(insert i S) => C l) :
    LinearProduct k (C i) (FamilyProduct k fun l : S => C l) :=
  (p.obj (newPlace i S), restrict p)

/-- The morphisms of families over `S` and `i` are the tensors of the morphisms at `i` and of those
over `S`. -/
def splitHom (hi : i ∉ S) (p q : FamilyProduct k fun l : ↥(insert i S) => C l) :
    (p ⟶ q) ≃ₗ[k] (splitObj p ⟶ splitObj q) :=
  insertTensor k (fun l => p.obj l ⟶ q.obj l) hi

/-- A family of morphisms splits into its member at `i` and the family of the others. -/
@[simp]
theorem splitHom_homMk (hi : i ∉ S) {p q : FamilyProduct k fun l : ↥(insert i S) => C l}
    (f : ∀ l, p.obj l ⟶ q.obj l) :
    splitHom hi p q (FamilyProduct.homMk f) =
      LinearProduct.homMk (p := splitObj p) (q := splitObj q) (f (newPlace i S))
        (FamilyProduct.homMk fun l => f (oldPlace i l)) :=
  insertTensor_tprod (fun l => p.obj l ⟶ q.obj l) hi f

variable (k C) in
/-- The functor that splits the member at `i` off a family. -/
def split (hi : i ∉ S) :
    FamilyProduct k (fun l : ↥(insert i S) => C l) ⥤
      LinearProduct k (C i) (FamilyProduct k fun l : S => C l) where
  obj := splitObj
  map {p q} s := splitHom hi p q s
  map_id p := splitHom_homMk hi fun l => 𝟙 (p.obj l)
  map_comp {p q r} s t := by
    induction s using FamilyProduct.hom_induction with
    | add s s' hs hs' => rw [Preadditive.add_comp, map_add, hs, hs', map_add, Preadditive.add_comp]
    | smul_homMk a f =>
      induction t using FamilyProduct.hom_induction with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, map_add, ht, ht', map_add, Preadditive.comp_add]
      | smul_homMk b g =>
        rw [Linear.smul_comp, Linear.comp_smul, FamilyProduct.homMk_comp_homMk, map_smul, map_smul,
          map_smul, map_smul, Linear.smul_comp, Linear.comp_smul, splitHom_homMk, splitHom_homMk,
          splitHom_homMk, LinearProduct.homMk_comp_homMk, FamilyProduct.homMk_comp_homMk]

instance split_additive (hi : i ∉ S) : (split k C hi).Additive where
  map_add {p q s t} := (splitHom hi p q).map_add s t

instance split_linear (hi : i ∉ S) : (split k C hi).Linear k where
  map_smul {p q} s a := (splitHom hi p q).map_smul a s

instance split_full (hi : i ∉ S) : (split k C hi).Full where
  map_surjective {p q} := (splitHom hi p q).surjective

instance split_faithful (hi : i ∉ S) : (split k C hi).Faithful where
  map_injective {p q} := (splitHom hi p q).injective

instance split_essSurj (hi : i ∉ S) : (split k C hi).EssSurj where
  mem_essImage := fun (X, q) => by
    let e := Equiv.piCongrLeft (fun l : ↥(insert i S) => C l) (insertPlaces hi)
    let p : FamilyProduct k fun l : ↥(insert i S) => C l := e fun
      | .inl _ => X
      | .inr l => q.obj l
    have h₁ : p.obj (newPlace i S) = X :=
      Equiv.piCongrLeft_apply_apply (fun l : ↥(insert i S) => C l) (insertPlaces hi) _ (.inl ())
    have h₂ : restrict p = q := funext fun l =>
      Equiv.piCongrLeft_apply_apply (fun l : ↥(insert i S) => C l) (insertPlaces hi) _ (.inr l)
    exact ⟨p, ⟨eqToIso (Prod.ext h₁ h₂)⟩⟩

section Monoidal

variable [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)]

/-- The tensor product of morphisms is split factor by factor. -/
theorem splitHom_tensorHom (hi : i ∉ S)
    {p q p' q' : FamilyProduct k fun l : ↥(insert i S) => C l} (s : p ⟶ q) (t : p' ⟶ q') :
    splitHom hi (p ⊗ p') (q ⊗ q') (FamilyProduct.tensorHomₗ _ _ _ _ s t) =
      LinearProduct.tensorHom (splitHom hi p q s) (splitHom hi p' q' t) := by
  induction s using FamilyProduct.hom_induction with
  | add s s' hs hs' =>
    rw [map_add, LinearMap.add_apply, map_add, hs, hs', map_add, LinearProduct.tensorHom_add_left]
  | smul_homMk a f =>
    induction t using FamilyProduct.hom_induction with
    | add t t' ht ht' =>
      rw [map_add, map_add, ht, ht', map_add, LinearProduct.tensorHom_add_right]
    | smul_homMk b g =>
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul,
        FamilyProduct.tensorHomₗ_homMk, splitHom_homMk, splitHom_homMk, splitHom_homMk]
      change _ = tensorHomₗ k (splitObj p) (splitObj q) (splitObj p') (splitObj q') (a • _) (b • _)
      rw [map_smul, map_smul, LinearMap.smul_apply]
      exact congrArg (fun x => b • a • LinearProduct.homMk (p := splitObj p ⊗ splitObj p')
        (q := splitObj q ⊗ splitObj q') _ x) (FamilyProduct.tensorHomₗ_homMk _ _).symm

/-- The functor that splits off a member is monoidal, with identities as structure morphisms. -/
instance splitMonoidal (hi : i ∉ S) : (split k C hi).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (LinearProduct k (C i) (FamilyProduct k fun l : S => C l)))
      μIso p q := Iso.refl (splitObj p ⊗ splitObj q)
      μIso_hom_natural_left {p q} s r := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (splitHom_tensorHom hi s (𝟙 r)).symm
        exact congrArg (LinearProduct.tensorHom _) ((split k C hi).map_id r).symm
      μIso_hom_natural_right {p q} r s := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (splitHom_tensorHom hi (𝟙 r) s).symm
        exact congrArg (LinearProduct.tensorHom · _) ((split k C hi).map_id r).symm
      associativity p q r := by
        refine (congrArg (fun x => _ ≫ _ ≫ x) (splitHom_homMk hi _)).trans ?_
        exact show 𝟙 (splitObj p ⊗ splitObj q) ▷ splitObj r ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
          (α_ _ _ _).hom ≫ splitObj p ◁ 𝟙 (splitObj q ⊗ splitObj r) ≫ 𝟙 _ by simp
      left_unitality p := by
        refine Eq.trans ?_ (congrArg (fun x => _ ≫ _ ≫ x) (splitHom_homMk hi _)).symm
        exact show (λ_ _).hom = 𝟙 (𝟙_ _) ▷ splitObj p ≫ 𝟙 _ ≫ (λ_ _).hom by simp
      right_unitality p := by
        refine Eq.trans ?_ (congrArg (fun x => _ ≫ _ ≫ x) (splitHom_homMk hi _)).symm
        exact show (ρ_ _).hom = splitObj p ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ _).hom by simp }

/-- The functor that splits off a member is braided. -/
instance splitBraided [∀ i, BraidedCategory (C i)] (hi : i ∉ S) : (split k C hi).Braided where
  braided _ _ := (Category.id_comp _).trans
    ((splitHom_homMk hi _).trans (Category.comp_id _).symm)

end Monoidal

/-- A twist is split factor by factor. -/
theorem split_map_twist (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) (hi : i ∉ S)
    (p : FamilyProduct k fun l : ↥(insert i S) => C l) :
    (split k C hi).map ((FamilyProduct.twist fun l : ↥(insert i S) => θ l).hom.app p) =
      LinearProduct.homMk (p := splitObj p) (q := splitObj p) ((θ i).hom.app (p.obj (newPlace i S)))
        ((FamilyProduct.twist fun l : S => θ l).hom.app (restrict p)) :=
  splitHom_homMk hi _

end FurtherTheory.RTDefect

end
