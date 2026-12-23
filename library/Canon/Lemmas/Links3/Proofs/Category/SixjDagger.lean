import Canon.Lemmas.Links3.Proofs.Category.SixjBraiding
import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Unitary
import Canon.Published3.FusionCategory.DaggerCategory
import Canon.TensorCat.UnitaryModule

/-!
# Adjoints in the category of 6j-symbols

The category of a system of 6j-symbols with antiparticles and the official category of the system of
F-symbols with the same numbers both consist of finite families of labels and of matrices. The
functor that keeps the labels and the matrices is a linear monoidal equivalence. Over the complex
numbers both categories have the conjugate transpose as adjoint, and the functor is unitary.

## Main definitions and results

* `Published3.Links.SixjDagger.coords`: the functor that keeps the labels and the matrices.
* `Published3.Links.SixjDagger.exists_isUnitaryMonoidalFunctor`: it is a unitary monoidal
  equivalence.
* `Published3.Links.SixjDagger.exists_braided_isUnitaryMonoidalFunctor`: it is braided.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published3.Links.SixjDagger

open FusionSymbolSystem Canon.GradedVect

variable {k : Type v} [Field k] {L : Type u}

section Objects

open FusionMat

/-- The labels of a based graded space. -/
abbrev labels (X : Canon.GradedVect k L) : Obj k L :=
  ⟨X.Index, X.fintype, fun s => some (X.degree s)⟩

/-- The matrix of a morphism of based graded spaces. -/
def entries {X Y : Canon.GradedVect k L} (f : X ⟶ Y) : labels X ⟶ labels Y :=
  ⟨matrix f, fun _ _ h => matrix_eq_zero f fun h' => h ⟨congrArg some h', by simp⟩⟩

variable [Fintype L] [DecidableEq L] (S : Canon.FusionSymbols k L)

/-- The summand of a tensor product of labels that belongs to a basis vector of the tensor product
of based spaces. -/
def summand (X Y : Canon.GradedVect k L) (a : (S.tensor X Y).Index) : X.Index × Y.Index × L :=
  (a.1.1, a.1.2, a.2.1)

omit [Fintype L] [DecidableEq L] in
/-- Different basis vectors belong to different summands. -/
theorem summand_injective (X Y : Canon.GradedVect k L) : Function.Injective (summand S X Y) :=
  fun _ _ h => (Canon.FusionSymbols.tensor_index_ext (S := S)).2
    ⟨(Prod.ext_iff.1 h).1, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

/-- The fusion rules as a relation. -/
abbrev rules (a b c : L) : Prop := c ∈ S.fusion a b

/-- The product of the labels of two based spaces. -/
abbrev product (A B : Obj k L) : Obj k L := tensorObj (rules S) A B

/-- The label of the summand of a basis vector is its degree. -/
theorem label_summand (X Y : Canon.GradedVect k L) (a : (S.tensor X Y).Index) :
    (product S (labels X) (labels Y)).2.2 (summand S X Y a) = some a.2.1 :=
  if_pos a.2.2

/-- A summand that is not zero belongs to a basis vector. -/
theorem exists_summand {X Y : Canon.GradedVect k L} {p : X.Index × Y.Index × L}
    (h : (product S (labels X) (labels Y)).2.2 p ≠ none) : ∃ a, summand S X Y a = p := by
  obtain ⟨i, j, u⟩ := p
  have h' : u ∈ S.fusion (X.degree i) (Y.degree j) := by
    by_contra h'
    exact h (if_neg h')
  exact ⟨⟨(i, j), u, h'⟩, rfl⟩

open scoped Classical in
/-- The decomposition of the labels of a tensor product. -/
def split (X Y : Canon.GradedVect k L) : labels (S.tensor X Y) ⟶ product S (labels X) (labels Y) :=
  ⟨fun a p => if summand S X Y a = p then 1 else 0, fun a p h => if_neg fun h' => h
    ⟨by rw [← h', label_summand], by simp⟩⟩

open scoped Classical in
/-- The inverse of the decomposition. -/
def merge (X Y : Canon.GradedVect k L) : product S (labels X) (labels Y) ⟶ labels (S.tensor X Y) :=
  ⟨fun p a => if summand S X Y a = p then 1 else 0, fun p a h => if_neg fun h' => h
    ⟨by rw [← h', label_summand], by rw [← h', label_summand]; simp⟩⟩

variable {S}

/-- A sum over the products of labels with the entries of the decomposition. -/
theorem sum_split_mul {X Y : Canon.GradedVect k L} (a : (S.tensor X Y).Index)
    (f : X.Index × Y.Index × L → k) : ∑ p, (split S X Y).1 a p * f p = f (summand S X Y a) := by
  classical
  refine (Finset.sum_congr rfl fun p _ => ?_).trans (Fintype.sum_ite_eq (summand S X Y a) f)
  exact (ite_mul ..).trans (by rw [one_mul, zero_mul])

/-- A sum over the basis of a tensor product with the entries of the decomposition. -/
theorem sum_mul_split {X Y : Canon.GradedVect k L} (a : (S.tensor X Y).Index)
    (f : (S.tensor X Y).Index → k) : ∑ b, f b * (split S X Y).1 b (summand S X Y a) = f a := by
  classical
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (Fintype.sum_ite_eq' a f)
  refine (mul_ite ..).trans ?_
  rw [mul_one, mul_zero]
  exact if_congr (summand_injective S X Y).eq_iff rfl rfl

/-- A composite with the decomposition. -/
theorem split_comp {X Y : Canon.GradedVect k L} {B : Obj k L}
    (g : product S (labels X) (labels Y) ⟶ B) (a : (S.tensor X Y).Index) (c : B.1) :
    (split S X Y ≫ g).1 a c = g.1 (summand S X Y a) c :=
  sum_split_mul a fun p => g.1 p c

/-- A composite with the decomposition, at a summand. -/
theorem comp_split {X Y : Canon.GradedVect k L} {A : Obj k L} (g : A ⟶ labels (S.tensor X Y))
    (c : A.1) (a : (S.tensor X Y).Index) :
    (g ≫ split S X Y).1 c (summand S X Y a) = g.1 c a :=
  sum_mul_split a fun b => g.1 c b

/-- Morphisms to a tensor product are determined by their entries at the summands. -/
theorem hom_ext_summand {X Y : Canon.GradedVect k L} {A : Obj k L}
    {f g : A ⟶ product S (labels X) (labels Y)}
    (h : ∀ c a, f.1 c (summand S X Y a) = g.1 c (summand S X Y a)) : f = g := by
  refine hom_ext fun c p => ?_
  by_cases hp : (product S (labels X) (labels Y)).2.2 p = none
  · rw [val_eq_zero f fun h' => h'.2 (h'.1.trans hp), val_eq_zero g fun h' => h'.2 (h'.1.trans hp)]
  · obtain ⟨a, rfl⟩ := exists_summand S hp
    exact h c a

/-- The two maps are inverse to one another. -/
theorem split_merge (X Y : Canon.GradedVect k L) : split S X Y ≫ merge S X Y = 𝟙 _ := by
  refine hom_ext fun a b => (split_comp _ a b).trans ?_
  by_cases h : a = b
  · subst h
    exact (if_pos rfl).trans (if_pos ⟨rfl, by simp⟩).symm
  · exact (if_neg fun h' => h (summand_injective S X Y h').symm).trans
      (if_neg fun h' => h h'.1).symm

/-- The two maps are inverse to one another. -/
theorem merge_split (X Y : Canon.GradedVect k L) : merge S X Y ≫ split S X Y = 𝟙 _ := by
  refine hom_ext_summand fun p a => (comp_split _ p a).trans ?_
  by_cases h : p = summand S X Y a
  · subst h
    exact (if_pos rfl).trans (if_pos ⟨rfl, by rw [label_summand]; simp⟩).symm
  · exact (if_neg fun h' => h h'.symm).trans (if_neg fun h' => h h'.1).symm

omit [Fintype L] [DecidableEq L] in
/-- The matrix of an identity. -/
theorem entries_id (X : Canon.GradedVect k L) : entries (𝟙 X) = 𝟙 (labels X) := by
  classical
  exact hom_ext fun s t => (matrix_id_apply s t).trans
    (if_congr (and_iff_left (by simp)).symm rfl rfl)

/-- The decomposition is natural. -/
theorem split_naturality {X X' Y Y' : Canon.GradedVect k L} (f : X ⟶ X') (g : Y ⟶ Y') :
    split S X Y ≫ tensorHom (rules S) (entries f) (entries g) =
      entries (S.tensorMap f g) ≫ split S X' Y' := by
  refine hom_ext_summand fun a b => (split_comp _ a _).trans (Eq.trans ?_ (comp_split _ a b).symm)
  by_cases h : a.2.1 = b.2.1
  · exact (if_pos ⟨h, fun h' => Option.some_ne_none _
      ((label_summand S X Y a).symm.trans h')⟩).trans (if_pos h).symm
  · exact (if_neg fun h' => h h'.1).trans (if_neg h).symm

/-- The decomposition respects the associativity morphisms. -/
theorem split_associatorHom (X Y Z : Canon.GradedVect k L) :
    split S (S.tensor X Y) Z ≫ tensorHom (rules S) (split S X Y) (𝟙 (labels Z)) ≫
        assocHom (rules S) S.F (labels X) (labels Y) (labels Z) =
      (entries (S.associatorHom X Y Z) ≫ split S X (S.tensor Y Z)) ≫
        tensorHom (rules S) (𝟙 (labels X)) (split S Y Z) := by
  classical
  refine hom_ext fun a p => ?_
  by_cases hp : (product S (labels X) (product S (labels Y) (labels Z))).2.2 p = none
  · exact (val_eq_zero _ fun h' => h'.2 (h'.1.trans hp)).trans
      (val_eq_zero _ fun h' => h'.2 (h'.1.trans hp)).symm
  obtain ⟨i, q, v⟩ := p
  obtain ⟨c, rfl⟩ : ∃ c, summand S Y Z c = q := exists_summand S fun h => hp (by
    rw [tensorObj_lbl, h, tensorLabel_none_right])
  have hv : v ∈ S.fusion (X.degree i) c.2.1 := by
    by_contra hv
    refine hp ?_
    rw [tensorObj_lbl, label_summand]
    exact if_neg hv
  let b : (S.tensor X (S.tensor Y Z)).Index := ⟨(i, c), v, hv⟩
  refine ((split_comp _ a _).trans ((tensorHom_id_comp_val _ _ _ _ _ _ _ _).trans
    (sum_split_mul a.1.1 fun q => assocMat (rules S) S.F (labels X) (labels Y)
      (labels Z) (q, a.1.2, a.2.1) (i, summand S Y Z c, v)))).trans (Eq.trans ?_
        ((comp_id_tensorHom_val _ _ _ _ _ _ _ _).trans ((sum_mul_split c fun c' =>
          (entries (S.associatorHom X Y Z) ≫ split S X (S.tensor Y Z)).1 a (i, c', v)).trans
            (comp_split _ a b))).symm)
  by_cases h : a.1.1.1.1 = i ∧ a.1.1.1.2 = c.1.1 ∧ a.1.2 = c.1.2 ∧ a.2.1 = v
  · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    exact ite_eq_left_iff.2 fun h' => (S.F_eq_zero _ _ _ _ _ _ h').symm
  · exact (if_neg h).trans (if_neg h).symm

/-- The decomposition respects the left unit morphisms. -/
theorem lUnitorInv_labels (X : Canon.GradedVect k L) :
    lUnitorInv (rules S) S.unit (labels X) =
      entries (S.leftUnitorInv X) ≫ split S (single S.unit) X := by
  refine hom_ext_summand (X := single S.unit) fun s b => Eq.trans ?_
    (comp_split (entries (S.leftUnitorInv X)) s b).symm
  have hb := S.degree_unit_tensor b
  by_cases h : b.1.2 = s
  · refine (if_pos ⟨h, congrArg some hb.symm, ?_⟩).trans (if_pos h).symm
    change b.2.1 ∈ S.fusion S.unit b.2.1
    simp [S.unit_fusion]
  · exact (if_neg fun h' => h h'.1).trans (if_neg h).symm

/-- The decomposition respects the right unit morphisms. -/
theorem rUnitorInv_labels (X : Canon.GradedVect k L) :
    rUnitorInv (rules S) S.unit (labels X) =
      entries (S.rightUnitorInv X) ≫ split S X (single S.unit) := by
  refine hom_ext_summand (Y := single S.unit) fun s b => Eq.trans ?_
    (comp_split (entries (S.rightUnitorInv X)) s b).symm
  have hb := S.degree_tensor_unit b
  by_cases h : b.1.1 = s
  · refine (if_pos ⟨h, congrArg some hb.symm, ?_⟩).trans (if_pos h).symm
    change b.2.1 ∈ S.fusion b.2.1 S.unit
    simp [S.fusion_unit]
  · exact (if_neg fun h' => h h'.1).trans (if_neg h).symm

/-- The decomposition respects the braidings with the same scalars. -/
theorem split_braidHom (hc : ∀ x y, S.fusion x y = S.fusion y x) {R : L → L → L → kˣ}
    {R' : L → L → L → k} (hR : ∀ x y z, z ∈ S.fusion x y → R' x y z = R x y z)
    (hN : SymmFusion (rules S)) (X Y : Canon.GradedVect k L) :
    split S X Y ≫ braidHom hN R' (labels X) (labels Y) =
      entries (Canon.FusionSymbols.braidIso hc R X Y).hom ≫ split S Y X := by
  refine hom_ext_summand fun a b => (split_comp _ a _).trans (Eq.trans ?_
    ((comp_split _ a b).trans (Canon.FusionSymbols.matrix_braid hc R a b)).symm)
  by_cases h : Canon.FusionSymbols.swapIndex hc X Y a = b
  · subst h
    refine (if_pos ⟨rfl, rfl, rfl⟩).trans (Eq.trans ?_ (if_pos rfl).symm)
    exact (if_pos a.2.2).trans (hR _ _ _ a.2.2)
  · exact (if_neg fun h' => h (Canon.FusionSymbols.tensor_index_ext.2
      ⟨h'.2.1, h'.1, h'.2.2⟩)).trans (if_neg h).symm

/-- The inverse of the decomposition respects the braidings with the same scalars. -/
theorem merge_braid (hc : ∀ x y, S.fusion x y = S.fusion y x) {R : L → L → L → kˣ}
    {R' : L → L → L → k} (hR : ∀ x y z, z ∈ S.fusion x y → R' x y z = R x y z)
    (hN : SymmFusion (rules S)) (X Y : Canon.GradedVect k L) :
    merge S X Y ≫ entries (Canon.FusionSymbols.braidIso hc R X Y).hom =
      braidHom hN R' (labels X) (labels Y) ≫ merge S Y X := by
  rw [← Category.comp_id (entries _), ← split_merge, ← Category.assoc (entries _),
    ← split_braidHom hc hR hN, Category.assoc, ← Category.assoc, merge_split, Category.id_comp]

end Objects

variable [Fintype L] [DecidableEq L] (S : Canon.FusionSymbols k L) (hA : HasAntiparticles S)

/-- The functor to the official category that keeps the labels and the matrices. -/
def coords : S.Cat ⥤ (toSystem S hA).MatrixCat where
  obj X := labels X
  map f := entries f
  map_id X := entries_id X
  map_comp _ _ := rfl

instance : (coords S hA).Additive where
  map_add := rfl

instance : (coords S hA).Linear k where
  map_smul _ _ := rfl

instance : (coords S hA).Faithful where
  map_injective h := hom_ext fun s t => congrFun (congrFun (congrArg Subtype.val h) s) t

instance : (coords S hA).Full where
  map_surjective f := ⟨homMk f.1 fun _ _ h =>
    FusionMat.val_eq_zero f fun h' => h (Option.some.inj h'.1), rfl⟩

/-- The nonzero summands of an object of the official category. -/
abbrev nonzero (A : FusionMat.Obj k L) : Canon.GradedVect k L :=
  letI := A.2.1
  letI := Classical.decPred fun i => (A.2.2 i).isSome
  ⟨{i // (A.2.2 i).isSome}, fun i => (A.2.2 i.1).get i.2⟩

open scoped Classical in
/-- An object of the official category is the sum of its nonzero summands. -/
def nonzeroIso (A : FusionMat.Obj k L) : labels (nonzero A) ≅ A where
  hom := ⟨fun i j => if i.1 = j then 1 else 0, fun i j h => if_neg fun h' => h (by
    subst h'
    exact ⟨Option.some_get i.2, Option.some_ne_none _⟩)⟩
  inv := ⟨fun j i => if i.1 = j then 1 else 0, fun j i h => if_neg fun h' => h (by
    subst h'
    exact ⟨(Option.some_get i.2).symm, Option.isSome_iff_ne_none.1 i.2⟩)⟩
  hom_inv_id := FusionMat.hom_ext fun i i' => by
    rw [FusionMat.comp_val, FusionMat.id_val]
    by_cases h : i = i'
    · subst h
      rw [if_pos ⟨rfl, Option.some_ne_none _⟩]
      simp
    · rw [if_neg fun h' => h h'.1]
      simpa [Subtype.ext_iff, eq_comm] using h
  inv_hom_id := FusionMat.hom_ext fun j j' => by
    rw [FusionMat.comp_val, FusionMat.id_val]
    by_cases hj : A.2.2 j = none
    · rw [if_neg fun h => h.2 hj]
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (if_neg ?_) _
      rintro rfl
      exact Option.isSome_iff_ne_none.1 i.2 hj
    · rw [Finset.sum_eq_single (⟨j, Option.isSome_iff_ne_none.2 hj⟩ : (nonzero A).Index)
        (fun i _ hi => mul_eq_zero_of_left (if_neg fun h => hi (Subtype.ext h)) _)
        fun h => absurd (@Finset.mem_univ _ (nonzero A).fintype _) h]
      simp [hj]

instance : (coords S hA).EssSurj where
  mem_essImage A := ⟨nonzero A, ⟨nonzeroIso A⟩⟩

/-- The functor is an equivalence. -/
theorem coords_isEquivalence : (coords S hA).IsEquivalence where

/-- The functor respects the tensor product. -/
def core : (coords S hA).CoreMonoidal :=
  Functor.CoreMonoidal.mk' (F := coords S hA) (Iso.refl _)
    (fun X Y => ⟨merge S X Y, split S X Y, merge_split X Y, split_merge X Y⟩)
    (fun f Z => (congrArg (fun g => split S _ _ ≫ FusionMat.tensorHom (rules S) (entries f) g)
      (entries_id Z).symm).trans (split_naturality f (𝟙 Z)))
    (fun Z f => (congrArg (fun g => split S _ _ ≫ FusionMat.tensorHom (rules S) g (entries f))
      (entries_id Z).symm).trans (split_naturality (𝟙 Z) f))
    (fun X Y Z => (split_associatorHom X Y Z).trans (Category.assoc ..))
    (fun X => (lUnitorInv_labels X).trans (congrArg (entries (S.leftUnitorInv X) ≫ ·)
      ((Category.comp_id _).symm.trans (congrArg (split S (single S.unit) X ≫ ·)
        (FusionMat.tensorHom_id (toSystem S hA).N (labels (single S.unit)) (labels X)).symm))))
    (fun X => (rUnitorInv_labels X).trans (congrArg (entries (S.rightUnitorInv X) ≫ ·)
      ((Category.comp_id _).symm.trans (congrArg (split S X (single S.unit) ≫ ·)
        (FusionMat.tensorHom_id (toSystem S hA).N (labels X) (labels (single S.unit))).symm))))

section Dagger

variable (S : Canon.FusionSymbols ℂ L) (hA : HasAntiparticles S)
  (hS : ∀ x y z w p q, p ∈ S.fusion x y → w ∈ S.fusion p z → q ∈ S.fusion y z →
    w ∈ S.fusion x q → S.Finv x y z w q p = starRingEnd ℂ (S.F x y z w p q))

/-- The functor respects the adjoints. -/
theorem isUnitaryMonoidalFunctor_coords :
    letI := UnitaryFusion.daggerCategory (S.unitaryStructure hS)
    letI := (toSystem S hA).daggerCategory
    letI := (core S hA).toMonoidal
    TensorCat.IsUnitaryMonoidalFunctor (coords S hA) := by
  refine ⟨fun X Y f => rfl, fun X Y => FusionMat.hom_ext fun a p => ?_,
    FusionMat.hom_ext fun i j => ?_⟩
  · change starRingEnd ℂ ((merge S X Y).1 p a) = (split S X Y).1 a p
    by_cases h : summand S X Y a = p
    · exact (congrArg _ (if_pos h)).trans ((map_one _).trans (if_pos h).symm)
    · exact (congrArg _ (if_neg h)).trans ((map_zero _).trans (if_neg h).symm)
  · have h (i j : PUnit) : FusionMat.idMat (labels (k := ℂ) (single S.unit)) i j = 1 :=
      if_pos ⟨rfl, Option.some_ne_none _⟩
    exact (congrArg (starRingEnd ℂ) (h j i)).trans ((map_one _).trans (h i j).symm)

/-- **The adjoints.**  For unitary 6j-symbols, the category of the proofs with its adjoints is
equivalent to the official category with the official adjoints, by a unitary monoidal functor. -/
theorem exists_isUnitaryMonoidalFunctor :
    letI := UnitaryFusion.daggerCategory (S.unitaryStructure hS)
    letI := (toSystem S hA).daggerCategory
    ∃ (Φ : S.Cat ⥤ (toSystem S hA).MatrixCat) (_ : Φ.Monoidal) (_ : Φ.Additive),
      Φ.Linear ℂ ∧ Φ.IsEquivalence ∧ TensorCat.IsUnitaryMonoidalFunctor Φ :=
  ⟨coords S hA, (core S hA).toMonoidal, inferInstance, inferInstance, coords_isEquivalence S hA,
    isUnitaryMonoidalFunctor_coords S hA hS⟩

/-- **The adjoints of a braided category.**  The same holds for the braided categories, when the
braiding scalars have modulus one. -/
theorem exists_braided_isUnitaryMonoidalFunctor (hc : ∀ x y, S.fusion x y = S.fusion y x)
    (R : L → L → L → ℂˣ) (h₁ : S.Hexagon R) (h₂ : S.Hexagon fun x y z => (R y x z)⁻¹)
    (hR : ∀ x y z, starRingEnd ℂ (R x y z : ℂ) = ((R x y z)⁻¹ : ℂˣ)) (β : (toSystem S hA).Braiding)
    (hβ : ∀ x y z, z ∈ S.fusion x y → β.R x y z = R x y z) :
    letI := Canon.FusionSymbols.braidedCategory hc R h₁ h₂
    letI := β.braidedCategory
    letI := UnitaryFusion.daggerCategory (Canon.FusionSymbols.braidedUnitaryStructure hS hc R h₁ h₂
      hR).toMonoidalUnitaryStructure
    letI := (toSystem S hA).daggerCategory
    ∃ (Φ : S.Cat ⥤ (toSystem S hA).MatrixCat) (_ : Φ.Braided) (_ : Φ.Additive),
      Φ.Linear ℂ ∧ Φ.IsEquivalence ∧ TensorCat.IsUnitaryMonoidalFunctor Φ := by
  let _ := Canon.FusionSymbols.braidedCategory hc R h₁ h₂
  let _ := β.braidedCategory
  refine ⟨coords S hA, { (core S hA).toMonoidal with braided := fun X Y => ?_ }, inferInstance,
    inferInstance, coords_isEquivalence S hA, isUnitaryMonoidalFunctor_coords S hA hS⟩
  exact merge_braid hc hβ β.N_comm X Y

end Dagger

end Published3.Links.SixjDagger
