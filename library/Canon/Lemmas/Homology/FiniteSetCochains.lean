/-
Cochains of a functor on finite sets.
-/
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Data.Finite.Sum

/-!
# Cochains of functors on finite sets

A functor on finite sets has a cochain complex, the alternating sum over its restriction to the
simplices. The functor is thought of as a sheaf on the nerve of a groupoid, so the complex computes
its cohomology. If the finite sets all carry one more chosen point, the complex is contractible
onto the value at the added set.
-/

open CategoryTheory Limits Simplicial

universe v u

namespace FintypeCat

variable {V : Type u} [Category.{v} V]

/-- The vertices of a simplex as a finite set. -/
def ofSimplex : SimplexCategory ⥤ FintypeCat.{0} where
  obj n := of (Fin (n.len + 1))
  map f := homMk f.toOrderHom

instance (n : SimplexCategory) : Nonempty (ofSimplex.obj n) :=
  ⟨(0 : Fin (n.len + 1))⟩

/-- Add a fixed finite set on the right. -/
def appendRight (T : FintypeCat.{0}) : FintypeCat.{0} ⥤ FintypeCat.{0} where
  obj S := of (S ⊕ T)
  map f := homMk (Sum.map f id)
  map_id S := by ext (x | x) <;> rfl
  map_comp f g := by ext (x | x) <;> rfl

/-- The inclusion of the added set. -/
def inrHom (S T : FintypeCat.{0}) : T ⟶ (appendRight T).obj S :=
  homMk Sum.inr

/-- Add a fixed finite set, remembered as a set under it. -/
def appendUnder (T : FintypeCat.{0}) : FintypeCat.{0} ⥤ Under T where
  obj S := Under.mk (inrHom S T)
  map f := Under.homMk ((appendRight T).map f) (by rfl)
  map_id S := Under.UnderMorphism.ext ((appendRight T).map_id S)
  map_comp f g := Under.UnderMorphism.ext ((appendRight T).map_comp f g)

/-- The inclusion of the added set, as a map under it. -/
def inrUnder (S T : FintypeCat.{0}) : Under.mk (𝟙 T) ⟶ (appendUnder T).obj S :=
  Under.homMk (inrHom S T) (by rfl)

variable [Preadditive V]

/-- The cochain complex of a functor on finite sets. -/
noncomputable def cochains : (FintypeCat.{0} ⥤ V) ⥤ CochainComplex V ℕ :=
  (Functor.whiskeringLeft _ _ V).obj ofSimplex ⋙ AlgebraicTopology.alternatingCofaceMapComplex V

/-- The differential of the cochain complex. -/
theorem cochains_obj_d (F : FintypeCat.{0} ⥤ V) (n : ℕ) :
    (cochains.obj F).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (homMk (Fin.succAbove i) :
        of (Fin (n + 1)) ⟶ of (Fin (n + 2))) :=
  CochainComplex.of_d _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD (ofSimplex ⋙ F)) n

/-- Cochains commute with additive functors. -/
noncomputable def mapCochainsIso {W : Type*} [Category* W] [Preadditive W] (G : V ⥤ W)
    [G.Additive] (F : FintypeCat.{0} ⥤ V) :
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (cochains.obj F) ≅ cochains.obj (F ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    rw [Functor.mapHomologicalComplex_obj_d, cochains_obj_d, cochains_obj_d]
    refine Eq.trans ?_ (G.map_sum _ Finset.univ).symm
    exact Finset.sum_congr rfl fun _ _ ↦ (G.map_zsmul).symm

section ExtraPoint

variable {T : FintypeCat.{0}} (t : T)

/-- Send the first vertex to the chosen point and shift the others down. -/
private def dropFirst (n : ℕ) :
    (appendUnder T).obj (of (Fin (n + 1))) ⟶ (appendUnder T).obj (of (Fin n)) :=
  Under.homMk (homMk (Sum.elim (Fin.cases (Sum.inr t) Sum.inl) Sum.inr)) (by rfl)

private lemma dropFirst_zero (n : ℕ) :
    (appendUnder T).map (homMk (Fin.succAbove (0 : Fin (n + 1))) :
      of (Fin n) ⟶ of (Fin (n + 1))) ≫ dropFirst t n = 𝟙 _ := by
  refine Under.UnderMorphism.ext ?_
  ext (x | x) <;> simp [appendUnder, appendRight, dropFirst] <;> rfl

private lemma dropFirst_succ (n : ℕ) (i : Fin (n + 1)) :
    (appendUnder T).map (homMk (Fin.succAbove i.succ) :
      of (Fin (n + 1)) ⟶ of (Fin (n + 2))) ≫ dropFirst t (n + 1) =
    dropFirst t n ≫ (appendUnder T).map (homMk (Fin.succAbove i) :
      of (Fin n) ⟶ of (Fin (n + 1))) := by
  refine Under.UnderMorphism.ext ?_
  ext (x | x)
  · induction x using Fin.cases with
    | zero =>
      change Sum.elim (Fin.cases (Sum.inr t) Sum.inl) Sum.inr
          (Sum.inl (i.succ.succAbove (0 : Fin (n + 1))) : Fin (n + 2) ⊕ T) =
        Sum.map i.succAbove id (Sum.inr t : Fin n ⊕ T)
      simp
    | succ x =>
      change Sum.elim (Fin.cases (Sum.inr t) Sum.inl) Sum.inr
          (Sum.inl (i.succ.succAbove x.succ) : Fin (n + 2) ⊕ T) =
        Sum.map i.succAbove id (Sum.inl x : Fin n ⊕ T)
      simp
  · rfl

/-- The contracting map, by the degree of its target. -/
private def contraction (F : Under T ⥤ V) (n : ℕ) :
    (cochains.obj (appendUnder T ⋙ F)).X (n + 1) ⟶ (cochains.obj (appendUnder T ⋙ F)).X n :=
  F.map (dropFirst t (n + 1))

private lemma contraction_d (F : Under T ⥤ V) (n : ℕ) :
    (cochains.obj (appendUnder T ⋙ F)).d (n + 1) (n + 2) ≫ contraction t F (n + 1) +
      contraction t F n ≫ (cochains.obj (appendUnder T ⋙ F)).d n (n + 1) = 𝟙 _ := by
  rw [cochains_obj_d, cochains_obj_d]
  change (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • F.map ((appendUnder T).map
      (homMk (Fin.succAbove i) : of (Fin (n + 2)) ⟶ of (Fin (n + 3))))) ≫
      F.map (dropFirst t (n + 2)) +
    F.map (dropFirst t (n + 1)) ≫ (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map ((appendUnder T).map
      (homMk (Fin.succAbove i) : of (Fin (n + 1)) ⟶ of (Fin (n + 2))))) = 𝟙 _
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_zsmul, Preadditive.neg_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← F.map_comp,
    dropFirst_zero, dropFirst_succ, F.map_id, Finset.sum_neg_distrib, add_assoc, neg_add_cancel,
    add_zero]

private lemma contraction_d_zero (F : Under T ⥤ V) :
    (cochains.obj (appendUnder T ⋙ F)).d 0 1 ≫ contraction t F 0 =
      𝟙 _ - F.map (dropFirst t 0 ≫
        (appendUnder T).map (homMk Fin.elim0 : of (Fin 0) ⟶ of (Fin 1))) := by
  rw [cochains_obj_d]
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • F.map ((appendUnder T).map
      (homMk (Fin.succAbove i) : of (Fin 1) ⟶ of (Fin 2)))) ≫ F.map (dropFirst t 1) =
    𝟙 (F.obj ((appendUnder T).obj (of (Fin 1)))) - _
  have h₀ : (homMk (Fin.succAbove (0 : Fin 1)) : of (Fin 0) ⟶ of (Fin 1)) = homMk Fin.elim0 := by
    ext x
    exact x.elim0
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_one, zero_add, neg_zsmul,
    Preadditive.add_comp, Preadditive.neg_comp, ← F.map_comp, dropFirst_zero, dropFirst_succ,
    F.map_id, sub_eq_add_neg, h₀]

end ExtraPoint

end FintypeCat

namespace FintypeCat

variable {V : Type u} [Category.{v} V] [Abelian V] {T : FintypeCat.{0}}

/-- With an added point the cochains have no cohomology in positive degree. -/
theorem isZero_homology_cochains_appendRight (t : T) (F : Under T ⥤ V) {n : ℕ}
    (hn : 1 ≤ n) : IsZero ((cochains.obj (appendUnder T ⋙ F)).homology n) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (cochains.obj (appendUnder T ⋙ F)).exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  refine ⟨A, 𝟙 A, inferInstance, x ≫ contraction t F n, ?_⟩
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hx ⊢
  have h := (x ≫= contraction_d t F n)
  refine (Category.id_comp x).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact (((Category.comp_id x).symm.trans h.symm).trans (Preadditive.comp_add _ _ _ _ _ _)).trans
    ((congrArg (· + _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hx).trans zero_comp))).trans (zero_add _))

/-- The map from the value at the added set to the cochains of degree zero. -/
noncomputable def augmentation (F : Under T ⥤ V) :
    F.obj (Under.mk (𝟙 T)) ⟶ (cochains.obj (appendUnder T ⋙ F)).X 0 :=
  F.map (inrUnder (of (Fin 1)) T)

/-- The augmentation lands in the cocycles. -/
theorem augmentation_d (F : Under T ⥤ V) :
    augmentation F ≫ (cochains.obj (appendUnder T ⋙ F)).d 0 1 = 0 := by
  rw [cochains_obj_d]
  change F.map (inrUnder (of (Fin 1)) T) ≫ ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
    F.map ((appendUnder T).map (homMk (Fin.succAbove i) : of (Fin 1) ⟶ of (Fin 2))) = 0
  rw [Preadditive.comp_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
    Preadditive.comp_neg, ← F.map_comp]
  exact add_neg_cancel (F.map (inrUnder (of (Fin 2)) T))

/-- The augmentation is split injective. -/
theorem mono_augmentation (t : T) (F : Under T ⥤ V) : Mono (augmentation (T := T) F) := by
  have h : augmentation (T := T) F ≫
      F.map (Under.homMk (homMk (Sum.elim (fun _ ↦ t) id)) (by rfl) :
        (appendUnder T).obj (of (Fin 1)) ⟶ Under.mk (𝟙 T)) = 𝟙 _ := by
    rw [← F.map_id (Under.mk (𝟙 T))]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (Under.UnderMorphism.ext (by ext x; rfl)))
  exact mono_of_mono_fac h

/-- With an added point the cocycles of degree zero are the value at the added set. -/
theorem exact_augmentation (t : T) (F : Under T ⥤ V) :
    (ShortComplex.mk (augmentation F) _ (augmentation_d (T := T) F)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  let b : (appendUnder T).obj (of (Fin 0)) ⟶ Under.mk (𝟙 T) :=
    Under.homMk (homMk (Sum.elim Fin.elim0 id)) (by rfl)
  refine ⟨A, 𝟙 A, inferInstance, x ≫ F.map (dropFirst t 0 ≫ b), ?_⟩
  dsimp only at hx ⊢
  have h := x ≫= contraction_d_zero t F
  refine (Category.id_comp x).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (x ≫ ·) (F.map_comp _ _))
  have hb : (dropFirst t 0 ≫ b) ≫ inrUnder (of (Fin 1)) T =
      dropFirst t 0 ≫ (appendUnder T).map (homMk Fin.elim0 : of (Fin 0) ⟶ of (Fin 1)) := by
    refine Under.UnderMorphism.ext ?_
    ext (y | y)
    · induction y using Fin.cases with
      | zero => rfl
      | succ y => exact y.elim0
    · rfl
  refine Eq.trans ?_ (congrArg (fun g ↦ x ≫ F.map g) hb.symm)
  exact ((Category.comp_id x).symm.trans (sub_eq_zero.mp
      ((Preadditive.comp_sub _ _ _).symm.trans (h.symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans zero_comp))))))

/-- Zeroth cohomology with an added point. -/
noncomputable def homologyZeroIso (t : T) (F : Under T ⥤ V) :
    F.obj (Under.mk (𝟙 T)) ≅ (cochains.obj (appendUnder T ⋙ F)).homology 0 :=
  have := mono_augmentation t F
  IsLimit.conePointUniqueUpToIso (exact_augmentation t F).fIsKernel
      ((cochains.obj (appendUnder T ⋙ F)).cyclesIsKernel 0 1 (CochainComplex.next ℕ 0)) ≪≫
    ((cochains.obj (appendUnder T ⋙ F)).isoHomologyπ₀)

/-- Zeroth cohomology with an added point is natural. -/
theorem homologyZeroIso_naturality {T' : FintypeCat.{0}} (t : T) (t' : T')
    {F : Under T ⥤ V} {F' : Under T' ⥤ V} (φ : appendUnder T ⋙ F ⟶ appendUnder T' ⋙ F')
    (ψ : F.obj (Under.mk (𝟙 T)) ⟶ F'.obj (Under.mk (𝟙 T')))
    (hψ : augmentation F ≫ φ.app (of (Fin 1)) = ψ ≫ augmentation F') :
    (homologyZeroIso t F).hom ≫ HomologicalComplex.homologyMap (cochains.map φ) 0 =
      ψ ≫ (homologyZeroIso t' F').hom := by
  have := mono_augmentation t F
  have := mono_augmentation t' F'
  have key : ∀ {T : FintypeCat.{0}} (t : T) (F : Under T ⥤ V),
      (homologyZeroIso t F).hom = (cochains.obj (appendUnder T ⋙ F)).liftCycles (augmentation F) 1
        (CochainComplex.next ℕ 0) (augmentation_d F) ≫
          (cochains.obj (appendUnder T ⋙ F)).homologyπ 0 := fun t F => by
    refine congrArg (· ≫ _) ?_
    rw [← cancel_mono ((cochains.obj (appendUnder _ ⋙ F)).iCycles 0),
      HomologicalComplex.liftCycles_i]
    exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  rw [key, key, Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [← cancel_mono ((cochains.obj (appendUnder T' ⋙ F')).iCycles 0), Category.assoc,
    Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.liftCycles_i]
  exact hψ

end FintypeCat
