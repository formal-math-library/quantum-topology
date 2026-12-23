import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The left derived functor on the bounded above derived category

For an additive functor `F : C ⥤ D` of abelian categories, where `C` has enough projectives,
every object `X` of `D⁻(C)` is isomorphic to a bounded above complex `P X` of projective
objects, and `X ↦ P X` is a functor to the homotopy category. The left derived functor sends
`X` to the complex `F (P X)`. On a bounded above complex of projective objects it is `F` applied
termwise, naturally in the complex.

## Main definitions

* `CategoryTheory.Functor.leftDerivedMinus F`: the functor `D⁻(C) ⥤ D⁻(D)`.
* `CategoryTheory.Functor.leftDerivedMinusIso F K`: its value on a bounded above complex of
  projective objects.
-/

universe w w' v v' u u'

open CategoryTheory Limits Opposite DerivedCategory

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]

/-- A complex that vanishes above `n` receives a quasi-isomorphism from a complex of projective
objects that vanishes above `n`. -/
theorem exists_quasiIso_projective (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    ∃ (L : CochainComplex C ℤ) (p : L ⟶ K), QuasiIso p ∧ (∀ i, Projective (L.X i)) ∧
      L.IsStrictlyLE n := by
  have : ((opEquivalence C).functor.obj (op K)).IsStrictlyGE (-n) := by
    rw [isStrictlyGE_iff]
    intro i hi
    exact (K.isZero_of_isStrictlyLE n (-i) (by lia)).op
  obtain ⟨M, i, hi, hM, hn⟩ := Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((opEquivalence C).functor.obj (op K)) (-n)
  let L := (opEquivalence C).functor.objPreimage M
  let e : (opEquivalence C).functor.obj L ≅ M := (opEquivalence C).functor.objObjPreimageIso M
  let j : op K ⟶ L := (opEquivalence C).functor.preimage (i ≫ e.inv)
  refine ⟨L.unop, j.unop, ?_, ?_, ?_⟩
  · have : QuasiIso ((opEquivalence C).functor.map j) := by
      rw [Functor.map_preimage]
      infer_instance
    exact quasiIso_of_quasiIso_op j.unop this
  · intro m
    have : Injective (((opEquivalence C).functor.obj L).X (-m)) :=
      Injective.of_iso ((HomologicalComplex.eval _ _ (-m)).mapIso e).symm (hM _)
    exact projective_of_injective_op _ m this
  · rw [isStrictlyLE_iff]
    intro m hm
    have h : IsZero (((opEquivalence C).functor.obj L).X (-m)) :=
      (M.isZero_of_isStrictlyGE (-n) _ (by lia)).of_iso
        ((HomologicalComplex.eval _ _ (-m)).mapIso e)
    exact isZero_of_isZero_op _ m h
where
  /-- A morphism is a quasi-isomorphism when its opposite is one. -/
  quasiIso_of_quasiIso_op {K L : CochainComplex C ℤ} (f : K ⟶ L)
      (h : QuasiIso ((opEquivalence C).functor.map f.op)) : QuasiIso f := by
    rw [quasiIso_iff]
    intro i
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = -j := ⟨-i, by simp⟩
    have h' := h.quasiIsoAt j
    rw [quasiIsoAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp)] at h'
    rw [quasiIsoAt_iff' f (-(j + 1)) (-j) (-(j - 1)) (by grind [prev]) (by grind [next]),
      ← ShortComplex.quasiIso_opMap_iff]
    exact h'
  /-- A term is projective when it is injective in the opposite category. -/
  projective_of_injective_op (L : (CochainComplex C ℤ)ᵒᵖ) (m : ℤ)
      (h : Injective (((opEquivalence C).functor.obj L).X (-m))) : Projective (L.unop.X m) := by
    have h' : Injective (op (L.unop.X (- -m))) := h
    rw [neg_neg] at h'
    exact Injective.projective_iff_injective_op.2 h'
  /-- A term is zero when it is zero in the opposite category. -/
  isZero_of_isZero_op (L : (CochainComplex C ℤ)ᵒᵖ) (m : ℤ)
      (h : IsZero (((opEquivalence C).functor.obj L).X (-m))) : IsZero (L.unop.X m) := by
    have h' : IsZero (op (L.unop.X (- -m))) := h
    rw [neg_neg] at h'
    exact h'.unop

end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

open HomotopyCategory

/-- Every object of `D⁻(C)` is a bounded above complex of projective objects. -/
theorem exists_projective_iso (X : DerivedCategory.Minus C) :
    ∃ (P : CochainComplex C ℤ) (n : ℤ), P.IsStrictlyLE n ∧ (∀ i, Projective (P.X i)) ∧
      Nonempty (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) ≅ X.obj) := by
  obtain ⟨n, hn⟩ := X.property
  have : X.obj.IsLE n := hn
  obtain ⟨K, hK, ⟨e⟩⟩ := X.obj.exists_iso_Q_obj_of_isLE n
  obtain ⟨P, p, hp, hP, hP'⟩ := CochainComplex.exists_quasiIso_projective K n
  exact ⟨P, n, hP', hP, ⟨(quotientCompQhIso C).app P ≪≫ asIso (DerivedCategory.Q.map p) ≪≫
    e.symm⟩⟩

/-- A chosen bounded above complex of projective objects isomorphic to `X` in `D⁻(C)`. -/
noncomputable def projComplex (X : DerivedCategory.Minus C) : CochainComplex C ℤ :=
  (exists_projective_iso X).choose

/-- The chosen complex is bounded above. -/
theorem exists_isStrictlyLE (X : DerivedCategory.Minus C) :
    ∃ n, (projComplex X).IsStrictlyLE n :=
  ⟨_, (exists_projective_iso X).choose_spec.choose_spec.1⟩

instance (X : DerivedCategory.Minus C) : (projComplex X).IsKProjective :=
  have h := (exists_projective_iso X).choose_spec.choose_spec
  have : (projComplex X).IsStrictlyLE (exists_projective_iso X).choose_spec.choose := h.1
  have : ∀ i, Projective ((projComplex X).X i) := h.2.1
  CochainComplex.isKProjective_of_projective (projComplex X) (exists_projective_iso X).choose_spec.choose

/-- The isomorphism of the chosen complex with `X`. -/
noncomputable def projComplexIso (X : DerivedCategory.Minus C) :
    DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj (projComplex X)) ≅ X.obj :=
  (exists_projective_iso X).choose_spec.choose_spec.2.2.some

/-- Maps from a K-projective complex in the homotopy category are the maps in `D(C)`. -/
noncomputable def qhEquiv (K : CochainComplex C ℤ) [K.IsKProjective]
    (L : HomotopyCategory C (ComplexShape.up ℤ)) :
    ((HomotopyCategory.quotient _ _).obj K ⟶ L) ≃
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K) ⟶
        DerivedCategory.Qh.obj L) :=
  Equiv.ofBijective _ (CochainComplex.IsKProjective.Qh_map_bijective K L)

omit [EnoughProjectives C] in
/-- The functor to the derived category sends the preimage of a map to that map. -/
theorem Qh_map_qhEquiv_symm (K : CochainComplex C ℤ) [K.IsKProjective]
    {L : HomotopyCategory C (ComplexShape.up ℤ)}
    (f : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K) ⟶
      DerivedCategory.Qh.obj L) :
    DerivedCategory.Qh.map ((qhEquiv K L).symm f) = f :=
  (qhEquiv K L).apply_symm_apply f

/-- An isomorphism in the derived category of K-projective complexes comes from the homotopy
category. -/
noncomputable def qhPreimageIso (K L : CochainComplex C ℤ) [K.IsKProjective] [L.IsKProjective]
    (f : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K) ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj L)) :
    (HomotopyCategory.quotient _ _).obj K ≅ (HomotopyCategory.quotient _ _).obj L where
  hom := (qhEquiv K _).symm f.hom
  inv := (qhEquiv L _).symm f.inv
  hom_inv_id := (CochainComplex.IsKProjective.Qh_map_bijective K _).1 (by
    rw [Functor.map_comp, Qh_map_qhEquiv_symm, Qh_map_qhEquiv_symm, f.hom_inv_id, Functor.map_id])
  inv_hom_id := (CochainComplex.IsKProjective.Qh_map_bijective L _).1 (by
    rw [Functor.map_comp, Qh_map_qhEquiv_symm, Qh_map_qhEquiv_symm, f.inv_hom_id, Functor.map_id])

variable (C) in
/-- The chosen complexes of projective objects as a functor to the homotopy category. -/
noncomputable def projFunctor :
    DerivedCategory.Minus C ⥤ HomotopyCategory C (ComplexShape.up ℤ) where
  obj X := (HomotopyCategory.quotient _ _).obj (projComplex X)
  map {X Y} f := (qhEquiv _ _).symm
    ((projComplexIso X).hom ≫ f.hom ≫ (projComplexIso Y).inv)
  map_id X := (CochainComplex.IsKProjective.Qh_map_bijective _ _).1 (by
    rw [Qh_map_qhEquiv_symm, Functor.map_id]
    simp)
  map_comp {X Y Z} f g := (CochainComplex.IsKProjective.Qh_map_bijective _ _).1 (by
    rw [Qh_map_qhEquiv_symm, Functor.map_comp, Qh_map_qhEquiv_symm, Qh_map_qhEquiv_symm]
    simp)

variable (F : C ⥤ D) [F.Additive]

/-- The value of the left derived functor is bounded above. -/
theorem leftDerivedMinus_mem (X : DerivedCategory.Minus C) :
    (DerivedCategory.TStructure.t (C := D)).minus
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj
        ((projFunctor C).obj X)) := by
  obtain ⟨n, hn⟩ := exists_isStrictlyLE X
  refine ⟨n, ⟨(F.mapHomologicalComplex _).obj (projComplex X), ?_, ?_⟩⟩
  · exact DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors _).app (projComplex X)) ≪≫
      (quotientCompQhIso D).app _
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact F.map_isZero ((projComplex X).isZero_of_isStrictlyLE n i hi)

/-- The left derived functor `D⁻(C) ⥤ D⁻(D)` of an additive functor `F`, for `C` with enough
projective objects: `F` applied termwise to a bounded above complex of projective objects that
is isomorphic to the given object. -/
noncomputable def leftDerivedMinus : DerivedCategory.Minus C ⥤ DerivedCategory.Minus D :=
  ObjectProperty.lift _ (projFunctor C ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh) (leftDerivedMinus_mem F)

/-- On a bounded above complex of projective objects the left derived functor is `F` applied
termwise. -/
noncomputable def leftDerivedMinusIso (X : DerivedCategory.Minus C) (K : CochainComplex C ℤ)
    [K.IsKProjective] (e : DerivedCategory.Q.obj K ≅ X.obj) :
    ((leftDerivedMinus F).obj X).obj ≅ DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K) :=
  DerivedCategory.Qh.mapIso ((F.mapHomotopyCategory _).mapIso
      (qhPreimageIso _ K (projComplexIso X ≪≫ ((quotientCompQhIso C).app K ≪≫ e).symm))) ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors _).app K) ≪≫
    (quotientCompQhIso D).app _

end CategoryTheory.Functor
