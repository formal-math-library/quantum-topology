/-
Products of functions as multilinear maps of complexes of sheaves.
-/
import Canon.DerivedGeometry.ComplexMultilinearMap
import Mathlib.Algebra.Homology.Single

/-!
# Products of functions

The structure sheaf, placed in one degree, is a complex.  Along a morphism `f : Y ⟶ X` the product
of functions on `X`, placed in degrees `d a`, is a multilinear map to the structure sheaf of `Y` in
degree `∑ a, d a`: it pulls the product back to `Y`.
-/

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

open CategoryTheory HomologicalComplex AlgebraicGeometry AlgebraicGeometry.Scheme

/-- The structure sheaf as a complex in degree `m`. -/
abbrev functionsIn (X : Scheme.{u}) (m : ℤ) : CochainComplex X.Modules ℤ :=
  (single X.Modules (ComplexShape.up ℤ) m).obj (SheafOfModules.unit X.ringCatSheaf)

variable {X Y : Scheme.{u}}

/-- The function of a homogeneous section of the structure sheaf in degree `m`. -/
def coefficient (m : ℤ) {U : X.Opens} (x : GradedSection (functionsIn X m) U) : Γ(X, U) :=
  Modules.Hom.app (singleObjXSelf (ComplexShape.up ℤ) m
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)).hom U (x.component m)

/-- A function, as a homogeneous section of degree `m`. -/
def ofFunction (m : ℤ) {U : X.Opens} (r : Γ(X, U)) : GradedSection (functionsIn X m) U :=
  ⟨m, Modules.Hom.app (singleObjXSelf (ComplexShape.up ℤ) m
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)).inv U r⟩

/-- Components are additive. -/
theorem component_add {K : CochainComplex X.Modules ℤ} {U : X.Opens} (m n : ℤ)
    (v w : Γ(K.X m, U)) :
    GradedSection.component (⟨m, v + w⟩ : GradedSection K U) n =
      GradedSection.component (⟨m, v⟩ : GradedSection K U) n +
        GradedSection.component (⟨m, w⟩ : GradedSection K U) n := by
  by_cases h : m = n
  · subst h
    rw [GradedSection.component_self ⟨m, v + w⟩, GradedSection.component_self ⟨m, v⟩,
      GradedSection.component_self ⟨m, w⟩]
  · rw [GradedSection.component_of_ne ⟨m, v + w⟩ h, GradedSection.component_of_ne ⟨m, v⟩ h,
      GradedSection.component_of_ne ⟨m, w⟩ h, add_zero]

/-- Components are linear. -/
theorem component_smul {K : CochainComplex X.Modules ℤ} {U : X.Opens} (m n : ℤ) (r : Γ(X, U))
    (v : Γ(K.X m, U)) :
    GradedSection.component (⟨m, r • v⟩ : GradedSection K U) n =
      r • GradedSection.component (⟨m, v⟩ : GradedSection K U) n := by
  by_cases h : m = n
  · subst h
    rw [GradedSection.component_self ⟨m, r • v⟩, GradedSection.component_self ⟨m, v⟩]
  · rw [GradedSection.component_of_ne ⟨m, r • v⟩ h, GradedSection.component_of_ne ⟨m, v⟩ h,
      smul_zero]

/-- Components commute with restriction. -/
theorem component_restrict {K : CochainComplex X.Modules ℤ} {U V : X.Opens} (i : U ⟶ V)
    (y : GradedSection K V) (n : ℤ) :
    (K.X n).presheaf.map i.op (y.component n) =
      GradedSection.component (GradedSection.restrict i y) n := by
  obtain ⟨m, v⟩ := y
  by_cases h : m = n
  · subst h
    rw [GradedSection.component_self ⟨m, v⟩]
    exact (GradedSection.component_self
      (GradedSection.restrict i (⟨m, v⟩ : GradedSection K V))).symm
  · rw [GradedSection.component_of_ne ⟨m, v⟩ h,
      GradedSection.component_of_ne (GradedSection.restrict i (⟨m, v⟩ : GradedSection K V)) h]
    exact map_zero _

/-- An isomorphism of sheaves undoes its inverse on sections. -/
theorem hom_inv_app {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (r : Γ(N, U)) :
    e.hom.app U (e.inv.app U r) = r := by
  rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, e.inv_hom_id]
  rfl

/-- Functions are recovered from their degree. -/
theorem coefficient_ofFunction (m : ℤ) {U : X.Opens} (r : Γ(X, U)) :
    coefficient m (ofFunction m r) = r := by
  unfold coefficient
  rw [show (ofFunction m r).component m = (ofFunction m r).2 from GradedSection.component_self _]
  exact hom_inv_app (singleObjXSelf (ComplexShape.up ℤ) m
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)) U r

/-- A section outside degree `m` has function zero. -/
theorem coefficient_of_ne (m : ℤ) {U : X.Opens} (x : GradedSection (functionsIn X m) U)
    (h : x.1 ≠ m) : coefficient m x = 0 := by
  unfold coefficient
  rw [GradedSection.component_of_ne _ h]
  exact map_zero _

/-- The coefficient is additive. -/
theorem coefficient_add (m : ℤ) {U : X.Opens} (k : ℤ) (v w : Γ((functionsIn X m).X k, U)) :
    coefficient m (⟨k, v + w⟩ : GradedSection (functionsIn X m) U) =
      coefficient m ⟨k, v⟩ + coefficient m ⟨k, w⟩ :=
  (congrArg _ (component_add k m v w)).trans (map_add _ _ _)

/-- The coefficient is linear. -/
theorem coefficient_smul (m : ℤ) {U : X.Opens} (k : ℤ) (r : Γ(X, U))
    (v : Γ((functionsIn X m).X k, U)) :
    coefficient m (⟨k, r • v⟩ : GradedSection (functionsIn X m) U) = r * coefficient m ⟨k, v⟩ :=
  (congrArg _ (component_smul k m r v)).trans (Modules.Hom.app_smul _ r _)

/-- A zero section has coefficient zero. -/
theorem coefficient_zero (m : ℤ) {U : X.Opens} (k : ℤ) :
    coefficient m (⟨k, 0⟩ : GradedSection (functionsIn X m) U) = 0 := by
  have h := coefficient_smul m k (0 : Γ(X, U)) (0 : Γ((functionsIn X m).X k, U))
  rwa [smul_zero, zero_mul] at h

/-- The coefficient commutes with restriction. -/
theorem coefficient_restrict (m : ℤ) {U V : X.Opens} (i : U ⟶ V)
    (y : GradedSection (functionsIn X m) V) :
    X.presheaf.map i.op (coefficient m y) = coefficient m (GradedSection.restrict i y) :=
  (NatTrans.naturality_apply (Modules.Hom.mapPresheaf (singleObjXSelf (ComplexShape.up ℤ) m
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)).hom) i.op _).symm.trans
      (congrArg _ (component_restrict i y m))

/-- The component in degree `n` of the function zero in degree `m`. -/
theorem component_ofFunction_zero {U : X.Opens} (m n : ℤ) :
    (ofFunction m (0 : Γ(X, U))).component n = 0 := by
  by_cases h : m = n
  · subst h
    exact (GradedSection.component_self (ofFunction m (0 : Γ(X, U)))).trans (map_zero _)
  · exact GradedSection.component_of_ne (ofFunction m (0 : Γ(X, U))) h

variable {ι : Type} [Fintype ι] [LinearOrder ι] (d : ι → ℤ)

/-- Changing one factor of a product of coefficients. -/
theorem prod_update_coefficient {U : X.Opens} (x : ∀ a, GradedSection (functionsIn X (d a)) U)
    (a : ι) (y : GradedSection (functionsIn X (d a)) U) :
    (∏ b, coefficient (d b) (Function.update x a y b)) =
      coefficient (d a) y * ∏ b ∈ Finset.univ.erase a, coefficient (d b) (x b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun b hb => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])

/-- The pullback along `f` of the product of functions placed in degrees `d a`, in the sum of these
degrees. -/
def functionProduct (f : Y ⟶ X) (m : ℤ) (hm : ∑ a, d a = m) :
    ComplexMultilinearMap f (fun a => functionsIn X (d a)) (functionsIn Y m) where
  app U x n := (ofFunction m ((f.app U).hom (∏ a, coefficient (d a) (x a)))).component n
  app_eq_zero U x n h := by
    by_cases hx : ∀ a, (x a).1 = d a
    · exact GradedSection.component_of_ne _ (by simpa [ofFunction, hx, hm] using h)
    · obtain ⟨a, ha⟩ := not_forall.1 hx
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (coefficient_of_ne _ _ ha), map_zero]
      exact component_ofFunction_zero m n
  map_add U x a k v w n := by
    simp only [fun y => prod_update_coefficient d x a y, coefficient_add, add_mul, map_add]
    exact (congrArg (fun t => GradedSection.component
      (⟨m, t⟩ : GradedSection (functionsIn Y m) (f ⁻¹ᵁ U)) n) (map_add _ _ _)).trans
        (component_add m n _ _)
  map_smul U x a k r v n := by
    simp only [fun y => prod_update_coefficient d x a y, coefficient_smul, mul_assoc, map_mul]
    exact (congrArg (fun t => GradedSection.component
      (⟨m, t⟩ : GradedSection (functionsIn Y m) (f ⁻¹ᵁ U)) n) (Modules.Hom.app_smul _ _ _)).trans
        (component_smul m n _ _)
  naturality {U V} i x n := by
    refine (component_restrict ((TopologicalSpace.Opens.map f.base).map i)
      (ofFunction m ((f.app V).hom (∏ a, coefficient (d a) (x a)))) n).trans ?_
    refine congrArg (fun t => GradedSection.component
      (⟨m, t⟩ : GradedSection (functionsIn Y m) (f ⁻¹ᵁ U)) n) ?_
    refine (NatTrans.naturality_apply (Modules.Hom.mapPresheaf (singleObjXSelf
      (ComplexShape.up ℤ) m (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)).inv)
        ((TopologicalSpace.Opens.map f.base).map i).op _).symm.trans (congrArg _ ?_)
    refine (ConcreteCategory.congr_hom (f.naturality i.op) _).symm.trans
      (congrArg (f.app U).hom ?_)
    exact (map_prod (X.presheaf.map i.op).hom _ _).trans
      (Finset.prod_congr rfl fun a _ => coefficient_restrict (d a) i (x a))
  leibniz U x n := by
    have hd : ∀ (Z : Scheme.{u}) c k l, (functionsIn Z c).d k l = 0 :=
      fun Z c k l => single_obj_d _ _ _ _ _
    refine Eq.trans (congrArg (fun φ => Modules.Hom.app φ _ _) (hd Y m n (n + 1))) ?_
    refine Eq.trans rfl (Finset.sum_eq_zero fun a _ => ?_).symm
    have hz : coefficient (d a) ((x a).differential) = 0 := by
      refine Eq.trans (congrArg (fun φ => coefficient (d a)
        (⟨(x a).1 + 1, Modules.Hom.app φ U (x a).2⟩ : GradedSection (functionsIn X (d a)) U))
        (hd X (d a) (x a).1 ((x a).1 + 1))) ?_
      exact coefficient_zero _ _
    rw [prod_update_coefficient d x a, hz, zero_mul, map_zero, component_ofFunction_zero]
    exact smul_zero _

/-- The value of the product on functions. -/
theorem functionProduct_value (f : Y ⟶ X) (m : ℤ) (hm : ∑ a, d a = m) (U : X.Opens)
    (r : ι → Γ(X, U)) :
    (functionProduct d f m hm).app U (fun a => ofFunction (d a) (r a)) m =
      (ofFunction m ((f.app U).hom (∏ a, r a))).2 := by
  refine Eq.trans (congrArg (fun t => (ofFunction m ((f.app U).hom t)).component m)
    (Finset.prod_congr rfl fun a _ => coefficient_ofFunction (d a) (r a))) ?_
  exact GradedSection.component_self _

end FurtherNotions.KFlatTuples

end
