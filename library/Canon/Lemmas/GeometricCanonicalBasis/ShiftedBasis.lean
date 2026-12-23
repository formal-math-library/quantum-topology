import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Objects that are the sum of an object and one of its shifts

Two morphisms `u : S ⟶ P` and `x : S ⟶ P⟦n⟧` are a basis of `P` over `S` if they make `P` the sum
of `S` and `S⟦-n⟧`. The example that we have in mind is the direct image `P` of the constant sheaf
on a bundle of projective lines: then `u` is the unit and `x` a class of degree two.
-/

open CategoryTheory Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D] [HasShift C ℤ] [HasShift D ℤ]

/-- The morphisms `u : S ⟶ P` and `x : S ⟶ P⟦n⟧` make `P` the sum of `S` and `S⟦-n⟧`. -/
def IsShiftedBasis {S P : C} {n : ℤ} (u : S ⟶ P) (x : ShiftedHom S P n) : Prop :=
  IsIso (biprod.desc (u⟦n⟧' ) x)

variable {S S' P P' : C} {n : ℤ} {u : S ⟶ P} {x : ShiftedHom S P n}

/-- A functor takes a basis to a basis if and only if it takes the isomorphism of the definition
to an isomorphism. -/
theorem isShiftedBasis_map_iff (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] :
    IsShiftedBasis (F.map u) (x.map F) ↔ IsIso (F.map (biprod.desc (u⟦n⟧' ) x)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let c (T : C) : F.obj (T⟦n⟧) ≅ (F.obj T)⟦n⟧ := (F.commShiftIso n).app T
  have h1 : F.map (biprod.desc (u⟦n⟧' ) x) ≫ (c P).hom = (F.mapBiprod _ _).hom ≫
      (biprod.mapIso (c S) (Iso.refl (F.obj S))).hom ≫ biprod.desc ((F.map u)⟦n⟧' ) (x.map F) := by
    rw [← biprod.mapBiprod_hom_desc, Category.assoc]
    congr 1
    ext
    · rw [biprod.inl_desc_assoc, biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc]
      exact F.commShiftIso_hom_naturality u n
    · simp [c, ShiftedHom.map]
  rw [← isIso_comp_right_iff _ (c P).hom, h1, isIso_comp_left_iff, isIso_comp_left_iff]
  rfl

/-- Isomorphisms take a basis to a basis. -/
theorem isShiftedBasis_iff_of_iso (a : S ≅ S') (b : P ≅ P') {u' : S' ⟶ P'}
    {x' : ShiftedHom S' P' n} (hu : u ≫ b.hom = a.hom ≫ u') (hx : x ≫ b.hom⟦n⟧' = a.hom ≫ x') :
    IsShiftedBasis u x ↔ IsShiftedBasis u' x' := by
  have h1 : biprod.desc (u⟦n⟧' ) x ≫ b.hom⟦n⟧' =
      biprod.map (a.hom⟦n⟧' ) a.hom ≫ biprod.desc (u'⟦n⟧' ) x' := by
    ext
    · simp [← Functor.map_comp, hu]
    · simp [hx]
  have h2 : IsIso (biprod.map (a.hom⟦n⟧' ) a.hom) :=
    (biprod.mapIso ((shiftFunctor C n).mapIso a) a).isIso_hom
  rw [IsShiftedBasis, ← isIso_comp_right_iff _ (b.hom⟦n⟧' ), h1, isIso_comp_left_iff]
  rfl

namespace IsShiftedBasis

/-- A multiple of the second member of a basis is as good as this member. -/
theorem smul {K : Type*} [Field K] [Linear K C] (h : IsShiftedBasis u x) {a : K} (ha : a ≠ 0) :
    IsShiftedBasis u (a • x) := by
  have : IsIso (biprod.desc (u⟦n⟧' ) x) := h
  have h1 : biprod.desc (u⟦n⟧' ) (a • x) =
      biprod.map (𝟙 _) (a • 𝟙 _) ≫ biprod.desc (u⟦n⟧' ) x := by
    ext <;> simp
  have h2 : IsIso (biprod.map (𝟙 (S⟦n⟧)) (a • 𝟙 S)) :=
    (biprod.mapIso (Iso.refl _) ⟨a • 𝟙 S, a⁻¹ • 𝟙 S, by simp [smul_smul, ha],
      by simp [smul_smul, ha]⟩).isIso_hom
  rw [IsShiftedBasis, h1]
  infer_instance

section Shift

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The morphisms to `P` in terms of a basis. -/
theorem bijective (h : IsShiftedBasis u x) (T : C) {m m' : ℤ} (hm : n + m' = m) :
    Function.Bijective fun y : ShiftedHom T S m × ShiftedHom T S m' =>
      y.1 ≫ u⟦m⟧' + y.2.comp x hm := by
  have : IsIso (biprod.desc (u⟦n⟧' ) x) := h
  let e : (S⟦n⟧ ⊞ S)⟦m'⟧ ≅ P⟦m⟧ := (shiftFunctor C m').mapIso (asIso (biprod.desc (u⟦n⟧' ) x)) ≪≫
    ((shiftFunctorAdd' C n m' m hm).app P).symm
  let f : S⟦m⟧ ≅ S⟦n⟧⟦m'⟧ := (shiftFunctorAdd' C n m' m hm).app S
  have key (a : T ⟶ S⟦m⟧) (b : T ⟶ S⟦m'⟧) : a ≫ u⟦m⟧' + ShiftedHom.comp b x hm =
      (a ≫ f.hom ≫ biprod.inl⟦m'⟧' + b ≫ biprod.inr⟦m'⟧' ) ≫ e.hom := by
    have h1 := (shiftFunctorAdd' C n m' m hm).hom.naturality u
    simp only [f, e, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Iso.app_inv,
      Iso.app_hom, Preadditive.add_comp, Category.assoc, ← Functor.map_comp_assoc, biprod.inl_desc,
      biprod.inr_desc, ShiftedHom.comp]
    simp [← reassoc_of% h1]
  have h2 : (biprod.fst (X := S⟦n⟧) (Y := S))⟦m'⟧' ≫ biprod.inl⟦m'⟧' +
      (biprod.snd (X := S⟦n⟧) (Y := S))⟦m'⟧' ≫ biprod.inr⟦m'⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
      CategoryTheory.Functor.map_id]
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [key, cancel_mono] at hab
    have h3 := hab =≫ biprod.fst⟦m'⟧'
    have h4 := hab =≫ biprod.snd⟦m'⟧'
    simp only [Preadditive.add_comp, Category.assoc, ← Functor.map_comp, biprod.inl_fst,
      biprod.inr_fst, biprod.inl_snd, biprod.inr_snd, CategoryTheory.Functor.map_id,
      Functor.map_zero, comp_zero, add_zero, zero_add, Category.comp_id, cancel_mono] at h3 h4
    exact Prod.ext h3 h4
  · intro c
    refine ⟨(c ≫ e.inv ≫ biprod.fst⟦m'⟧' ≫ f.inv, c ≫ e.inv ≫ biprod.snd⟦m'⟧' ), (key _ _).trans ?_⟩
    simp only [Category.assoc, f.inv_hom_id_assoc]
    rw [← Preadditive.comp_add, ← Preadditive.comp_add, h2, Category.comp_id, Category.assoc,
      e.inv_hom_id, Category.comp_id]

/-- The projections that belong to a basis `u`, `u.comp y` with a class `y` of `P`. -/
theorem exists_projections {y : ShiftedHom P P n}
    (h : IsShiftedBasis u ((ShiftedHom.mk₀ (0 : ℤ) rfl u).comp y (add_zero n))) :
    ∃ (r : ShiftedHom P S (0 : ℤ)) (p : ShiftedHom P S (-n)),
      r.comp (ShiftedHom.mk₀ (0 : ℤ) rfl u) (zero_add 0) +
          p.comp ((ShiftedHom.mk₀ (0 : ℤ) rfl u).comp y (add_zero n)) (add_neg_cancel n) =
        ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 P) ∧
      ((ShiftedHom.mk₀ (0 : ℤ) rfl u).comp y (add_zero n)).comp p (neg_add_cancel n) =
        ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 S) ∧
      (ShiftedHom.mk₀ (0 : ℤ) rfl u).comp p (add_zero (-n)) = 0 := by
  set v := ShiftedHom.mk₀ (0 : ℤ) rfl u with hv
  set x := v.comp y (add_zero n) with hx
  have huniq {T : C} {m m' : ℤ} (hm : n + m' = m) {a a' : ShiftedHom T S m}
      {b b' : ShiftedHom T S m'}
      (e : a.comp v (zero_add m) + b.comp x hm = a'.comp v (zero_add m) + b'.comp x hm) :
      a = a' ∧ b = b' := by
    rw [hv, ShiftedHom.comp_mk₀, ShiftedHom.comp_mk₀] at e
    exact Prod.ext_iff.1 ((h.bijective T hm).1 (a₁ := (a, b)) (a₂ := (a', b')) e)
  obtain ⟨⟨r, p⟩, hrp⟩ := (h.bijective P (add_neg_cancel n)).2 (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 P))
  simp only [← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl] at hrp
  refine ⟨r, p, hrp, ?_, ?_⟩
  · have h1 := congr(ShiftedHom.comp x $hrp (zero_add n))
    rw [ShiftedHom.comp_add, ShiftedHom.comp_mk₀_id,
      ← ShiftedHom.comp_assoc x r v (zero_add n) (zero_add 0) (by omega),
      ← ShiftedHom.comp_assoc x p x (neg_add_cancel n) (add_neg_cancel n) (by omega)] at h1
    refine (huniq (add_zero n) (a' := 0) (h1.trans ?_)).2
    rw [ShiftedHom.zero_comp, zero_add, ShiftedHom.mk₀_id_comp]
  · have h1 := congr(ShiftedHom.comp v $hrp (zero_add 0))
    rw [ShiftedHom.comp_add, ShiftedHom.comp_mk₀_id,
      ← ShiftedHom.comp_assoc v r v (zero_add 0) (zero_add 0) (by omega),
      ← ShiftedHom.comp_assoc v p x (add_zero (-n)) (add_neg_cancel n) (by omega)] at h1
    refine (huniq (add_neg_cancel n) (a' := ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 S)) (h1.trans ?_)).2
    rw [ShiftedHom.zero_comp, add_zero, ShiftedHom.mk₀_id_comp]

end Shift

end IsShiftedBasis

end ComparisonTheorems.GeometricCanonicalBasis
