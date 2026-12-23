import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Transfer

/-!
# Transforms along a twisted line

Let `L ⊣ R` be an adjunction between triangulated categories with `R` fully faithful, for instance
the direct image with proper supports along an affine line and its right adjoint. Let `t` and `t'`
be mutually inverse automorphisms of the source of `L`, and let `Φ K` be `L (t (R K))⟦-2⟧`, for
instance the Fourier transform in one variable. Let `Φ'` be the transform for `t'`, and suppose that
the two transforms are mutually inverse, up to a shift, on a triangulated subcategory.

## Main results

* `bijective_map_transform`: the transform is fully faithful on the subcategory.
* `prop_transform`: the transform is exact up to a shift.
* `isStoutIn_transform_iff`: the transform preserves stout objects up to a shift.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

/-! ### Mutually inverse functors -/

section

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- A functor with a left inverse is injective on morphisms. -/
theorem injective_map_of_isIso_app (e : F ⋙ G ⟶ 𝟭 C) {K K' : C} [IsIso (e.app K)] :
    Function.Injective (F.map : (K ⟶ K') → _) := fun f g h ↦
  (cancel_epi (e.app K)).1 ((e.naturality f).symm.trans
    ((congrArg (G.map · ≫ e.app K') h).trans (e.naturality g)))

/-- Functors that are mutually inverse on some objects are fully faithful there. -/
theorem bijective_map_of_isIso_app (e : F ⋙ G ⟶ 𝟭 C) (e' : G ⋙ F ⟶ 𝟭 D) {K K' : C}
    [IsIso (e.app K)] [IsIso (e.app K')] [IsIso (e'.app (F.obj K))] :
    Function.Bijective (F.map : (K ⟶ K') → _) :=
  ⟨injective_map_of_isIso_app e, fun g ↦ ⟨inv (e.app K) ≫ G.map g ≫ e.app K',
    injective_map_of_isIso_app e' ((cancel_mono (e.app K')).1
      ((e.naturality _).trans (IsIso.hom_inv_id_assoc _ _)))⟩⟩

variable [HasShift C ℤ] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [R.Full] [R.Faithful] {t t' : D ⥤ D}
  {Φ Φ' : C ⥤ C} (u : R ⋙ t ⋙ L ≅ Φ ⋙ shiftFunctor C (2 : ℤ)) (a : t ⋙ L ⋙ Φ' ⟶ L)

/-- The transform `Φ'` is a left inverse of the transform `Φ` up to a shift. -/
def transformHom : (Φ ⋙ shiftFunctor C (2 : ℤ)) ⋙ Φ' ⟶ 𝟭 C :=
  Functor.whiskerRight u.inv Φ' ≫ Functor.whiskerLeft R a ≫ adj.counit

/-- The components of `transformHom`. -/
theorem isIso_transformHom_app {K : C} [IsIso (a.app (R.obj K))] :
    IsIso ((transformHom adj u a).app K) := by
  have : (transformHom adj u a).app K = Φ'.map (u.inv.app K) ≫ a.app (R.obj K) ≫
    adj.counit.app K := rfl
  rw [this]
  infer_instance

variable [Φ.CommShift ℤ] (u' : R ⋙ t' ⋙ L ≅ Φ' ⋙ shiftFunctor C (2 : ℤ)) (a' : t' ⋙ L ⋙ Φ ⟶ L)

/-- The transform `Φ'` is a right inverse of the transform `Φ` up to a shift. -/
def transformHom' : Φ' ⋙ Φ ⋙ shiftFunctor C (2 : ℤ) ⟶ 𝟭 C :=
  Functor.whiskerLeft Φ' (Φ.commShiftIso (2 : ℤ)).inv ≫ transformHom adj u' a'

/-- The components of `transformHom'`. -/
theorem isIso_transformHom'_app {K : C} [IsIso (a'.app (R.obj K))] :
    IsIso ((transformHom' adj u' a').app K) := by
  have := isIso_transformHom_app adj u' a' (K := K)
  have : (transformHom' adj u' a').app K = (Φ.commShiftIso (2 : ℤ)).inv.app (Φ'.obj K) ≫
    (transformHom adj u' a').app K := rfl
  rw [this]
  infer_instance

variable {P : ObjectProperty C} (ha : ∀ K, P K → IsIso (a.app (R.obj K)))
  (ha' : ∀ K, P K → IsIso (a'.app (R.obj K))) (hΦ : ∀ K, P K → P (Φ.obj K))

include adj u u' ha ha' hΦ in
/-- The transform is fully faithful where it is invertible. -/
theorem bijective_map_transform [P.IsStableUnderShift ℤ] {K K' : C} (hK : P K) (hK' : P K') :
    Function.Bijective (Φ.map : (K ⟶ K') → _) := by
  have := ha K hK
  have := ha K' hK'
  have : IsIso (a'.app (R.obj ((Φ ⋙ shiftFunctor C (2 : ℤ)).obj K))) :=
    ha' _ (P.le_shift (2 : ℤ) _ (hΦ K hK))
  have := isIso_transformHom_app adj u a (K := K)
  have := isIso_transformHom_app adj u a (K := K')
  have := isIso_transformHom'_app adj u' a' (K := (Φ ⋙ shiftFunctor C (2 : ℤ)).obj K)
  exact (Function.Bijective.of_comp_iff' (f := (shiftFunctor C (2 : ℤ)).map)
    (Functor.FullyFaithful.map_bijective (.ofFullyFaithful _) _ _) _).1
      (bijective_map_of_isIso_app (transformHom adj u a) (transformHom' adj u' a'))

end

/-! ### Exactness -/

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [L.CommShift ℤ]
  [L.IsTriangulated] [R.Full] [R.Faithful] {t t' : D ⥤ D} (e : t ⋙ t' ≅ 𝟭 D) (e' : t' ⋙ t ≅ 𝟭 D)
  [t'.CommShift ℤ] [t'.IsTriangulated]

/-- The adjunction for the twisted line. -/
def twistAdjunction : t' ⋙ L ⊣ R ⋙ t :=
  (CategoryTheory.Equivalence.mk t' t e'.symm e).toAdjunction.comp adj

variable {S : ObjectProperty D} [S.IsClosedUnderIsomorphisms]
  (hS : ∀ ⦃E' E : D⦄ (i : E' ⟶ E) (δ : R.obj (L.obj E) ⟶ E'⟦(1 : ℤ)⟧),
    Triangle.mk i (adj.unit.app E) δ ∈ distTriang D → S E → S E')
  (ht : ∀ K, S K → S (t.obj K)) (ht' : ∀ K, S K → S (t'.obj K))

include hS ht ht' in
/-- If `S` is closed under the fibres of the units of `L ⊣ R` and invariant under the automorphism,
then it is closed under the fibres of the units of the twisted adjunction. -/
theorem prop_of_distTriang_twist {E' E : D} {i : E' ⟶ E}
    {δ : (R ⋙ t).obj ((t' ⋙ L).obj E) ⟶ E'⟦(1 : ℤ)⟧}
    (h : Triangle.mk i ((twistAdjunction adj e e').unit.app E) δ ∈ distTriang D) (hE : S E) :
    S E' := by
  have : t.Full := (CategoryTheory.Equivalence.mk t' t e'.symm e).full_inverse
  have : t.Faithful := (CategoryTheory.Equivalence.mk t' t e'.symm e).faithful_inverse
  obtain ⟨δ', h'⟩ := exists_distTriang_unit_of_isZero adj (t'.map_distinguished _ h)
    (isZero_fibre (twistAdjunction adj e e') h) ⟨_, ⟨(e.app _).symm⟩⟩
  exact S.prop_of_iso (e'.app E') (ht _ (hS _ _ h' (ht' _ hE)))

variable [IsTriangulated D] [S.IsTriangulatedClosed₂] [R.CommShift ℤ] [R.IsTriangulated]
  [t.CommShift ℤ] [t.IsTriangulated] (hS₁ : ∀ K, S K → S (K⟦(1 : ℤ)⟧))

include e e' hS ht ht' hS₁ in
/-- The transform is exact on objects where it is invertible. -/
theorem prop_obj_of_twist {K : C}
    (i : L.obj (t'.obj (R.obj (L.obj (t.obj (R.obj K))))) ≅ K⟦(2 : ℤ)⟧) (hK : S (R.obj K)) :
    S ((R.obj (L.obj (t.obj (R.obj K))))⟦(-1 : ℤ)⟧) := by
  have : t.Full := (CategoryTheory.Equivalence.mk t' t e'.symm e).full_inverse
  have : t.Faithful := (CategoryTheory.Equivalence.mk t' t e'.symm e).faithful_inverse
  refine prop_shift_obj_obj_obj (twistAdjunction adj e e') adj S
    (fun _ _ _ _ h hE ↦ prop_of_distTriang_twist adj e e' hS ht ht' h hE) hS (K := K) (ht _ hK) ?_
  exact S.prop_of_iso ((shiftFunctor D (-1 : ℤ)).mapIso ((R ⋙ t).mapIso i ≪≫
    ((R ⋙ t).commShiftIso (2 : ℤ)).app K) ≪≫
    ((shiftFunctorAdd' D (2 : ℤ) (-1) 1 (by simp)).app _).symm).symm (hS₁ _ (ht _ hK))

variable {Φ Φ' : C ⥤ C} [Φ.CommShift ℤ] (u : R ⋙ t ⋙ L ≅ Φ ⋙ shiftFunctor C (2 : ℤ))
  (u' : R ⋙ t' ⋙ L ≅ Φ' ⋙ shiftFunctor C (2 : ℤ)) (a : t ⋙ L ⋙ Φ' ⟶ L) (a' : t' ⋙ L ⋙ Φ ⟶ L)
  {P : ObjectProperty C} (ha : ∀ K, P K → IsIso (a.app (R.obj K)))
  (ha' : ∀ K, P K → IsIso (a'.app (R.obj K))) (hΦ : ∀ K, P K → P (Φ.obj K))
  (hΦ' : ∀ K, P K → P (Φ'.obj K)) {S₀ : ObjectProperty C} [S₀.IsClosedUnderIsomorphisms]
  (hR : ∀ K, S ((R.obj K)⟦(-1 : ℤ)⟧) ↔ S₀ K)

include e e' hS ht ht' hS₁ u u' ha hR in
/-- The transform is exact up to a shift. -/
theorem prop_transform [P.IsStableUnderShift ℤ] {K : C} (hK : P K) (h : S₀ K) :
    S₀ ((Φ.obj K)⟦(1 : ℤ)⟧) := by
  have := ha _ (P.le_shift (-1 : ℤ) _ hK)
  have := isIso_transformHom_app adj u a (K := K⟦(-1 : ℤ)⟧)
  have := prop_obj_of_twist adj e e' hS ht ht' hS₁ (K := K⟦(-1 : ℤ)⟧)
    (u'.app _ ≪≫ (shiftFunctor C (2 : ℤ)).mapIso (Φ'.mapIso (u.app _) ≪≫
      asIso ((transformHom adj u a).app (K⟦(-1 : ℤ)⟧))))
    (S.prop_of_iso ((R.commShiftIso (-1 : ℤ)).symm.app K) ((hR K).2 h))
  exact S₀.prop_of_iso (u.app _ ≪≫ (shiftFunctor C (2 : ℤ)).mapIso
    ((Φ.commShiftIso (-1 : ℤ)).app K) ≪≫
      ((shiftFunctorAdd' C (-1 : ℤ) 2 1 (by simp)).app _).symm) ((hR _).1 this)

variable [Φ'.CommShift ℤ] [Φ'.IsTriangulated] [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

include e e' hS ht ht' hS₁ u u' ha ha' hΦ hΦ' hR in
/-- The transform sends stout objects to stout objects up to a shift. -/
theorem IsStoutIn.transform {K : C} (hK : IsStoutIn P S₀ K) :
    IsStoutIn P S₀ ((Φ.obj K)⟦(1 : ℤ)⟧) := by
  let i (K : C) : ((R ⋙ t ⋙ L).obj K)⟦(-1 : ℤ)⟧ ≅ (Φ.obj K)⟦(1 : ℤ)⟧ :=
    (shiftFunctor C (-1 : ℤ)).mapIso (u.app K) ≪≫
      ((shiftFunctorAdd' C (2 : ℤ) (-1) 1 (by simp)).app _).symm
  have h₁ : IsStoutIn P (S₀.shift (-1 : ℤ)) ((R ⋙ t ⋙ L).obj K) := by
    refine IsStoutIn.obj (F := R ⋙ t ⋙ L) (G := Φ')
      (Functor.whiskerRight u.hom Φ' ≫ transformHom adj u a)
      (Functor.whiskerLeft Φ' u.hom ≫ transformHom' adj u' a') (fun K hK ↦ ?_) (fun K hK ↦ ?_)
      (fun K hK ↦ P.prop_of_iso (u.app K).symm (P.le_shift (2 : ℤ) _ (hΦ K hK))) hΦ'
      (fun K hK h ↦ ?_) (fun K hK h ↦ ?_) hK
    · have := ha K hK
      have := isIso_transformHom_app adj u a (K := K)
      rw [NatTrans.comp_app, Functor.whiskerRight_app]
      infer_instance
    · have := ha' K hK
      have := isIso_transformHom'_app adj u' a' (K := K)
      rw [NatTrans.comp_app, Functor.whiskerLeft_app]
      infer_instance
    · exact S₀.prop_of_iso (i K).symm
        (prop_transform adj e e' hS ht ht' hS₁ u u' a ha hR hK h)
    · exact S₀.prop_of_iso ((shiftFunctor C (1 : ℤ)).mapIso ((Φ'.commShiftIso (-1 : ℤ)).app K) ≪≫
        (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).app _) (prop_transform adj e' e hS ht' ht hS₁
          u' u a' ha' hR (P.le_shift (-1 : ℤ) _ hK) h)
  exact h₁.shift.of_iso (i K)

variable [Φ.IsTriangulated]

include e e' hS ht ht' hS₁ u u' ha ha' hΦ hΦ' hR in
/-- The transform preserves stout objects up to a shift. -/
theorem isStoutIn_transform_iff {K : C} (hK : P K) :
    IsStoutIn P S₀ ((Φ.obj K)⟦(1 : ℤ)⟧) ↔ IsStoutIn P S₀ K := by
  refine ⟨fun h ↦ ?_, .transform adj e e' hS ht ht' hS₁ u u' a a' ha ha' hΦ hΦ' hR⟩
  have := ha K hK
  have := isIso_transformHom_app adj u a (K := K)
  exact (IsStoutIn.transform adj e' e hS ht' ht hS₁ u' u a' a ha' ha hΦ' hΦ hR h).of_iso
    (((Φ'.commShiftIso (1 : ℤ)).symm.app _ ≪≫ Φ'.mapIso
      ((shiftFunctorAdd' C (1 : ℤ) 1 2 (by simp)).symm.app _)) ≪≫
        asIso ((transformHom adj u a).app K))

end ComparisonTheorems.GeometricCanonicalBasis
