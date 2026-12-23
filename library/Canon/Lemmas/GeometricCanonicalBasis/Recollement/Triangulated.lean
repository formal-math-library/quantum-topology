import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Recollement of triangulated categories

Let `L ⊣ I` and `R ⊣ J` be the restriction to and the direct image from a closed subspace and its
open complement. We show that `I` has a right adjoint `S`, that `R` has a left adjoint `E` and that
every object `K` lies in exact triangles `E R K ⟶ K ⟶ I L K` and `I S K ⟶ K ⟶ J R K`.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D D₁ D₂ : Type*} [Category* D] [Category* D₁] [Category* D₂]

/-- Two functors `L : D ⥤ D₁` and `R : D ⥤ D₂` form a recollement if they have fully faithful right
adjoints, `R` vanishes on the image of the right adjoint of `L`, and every object at which both
vanish is zero. -/
structure IsRecollement {L : D ⥤ D₁} {I : D₁ ⥤ D} {R : D ⥤ D₂} {J : D₂ ⥤ D} (adj : L ⊣ I)
    (adj' : R ⊣ J) : Prop where
  full : I.Full
  faithful : I.Faithful
  full' : J.Full
  faithful' : J.Faithful
  isZero_obj (M : D₁) : IsZero (R.obj (I.obj M))
  isZero_of_isZero {K : D} : IsZero (L.obj K) → IsZero (R.obj K) → IsZero K

section

variable {L : D ⥤ D₁} {I : D₁ ⥤ D} {R : D ⥤ D₂} {J : D₂ ⥤ D} {adj : L ⊣ I} {adj' : R ⊣ J}
  (h : IsRecollement adj adj') [HasZeroMorphisms D₁]

include h

/-- The left adjoint of the restriction to the open subspace vanishes on the closed subspace. -/
theorem IsRecollement.isZero_obj_leftAdjoint {E : D₂ ⥤ D} (adj'' : E ⊣ R) (V : D₂) :
    IsZero (L.obj (E.obj V)) :=
  (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv _ _).injective
    ((adj''.homEquiv _ _).injective ((h.isZero_obj _).eq_of_tgt _ _)))

/-- The right adjoint of the direct image from the closed subspace vanishes on the direct images
from the open subspace. -/
theorem IsRecollement.isZero_obj_rightAdjoint {S : D ⥤ D₁} (adj'' : I ⊣ S) (V : D₂) :
    IsZero (S.obj (J.obj V)) :=
  (IsZero.iff_id_eq_zero _).2 ((adj''.homEquiv _ _).symm.injective
    ((adj'.homEquiv _ _).symm.injective ((h.isZero_obj _).eq_of_src _ _)))

end

variable [Preadditive D] [HasShift D ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]

/-- There are no morphisms to the shifts of a value of the right adjoint from an object at which the
left adjoint vanishes. -/
theorem eq_zero_of_adjunction {L : D ⥤ D₁} {I : D₁ ⥤ D} [I.CommShift ℤ] (adj : L ⊣ I) {K K' : D}
    (hK : IsZero (L.obj K)) [IsIso (adj.unit.app K')] (n : ℤ) (f : K ⟶ K'⟦n⟧) : f = 0 := by
  rw [← cancel_mono ((adj.unit.app K')⟦n⟧' ≫ (I.commShiftIso n).inv.app (L.obj K')), zero_comp]
  exact (adj.homEquiv _ _).symm.injective (hK.eq_of_src _ _)

variable [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section Triangle

variable {T : Triangle D} (hT : T ∈ distTriang D) {X : D}

include hT

/-- If there are no morphisms from `X` to the shifts of the third object of an exact triangle, then
the morphisms to the first two agree. -/
theorem bijective_comp_mor₁ (h : ∀ (n : ℤ) (f : X ⟶ T.obj₃⟦n⟧), f = 0) :
    Function.Bijective fun f : X ⟶ T.obj₁ ↦ f ≫ T.mor₁ := by
  refine ⟨fun f g hfg ↦ sub_eq_zero.1 ?_, fun f ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hfg))
    exact ha.trans ((congrArg (· ≫ T.invRotate.mor₁) (h (-1) a)).trans zero_comp)
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f <| by
      rw [← cancel_mono ((shiftFunctorZero D ℤ).inv.app T.obj₃), zero_comp, h 0 (_ ≫ _)]
    exact ⟨g, hg.symm⟩

/-- If there are no morphisms from `X` to the shifts of the first object of an exact triangle, then
the morphisms to the other two agree. -/
theorem bijective_comp_mor₂ (h : ∀ (n : ℤ) (f : X ⟶ T.obj₁⟦n⟧), f = 0) :
    Function.Bijective fun f : X ⟶ T.obj₂ ↦ f ≫ T.mor₂ := by
  refine ⟨fun f g hfg ↦ sub_eq_zero.1 ?_, fun f ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT (f - g)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hfg))
    have : a = 0 := by
      rw [← cancel_mono ((shiftFunctorZero D ℤ).inv.app T.obj₁), zero_comp, h 0 (_ ≫ _)]
    rw [ha, this, zero_comp]
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT f (h 1 _)
    exact ⟨g, hg.symm⟩

omit hT in
/-- The first object of an exact triangle may be replaced by an isomorphic one. -/
theorem exists_distTriang_of_iso {Y Z X' : D} {f : X ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g k ∈ distTriang D) (e : X' ≅ X) :
    ∃ δ, Triangle.mk (e.hom ≫ f) g δ ∈ distTriang D :=
  ⟨k ≫ (shiftFunctor D 1).map e.inv, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e (Iso.refl Y) (Iso.refl Z) (Category.comp_id _)
      ((Category.comp_id g).trans (Category.id_comp g).symm) <| by
        have h : (k ≫ (shiftFunctor D 1).map e.inv) ≫ (shiftFunctor D 1).map e.hom = 𝟙 Z ≫ k := by
          rw [Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
            Category.comp_id, Category.id_comp]
        exact h)⟩

end Triangle

section Fibre

variable {R : D ⥤ D₂} {J : D₂ ⥤ D} (adj' : R ⊣ J)

variable [J.Full] [J.Faithful] {K X : D} {f : X ⟶ K} {g : J.obj (R.obj K) ⟶ X⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f (adj'.unit.app K) g ∈ distTriang D)

include hT

/-- A morphism to `K` from an object at which `R` vanishes factors uniquely through the fibre of the
unit of an adjunction `R ⊣ J`. -/
theorem bijective_comp_fibre [J.CommShift ℤ] {Y : D} (hY : IsZero (R.obj Y)) :
    Function.Bijective fun k : Y ⟶ X ↦ k ≫ f :=
  bijective_comp_mor₁ hT (eq_zero_of_adjunction adj' hY (K' := J.obj (R.obj K)))

/-- The fibre of the unit of an adjunction `R ⊣ J` vanishes under `R`. -/
theorem isZero_fibre [Preadditive D₂] [HasZeroObject D₂] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
    [Pretriangulated D₂] [R.CommShift ℤ] [R.IsTriangulated] : IsZero (R.obj X) :=
  (Triangle.isZero₁_iff_isIso₂ _ (R.map_distinguished _ hT)).2
    (inferInstanceAs (IsIso (R.map (adj'.unit.app K))))

end Fibre

namespace IsRecollement

variable [Preadditive D₁] [Preadditive D₂] [HasZeroObject D₁] [HasZeroObject D₂]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
  [Pretriangulated D₁] [Pretriangulated D₂]
  {L : D ⥤ D₁} {I : D₁ ⥤ D} {R : D ⥤ D₂} {J : D₂ ⥤ D} {adj : L ⊣ I} {adj' : R ⊣ J}
  [L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated]
  (h : IsRecollement adj adj')

include h

/-- A morphism is an isomorphism if its restrictions are. -/
theorem isIso_of_isIso_map {K K' : D} (f : K ⟶ K') [IsIso (L.map f)] [IsIso (R.map f)] :
    IsIso f := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h.isZero_of_isZero ?_ ?_)
  · exact (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).2 ‹_›
  · exact (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).2 ‹_›

/-- An object that vanishes on the open subspace is the direct image of its restriction to the
closed subspace. -/
theorem isIso_unit_app {K : D} (hK : IsZero (R.obj K)) : IsIso (adj.unit.app K) := by
  have := h.full
  have := h.faithful
  have : IsIso (R.map (adj.unit.app K)) :=
    ⟨0, hK.eq_of_src _ _, (h.isZero_obj _).eq_of_src _ _⟩
  exact h.isIso_of_isIso_map _

/-- The direct image from the closed subspace has a right adjoint. -/
theorem isLeftAdjoint [J.CommShift ℤ] : I.IsLeftAdjoint := by
  have := h.full
  have := h.faithful
  have := h.full'
  have := h.faithful'
  refine Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (funext fun K ↦ eq_true ?_)
  obtain ⟨X, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj'.unit.app K)
  have := h.isIso_unit_app (isZero_fibre adj' hT)
  exact Functor.RepresentableBy.isRepresentable (Y := L.obj X)
    { homEquiv := fun {M} ↦ (Functor.FullyFaithful.ofFullyFaithful I).homEquiv.trans
        (((asIso (adj.unit.app X)).symm.homToEquiv).trans
          (Equiv.ofBijective _ (bijective_comp_fibre adj' hT (h.isZero_obj M))))
      homEquiv_comp := fun {M M'} k k' ↦ by
        simp [Functor.FullyFaithful.homEquiv] }

/-- The exact triangle of the right adjoint of the direct image from the closed subspace. -/
theorem exists_triangle_unit [J.CommShift ℤ] {S : D ⥤ D₁} (adj'' : I ⊣ S) (K : D) :
    ∃ δ, Triangle.mk (adj''.counit.app K) (adj'.unit.app K) δ ∈ distTriang D := by
  have := h.full
  have := h.faithful
  have := h.full'
  have := h.faithful'
  obtain ⟨X, (f : X ⟶ K), g, hT⟩ := distinguished_cocone_triangle₁ (adj'.unit.app K)
  have hX := isZero_fibre adj' hT
  have := h.isIso_unit_app hX
  obtain ⟨e, he⟩ := (bijective_comp_fibre adj' hT (h.isZero_obj (S.obj K))).2 (adj''.counit.app K)
  let u : X ≅ I.obj (L.obj X) := asIso (adj.unit.app X)
  let k : X ⟶ I.obj (S.obj K) := u.hom ≫ I.map (adj''.homEquiv _ _ (u.inv ≫ f))
  have hk : k ≫ adj''.counit.app K = f := by
    have : I.map (adj''.homEquiv _ _ (u.inv ≫ f)) ≫ adj''.counit.app K = u.inv ≫ f :=
      (adj''.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [Category.assoc, this, u.hom_inv_id_assoc]
  have : IsIso e := by
    refine ⟨k, ?_, (bijective_comp_fibre adj' hT hX).1 ?_⟩
    · obtain ⟨k', hk'⟩ := I.map_surjective (e ≫ k)
      have : k' = 𝟙 _ := (adj''.homEquiv _ _).symm.injective <| by
        rw [adj''.homEquiv_counit, adj''.homEquiv_counit, hk', Category.assoc, hk]
        simpa using he
      rw [← hk', this, I.map_id]
    · change (k ≫ e) ≫ f = 𝟙 X ≫ f
      rw [Category.assoc, Category.id_comp]
      exact (congrArg (k ≫ ·) he).trans hk
  obtain ⟨δ, hδ⟩ := exists_distTriang_of_iso hT (asIso e)
  exact ⟨δ, by rwa [← he]⟩

section

variable [I.CommShift ℤ]

/-- The restriction to the open subspace is fully faithful on morphisms from an object that vanishes
on the closed subspace. -/
theorem bijective_map {X : D} (hX : IsZero (L.obj X)) (K : D) :
    Function.Bijective (R.map : (X ⟶ K) → _) := by
  have := h.full'
  have := h.faithful'
  obtain ⟨W, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj'.unit.app K)
  have := h.isIso_unit_app (isZero_fibre adj' hT)
  have hK : Function.Bijective fun k : X ⟶ K ↦ k ≫ adj'.unit.app K :=
    bijective_comp_mor₂ hT (eq_zero_of_adjunction adj hX (K' := W))
  convert (adj'.homEquiv _ _).symm.bijective.comp hK
  ext k
  simp [Adjunction.homEquiv_counit]

/-- The restriction to the open subspace has a left adjoint. -/
theorem isRightAdjoint : R.IsRightAdjoint := by
  have := h.full
  have := h.faithful
  have := h.full'
  have := h.faithful'
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun V ↦ eq_true ?_)
  obtain ⟨X, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app (J.obj V))
  have hf : IsIso (R.map f) := (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).1
    (h.isZero_obj _)
  exact Functor.CorepresentableBy.isCorepresentable (X := X)
    { homEquiv := fun {K} ↦ (Equiv.ofBijective _ (h.bijective_map (isZero_fibre adj hT) K)).trans
        (asIso (R.map f) ≪≫ asIso (adj'.counit.app V)).homFromEquiv
      homEquiv_comp := fun {M M'} k k' ↦ by
        simp }

/-- The exact triangle of the left adjoint of the restriction to the open subspace. -/
theorem exists_triangle_counit {E : D₂ ⥤ D} (adj'' : E ⊣ R) (K : D) :
    ∃ δ, Triangle.mk (adj''.counit.app K) (adj.unit.app K) δ ∈ distTriang D := by
  have := h.full
  have := h.faithful
  have := h.full'
  have := h.faithful'
  obtain ⟨X, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app K)
  have hX := isZero_fibre adj hT
  have hE := h.isZero_obj_leftAdjoint adj'' (R.obj K)
  obtain ⟨e, he : e ≫ f = _⟩ := (bijective_comp_fibre adj hT hE).2 (adj''.counit.app K)
  have hf : IsIso (R.map f) := (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).1
    (h.isZero_obj _)
  have : IsIso e := by
    have : IsIso (L.map e) := ⟨0, hE.eq_of_src _ _, hX.eq_of_src _ _⟩
    let t : Adjunction.Triple E R J := ⟨adj'', adj'⟩
    have := (t.fullyFaithfulEquiv.symm (.ofFullyFaithful J)).full
    have := (t.fullyFaithfulEquiv.symm (.ofFullyFaithful J)).faithful
    have : IsIso (R.map e ≫ R.map f) := by
      rw [← R.map_comp]
      exact he ▸ (inferInstance : IsIso (R.map (adj''.counit.app K)))
    have : IsIso (R.map e) := IsIso.of_isIso_comp_right _ (R.map f)
    exact h.isIso_of_isIso_map e
  obtain ⟨δ, hδ⟩ := exists_distTriang_of_iso hT (asIso e)
  exact ⟨δ, by rwa [← he]⟩

end

end IsRecollement

end ComparisonTheorems.GeometricCanonicalBasis
