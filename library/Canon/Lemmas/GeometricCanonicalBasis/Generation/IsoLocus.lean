import Canon.Lemmas.GeometricCanonicalBasis.Generation.WayOut
import Canon.Lemmas.GeometricCanonicalBasis.Truncation
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# The objects at which a natural transformation is an isomorphism

The objects at which a natural transformation between triangulated functors is an isomorphism form a
thick triangulated subcategory. It is closed under approximation if the functors are bounded below.
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory ZeroObject

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D E : Type*} [Category* D] [Category* E]

/-- The objects at which a natural transformation is an isomorphism. -/
def isoLocus {Φ Ψ : D ⥤ E} (α : Φ ⟶ Ψ) : ObjectProperty D := fun K ↦ IsIso (α.app K)

instance {Φ Ψ : D ⥤ E} (α : Φ ⟶ Ψ) : (isoLocus α).IsStableUnderRetracts where
  of_retract {K G} r (_ : IsIso (α.app G)) := by
    refine ⟨Ψ.map r.i ≫ inv (α.app G) ≫ Φ.map r.r, ?_, ?_⟩
    · rw [← α.naturality_assoc, IsIso.hom_inv_id_assoc, ← Φ.map_comp, r.retract, Φ.map_id]
    · rw [Category.assoc, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc, ← Ψ.map_comp,
        r.retract, Ψ.map_id]

section Triangulated

variable [HasZeroObject D] [HasZeroObject E] [Preadditive D] [Preadditive E] [HasShift D ℤ]
  [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E] {Φ Ψ : D ⥤ E} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]
  [Φ.IsTriangulated] [Ψ.IsTriangulated] (α : Φ ⟶ Ψ) [NatTrans.CommShift α ℤ]

instance : (isoLocus α).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, 0, (Φ.map_isZero (isZero_zero D)).eq_of_src _ _,
    (Ψ.map_isZero (isZero_zero D)).eq_of_src _ _⟩
  isStableUnderShiftBy n := ⟨fun K (_ : IsIso (α.app K)) ↦ by
    change IsIso (α.app (K⟦n⟧))
    rw [NatTrans.app_shift]
    infer_instance⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    let φ : Φ.mapTriangle.obj T ⟶ Ψ.mapTriangle.obj T :=
      { hom₁ := α.app _
        hom₂ := α.app _
        hom₃ := α.app _
        comm₁ := α.naturality _
        comm₂ := α.naturality _
        comm₃ := (Category.assoc _ _ _).trans ((congrArg (Φ.map T.mor₃ ≫ ·)
          (NatTrans.shift_app_comm α (1 : ℤ) T.obj₁)).trans (α.naturality_assoc _ _)) }
    exact isIso₂_of_isIso₁₃ φ (Φ.map_distinguished _ hT) (Ψ.map_distinguished _ hT) h₁ h₃

end Triangulated

section Approximation

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The cohomology of the last two objects of an exact triangle agrees below the degrees of the
first one. -/
theorem isIso_homologyMap_mor₂ {T : Triangle (Plus A)} (hT : T ∈ distTriang (Plus A)) {n i : ℤ}
    (h : T.obj₁.IsGE n) (hi : i + 1 < n) : IsIso ((Plus.homologyFunctor A i).map T.mor₂) := by
  let F := Plus.homologyFunctor A 0
  have hz (j : ℤ) (hj : j < n) : IsZero ((F.shift j).obj T.obj₁) := (plus_isGE_iff _ n).1 h j hj
  have h₁ : Epi ((F.shift i).map T.mor₂) :=
    (F.homologySequence_epi_shift_map_mor₂_iff _ hT i (i + 1) rfl).2 ((hz _ hi).eq_of_tgt _ _)
  have h₂ : Mono ((F.shift i).map T.mor₂) :=
    (F.homologySequence_mono_shift_map_mor₂_iff _ hT i).2 ((hz i (by lia)).eq_of_src _ _)
  exact isIso_of_mono_of_epi ((F.shift i).map T.mor₂)

variable [HasZeroObject D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {t : TStructure D} {Φ Ψ : D ⥤ Plus A} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]
  [Φ.IsTriangulated] [Ψ.IsTriangulated]

/-- The objects at which a natural transformation between bounded below functors is an isomorphism
are closed under approximation. -/
theorem isClosedUnderApproximation_isoLocus (α : Φ ⟶ Ψ) {a : ℤ}
    (hΦ : ∀ K n, t.IsGE K n → (Φ.obj K).IsGE (n - a))
    (hΨ : ∀ K n, t.IsGE K n → (Ψ.obj K).IsGE (n - a)) :
    IsClosedUnderApproximation t (isoLocus α) := fun K hK ↦ by
  refine (Plus.isIso_iff _).2 fun i ↦ ?_
  obtain ⟨F, G, f, g, h, hT, (hG : IsIso (α.app G)), hF⟩ := hK (i + 2 + a)
  have h₁ : IsIso ((Plus.homologyFunctor A i).map (Φ.map g)) :=
    isIso_homologyMap_mor₂ (Φ.map_distinguished _ hT) (hΦ F _ hF) (by lia)
  have h₂ : IsIso ((Plus.homologyFunctor A i).map (Ψ.map g)) :=
    isIso_homologyMap_mor₂ (Ψ.map_distinguished _ hT) (hΨ F _ hF) (by lia)
  have h₃ : IsIso ((Plus.homologyFunctor A i).map (α.app K ≫ Ψ.map g)) := by
    rw [← α.naturality, Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at h₃
  exact IsIso.of_isIso_comp_right _ ((Plus.homologyFunctor A i).map (Ψ.map g))

end Approximation

end ComparisonTheorems.GeometricCanonicalBasis
