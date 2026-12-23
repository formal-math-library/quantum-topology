import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.GeometricCanonicalBasis.Generation.IsoLocus

/-!
# Natural transformations that need not commute with shifts

Let `τ` be a natural transformation between functors that preserve distinguished triangles, not
necessarily compatible with the shifts, for example from a triangulated functor to a shift of
another one. The objects all of whose shifts are inverted by `τ` form a thick triangulated
subcategory. It is closed under approximation if the functors are bounded below.

## Main definitions

* `PreservesTriangles`: functors that preserve distinguished triangles for some third morphism.
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory ZeroObject

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

instance [HasShift D ℤ] {Φ Ψ : D ⥤ E} (τ : Φ ⟶ Ψ) : τ.shiftInvertible.IsStableUnderRetracts where
  of_retract r h n := (isoLocus τ).prop_of_retract (r.map (shiftFunctor D n)) (h n)

variable [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [Preadditive C] [Preadditive D]
  [Preadditive E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]

/-- A functor that takes the first two morphisms of distinguished triangles to the first two
morphisms of distinguished triangles. -/
class PreservesTriangles (Φ : D ⥤ E) : Prop extends Φ.Additive where
  exists_distinguished {T : Triangle D} (hT : T ∈ distTriang D) :
    ∃ h, Triangle.mk (Φ.map T.mor₁) (Φ.map T.mor₂) h ∈ distTriang E

namespace PreservesTriangles

instance (Φ : D ⥤ E) [Φ.CommShift ℤ] [Φ.IsTriangulated] : PreservesTriangles Φ where
  exists_distinguished hT := ⟨_, Φ.map_distinguished _ hT⟩

instance (Φ : C ⥤ D) (Ψ : D ⥤ E) [PreservesTriangles Φ] [PreservesTriangles Ψ] :
    PreservesTriangles (Φ ⋙ Ψ) where
  exists_distinguished hT := by
    obtain ⟨_, h⟩ := exists_distinguished (Φ := Φ) hT
    exact exists_distinguished (Φ := Ψ) h

/-- The first two signs of a distinguished triangle can be removed together. -/
theorem distinguished_of_smul {X Y Z : E} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (ε : ℤˣ)
    (H : Triangle.mk (ε • f) (ε • g) h ∈ distTriang E) : Triangle.mk f g h ∈ distTriang E := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simpa using H
  · have h₁ : f ≫ (-𝟙 Y) = 𝟙 X ≫ ((-1 : ℤˣ) • f) := by simp
    have h₂ : g ≫ 𝟙 Z = (-𝟙 Y) ≫ ((-1 : ℤˣ) • g) := by simp
    have h₃ : h ≫ (𝟙 X)⟦1⟧' = 𝟙 Z ≫ h := by simp
    exact isomorphic_distinguished _ H _
      (Triangle.isoMk _ _ (Iso.refl X) (-Iso.refl Y) (Iso.refl Z) h₁ h₂ h₃)

instance (m : ℤ) : PreservesTriangles (shiftFunctor E m) where
  exists_distinguished hT :=
    ⟨_, distinguished_of_smul m.negOnePow (Triangle.shift_distinguished _ hT m)⟩

variable (Φ : D ⥤ E) [PreservesTriangles Φ]

/-- A functor that preserves distinguished triangles takes them to exact sequences of morphisms. -/
theorem exists_eq_comp_map {T : Triangle D} (hT : T ∈ distTriang D) {X : E}
    (f : X ⟶ Φ.obj T.obj₂) (hf : f ≫ Φ.map T.mor₂ = 0) :
    ∃ g : X ⟶ Φ.obj T.obj₁, f = g ≫ Φ.map T.mor₁ := by
  obtain ⟨_, h⟩ := exists_distinguished (Φ := Φ) hT
  exact Triangle.coyoneda_exact₂ _ h f hf

end PreservesTriangles

open PreservesTriangles

instance {Φ Ψ : D ⥤ E} [PreservesTriangles Φ] [PreservesTriangles Ψ] (τ : Φ ⟶ Ψ) :
    τ.shiftInvertible.IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, fun n ↦ ⟨0,
    (Φ.map_isZero ((shiftFunctor D n).map_isZero (isZero_zero D))).eq_of_src _ _,
    (Ψ.map_isZero ((shiftFunctor D n).map_isZero (isZero_zero D))).eq_of_src _ _⟩⟩
  isStableUnderShiftBy m := ⟨fun K h n ↦ (NatTrans.isIso_app_iff_of_iso τ
    ((shiftFunctorAdd D m n).app K)).1 (h (m + n))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n ↦ by
    have h {K : D} (h : τ.shiftInvertible K) (m : ℤ) : IsIso (τ.app (K⟦n⟧⟦m⟧)) :=
      (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd D n m).app K)).1 (h (n + m))
    exact τ.isIso_app_obj₂_of_exact (fun _ ↦ exists_eq_comp_map Φ) (fun _ ↦ exists_eq_comp_map Ψ)
      (Triangle.shift_distinguished T hT n) (h h₃ (-1)) (h₁ n) (h₃ n) (h h₁ 1)

section Approximation

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {t : TStructure D}
  {Φ Ψ : D ⥤ Plus A} [PreservesTriangles Φ] [PreservesTriangles Ψ] (τ : Φ ⟶ Ψ) {a b : ℤ}

/-- The objects all of whose shifts are inverted by a natural transformation between bounded below
functors are closed under approximation. -/
theorem isClosedUnderApproximation_shiftInvertible
    (hΦ : ∀ K n, t.IsGE K n → (Φ.obj K).IsGE (n - a))
    (hΨ : ∀ K n, t.IsGE K n → (Ψ.obj K).IsGE (n - b)) :
    IsClosedUnderApproximation t τ.shiftInvertible := fun K hK m ↦ by
  refine (Plus.isIso_iff _).2 fun i ↦ ?_
  let H := Plus.homologyFunctor A i
  have key {T : Triangle D} (hT : T ∈ distTriang D) (h₁ : t.IsGE T.obj₁ (i + 2 + max a b))
      (h₃ : IsIso (τ.app T.obj₃)) : IsIso (H.map (τ.app T.obj₂)) := by
    obtain ⟨_, hT'⟩ := exists_distinguished (Φ := Φ) hT
    obtain ⟨_, hT''⟩ := exists_distinguished (Φ := Ψ) hT
    have : IsIso (H.map (Φ.map T.mor₂)) := isIso_homologyMap_mor₂ hT' (hΦ _ _ h₁) (by lia)
    have : IsIso (H.map (Ψ.map T.mor₂)) := isIso_homologyMap_mor₂ hT'' (hΨ _ _ h₁) (by lia)
    have h : IsIso (H.map (τ.app T.obj₂) ≫ H.map (Ψ.map T.mor₂)) := by
      rw [← H.map_comp, ← τ.naturality, H.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (H.map (Ψ.map T.mor₂))
  obtain ⟨F, G, f, g, h, hT, hG, hF⟩ := hK (i + 2 + max a b + m)
  have hF' := t.isGE_shift F (i + 2 + max a b + m) m (i + 2 + max a b) (by lia)
  exact key (Triangle.shift_distinguished _ hT m) hF' (hG m)

end Approximation

end ComparisonTheorems.GeometricCanonicalBasis
