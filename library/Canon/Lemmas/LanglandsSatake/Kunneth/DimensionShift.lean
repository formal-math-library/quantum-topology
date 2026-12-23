import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Invertibility of a natural map by dimension shifting

Let `α : P ⟶ P'` be a natural map between triangulated functors of derived categories, and `S` a
class of objects whose shifts `P` and `P'` send to non-negative degrees, in which every object
embeds with quotient in `S` into one on all whose shifts `α` is invertible and `P`, `P'` have no
higher cohomology. Then `α` is invertible on the shifts of the objects of `S`. Nothing is asked of
`α` with respect to the shifts of the functors.

## Main results

* `LanglandsSatake.isIso_app_single_of_effaceable`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w' v v' u u'

namespace LanglandsSatake

section

variable {C : Type*} [Category* C] [Abelian C]

/-- A map of left exact sequences invertible in the middle and injective on the right is
invertible on the left. -/
theorem isIso_τ₁_of_isIso_τ₂_of_mono_τ₃ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (h₁ : S₁.Exact)
    [Mono S₁.f] [Mono S₂.f] [IsIso φ.τ₂] [Mono φ.τ₃] : IsIso φ.τ₁ := by
  have hk : (S₂.f ≫ inv φ.τ₂) ≫ S₁.g = 0 := by
    rw [← cancel_mono φ.τ₃, Category.assoc, Category.assoc, ← φ.comm₂₃, IsIso.inv_hom_id_assoc,
      S₂.zero, zero_comp]
  obtain ⟨l, hl⟩ : ∃ l : S₂.X₁ ⟶ S₁.X₁, l ≫ S₁.f = S₂.f ≫ inv φ.τ₂ :=
    ⟨h₁.lift _ hk, h₁.lift_f _ hk⟩
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono S₁.f, Category.assoc, hl, Category.id_comp, φ.comm₁₂_assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · rw [← cancel_mono S₂.f, Category.assoc, φ.comm₁₂, reassoc_of% hl, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- A map of right exact sequences invertible on the left and in the middle is invertible on the
right. -/
theorem isIso_τ₃_of_isIso_τ₁_τ₂ {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (h₂ : S₂.Exact)
    [Epi S₁.g] [Epi S₂.g] [IsIso φ.τ₁] [IsIso φ.τ₂] : IsIso φ.τ₃ := by
  have hk : S₂.f ≫ inv φ.τ₂ ≫ S₁.g = 0 := by
    rw [← cancel_epi φ.τ₁, φ.comm₁₂_assoc, IsIso.hom_inv_id_assoc, S₁.zero, comp_zero]
  obtain ⟨l, hl⟩ : ∃ l : S₂.X₃ ⟶ S₁.X₃, S₂.g ≫ l = inv φ.τ₂ ≫ S₁.g :=
    ⟨h₂.desc _ hk, h₂.g_desc _ hk⟩
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_epi S₁.g, ← φ.comm₂₃_assoc, hl, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi S₂.g, reassoc_of% hl, ← φ.comm₂₃, IsIso.inv_hom_id_assoc, Category.comp_id]

end

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {P P' : DerivedCategory A ⥤ DerivedCategory B} [P.CommShift ℤ] [P.IsTriangulated]
  [P'.CommShift ℤ] [P'.IsTriangulated] (α : P ⟶ P')

/-- The three terms of a distinguished triangle in one cohomological degree. -/
abbrev homologyComplex (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ) :
    ShortComplex B :=
  ShortComplex.mk ((homologyFunctor B n).map (F.map T.mor₁))
    ((homologyFunctor B n).map (F.map T.mor₂)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT,
        F.map_zero, Functor.map_zero])

/-- The map of these complexes given by a natural map. -/
abbrev homologyComplexMap (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ) :
    homologyComplex P T hT n ⟶ homologyComplex P' T hT n :=
  ShortComplex.homMk ((homologyFunctor B n).map (α.app _)) ((homologyFunctor B n).map (α.app _))
    ((homologyFunctor B n).map (α.app _))
    (by simp only [← Functor.map_comp, α.naturality])
    (by simp only [← Functor.map_comp, α.naturality])

/-- The terms of a distinguished triangle in one degree form an exact sequence. -/
theorem exact_homologyComplex (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
    [F.IsTriangulated] (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ) :
    (homologyComplex F T hT n).Exact :=
  HomologySequence.exact₂ _ (F.map_distinguished T hT) n

variable (S : ObjectProperty A)
  (hneg : ∀ K, S K → ∀ i j : ℤ, i + j < 0 →
    IsZero ((homologyFunctor B j).obj (P.obj (((singleFunctor A 0).obj K)⟦i⟧))) ∧
      IsZero ((homologyFunctor B j).obj (P'.obj (((singleFunctor A 0).obj K)⟦i⟧))))
  (heff : ∀ K, S K → ∃ (J : A) (m : K ⟶ J), Mono m ∧ S (cokernel m) ∧
    ∀ i : ℤ, IsIso (α.app (((singleFunctor A 0).obj J)⟦i⟧)) ∧ ∀ j : ℤ, 0 < i + j →
      IsZero ((homologyFunctor B j).obj (P.obj (((singleFunctor A 0).obj J)⟦i⟧))) ∧
      IsZero ((homologyFunctor B j).obj (P'.obj (((singleFunctor A 0).obj J)⟦i⟧))))

omit [P.CommShift ℤ] [P.IsTriangulated] [P'.CommShift ℤ] [P'.IsTriangulated] in
/-- Invertibility in one degree passes to isomorphic objects. -/
theorem isIso_homology_app_of_iso {X Y : DerivedCategory A} (e : X ≅ Y) (n : ℤ)
    [IsIso ((homologyFunctor B n).map (α.app X))] :
    IsIso ((homologyFunctor B n).map (α.app Y)) := by
  have : α.app Y = P.map e.inv ≫ α.app X ≫ P'.map e.hom := by
    rw [← α.naturality, ← P.map_comp_assoc, e.inv_hom_id, P.map_id, Category.id_comp]
  rw [this, Functor.map_comp, Functor.map_comp]
  infer_instance

include hneg heff

omit [P'.CommShift ℤ] [P'.IsTriangulated] in
/-- On the class the map is injective in the lowest degree. -/
theorem mono_homology_app_single {K : A} (hK : S K) {i j : ℤ} (h : i + j = 0) :
    Mono ((homologyFunctor B j).map (α.app (((singleFunctor A 0).obj K)⟦i⟧))) := by
  obtain ⟨J, m, _, hQ, hJ⟩ := heff K hK
  let E := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
  have hE : E.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m) }
  let T := (Triangle.shiftFunctor (DerivedCategory A) i).obj hE.singleTriangle
  have hT : T ∈ distTriang _ := Triangle.shift_distinguished _ hE.singleTriangle_distinguished i
  let T' := T.invRotate
  have hT' : T' ∈ distTriang _ := inv_rot_of_distTriang T hT
  have e : T'.obj₁ ≅ ((singleFunctor A 0).obj (cokernel m))⟦i - 1⟧ :=
    ((shiftFunctorAdd' _ i (-1) (i - 1) (by omega)).app _).symm
  have : Mono ((homologyFunctor B j).map (P.map T'.mor₂)) :=
    (exact_homologyComplex P T' hT' j).mono_g
      ((((hneg _ hQ (i - 1) j (by omega)).1).of_iso
        ((homologyFunctor B j).mapIso (P.mapIso e))).eq_of_src _ _)
  have : IsIso (α.app T'.obj₃) := (hJ i).1
  have h : (homologyFunctor B j).map (α.app T'.obj₂) ≫
      (homologyFunctor B j).map (P'.map T'.mor₂) =
      (homologyFunctor B j).map (P.map T'.mor₂) ≫ (homologyFunctor B j).map (α.app T'.obj₃) := by
    simp only [← Functor.map_comp, α.naturality]
  have : IsIso ((homologyFunctor B j).map (α.app T'.obj₃)) := Functor.map_isIso _ _
  have hm : Mono ((homologyFunctor B j).map (P.map T'.mor₂) ≫
      (homologyFunctor B j).map (α.app T'.obj₃)) :=
    mono_comp' ‹Mono ((homologyFunctor B j).map (P.map T'.mor₂))› inferInstance
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hm h

/-- In each degree the map is invertible on the shifts of the objects of the class. -/
theorem isIso_homology_app_single {K : A} (hK : S K) (i j : ℤ) :
    IsIso ((homologyFunctor B j).map (α.app (((singleFunctor A 0).obj K)⟦i⟧))) := by
  rcases lt_or_ge (i + j) 0 with h | h
  · exact ⟨0, (hneg K hK i j h).1.eq_of_src _ _, (hneg K hK i j h).2.eq_of_src _ _⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  clear h
  induction n generalizing K i j with
  | zero =>
    obtain ⟨J, m, _, hQ, hJ⟩ := heff K hK
    let E := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
    have hE : E.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m) }
    let T := (Triangle.shiftFunctor (DerivedCategory A) i).obj hE.singleTriangle
    have hT : T ∈ distTriang _ := Triangle.shift_distinguished _ hE.singleTriangle_distinguished i
    let T' := T.invRotate
    have hT' : T' ∈ distTriang _ := inv_rot_of_distTriang T hT
    have e : T'.obj₁ ≅ ((singleFunctor A 0).obj (cokernel m))⟦i - 1⟧ :=
      ((shiftFunctorAdd' _ i (-1) (i - 1) (by omega)).app _).symm
    have : Mono (homologyComplex P T hT j).f :=
      (exact_homologyComplex P T' hT' j).mono_g
        ((((hneg _ hQ (i - 1) j (by omega)).1).of_iso
          ((homologyFunctor B j).mapIso (P.mapIso e))).eq_of_src _ _)
    have : Mono (homologyComplex P' T hT j).f :=
      (exact_homologyComplex P' T' hT' j).mono_g
        ((((hneg _ hQ (i - 1) j (by omega)).2).of_iso
          ((homologyFunctor B j).mapIso (P'.mapIso e))).eq_of_src _ _)
    have : IsIso (homologyComplexMap α T hT j).τ₂ := by
      have := (hJ i).1
      exact inferInstanceAs (IsIso ((homologyFunctor B j).map
        (α.app (((singleFunctor A 0).obj J)⟦i⟧))))
    have : Mono (homologyComplexMap α T hT j).τ₃ :=
      mono_homology_app_single α S hneg heff hQ (by omega)
    exact isIso_τ₁_of_isIso_τ₂_of_mono_τ₃ (homologyComplexMap α T hT j)
      (exact_homologyComplex P T hT j)
  | succ n ih =>
    obtain ⟨J, m, _, hQ, hJ⟩ := heff K hK
    let E := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
    have hE : E.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel m) }
    let T := (Triangle.shiftFunctor (DerivedCategory A) (i - 1)).obj hE.singleTriangle
    have hT : T ∈ distTriang _ :=
      Triangle.shift_distinguished _ hE.singleTriangle_distinguished (i - 1)
    have hT₁ : T.rotate ∈ distTriang _ := rot_of_distTriang T hT
    have hT₂ : T.rotate.rotate ∈ distTriang _ := rot_of_distTriang _ hT₁
    have e : T.rotate.obj₃ ≅ ((singleFunctor A 0).obj K)⟦i⟧ :=
      ((shiftFunctorAdd' _ (i - 1) 1 i (by omega)).app _).symm
    have e' : T.rotate.rotate.obj₃ ≅ ((singleFunctor A 0).obj J)⟦i⟧ :=
      ((shiftFunctorAdd' _ (i - 1) 1 i (by omega)).app _).symm
    have : Epi (homologyComplex P T.rotate hT₁ j).g :=
      (exact_homologyComplex P _ hT₂ j).epi_f
        (((((hJ i).2 j (by omega)).1).of_iso
          ((homologyFunctor B j).mapIso (P.mapIso e'))).eq_of_tgt _ _)
    have : Epi (homologyComplex P' T.rotate hT₁ j).g :=
      (exact_homologyComplex P' _ hT₂ j).epi_f
        (((((hJ i).2 j (by omega)).2).of_iso
          ((homologyFunctor B j).mapIso (P'.mapIso e'))).eq_of_tgt _ _)
    have : IsIso (homologyComplexMap α T.rotate hT₁ j).τ₁ := by
      have := (hJ (i - 1)).1
      exact inferInstanceAs (IsIso ((homologyFunctor B j).map
        (α.app (((singleFunctor A 0).obj J)⟦i - 1⟧))))
    have : IsIso (homologyComplexMap α T.rotate hT₁ j).τ₂ := ih hQ (i - 1) j (by omega)
    have : IsIso ((homologyFunctor B j).map (α.app T.rotate.obj₃)) :=
      isIso_τ₃_of_isIso_τ₁_τ₂ (homologyComplexMap α T.rotate hT₁ j)
        (exact_homologyComplex P' _ hT₁ j)
    exact isIso_homology_app_of_iso α e j

/-- **Dimension shifting.** The map is invertible on the shifts of the objects of the class. -/
theorem isIso_app_single_of_effaceable {K : A} (hK : S K) (i : ℤ) :
    IsIso (α.app (((singleFunctor A 0).obj K)⟦i⟧)) :=
  (DerivedCategory.isIso_iff _ _).2 (isIso_homology_app_single α S hneg heff hK i)

end LanglandsSatake

end
