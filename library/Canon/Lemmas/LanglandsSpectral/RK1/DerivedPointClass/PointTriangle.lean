import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The triangle on the unit of the closed point of a derived point

Let `P : A ⥤ D` and `I : D ⥤ C` be monoidal exact left adjoints, as pullback from the point to a
derived point `O` and from `O` to its closed point, with the composite fully faithful, such that
the right adjoint of `P` detects zero objects, takes the unit to the sum of the unit and its
shift by one, and there are no maps downwards between objects over shifts of the unit.  Then the
cofibre of `𝟙 ⟶ S 𝟙` is the image of the shift by two of the unit.

## Main result

* `LanglandsSpectral.RankOne.exists_unitTriangle_of_retraction`
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [HasShift C ℤ]
  {P : A ⥤ D} [P.Monoidal] [P.CommShift ℤ] [P.IsTriangulated] {Γ : D ⥤ A} (adjP : P ⊣ Γ)
  {I : D ⥤ C} [I.Monoidal] [I.CommShift ℤ] {S : C ⥤ D} (adj : I ⊣ S)

omit [HasShift C ℤ] [I.CommShift ℤ] [HasShift A ℤ] [HasZeroObject A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [P.CommShift ℤ] [P.IsTriangulated]
  [Preadditive A] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- The unit of `A` goes isomorphically to the pushforward of the unit of `C`. -/
theorem isIso_homEquiv_comp_map_homEquiv [IsIso ((adjP.comp adj).unit.app (𝟙_ A))] :
    IsIso (adjP.homEquiv _ _ (η P) ≫ Γ.map (adj.homEquiv (𝟙_ D) (𝟙_ C) (η I))) := by
  have h : adjP.homEquiv _ _ (η P) ≫ Γ.map (adj.homEquiv (𝟙_ D) (𝟙_ C) (η I)) =
      (adjP.comp adj).unit.app (𝟙_ A) ≫ (S ⋙ Γ).map (I.map (η P) ≫ η I) := by
    simp [Adjunction.homEquiv_unit, Adjunction.comp_unit_app, ← Functor.map_comp]
    simp
  rw [h]; infer_instance

/-- **The triangle on the unit at the derived point.** -/
theorem exists_unitTriangle_of_retraction [IsIso ((adjP.comp adj).unit.app (𝟙_ A))]
    (hsplit : ∃ ι : (𝟙_ A)⟦(1 : ℤ)⟧ ⟶ Γ.obj (𝟙_ D),
      Nonempty (IsColimit (BinaryCofan.mk (adjP.homEquiv _ _ (η P)) ι)))
    (hdet : ∀ Z : D, IsZero (Γ.obj Z) → IsZero Z)
    (horth : ∀ Z Z' : D, Nonempty (Γ.obj Z ≅ (𝟙_ A)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) →
      Nonempty (Γ.obj Z' ≅ (𝟙_ A)⟦(1 : ℤ)⟧) → ∀ f : Z ⟶ Z', f = 0) :
    ∃ T : UnitTriangle adj, Nonempty (T.degree ≅ (𝟙_ C)⟦(2 : ℤ)⟧) := by
  let := adjP.rightAdjointCommShift ℤ
  have := adjP.commShift_of_leftAdjoint ℤ
  have : Γ.IsTriangulated := adjP.isTriangulated_rightAdjoint
  let := adj.rightAdjointCommShift ℤ
  let u : 𝟙_ D ⟶ S.obj (𝟙_ C) := adj.homEquiv _ _ (η I)
  let ε₁ : 𝟙_ A ⟶ Γ.obj (𝟙_ D) := adjP.homEquiv _ _ (η P)
  obtain ⟨ι, ⟨hc⟩⟩ := hsplit
  obtain ⟨F, i, δ, hT⟩ := distinguished_cocone_triangle₁ u
  have hiu : Γ.map i ≫ Γ.map u = 0 := by
    have h : i ≫ u = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← Γ.map_comp, h, Γ.map_zero]
  have he : IsIso (ε₁ ≫ Γ.map u) := isIso_homEquiv_comp_map_homEquiv adjP adj
  let e := asIso (ε₁ ≫ Γ.map u)
  have hu : Epi (Γ.map u) := epi_of_epi ε₁ _
  have hmono : Mono (Γ.map i) := by
    have h₃ := (Triangle.mor₃_eq_zero_iff_epi₂ _ (Γ.map_distinguished _ hT)).2 hu
    exact (Triangle.mor₃_eq_zero_iff_mono₁ _ (Γ.map_distinguished _ hT)).1 h₃
  -- the complement of the unit
  let ι' : (𝟙_ A)⟦(1 : ℤ)⟧ ⟶ Γ.obj (𝟙_ D) := ι - ι ≫ Γ.map u ≫ e.inv ≫ ε₁
  have hι' : ι' ≫ Γ.map u = 0 := by
    have : e.inv ≫ ε₁ ≫ Γ.map u = 𝟙 _ := e.inv_hom_id
    simp only [ι', Preadditive.sub_comp, assoc, this, comp_id, sub_self]
  obtain ⟨j, hj⟩ : ∃ j : (𝟙_ A)⟦(1 : ℤ)⟧ ⟶ Γ.obj F, ι' = j ≫ Γ.map i :=
    Triangle.coyoneda_exact₂ _ (Γ.map_distinguished _ hT) ι' hι'
  let r : Γ.obj (𝟙_ D) ⟶ (𝟙_ A)⟦(1 : ℤ)⟧ := hc.desc (BinaryCofan.mk 0 (𝟙 _))
  let p : Γ.obj (𝟙_ D) ⟶ 𝟙_ A := hc.desc (BinaryCofan.mk (𝟙 _) 0)
  have hr : ε₁ ≫ r = 0 ∧ ι ≫ r = 𝟙 _ := ⟨hc.fac (BinaryCofan.mk 0 (𝟙 _)) ⟨WalkingPair.left⟩,
    hc.fac (BinaryCofan.mk 0 (𝟙 _)) ⟨WalkingPair.right⟩⟩
  have hid : p ≫ ε₁ + r ≫ ι = 𝟙 _ := by
    have hp : ε₁ ≫ p = 𝟙 _ ∧ ι ≫ p = 0 := ⟨hc.fac (BinaryCofan.mk (𝟙 _) 0) ⟨WalkingPair.left⟩,
      hc.fac (BinaryCofan.mk (𝟙 _) 0) ⟨WalkingPair.right⟩⟩
    refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
    · show ε₁ ≫ _ = ε₁ ≫ 𝟙 _
      simp [reassoc_of% hp.1, reassoc_of% hr.1]
    · show ι ≫ _ = ι ≫ 𝟙 _
      simp [reassoc_of% hp.2, reassoc_of% hr.2]
  have : IsIso j := by
    refine ⟨Γ.map i ≫ r, ?_, ?_⟩
    · rw [← reassoc_of% hj]
      simp [ι', hr.1, hr.2]
    · rw [← cancel_mono (Γ.map i), id_comp, assoc, assoc, ← hj]
      have h₁ : Γ.map i ≫ r ≫ ι = Γ.map i - Γ.map i ≫ p ≫ ε₁ := by
        rw [eq_sub_iff_add_eq', ← Preadditive.comp_add, hid, comp_id]
      have h₂ : e.hom = ε₁ ≫ Γ.map u := rfl
      simp only [ι', Preadditive.comp_sub, reassoc_of% h₁, Preadditive.sub_comp, assoc,
        reassoc_of% hiu, zero_comp, zero_sub, ← reassoc_of% h₂, Iso.hom_inv_id_assoc]
      simp [h₁]
  -- the map to the fibre, and its factorisation
  let c : P.obj ((𝟙_ A)⟦(1 : ℤ)⟧) ≅ (𝟙_ D)⟦(1 : ℤ)⟧ := (P.commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor D (1 : ℤ)).mapIso (Functor.Monoidal.εIso P).symm
  let a : (𝟙_ D)⟦(1 : ℤ)⟧ ⟶ F := c.inv ≫ (adjP.homEquiv _ _).symm j
  have hS : Triangle.mk (-i⟦(1 : ℤ)⟧' ) (-u⟦(1 : ℤ)⟧' )
      (-δ⟦(1 : ℤ)⟧' ) ∈ distTriang D :=
    rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
  have ha : i⟦(1 : ℤ)⟧' ≫ a = 0 :=
    horth _ _ ⟨(Γ.commShiftIso (1 : ℤ)).app F ≪≫ (shiftFunctor A (1 : ℤ)).mapIso (asIso j).symm⟩
      ⟨(asIso j).symm⟩ _
  obtain ⟨b', hb'⟩ := Triangle.yoneda_exact₂ _ hS a (by
    change (-i⟦(1 : ℤ)⟧' ) ≫ a = 0
    rw [Preadditive.neg_comp, ha, neg_zero])
  let b : (S.obj (𝟙_ C))⟦(1 : ℤ)⟧ ⟶ F := -b'
  have hb : a = u⟦(1 : ℤ)⟧' ≫ b :=
    hb'.trans ((Preadditive.neg_comp _ _).trans (Preadditive.comp_neg _ _).symm)
  have : IsIso b := by
    have hj' : j = adjP.homEquiv _ _ c.hom ≫ Γ.map a := by
      rw [← adjP.homEquiv_naturality_right]
      simp [a]
    have h : IsIso (adjP.homEquiv _ _ c.hom ≫ Γ.map (u⟦(1 : ℤ)⟧' )) := by
      have h : adjP.homEquiv _ _ c.hom =
          ε₁⟦(1 : ℤ)⟧' ≫ (Γ.commShiftIso (1 : ℤ)).inv.app (𝟙_ D) := by
        simp [c, ε₁, Adjunction.homEquiv_unit, Functor.commShiftIso_inv_naturality,
          adjP.shift_unit_app_assoc]
      have hn := (Γ.commShiftIso (1 : ℤ)).inv.naturality u
      simp only [Functor.comp_map] at hn
      rw [h, assoc, ← hn, ← Functor.map_comp_assoc]
      infer_instance
    have hΓb : IsIso (Γ.map b) := by
      have : IsIso ((adjP.homEquiv _ _ c.hom ≫ Γ.map (u⟦(1 : ℤ)⟧' )) ≫ Γ.map b) := by
        rw [assoc, ← Γ.map_comp, ← hb, ← hj']; infer_instance
      exact IsIso.of_isIso_comp_left (adjP.homEquiv _ _ c.hom ≫ Γ.map (u⟦(1 : ℤ)⟧' )) (Γ.map b)
    obtain ⟨K, g, h', hK⟩ := distinguished_cocone_triangle b
    exact (Triangle.isZero₃_iff_isIso₁ _ hK).1
      (hdet K (Triangle.isZero₃_of_isIso₁ _ (Γ.map_distinguished _ hK) hΓb))
  exact ⟨⟨F, (𝟙_ C)⟦(2 : ℤ)⟧, i, δ, hT, (shiftFunctor D (1 : ℤ)).mapIso (asIso b).symm ≪≫
    (shiftFunctorAdd' D (1 : ℤ) 1 2 (by norm_num)).symm.app _ ≪≫
      ((S.commShiftIso (2 : ℤ)).app _).symm⟩, ⟨Iso.refl _⟩⟩

end LanglandsSpectral.RankOne

end
