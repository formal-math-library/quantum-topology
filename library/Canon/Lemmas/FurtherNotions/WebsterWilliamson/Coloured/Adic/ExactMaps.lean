import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Localisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Truncation
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Maps of complexes and exact functors

Let an exact functor between abelian categories be fully faithful. On the derived categories it need
not be so. But it is bijective on the maps from a complex in degrees at most `n` to a complex in
degrees at least `n`, and injective on the maps of degree one.

## Main definition

* `FurtherNotions.WebsterWilliamson.homBijectiveBelow F Y`: the objects from which a functor `F` is
  bijective on the maps to `Y` of degree at most zero, and injective on those of degree one.

## Main results

* `FurtherNotions.WebsterWilliamson.homBijectiveBelow_mapDerivedPlus`: complexes and exact functors.
* `FurtherNotions.WebsterWilliamson.homBijectiveBelow_of_triangle`,
  `FurtherNotions.WebsterWilliamson.homBijectiveBelow_of_isLocalisation`: how to go on from there.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated Triangulated
open WebsterWilliamson StatementNotions.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [Preadditive D] (F : C ⥤ D)

/-- The objects from which a functor is bijective on the maps to `Y` of degree at most zero, and
injective on those of degree one. -/
def homBijectiveBelow (Y : C) : ObjectProperty C := fun X ↦
  ∀ n : ℤ, (-1 ≤ n → Function.Injective (F.map : (X⟦n⟧ ⟶ Y) → _)) ∧
    (0 ≤ n → Function.Surjective (F.map : (X⟦n⟧ ⟶ Y) → _))

variable {F} {X Y : C}

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

omit [HasShift D ℤ] in
theorem homBijectiveBelow_of_isZero [F.PreservesZeroMorphisms] (hX : IsZero X) :
    homBijectiveBelow F Y X := fun n ↦
  have h : IsZero (X⟦n⟧) := (shiftFunctor C n).map_isZero hX
  ⟨fun _ _ _ _ ↦ h.eq_of_src _ _, fun _ _ ↦ ⟨0, (F.map_isZero h).eq_of_src _ _⟩⟩

variable [HasZeroObject C] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

omit [HasShift D ℤ] [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- Let the second functor of a localisation kill `X`. Then the maps from `X` lift uniquely along
the maps that the first functor inverts. -/
theorem bijective_comp_of_isLocalisation {A B : C ⥤ C} {τ : A ⟶ 𝟭 C} {η : 𝟭 C ⟶ B}
    (h : IsLocalisation τ η) (hX : IsZero (B.obj X)) {U V : C} (e : U ⟶ V) [IsIso (A.map e)] :
    Function.Bijective fun f : X ⟶ U ↦ f ≫ e := by
  obtain ⟨δ, hδ⟩ := h.1 X
  have : IsIso (τ.app X) := (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hX
  refine ⟨fun f g hfg ↦ (cancel_epi (τ.app X)).1 (h.lift_unique e ?_), fun g ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (τ.app X ≫ ·) hfg).trans
      (Category.assoc _ _ _).symm)
  · obtain ⟨b, hb⟩ := h.exists_lift e (τ.app X ≫ g)
    exact ⟨inv (τ.app X) ≫ b, by simp [hb]⟩

/-- Let the second functor of a localisation kill `X`. Then it is enough to consider the maps from
`X` to the value of the first functor at `Y`. -/
theorem homBijectiveBelow_of_isLocalisation {A B : C ⥤ C} [A.CommShift ℤ] [A.IsTriangulated]
    [B.CommShift ℤ] {τ : A ⟶ 𝟭 C} {η : 𝟭 C ⟶ B} (h : IsLocalisation τ η) {A' B' : D ⥤ D}
    {τ' : A' ⟶ 𝟭 D} {η' : 𝟭 D ⟶ B'} (h' : IsLocalisation τ' η') (e : A ⋙ F ≅ F ⋙ A')
    (hX : IsZero (B.obj X)) (hY : homBijectiveBelow F (A.obj Y) X) : homBijectiveBelow F Y X := by
  intro n
  have hX' : IsZero (B.obj (X⟦n⟧)) :=
    ((shiftFunctor C n).map_isZero hX).of_iso ((B.commShiftIso n).app X)
  obtain ⟨δ, hδ⟩ := h.1 (X⟦n⟧)
  have : IsIso (τ.app (X⟦n⟧)) := (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hX'
  have := h.isIso_map_left Y
  have : IsIso (A'.map (F.map (τ.app Y))) :=
    (NatIso.isIso_map_iff e (τ.app Y)).1 (F.map_isIso (A.map (τ.app Y)))
  have h₁ := bijective_comp_of_isLocalisation h hX' (τ.app Y)
  have h₂ := bijective_comp_of_isLocalisation h' (X := F.obj (X⟦n⟧)) ((h'.2.2 _).of_iso
    (B'.mapIso (F.mapIso (asIso (τ.app (X⟦n⟧))).symm ≪≫ e.app _))) (F.map (τ.app Y))
  have h₃ (f : X⟦n⟧ ⟶ A.obj Y) : F.map (f ≫ τ.app Y) = F.map f ≫ F.map (τ.app Y) := F.map_comp _ _
  refine ⟨fun hn f g hfg ↦ ?_, fun hn f ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := h₁.2 f
    obtain ⟨g, rfl⟩ := h₁.2 g
    exact congrArg (· ≫ τ.app Y) ((hY n).1 hn (h₂.1 ((h₃ f).symm.trans (hfg.trans (h₃ g)))))
  · obtain ⟨f, rfl⟩ := h₂.2 f
    obtain ⟨f, rfl⟩ := (hY n).2 hn f
    exact ⟨f ≫ τ.app Y, h₃ f⟩

variable [F.CommShift ℤ] [F.IsTriangulated]

/-- The four lemma for maps from a distinguished triangle. -/
theorem injective_map_obj₂ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : Function.Injective (F.map : (T.obj₁ ⟶ Y) → _))
    (h₁' : Function.Surjective (F.map : (T.obj₁⟦(1 : ℤ)⟧ ⟶ Y) → _))
    (h₃ : Function.Injective (F.map : (T.obj₃ ⟶ Y) → _)) :
    Function.Injective (F.map : (T.obj₂ ⟶ Y) → _) := by
  refine (injective_iff_map_eq_zero F.mapAddHom).2 fun f (hf : F.map f = 0) ↦ ?_
  obtain ⟨f, rfl⟩ := T.yoneda_exact₂ hT f (h₁ (by rw [F.map_comp, hf, comp_zero, F.map_zero]))
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (F.map_distinguished _ (rot_of_distTriang _ hT))
    (F.map f) ((F.map_comp _ _).symm.trans hf)
  obtain ⟨g, rfl⟩ := h₁' g
  obtain rfl : f = T.mor₃ ≫ g := h₃ (hg.trans (F.map_comp _ _).symm)
  rw [reassoc_of% comp_distTriang_mor_zero₂₃ _ hT, zero_comp]

theorem homBijectiveBelow_of_triangle {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : homBijectiveBelow F Y T.obj₁) (h₃ : homBijectiveBelow F Y T.obj₃) :
    homBijectiveBelow F Y T.obj₂ := by
  intro n
  have hT' := Triangle.shift_distinguished T hT n
  have hs (hn : 0 ≤ n + 1) : Function.Surjective (F.map : ((T.obj₁⟦n⟧)⟦(1 : ℤ)⟧ ⟶ Y) → _) :=
    (F.map_bijective_of_iso ((shiftFunctorAdd C n 1).app T.obj₁) (.refl Y)
      ⟨(h₁ (n + 1)).1 (by lia), (h₁ (n + 1)).2 hn⟩).2
  refine ⟨fun hn ↦ injective_map_obj₂ hT' ((h₁ n).1 hn) (hs (by lia)) ((h₃ n).1 hn), fun hn ↦
    (F.map_bijective_obj₂_left hT' ⟨(h₁ n).1 (by lia), (h₁ n).2 hn⟩ (hs (by lia))
      ⟨(h₃ n).1 (by lia), (h₃ n).2 hn⟩ fun f g hfg ↦ ?_).2⟩
  let e := (shiftFunctorAdd C n (-1)).app T.obj₃
  exact (cancel_epi e.hom).1 ((h₃ (n + -1)).1 (by lia)
    ((F.map_comp _ _).trans ((congrArg (F.map e.hom ≫ ·) hfg).trans (F.map_comp _ _).symm)))

section TStructure

variable {t : TStructure C} {t' : TStructure D}
  (hF : ∀ X n, t.IsLE X n → t'.IsLE (F.obj X) n) (hF' : ∀ X n, t.IsGE X n → t'.IsGE (F.obj X) n)
  (h : ∀ X Y n, t.IsLE X n → t.IsGE X n → t.IsLE Y n → t.IsGE Y n →
    Function.Bijective (F.map : (X ⟶ Y) → _)) {n : ℤ}
include hF hF' h

theorem bijective_map_of_isLE_of_isGE (hX : t.IsLE X n) (hY : t.IsGE Y n) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  obtain ⟨A, P, hA, hP, a, p, δ, hT⟩ := t.exists_triangle X (n - 1) n (sub_add_cancel n 1)
  obtain ⟨Q, B, hQ, hB, q, b, ε, hT'⟩ := t.exists_triangle Y n (n + 1) rfl
  have h₁ : t.IsLE A (n - 1) := ⟨hA⟩
  have h₂ : t.IsGE B (n + 1) := ⟨hB⟩
  have h₃ : t.IsLE (A⟦(1 : ℤ)⟧) (n - 2) := t.isLE_shift A (n - 1) 1 (n - 2)
  have h₄ : t.IsGE (B⟦(-1 : ℤ)⟧) (n + 2) := t.isGE_shift B (n + 1) (-1) (n + 2)
  have hT₁ := rot_of_distTriang _ hT
  have hT₂ := inv_rot_of_distTriang _ hT'
  have hP' : t.IsLE P n := t.isLE₂ _ hT₁ n hX (t.isLE_of_le (A⟦(1 : ℤ)⟧) (n - 2) n)
  have hQ' : t.IsGE Q n := t.isGE₂ _ hT₂ n (t.isGE_of_ge (B⟦(-1 : ℤ)⟧) n (n + 2)) hY
  obtain ⟨hi, hs⟩ := h P Q n hP' ⟨hP⟩ ⟨hQ⟩ hQ'
  have hFY := hF' _ _ hY
  have hFP := hF _ _ hP'
  refine ⟨(injective_iff_map_eq_zero F.mapAddHom).2 fun f (hf : F.map f = 0) ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ g, f = p ≫ g := Triangle.yoneda_exact₂ _ hT f
      (t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) h₁ hY)
    obtain ⟨f, rfl⟩ : ∃ g, f = g ≫ q := Triangle.coyoneda_exact₂ _ hT' f
      (t.zero_of_isLE_of_isGE _ n (n + 1) (by lia) hP' h₂)
    obtain ⟨g, hg⟩ : ∃ g : F.obj (A⟦(1 : ℤ)⟧) ⟶ F.obj Y, F.map (f ≫ q) = F.map δ ≫ g :=
      Triangle.yoneda_exact₂ _ (F.map_distinguished _ hT₁) _ ((F.map_comp _ _).symm.trans hf)
    rw [t'.zero_of_isLE_of_isGE g (n - 2) n (by lia) (hF _ _ h₃) hFY, comp_zero] at hg
    obtain ⟨g, hg⟩ : ∃ g : F.obj P ⟶ F.obj (B⟦(-1 : ℤ)⟧), F.map f = g ≫ F.map _ :=
      Triangle.coyoneda_exact₂ _ (F.map_distinguished _ hT₂) _ ((F.map_comp _ _).symm.trans hg)
    rw [t'.zero_of_isLE_of_isGE g n (n + 2) (by lia) hFP (hF' _ _ h₄), zero_comp] at hg
    have hf₀ : f = 0 := hi (hg.trans (F.map_zero _ _).symm)
    rw [hf₀, zero_comp, comp_zero]
  · obtain ⟨f, rfl⟩ : ∃ g, f = F.map p ≫ g := Triangle.yoneda_exact₂ _ (F.map_distinguished _ hT) f
      (t'.zero_of_isLE_of_isGE _ (n - 1) n (by lia) (hF _ _ h₁) hFY)
    obtain ⟨f, rfl⟩ : ∃ g, f = g ≫ F.map q := Triangle.coyoneda_exact₂ _
      (F.map_distinguished _ hT') f (t'.zero_of_isLE_of_isGE _ n (n + 1) (by lia) hFP (hF' _ _ h₂))
    obtain ⟨f, rfl⟩ := hs f
    exact ⟨p ≫ f ≫ q, by simp⟩

theorem injective_map_of_isLE_of_isGE (hX : t.IsLE X (n + 1)) (hY : t.IsGE Y n) :
    Function.Injective (F.map : (X ⟶ Y) → _) := by
  obtain ⟨A, P, hA, hP, a, p, δ, hT⟩ := t.exists_triangle X n (n + 1) rfl
  have h₁ : t.IsLE A n := ⟨hA⟩
  have h₂ : t.IsLE (A⟦(1 : ℤ)⟧) (n - 1) := t.isLE_shift A n 1 (n - 1)
  have hP' : t.IsLE P (n + 1) :=
    t.isLE₂ _ (rot_of_distTriang _ hT) _ hX (t.isLE_of_le (A⟦(1 : ℤ)⟧) (n - 1) (n + 1))
  refine injective_map_obj₂ hT (bijective_map_of_isLE_of_isGE hF hF' h h₁ hY).1 (fun f ↦ ⟨0, ?_⟩)
    ((injective_iff_map_eq_zero F.mapAddHom).2 fun (f : P ⟶ Y) (hf : F.map f = 0) ↦ ?_)
  · rw [F.map_zero]
    exact (t'.zero_of_isLE_of_isGE f (n - 1) n (by lia) (hF _ _ h₂) (hF' _ _ hY)).symm
  obtain ⟨W, w, ε, hW⟩ := distinguished_cocone_triangle₁ f
  have hW' : t.IsGE W (n + 1) := t.isGE₂ _ (inv_rot_of_distTriang _ hW) _
    (t.isGE_shift Y n (-1) (n + 1)) ⟨hP⟩
  obtain ⟨s, hs⟩ : ∃ s, 𝟙 (F.obj P) = s ≫ F.map w :=
    Triangle.coyoneda_exact₂ _ (F.map_distinguished _ hW) (𝟙 _) ((Category.id_comp _).trans hf)
  obtain ⟨s, rfl⟩ := (bijective_map_of_isLE_of_isGE hF hF' h hP' hW').2 s
  have hs' : 𝟙 P = s ≫ w := (h P P (n + 1) hP' ⟨hP⟩ hP' ⟨hP⟩).1 (by simpa using hs)
  have hw : s ≫ w ≫ f = 0 := (congrArg (s ≫ ·) (comp_distTriang_mor_zero₁₂ _ hW)).trans comp_zero
  exact (Category.id_comp f).symm.trans
    ((congrArg (· ≫ f) hs').trans ((Category.assoc _ _ _).trans hw))

end TStructure

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [G.Full] [G.Faithful] {X Y : Plus A} {n : ℤ}

/-- An exact and fully faithful functor is fully faithful on the complexes in a single degree. -/
theorem bijective_mapDerivedPlus_map (hX : X.IsLE n) (hX' : X.IsGE n) (hY : Y.IsLE n)
    (hY' : Y.IsGE n) : Function.Bijective (G.mapDerivedPlus.map : (X ⟶ Y) → _) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj X) n
  obtain ⟨N, ⟨e'⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj Y) n
  let T := singleFunctor A n
  let G' := G.mapDerivedCategory
  have : (T ⋙ G').Full := .of_iso (G.mapDerivedCategorySingleFunctor n).symm
  have : (T ⋙ G').Faithful := .of_iso (G.mapDerivedCategorySingleFunctor n).symm
  have h : Function.Bijective (G'.map : (T.obj M ⟶ T.obj N) → _) :=
    (Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful T).map_bijective M
      N)).1 ((Functor.FullyFaithful.ofFullyFaithful (T ⋙ G')).map_bijective M N)
  exact (Function.Bijective.of_comp_iff'
    ((Functor.FullyFaithful.ofFullyFaithful Plus.ι).map_bijective _ _) _).1
      ((Function.Bijective.of_comp_iff _
        ((Functor.FullyFaithful.ofFullyFaithful Plus.ι).map_bijective X Y)).2
          (G'.map_bijective_of_iso e.symm e'.symm h))

/-- An exact and fully faithful functor is bijective on the maps of degree at most zero from a
complex in degrees at most `n` to a complex in degrees at least `n`, and injective on the maps of
degree one. -/
theorem homBijectiveBelow_mapDerivedPlus (hX : X.IsLE n) (hY : Y.IsGE n) :
    homBijectiveBelow G.mapDerivedPlus Y X := by
  let t := Plus.TStructure.t (C := A)
  have h (X Y : Plus A) (n : ℤ) := bijective_mapDerivedPlus_map (X := X) (Y := Y) (n := n) G
  refine fun m ↦ ⟨fun hm ↦ injective_map_of_isLE_of_isGE (t := t) (t' := Plus.TStructure.t)
    (fun X n ↦ (isLE_mapDerivedPlus_iff G).2) (fun X n ↦ (isGE_mapDerivedPlus_iff G).2) h
    ?_ hY, fun hm ↦ (bijective_map_of_isLE_of_isGE (t := t) (t' := Plus.TStructure.t)
    (fun X n ↦ (isLE_mapDerivedPlus_iff G).2) (fun X n ↦ (isGE_mapDerivedPlus_iff G).2) h
    ?_ hY).2⟩
  · have := t.isLE_shift X n m (n - m)
    exact t.isLE_of_le _ (n - m) (n + 1)
  · have := t.isLE_shift X n m (n - m)
    exact t.isLE_of_le _ (n - m) n

end FurtherNotions.WebsterWilliamson
