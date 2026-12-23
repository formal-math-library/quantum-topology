import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.UniformExtensions
import Canon.StatementNotions.WebsterWilliamson.Adic.ExtSystem

/-!
# Triangulated functors that are bijective up to multiples

Consider the objects of a triangulated category such that a triangulated functor `F` is bijective up
to multiples by a power of `c` on the maps from them to the shifts of an object `N`. These objects
are a thick subcategory. The same holds for their images under a family of triangulated functors,
with one power of `c` for the family.

So one power of `ℓ` does for the maps from the restrictions of a constructible complex of `ℓ`-adic
sheaves to all charts, and for the inclusion of the `ℓ`-adic systems into the Weil systems.

## Main definitions

* `FurtherNotions.WebsterWilliamson.Uniform.uniformlyBijective F c N G`: the objects whose images under
  the functors `G x` have this property, with one power of `c` for all `x`.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_pow_smul_of_constructibleComplex`: constructible complexes.
-/

open CategoryTheory Abelian DerivedCategory Limits Pretriangulated WebsterWilliamson
open StatementNotions.WebsterWilliamson (singlePlusIso)

namespace FurtherNotions.WebsterWilliamson.Uniform

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C]
  [Pretriangulated D] {F : C ⥤ D} [F.CommShift ℤ] {c : ℕ} {N : C}

namespace IsBijectiveUpTo

omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] in
theorem shift {X Y : C} (h : IsBijectiveUpTo F c X Y) (n : ℤ) :
    IsBijectiveUpTo F c (X⟦n⟧) (Y⟦n⟧) where
  injective {f} hf := by
    obtain ⟨f, rfl⟩ := (shiftFunctor C n).map_surjective f
    rw [← Functor.map_nsmul, h.injective ((shiftFunctor D n).map_injective ?_), Functor.map_zero]
    rw [← cancel_epi ((F.commShiftIso n).hom.app X), ← F.commShiftIso_hom_naturality, hf]
    simp
  surjective g := by
    obtain ⟨g', hg'⟩ := (shiftFunctor D n).map_surjective
      ((F.commShiftIso n).inv.app X ≫ g ≫ (F.commShiftIso n).hom.app Y)
    obtain ⟨f, hf⟩ := h.surjective g'
    refine ⟨(shiftFunctor C n).map f, ?_⟩
    rw [← cancel_mono ((F.commShiftIso n).hom.app Y), F.commShiftIso_hom_naturality, hf,
      Functor.map_nsmul, hg']
    simp

omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] in
theorem shift_left {X : C} (h : ∀ n : ℤ, IsBijectiveUpTo F c X (N⟦n⟧)) (m n : ℤ) :
    IsBijectiveUpTo F c (X⟦m⟧) (N⟦n⟧) :=
  ((h (n - m)).shift m).of_iso (Iso.refl _)
    ((shiftFunctorAdd' C (n - m) m n (sub_add_cancel n m)).symm.app N)

/-- The five lemma for the maps out of a distinguished triangle. -/
theorem obj₂ [F.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : ∀ n : ℤ, IsBijectiveUpTo F c T.obj₁ (N⟦n⟧))
    (h₃ : ∀ n : ℤ, IsBijectiveUpTo F c T.obj₃ (N⟦n⟧)) (n : ℤ) :
    IsBijectiveUpTo F (c ^ 3) T.obj₂ (N⟦n⟧) where
  injective {f} hf := by
    obtain ⟨a, ha⟩ := T.yoneda_exact₂ hT (c • f) (by
      rw [Preadditive.comp_nsmul, (h₁ n).injective (by rw [F.map_comp, hf, comp_zero])])
    obtain ⟨b, hb⟩ := (F.mapTriangle.obj T).rotate.yoneda_exact₂
      (rot_of_distTriang _ (F.map_distinguished _ hT)) (F.map a) (by
        change F.map T.mor₂ ≫ F.map a = 0
        rw [← F.map_comp, ← ha, F.map_nsmul, hf, smul_zero])
    obtain ⟨e, he⟩ := (shift_left h₁ 1 n).surjective ((F.commShiftIso (1 : ℤ)).hom.app _ ≫ b)
    have h : F.map (c • a - T.mor₃ ≫ e) = 0 := by
      rw [F.map_sub, F.map_nsmul, F.map_comp, he, Preadditive.comp_nsmul, ← smul_sub, hb]
      exact (congrArg (c • ·) (sub_eq_zero.2 (Category.assoc ..))).trans (smul_zero c)
    have hw : T.mor₂ ≫ T.mor₃ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    have := congrArg (T.mor₂ ≫ ·) ((h₃ n).injective h)
    rw [Preadditive.comp_nsmul, Preadditive.comp_sub, Preadditive.comp_nsmul, reassoc_of% hw,
      zero_comp, sub_zero, comp_zero, ← ha] at this
    rw [pow_succ', pow_two, mul_smul, mul_smul, this]
  surjective g := by
    obtain ⟨a, ha⟩ := (h₁ n).surjective (F.map T.mor₁ ≫ g)
    have hT' := inv_rot_of_distTriang _ hT
    let δ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have hδ : F.map (δ ≫ a) = 0 := by
      have hw : δ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      rw [F.map_comp, ha, Preadditive.comp_nsmul, ← F.map_comp_assoc, hw, F.map_zero, zero_comp,
        smul_zero]
    obtain ⟨b, hb⟩ : ∃ b : T.obj₂ ⟶ N⟦n⟧, c • a = T.mor₁ ≫ b :=
      T.invRotate.yoneda_exact₂ hT' (c • a) ((Preadditive.comp_nsmul ..).trans
        ((shift_left h₃ (-1) n).injective hδ))
    obtain ⟨e, he⟩ : ∃ e : F.obj T.obj₃ ⟶ _, c ^ 2 • g - F.map b = F.map T.mor₂ ≫ e :=
      (F.mapTriangle.obj T).yoneda_exact₂ (F.map_distinguished _ hT) (c ^ 2 • g - F.map b) (by
        change F.map T.mor₁ ≫ (c ^ 2 • g - F.map b) = 0
        rw [Preadditive.comp_sub, ← F.map_comp, ← hb, F.map_nsmul, ha, Preadditive.comp_nsmul,
          pow_two, mul_smul, sub_self])
    obtain ⟨e', he'⟩ := (h₃ n).surjective e
    refine ⟨c • b + T.mor₂ ≫ e', ?_⟩
    rw [F.map_add, F.map_nsmul, F.map_comp, he', Preadditive.comp_nsmul, ← he, ← smul_add,
      add_sub_cancel, pow_succ' c 2, mul_smul]

end IsBijectiveUpTo

variable (F c N) {B : Type*} [Category* B] [HasZeroObject B] [HasShift B ℤ] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {I : Type*} (G : I → B ⥤ C)

/-- The objects such that `F` is bijective up to multiples by one power of `c` on the maps from
their images under all functors `G x` to the shifts of `N`. -/
def uniformlyBijective : ObjectProperty B := fun X ↦
  ∃ r : ℕ, ∀ (x : I) (n : ℤ), IsBijectiveUpTo F (c ^ r) ((G x).obj X) (N⟦n⟧)

instance : (uniformlyBijective F c N G).IsStableUnderRetracts where
  of_retract s h := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, fun x n ↦ (hr x n).of_retract (s.map (G x)) (.refl _)⟩

instance [F.IsTriangulated] [∀ x, (G x).CommShift ℤ] [∀ x, (G x).IsTriangulated] :
    (uniformlyBijective F c N G).IsTriangulated where
  exists_zero := ⟨_, isZero_zero B, 0, fun x n ↦
    have h := (G x).map_isZero (isZero_zero B)
    ⟨fun _ ↦ h.eq_of_src _ _, fun _ ↦ ⟨0, (F.map_isZero h).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy m := ⟨fun X ⟨r, hr⟩ ↦ ⟨r, fun x n ↦
    (IsBijectiveUpTo.shift_left (hr x) m n).of_iso (((G x).commShiftIso m).symm.app X)
      (Iso.refl _)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨max r s * 3, fun x n ↦ by
    rw [pow_mul]
    exact IsBijectiveUpTo.obj₂ ((G x).map_distinguished _ hT)
      (fun n ↦ (hr x n).of_dvd (pow_dvd_pow c (le_max_left r s)))
      (fun n ↦ (hs x n).of_dvd (pow_dvd_pow c (le_max_right r s))) n⟩

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

theorem isBijectiveUpTo_mapDerivedPlus_adicι {V W : Adic.ModuleSystem S F E}
    (hW : Weil.IsConstructible ℓ W.obj.obj.a) (n : ℤ) :
    IsBijectiveUpTo (adicι S F E).mapDerivedPlus (ℓ ^ 3) ((Plus.singleFunctor _ 0).obj V)
      (((Plus.singleFunctor _ 0).obj W)⟦n⟧) := by
  have : HasExt.{1} (WeilSystem S F (IntegerRing E)) := hasExt_of_enoughInjectives _
  have : HasExt.{1} (Adic.ModuleSystem S F E) := hasExt_of_enoughInjectives _
  exact isBijectiveUpTo_mapDerivedPlus (isExtBijective_of_isConstructible (fun _ ↦
    ⟨fun ⟨X, ⟨e⟩⟩ ↦ ObjectProperty.prop_of_iso _ e X.property, fun h ↦ ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩⟩)
      (fun x hx ↦ (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans hx)).resolve_left
        (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) V hW) n

end FurtherNotions.WebsterWilliamson.Uniform

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [S.IsAlgebraic] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- Consider the image of a constructible complex under an exact functor. On the maps from its
restrictions to the charts to the shifts of a constructible sheaf, the inclusion of the `ℓ`-adic
systems into the Weil systems is bijective up to multiples by one power of `ℓ`. -/
theorem exists_pow_smul_of_constructibleComplex
    (I : Adic.ModuleSystem S F E ⥤ Adic.ModuleSystem T F E) [I.Additive] [PreservesFiniteLimits I]
    [PreservesFiniteColimits I] {L : Plus (Adic.ModuleSystem S F E)}
    (hL : Adic.constructibleComplex S F E L) {N : Adic.ModuleSystem T F E}
    (hN : Weil.IsConstructible ℓ N.obj.obj.a) : ∃ r : ℕ, ∀ (X : QuotientStack.Chart T F) (j : ℤ),
      (∀ f : ((Adic.chartRestriction T F E).obj X).mapDerivedPlus.obj (I.mapDerivedPlus.obj L) ⟶
        ((Plus.singleFunctor _ 0).obj N)⟦j⟧,
          (adicι T F E).mapDerivedPlus.map f = 0 → ℓ ^ r • f = 0) ∧
      ∀ g : (adicι T F E).mapDerivedPlus.obj (((Adic.chartRestriction T F E).obj
          X).mapDerivedPlus.obj (I.mapDerivedPlus.obj L)) ⟶
            (adicι T F E).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj N)⟦j⟧),
        ∃ f, (adicι T F E).mapDerivedPlus.map f = ℓ ^ r • g := by
  let R := Adic.chartRestriction T F E
  have key : adicSheaves S F E ≤ Uniform.uniformlyBijective (adicι T F E).mapDerivedPlus ℓ
      ((Plus.singleFunctor _ 0).obj N) fun X ↦ I.mapDerivedPlus ⋙ (R.obj X).mapDerivedPlus := by
    rintro K ⟨V, -, ⟨e⟩⟩
    refine ⟨3, fun X n ↦ (Uniform.isBijectiveUpTo_mapDerivedPlus_adicι hN n).of_iso
      (((singlePlusIso (R.obj X)).app (I.obj V)).symm ≪≫ (R.obj X).mapDerivedPlus.mapIso
        (((singlePlusIso I).app V).symm ≪≫ I.mapDerivedPlus.mapIso e)) (Iso.refl _)⟩
  obtain ⟨r, hr⟩ := (ObjectProperty.triangEnvelope_le_iff _).2 key L hL
  exact ⟨r, fun X j ↦ ⟨fun _ ↦ (hr X j).injective, (hr X j).surjective⟩⟩

end FurtherNotions.WebsterWilliamson
