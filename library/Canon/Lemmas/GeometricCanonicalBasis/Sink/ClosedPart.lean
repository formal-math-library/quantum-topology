import Canon.Lemmas.GeometricCanonicalBasis.SimpleMinded
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The parts of a complex on a closed subspace

Let `I` be the direct image from a closed subspace, with the left adjoint `L` and the right adjoint
`S`, and let `M` be a family of objects that live on the closed subspace, without morphisms of
negative degree. If `I L K` is built from shifts of members of `M`, then the morphisms from `K` to
the shifts of members of `M` decide which shifts occur. Dually for `I S K` and the morphisms to `K`.
-/

open CategoryTheory Limits ObjectProperty

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {L S : C ⥤ D}
  {I : D ⥤ C} [I.CommShift ℤ] (adj : L ⊣ I) (adj' : I ⊣ S)

/-- The shifts of an object that lives on the closed subspace come from the closed subspace. -/
theorem exists_iso_shift_of_isIso_unit {N : C} [IsIso (adj.unit.app N)] (n : ℤ) :
    ∃ X : D, Nonempty (N⟦n⟧ ≅ I.obj X) :=
  ⟨(L.obj N)⟦n⟧, ⟨(shiftFunctor C n).mapIso (asIso (adj.unit.app N)) ≪≫
    ((I.commShiftIso n).app (L.obj N)).symm⟩⟩

variable [I.Full]

/-- A morphism from the restriction of `K` to the closed subspace to an object that lives there is
determined by its composite with the restriction. -/
theorem injective_unit_comp (K N : C) [IsIso (adj.unit.app N)] (n : ℤ) :
    Function.Injective fun f : I.obj (L.obj K) ⟶ N⟦n⟧ => adj.unit.app K ≫ f := by
  obtain ⟨X, ⟨e⟩⟩ := exists_iso_shift_of_isIso_unit adj (N := N) n
  intro f g hfg
  obtain ⟨f', hf⟩ := I.map_surjective (f ≫ e.hom)
  obtain ⟨g', hg⟩ := I.map_surjective (g ≫ e.hom)
  have : f' = g' := (adj.homEquiv _ _).injective <| by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, hf, hg]
    simpa using congrArg (· ≫ e.hom) hfg
  rw [← cancel_mono e.hom, ← hf, ← hg, this]

/-- A morphism from an object that lives on the closed subspace is determined by its composite with
the counit. -/
theorem injective_comp_counit (K N : C) [IsIso (adj.unit.app N)] (n : ℤ) :
    Function.Injective fun f : N⟦n⟧ ⟶ I.obj (S.obj K) => f ≫ adj'.counit.app K := by
  obtain ⟨X, ⟨e⟩⟩ := exists_iso_shift_of_isIso_unit adj (N := N) n
  intro f g hfg
  obtain ⟨f', hf⟩ := I.map_surjective (e.inv ≫ f)
  obtain ⟨g', hg⟩ := I.map_surjective (e.inv ≫ g)
  have : f' = g' := (adj'.homEquiv _ _).symm.injective <| by
    rw [adj'.homEquiv_counit, adj'.homEquiv_counit, hf, hg]
    simpa using congrArg (e.inv ≫ ·) hfg
  rw [← cancel_epi e.inv, ← hf, ← hg, this]

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]
  [Pretriangulated C] [IsTriangulated C] {ι : Type*} {M : ι → C}

instance : (shiftsIn M Set.univ).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨by
    rintro X (hX | ⟨c, k, -, ⟨e⟩⟩)
    · exact .inl ((shiftFunctor C a).map_isZero hX)
    · exact .inr ⟨c, k + a, trivial, ⟨(shiftFunctor C a).mapIso e ≪≫
        ((shiftFunctorAdd C k a).app (M c)).symm⟩⟩⟩

instance {P : ObjectProperty C} [P.IsStableUnderShift ℤ] :
    (extensionClosure P).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X ⟨n, hX⟩ =>
    ⟨n, (P.extensionProductIter n).le_shift a X hX⟩⟩

/-- The direct summands of iterated extensions of shifts of members of `M` form a triangulated
subcategory. -/
instance : (extensionClosure (shiftsIn M Set.univ)).retractClosure.IsTriangulated where
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ =>
    monotone_retractClosure (extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) _
      (extensionProduct_retractClosure_retractClosure_le _ _ _ ⟨_, _, _, _, _, hT, h₁, h₃⟩)

namespace IsSimpleMinded

variable (hM : IsSimpleMinded M) (hI : ∀ c, IsIso (adj.unit.app (M c))) {K : C} {a : ℤ}

include hM hI

/-- If there are no morphisms from `K` to the shifts of members of `M` by at most `a`, then the
restriction of `K` to the closed subspace is built from the other shifts. -/
theorem retractClosure_unit
    (hK : (extensionClosure (shiftsIn M Set.univ)).retractClosure (I.obj (L.obj K)))
    (h : ∀ c, ∀ n ≤ a, ∀ f : K ⟶ (M c)⟦n⟧, f = 0) :
    (extensionClosure (shiftsIn M (Set.Ioi a))).retractClosure (I.obj (L.obj K)) :=
  hM.retractClosure_of_hom_eq_zero a hK fun c n hn _ =>
    injective_unit_comp adj K (M c) n ((h c n hn _).trans comp_zero.symm)

include adj' in
/-- If there are no morphisms to `K` from the shifts of members of `M` by more than `a`, then the
part of `K` with support in the closed subspace is built from the other shifts. -/
theorem retractClosure_counit
    (hK : (extensionClosure (shiftsIn M Set.univ)).retractClosure (I.obj (S.obj K)))
    (h : ∀ c, ∀ n > a, ∀ f : (M c)⟦n⟧ ⟶ K, f = 0) :
    (extensionClosure (shiftsIn M (Set.Iic a))).retractClosure (I.obj (S.obj K)) :=
  hM.retractClosure_of_eq_zero_hom a hK fun c n hn _ =>
    injective_comp_counit adj adj' K (M c) n ((h c n hn _).trans zero_comp.symm)

end IsSimpleMinded

end ComparisonTheorems.GeometricCanonicalBasis
