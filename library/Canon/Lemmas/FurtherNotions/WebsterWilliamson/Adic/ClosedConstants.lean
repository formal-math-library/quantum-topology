import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOne

/-!
# Constant `ℓ`-adic sheaves on closed substacks

## Main definitions

* `FurtherNotions.WebsterWilliamson.closedConstant F u Z`: the constant sheaves on closed substacks.

## Main results

* `FurtherNotions.WebsterWilliamson.constructibleComplex_constant`: these sheaves are constructible.
* `FurtherNotions.WebsterWilliamson.exists_mapDerivedPlus_adicι_iso`: sums of such sheaves in various
  degrees are constructible complexes of `ℓ`-adic systems.
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (u : (IntegerRing E)ˣ) (Z : Set (SemiInvariant S))

/-- At each level the power of `ℓ` that defines the level kills the constant sheaf. -/
theorem isModule_toSystem_constant :
    Adic.IsModule ℓ ((toSystem S F (IntegerRing E)).obj
      (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z)) := by
  intro m
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
  refine (Weil.hom_app_nsmul_id _ _ s).trans ?_
  let s' : LocallyConstant ((p.unop.toChart m).locus Z)
    (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E)} ^ m) := s
  refine LocallyConstant.ext (f := ((ℓ ^ m : ℕ) : IntegerRing E) • s') (g := 0) fun P ↦ ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (s' P)
  refine (congrArg (((ℓ ^ m : ℕ) : IntegerRing E) • ·) hx.symm).trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ ?_))
  exact Nat.cast_pow (α := IntegerRing E) ℓ m ▸
    Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m

variable (F) in
/-- The constant `ℓ`-adic sheaf on a closed substack, on which the geometric Frobenius automorphism
acts by the unit `u`. -/
abbrev closedConstant : Adic.ModuleSystem S F E :=
  ⟨_, isModule_toSystem_constant (F := F) u Z⟩

/-- The constant `ℓ`-adic sheaf has no torsion. -/
theorem isTorsionFree_constant : Adic.IsTorsionFree (closedConstant F u Z) := by
  intro m p s hs
  let M := adicQuotients ℓ (IntegerRing E)
  let f := LisseEtale.chartMap (𝟙 p.unop) m.le_succ
  let s' : LocallyConstant ((p.unop.toChart (m + 1)).locus Z) (M.obj (op (m + 1))) := s
  refine LocallyConstant.ext (g := (0 : LocallyConstant ((p.unop.toChart m).locus Z)
    (M.obj (op m)))) fun P ↦ ?_
  have h : ℓ • s' (Chart.locusMap Z f P) = 0 := DFunLike.congr_fun (F := LocallyConstant
    ((p.unop.toChart (m + 1)).locus Z) (M.obj (op (m + 1)))) hs _
  exact (congrArg ((scalarAut M u ^ f.power).hom.app _)
    (Adic.map_eq_zero_of_nsmul_eq_zero (Fact.out : ℓ.Prime).ne_zero m h)).trans (map_zero _)

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The constant `ℓ`-adic sheaf on a closed substack is constructible. -/
theorem constructibleComplex_constant : Adic.constructibleComplex S F E
    ((Plus.singleFunctor _ 0).obj (closedConstant F u Z)) :=
  ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _
    ⟨isConstructible_quotients ℓ _ Z, isTorsionFree_constant u Z⟩)

/-- Sums of shifted constant sheaves come from constructible complexes of `ℓ`-adic systems. -/
theorem exists_mapDerivedPlus_adicι_iso {m : ℕ} {Z : Fin m → Set (SemiInvariant S)}
    {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ}
    {K : Plus (Charts.WeilSheaf S F (IntegerRing E))} (e : Nonempty (K ≅ ⨁ fun i ↦
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ (u i)) (Z i)))⟦d i⟧)) :
    ∃ L : (Adic.constructibleComplex S F E).FullSubcategory, Nonempty
      ((adicι S F E).mapDerivedPlus.obj L.obj ≅ (toSystem S F _).mapDerivedPlus.obj K) := by
  obtain ⟨e⟩ := e
  let X (i : Fin m) : Plus (Adic.ModuleSystem S F E) :=
    ((Plus.singleFunctor _ 0).obj (closedConstant F (u i) (Z i)))⟦d i⟧
  have h (i) : Adic.constructibleComplex S F E (X i) :=
    (Adic.constructibleComplex S F E).le_shift (d i) _ (constructibleComplex_constant (u i) (Z i))
  have : (Adic.constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  let T := (toSystem S F (IntegerRing E)).mapDerivedPlus
  let I := (adicι S F E).mapDerivedPlus
  have e' (i) : I.obj (X i) ≅ T.obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (u i)) (Z i)))⟦d i⟧) :=
    (I.commShiftIso (d i)).app _ ≪≫ (shiftFunctor _ (d i)).mapIso
      ((singlePlusIso (adicι S F E)).app _ ≪≫ ((singlePlusIso (toSystem S F _)).app _).symm) ≪≫
        (T.commShiftIso (d i)).symm.app _
  exact ⟨⟨⨁ X, (Adic.constructibleComplex S F E).prop_of_iso (biproduct.isoProduct X).symm
    ((Adic.constructibleComplex S F E).prop_pi X h)⟩,
    ⟨I.mapBiproduct X ≪≫ biproduct.mapIso e' ≪≫ (T.mapBiproduct _).symm ≪≫ T.mapIso e.symm⟩⟩

end FurtherNotions.WebsterWilliamson
