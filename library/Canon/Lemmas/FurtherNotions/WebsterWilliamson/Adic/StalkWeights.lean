import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CohomologyWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.ConjugateEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.QuotientWeights

/-!
# The weights of a complex and the stalks of its cohomology sheaves

A complex with coefficients in the algebraic closure of the `ℓ`-adic numbers has weights at most `v`
if and only if its cohomology sheaves are mixed and, for every `j`, the eigenvalues of the Frobenius
automorphisms on the stalks of the cohomology sheaf in degree `j` have weights at most `v + j`.

## Main definitions

* `WebsterWilliamson.Adic.RationalSheaf.HasStalkWeights M U`: the eigenvalues on the stalks of the
  sheaf `M` have weights in the set `U`.

## Main results

* `WebsterWilliamson.HasPointwiseWeights.of_isKilledBy`: the pointwise weights of a mixed sheaf.
* `WebsterWilliamson.Adic.hasWeightLE_iff_hasStalkWeights`: the weights of a complex.
-/

open CategoryTheory Idempotents Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {P : (lisseEtaleTopology S F).Point}

instance : (stalkLimit P : WeilSystem S F R ⥤ ModuleCat.{0} R).Linear R where
  map_smul {V _} g r := limit.hom_ext fun m ↦ (limMap_π ..).trans
    ((congrArg (limit.π (V.obj.a ⋙ P.sheafFiber) m ≫ ·) ((memberStalk P m).map_smul r g)).trans
      ((Linear.comp_smul ..).trans ((congrArg (r • ·) (limMap_π (stalkHom g P) m).symm).trans
        (Linear.smul_comp ..).symm)))

/-- The Frobenius automorphisms of the `ℓ`-adic stalks of Weil sheaves at a point over a finite
field are natural. -/
def stalkLimitFrobenius {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) :
    (stalkLimit P : WeilSystem S F R ⥤ ModuleCat.{0} R) ⟶ stalkLimit P where
  app V := pointFrobenius V f
  naturality _ _ g := ((frobeniusStalk f).map g).h

theorem withEigenvalue_frobeniusStalk_iff {A : Type} [Field A] [Algebra R A] {α : A} {n : ℕ}
    {f : frobeniusPoint^[n] P ≅ P} {V : WeilSystem S F R} :
    withEigenvalue α ((frobeniusStalk f).obj V) ↔
      Module.End.HasEigenvalue (((stalkLimitFrobenius f).app V).hom.baseChange A) α := Iff.rfl

end

/-- The eigenvalues in the algebraic closure of the `ℓ`-adic numbers. -/
theorem hasStalkWeights_iff {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type}
    [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {V : WeilSystem S F (IntegerRing E)} {U : Set ℤ} : HasStalkWeights V U ↔
      ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
        ∀ α : AlgebraicClosure ℚ_[ℓ], Module.End.HasEigenvalue
          (((stalkLimitFrobenius f).app V).hom.baseChange (AlgebraicClosure ℚ_[ℓ])) α →
            ∃ u ∈ U, IsWeilNumber (Nat.card k ^ n) u α := by
  refine ⟨fun h P n f hn α hα ↦ h.exists_isWeilNumber f hn
    (withEigenvalue_frobeniusStalk_iff.2 hα), fun h P n f hn α hα ↦ ?_⟩
  have : Algebra.IsAlgebraic (IntegerRing E) (FractionRing (IntegerRing E)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : Algebra.IsAlgebraic (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    .trans _ (FractionRing (IntegerRing E)) _
  let σ : AlgebraicClosure (FractionRing (IntegerRing E)) →ₐ[IntegerRing E]
    AlgebraicClosure ℚ_[ℓ] := IsAlgClosed.lift
  obtain ⟨u, hu, h⟩ := h P n f hn _
    (withEigenvalue_frobeniusStalk_iff.1 (withEigenvalue_algHom σ hα))
  exact ⟨u, hu, isWeilNumber_of_algHom σ.toRingHom h⟩

namespace Adic.RationalSheaf

open ScalarExtension

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- At every point over the field with `q ^ n` elements, the eigenvalues of `F_(q ^ n)^*` on the
stalk are algebraic numbers with weights in the set `U`. -/
def HasStalkWeights (M : RationalSheaf S F E) (U : Set ℤ) : Prop :=
  ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
    ∀ α ∈ eigenvalues (stalkLimit P.toPoint) (stalkLimitFrobenius f) M,
      ∃ u ∈ U, IsWeilNumber (Nat.card k ^ n) u α

variable {M M' : RationalSheaf S F E} {U : Set ℤ}

/-- The weights of a direct summand. -/
theorem HasStalkWeights.of_retract (h : M'.HasStalkWeights U) (r : Retract M M') :
    M.HasStalkWeights U :=
  fun P n f hn α hα ↦ h P n f hn α (eigenvalues_subset r hα)

variable [FiniteDimensional ℚ_[ℓ] E]

/-- The weights of an `ℓ`-adic sheaf do not change if the scalars are extended. -/
theorem hasStalkWeights_of_iff {V : WeilSystem S F (IntegerRing E)} :
    ((of S F E).obj V).HasStalkWeights U ↔ WebsterWilliamson.HasStalkWeights V U := by
  rw [hasStalkWeights_iff]
  exact forall₄_congr fun P n f _ ↦ forall_congr' fun α ↦ imp_congr mem_eigenvalues_of_iff .rfl

/-- A mixed sheaf whose stalks have weights in `U` is a direct summand of such an `ℓ`-adic sheaf. -/
theorem exists_hasStalkWeights (hM : M.HasPointwiseWeights Set.univ) (h : M.HasStalkWeights U) :
    ∃ V, (WebsterWilliamson.HasPointwiseWeights V Set.univ ∧
      WebsterWilliamson.HasStalkWeights V U) ∧ Nonempty (Retract M ((of S F E).obj V)) := by
  obtain ⟨V, hV, ⟨r⟩⟩ := hM
  have := flat_algebraicClosure (E := E)
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := WeilSystem S F (IntegerRing E))
  obtain ⟨n, L, i, hi, hr, h'⟩ := exists_subobject.{0} r
  refine ⟨L, ⟨?_, hasStalkWeights_iff.2 fun P m f hm α hα ↦ ?_⟩, hr⟩
  · refine HasPointwiseWeights.of_mono (.of_isSummandUpTo one_ne_zero (fun N hN ↦ ⟨0, ?_⟩) hV
      Set.univ_nonempty) i
    rw [pow_zero, one_smul, ← biproduct.total]
    exact sum_mem fun j _ ↦ hN _ _
  · obtain ⟨σ, hσ⟩ := h' (stalkLimit P.toPoint) (stalkLimitFrobenius f) hα
    obtain ⟨w, hw, h⟩ := h P m f hm _ hσ
    exact ⟨w, hw, isWeilNumber_of_algHom σ.toAlgHom.toRingHom h⟩

end Adic.RationalSheaf

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {U : Set ℤ}

theorem IsKilledBy.of_injective {K : Type} [Field K] {A : Set K}
    {X Y : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (h : IsKilledBy A Y) (g : X ⟶ Y)
    (hg : Function.Injective g.hom) : IsKilledBy A X := by
  obtain ⟨p, hp, hp', h⟩ := h
  refine ⟨p, hp, hp', LinearMap.ext fun v ↦ hg ?_⟩
  exact (congr($(comp_aeval_eq (g.hom.isIntertwining' (.ofAdd 1, 1)) p) v)).trans
    (congr($h (g.hom v)).trans (map_zero g.hom).symm)

/-- A mixed sheaf has pointwise weights in `U`, if a polynomial whose roots have these weights kills
Frobenius on each stalk. -/
theorem HasPointwiseWeights.of_isKilledBy {V : WeilSystem S F (IntegerRing E)}
    (hV : HasPointwiseWeights V Set.univ) (hU : U.Nonempty)
    (h : ∀ (P : GeometricPoint S F) (r : ℕ) (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint), r ≠ 0 →
      IsKilledBy {α : AlgebraicClosure ℚ_[ℓ] | ∃ u ∈ U, IsWeilNumber (Nat.card k ^ r) u α}
        ((productRep _ ⋙ extendRep _ _ _).obj ((systemStalk f).obj V))) :
    HasPointwiseWeights V U := by
  have := flat_algebraicClosure (E := E)
  let R : ObjectProperty (WeilSystem S F (IntegerRing E)) := fun V ↦
    (∀ (P : GeometricPoint S F) (r : ℕ) (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint), r ≠ 0 →
      IsKilledBy {α : AlgebraicClosure ℚ_[ℓ] | ∃ u ∈ U, IsWeilNumber (Nat.card k ^ r) u α}
        ((productRep _ ⋙ extendRep _ _ _).obj ((systemStalk f).obj V))) → HasPointwiseWeights V U
  have key {V W : WeilSystem S F (IntegerRing E)} (g : V ⟶ W) [Mono g] {P : GeometricPoint S F}
      {r : ℕ} (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) {A : Set (AlgebraicClosure ℚ_[ℓ])}
      (h : IsKilledBy A ((productRep _ ⋙ extendRep _ _ _).obj ((systemStalk f).obj W))) :
      IsKilledBy A ((productRep _ ⋙ extendRep _ _ _).obj ((systemStalk f).obj V)) := by
    refine h.of_injective ((productRep _ ⋙ extendRep _ _ _).map ((systemStalk f).map g)) ?_
    refine Module.Flat.lTensor_preserves_injective_linearMap _ fun x y hxy ↦ funext fun m ↦ ?_
    exact (ModuleCat.mono_iff_injective ((memberStalk P.toPoint (.op m.down)).map g)).1
      inferInstance (congrFun hxy m)
  have : R.IsClosedUnderIsomorphisms :=
    ⟨fun e h h' ↦ (h fun P r f hr ↦ key e.hom f (h' P r f hr)).of_iso e.symm⟩
  refine HasFiniteFiltration.induction (R := R) (Q := hasPureWeight S F (IntegerRing E) Set.univ)
    (fun V hV _ ↦ hasPointwiseWeights_of_isZero hV U) ?_ hV h
  rintro T hT h₁ ⟨u, -, h₃⟩ h₂
  have := hT.mono_f
  have := hT.epi_g
  refine hasPointwiseWeights_of_shortExact hT (h₁ fun P r f hr ↦ key T.f f (h₂ P r f hr)) ?_
  by_cases hu : u ∈ U
  · exact (isPointwisePure_iff.1 h₃).hasPointwiseWeights hu
  · obtain ⟨u', hu'⟩ := hU
    refine HasStalkWeights.hasPointwiseWeights (u := u') (fun P n f hn α hα ↦ ?_) hu'
    obtain ⟨w, hw, h⟩ := hasStalkWeights_of_isKilledBy h₂ T.g P n f hn α hα
    exact absurd (eq_of_isWeilNumber (one_lt_pow₀ Finite.one_lt_card hn) h (h₃ P n f hn α hα) ▸ hw)
      hu

end

namespace Adic

open ScalarExtension FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex S F E} {v : ℤ}

/-- A complex has weights at most `v` if and only if its cohomology sheaves are mixed and the
eigenvalues of Frobenius on the stalks of its cohomology sheaf in degree `j` have weights at most
`v + j`, for every `j`. -/
theorem hasWeightLE_iff_hasStalkWeights : HasWeightLE v K ↔
    ∀ j, ((cohomologySheaf S F E j).obj K).HasPointwiseWeights Set.univ ∧
      ((cohomologySheaf S F E j).obj K).HasStalkWeights (Set.Iic (v + j)) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, hV, ⟨r⟩⟩ := hasWeightLE_iff_cohomologySheaf.1 h j
    exact ⟨⟨V, hV.mono (Set.subset_univ _), ⟨r⟩⟩,
      (RationalSheaf.hasStalkWeights_of_iff.2 hV.hasStalkWeights).of_retract r⟩
  · obtain ⟨L, ⟨r⟩, hL⟩ := exists_lattice (latticeSheaf S F E) (latticeSheafShiftIso S F E)
      (P := fun j V ↦ WebsterWilliamson.HasPointwiseWeights V Set.univ ∧
        WebsterWilliamson.HasStalkWeights V (Set.Iic (v + j)))
      (fun j V W hV hW ↦ ⟨(HasFiniteFiltration (hasPureWeight S F (IntegerRing E) _)).prop_biprod
        hV.1 hW.1, fun P n f hn α hα ↦ (withEigenvalue_frobeniusStalk_of_shortExact f
          (ShortComplex.Splitting.ofHasBinaryBiproduct V W).shortExact hα).elim
            (hV.2 P n f hn α) (hW.2 P n f hn α)⟩)
      (fun j V hV ↦ ⟨hV.1, fun P n f hn α hα ↦ (hV.2 P n f hn α hα).imp
        fun u hu ↦ ⟨Set.Iic_subset_Iic.2 (by lia) hu.1, hu.2⟩⟩) K
      fun j ↦ RationalSheaf.exists_hasStalkWeights (h j).1 (h j).2
    refine hasLattice_iff.2 ⟨L, fun j ↦ ?_, ⟨r⟩⟩
    obtain ⟨V, ⟨hV, hV'⟩, ⟨s⟩⟩ := hL j
    have h₁ := (RationalSheaf.hasPointwiseWeights_iff Set.univ_nonempty).1 ⟨V, hV, ⟨s⟩⟩
    have h₂ := RationalSheaf.hasStalkWeights_of_iff.1
      ((RationalSheaf.hasStalkWeights_of_iff.2 hV').of_retract s)
    refine h₁.of_isKilledBy Set.nonempty_Iic fun P r f hr ↦ isKilledBy_productRep
      (a := (ℓ : IntegerRing E)) ?_ ?_ fun α hα ↦ h₂.exists_isWeilNumber f hr hα
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
    · exact (ObjectProperty.prop_of_iso (IsNearlyAdic _) ((stalkSystem P.toPoint).mapIso
        (((adicι S F E).mapDerivedPlusHomologyIso j).app L.obj))
          (isNearlyAdic_homology (latticeComplex_mapDerivedPlus S F E L) j P))

end Adic

end WebsterWilliamson
