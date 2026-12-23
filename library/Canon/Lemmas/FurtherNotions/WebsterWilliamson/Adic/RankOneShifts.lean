import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidPages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationExamples

/-!
# Shifts of constant `ℓ`-adic sheaves of rank one

Only one shift of a complex can be perverse, if the complex is not zero. So the zero complex has
filtrations with pure graded pieces that no common shift makes perverse.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_of_isPerverse_shift`: perverse shifts.
* `FurtherNotions.WebsterWilliamson.isPure_shift_rankOneSheaf`: the weights of the shifts of a constant
  sheaf of rank one.
* `FurtherNotions.WebsterWilliamson.exists_spectralObject_not_isPerverse`: a filtration of the zero
  complex.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated Triangulated WebsterWilliamson
open QuotientStack StatementNotions.WebsterWilliamson WebsterWilliamson.SpectralObject ZeroObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- If a finite filtration has only one graded piece, then this is the whole object. -/
theorem nonempty_graded_iso_of_isZero {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {W : SpectralObject C EInt}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) {v : ℤ}
    (h : ∀ i ≠ v, IsZero (W.graded i)) :
    Nonempty (W.graded v ≅ W.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) := by
  obtain ⟨a, b, ha, hb⟩ := hW
  have key {i j : EInt} (hij : i ≤ j) (hv : ∀ l : ℤ, i < l → l ≤ j → l ≠ v) :
      IsZero (W.quotient hij) :=
    prop_quotient W ha hb (fun _ ↦ id) (fun T hT ↦ T.isZero₂_of_isZero₁₃ hT) hij
      fun l hl hl' ↦ h l (hv l hl hl')
  have h₁ := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ ((v - 1 : ℤ) : EInt)))
    (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt v).le))
  have h₂ := W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ (v : EInt))) (homOfLE le_top)
  have i₁ := (Triangle.isZero₁_iff_isIso₂ _ h₁).1 (key bot_le fun l _ hl ↦ by
    have := WithBotTop.coe_le_coe.1 hl
    lia)
  have i₂ := (Triangle.isZero₃_iff_isIso₁ _ h₂).1 (key le_top fun l hl _ ↦ by
    have := WithBotTop.coe_lt_coe.1 hl
    lia)
  exact ⟨(@asIso _ _ _ _ _ i₁).symm ≪≫ @asIso _ _ _ _ _ i₂⟩

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : Adic.RationalComplex S F E}

/-- A zero complex is perverse. -/
theorem isPerverse_of_isZero (hK : IsZero K) : Adic.IsPerverse K :=
  Adic.IsPerverse.prop_of_iso (((Adic.ofLattice S F E).map_isZero (isZero_zero _)).iso hK)
    (isPerverse_ofLattice (L := 0) ((HasPerverseDegrees ℓ).prop_of_isZero
      (((Adic.constructibleComplex S F E).ι ⋙ (adicι S F E).mapDerivedPlus ⋙
        (Weil.inverseImage F S.isSmooth_fromSpace _).mapDerivedPlus).map_isZero (isZero_zero _))))

/-- Only one shift of a complex that is not zero can be perverse. -/
theorem isZero_of_isPerverse_shift {a b : ℤ} (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
    (ha : Adic.IsPerverse (K⟦a⟧)) (hb : Adic.IsPerverse (K⟦b⟧)) (h : a < b) : IsZero K := by
  let G := toWeilRational S F E
  have hG {d : ℤ} (h : Adic.IsPerverse (K⟦d⟧)) :
      Weil.HasLattice (HasPerverseDegrees ℓ) ((G.obj K)⟦d⟧) :=
    (Weil.HasLattice _).prop_of_iso ((G.commShiftIso d).app K) (hasPerverseDegrees_toWeilRational h)
  exact (IsZero.iff_id_eq_zero K).2 (G.map_injective ((G.map_id K).trans
    ((eq_zero_of_shift_lt hS hd (hG ha) (hG hb) h (𝟙 _)).trans (G.map_zero _ _).symm)))

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {u : (IntegerRing E)ˣ}

theorem not_isZero_rankOneSheaf : ¬ IsZero (Adic.rankOneSheaf (braidStack w k) F u) := fun h ↦
  not_isZero_weilRankOneSheaf w k F u
    (((toWeilRational _ F E).map_isZero h).of_iso (Adic.toWeilRankOneIso _ F u).symm)

/-- A shift of a complex by `d` adds `d` to the weight. -/
theorem isPure_shift_rankOneSheaf {v : ℤ} (h : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (d : ℤ) :
    Adic.IsPure (v + d) ((Adic.rankOneSheaf (braidStack w k) F u)⟦d⟧) := by
  obtain ⟨K, ⟨i⟩, rfl⟩ := exists_rankOneSystem_iso (w := w) (k := k) (F := F) (u := u)
  let L : (Adic.constructibleComplex (braidStack w k) F E).FullSubcategory :=
    ⟨_, Adic.constructibleComplex_rankOneSystem _ F u⟩
  let T := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus
  let I := (adicι (braidStack w k) F E).mapDerivedPlus
  exact (Adic.IsPure _).prop_of_iso (((Adic.ofLattice _ F E).commShiftIso d).app L)
    (isPure_ofLattice_constant h (I.mapIso
      (((Adic.constructibleComplex _ F E).ι.commShiftIso d).app L) ≪≫ (I.commShiftIso d).app _ ≪≫
        (shiftFunctor _ d).mapIso (i ≪≫ T.mapIso ((shiftFunctorZero _ ℤ).app _)) ≪≫
          (T.commShiftIso d).symm.app _))

variable (w k F E) in
/-- The zero complex has a finite filtration with pure graded pieces of increasing weights that a
shift makes perverse, but not a common one. -/
theorem exists_spectralObject_not_isPerverse :
    ∃ W : SpectralObject (Adic.RationalComplex (braidStack w k) F E) EInt,
      IsZero (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) ∧
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
      (∀ i, Adic.IsPure i (W.graded i) ∧ ∃ d : ℤ, Adic.IsPerverse ((W.graded i)⟦d⟧)) ∧
        ¬ ∃ d : ℤ, ∀ i, Adic.IsPerverse ((W.graded i)⟦d⟧) := by
  have : (Adic.constructibleComplex (braidStack w k) F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  let L := Adic.rankOneSheaf (E := E) (braidStack w k) F 1
  have hL : ¬ IsZero L := not_isZero_rankOneSheaf
  have h₁ : IsWeilNumber (Nat.card k) 0 (algebraMap (IntegerRing E)
      (AlgebraicClosure (FractionRing (IntegerRing E))) (1 : (IntegerRing E)ˣ)) := by
    rw [Units.val_one, map_one]
    refine ⟨isAlgebraic_one, fun β hβ ↦ ?_⟩
    rw [minpoly.one, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hβ
    simp [hβ]
  obtain ⟨W, hW₀, hW, ⟨e₀⟩, hi⟩ :=
    exists_spectralObject_isZero (Adic.ofLattice _ F E) (Iso.refl L)
  have key {i d : ℤ} (e : W.graded i ≅ L⟦i⟧) (hd : Adic.IsPerverse ((W.graded i)⟦d⟧)) :
      Adic.IsPerverse (L⟦i + d⟧) :=
    Adic.IsPerverse.prop_of_iso ((shiftFunctor _ d).mapIso e ≪≫
      (shiftFunctorAdd _ i d).symm.app L) hd
  refine ⟨W, hW₀, hW, fun i ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · obtain h | ⟨⟨e⟩⟩ := hi i
    · exact ⟨isPure_of_isZero h i,
        0, isPerverse_of_isZero ((shiftFunctor _ (0 : ℤ)).map_isZero h)⟩
    · have h := isPure_shift_rankOneSheaf (w := w) (F := F) h₁ i
      rw [zero_add] at h
      obtain ⟨D, hD⟩ := exists_isPerverse_rankOneSheaf (w := w) (k := k) (F := F) (E := E) (u := 1)
      exact ⟨(Adic.IsPure i).prop_of_iso e.symm h, D - i, Adic.IsPerverse.prop_of_iso
        ((shiftFunctorAdd' _ i (D - i) D (by lia)).app L ≪≫
          (shiftFunctor _ (D - i)).mapIso e.symm) hD⟩
  · have hS := wellFounded_openPart_braidStack w k
    have hd' (U : OpenPart (braidStack w k)) (hU : Adic.IsIrreducibleComplement U) :=
      exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1
    obtain ⟨e⟩ := nonempty_graded_iso_of_isZero hW (v := 0) fun i hi₀ ↦ by
      obtain h | ⟨⟨e⟩⟩ := hi i
      · exact h
      obtain h | h := lt_or_gt_of_ne hi₀
      · exact (hL (isZero_of_isPerverse_shift hS hd' (key e (hd i)) (key e₀ (hd 0)) (by lia))).elim
      · exact (hL (isZero_of_isPerverse_shift hS hd' (key e₀ (hd 0)) (key e (hd i)) (by lia))).elim
    exact hL (((hW₀.of_iso e).of_iso e₀.symm).of_iso ((shiftFunctorZero _ ℤ).symm.app L))

end FurtherNotions.WebsterWilliamson
