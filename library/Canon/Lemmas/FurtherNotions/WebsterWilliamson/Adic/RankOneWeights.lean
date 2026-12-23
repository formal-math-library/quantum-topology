import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.VarietyDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeightTwists
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicExt
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.WeightBounds
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RankOneWeights

/-!
# The weights of constant `ℓ`-adic sheaves of rank one

On the stack of a closed braid, a constant `ℓ`-adic sheaf of rank one is pure if the Frobenius
automorphism acts by a Weil number. Otherwise it has no finite filtration with pure graded pieces.

## Main results

* `FurtherNotions.WebsterWilliamson.isPure_rankOneSheaf_iff`: the weight of such a sheaf.
* `FurtherNotions.WebsterWilliamson.exists_isPerverse_rankOneSheaf`: a shift makes it perverse.
* `FurtherNotions.WebsterWilliamson.le_of_hasWeightGE`: lower and upper bounds for weights.
* `FurtherNotions.WebsterWilliamson.exists_isWeilNumber_of_graded`: filtrations of such sheaves.
-/

open CategoryTheory DerivedCategory Limits Triangulated WebsterWilliamson QuotientStack ZeroObject
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- If a polynomial with roots in `A` kills the values of a homological functor at the graded pieces
of a finite filtration, then another one kills its value at the whole object. -/
private theorem isKilledBy_quotient {K : Type} [Field K] {A : Set K} {C D : Type*} [Category* C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated] (H : D ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) [H.IsHomological]
    (W : SpectralObject C EInt)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (h : ∀ i, IsKilledBy A ((G ⋙ H).obj (W.graded i))) :
    IsKilledBy A ((G ⋙ H).obj (W.quotient (bot_le : ⊥ ≤ ⊤))) := by
  obtain ⟨a, b, ha, hb⟩ := hW
  exact SpectralObject.prop_quotient W (P := (IsKilledBy A).inverseImage (G ⋙ H)) ha hb
    (fun _ hX ↦ IsKilledBy.of_isZero ((G ⋙ H).map_isZero hX))
      (fun T hT h₁ h₃ ↦ isKilledBy_obj_of_distTriang G hT H h₁ h₃) bot_le fun l _ _ ↦ h l

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A zero complex is pure of every weight. -/
theorem isPure_of_isZero {K : Adic.RationalComplex S F E} (hK : IsZero K) (v : ℤ) :
    Adic.IsPure v K := by
  have h₀ : IsZero (0 : (Adic.constructibleComplex S F E).FullSubcategory).obj :=
    (Adic.constructibleComplex S F E).ι.map_isZero (isZero_zero _)
  have i : K ≅ (Adic.ofLattice S F E).obj 0 :=
    hK.iso ((Adic.ofLattice S F E).map_isZero (isZero_zero _))
  refine ⟨Adic.hasLattice_iff.2 ⟨0, fun j ↦ hasPointwiseWeights_of_isZero
    ((Plus.homologyFunctor _ j ⋙ adicι S F E).map_isZero h₀) _, ⟨.ofIso i⟩⟩,
      Adic.hasWeightGE_iff.2 (Adic.hasLattice_iff.2 ⟨0, ?_, ⟨.ofIso i⟩⟩)⟩
  intro B _ _ _ I x hx j
  exact hasPointwiseWeights_of_isZero (((Adic.extSystem (affineStack k B) F E j).flip.obj
    _).map_isZero ((Adic.chartImage F E hx).rightDerivedFunctorPlus.op.map_isZero h₀.op)) _

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {u : (IntegerRing E)ˣ}

omit [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] in
/-- The constant sheaf of rank one is one of the constant sheaves on the closures of strata. -/
theorem exists_rankOneSystem_iso : ∃ K : Plus (Charts.WeilSheaf (braidStack w k) F (IntegerRing E)),
    Nonempty ((adicι _ F E).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
      (Adic.rankOneSystem _ F u)) ≅ (toSystem _ F _).mapDerivedPlus.obj K) ∧
    K = ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _) (scalarAut _ u)
      (braidStack.letter w k '' ((∅ : Finset (Fin w.length)) : Set _))))⟦(0 : ℤ)⟧ :=
  ⟨_, ⟨(singlePlusIso (adicι _ F E)).app (Adic.rankOneSystem _ F u) ≪≫ (mapRankOneIso _ F u).symm ≪≫
    (toSystem _ F _).mapDerivedPlus.mapIso
      (eqToIso (by simp) ≪≫ (shiftFunctorZero _ ℤ).symm.app _)⟩, rfl⟩

/-- A shift makes the constant sheaf of rank one perverse. -/
theorem exists_isPerverse_rankOneSheaf :
    ∃ d : ℤ, Adic.IsPerverse ((Adic.rankOneSheaf (braidStack w k) F u)⟦d⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨K, i, rfl⟩ := exists_rankOneSystem_iso (w := w) (k := k) (F := F) (u := u)
  obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
    ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
  exact ⟨_, isPerverse_shift_ofLattice i
    ((perverseDegrees ℓ (braidStack w k) F (IntegerRing E)).prop_of_iso
      ((shiftFunctorAdd' _ _ _ _ (zero_add _)).app _) (perverseDegrees_constant hq ∅ u))⟩

/-- A complex whose lattice is a shifted constant sheaf on the closure of a stratum is pure, if the
Frobenius automorphism acts by a Weil number. -/
theorem isPure_ofLattice_constant {v : ℤ} (h : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) {d : ℤ}
    {L : (Adic.constructibleComplex (braidStack w k) F E).FullSubcategory}
    {Z : Finset (Fin w.length)} (i : (adicι (braidStack w k) F E).mapDerivedPlus.obj L.obj ≅
      (toSystem (braidStack w k) F _).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          (braidStack.letter w k '' Z)))⟦d⟧)) :
    Adic.IsPure (v + d) ((Adic.ofLattice _ F E).obj L) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have e := Nonempty.intro (biproductUniqueIso fun _ : Fin 1 ↦
    ((Plus.singleFunctor (Charts.WeilSheaf (braidStack w k) F (IntegerRing E)) 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ _) (scalarAut _ u)
        (braidStack.letter w k '' Z)))⟦d⟧).symm
  have h₀ (i : Fin 1) : IsWeilNumber (Nat.card k) (v + d - d)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
    rwa [add_sub_cancel_right]
  refine isPure_ofLattice (fun j ↦ ?_) fun j ↦ (hasPointwiseWeights_dualHomology_sum h₀ e j).of_iso
    ((Weil.dualHomology _ F _ ℓ j).mapIso i.symm.op)
  exact ((hasStalkWeights_sum j (fun _ ↦ Set.toFinite _) h₀ e).of_iso
    ((Plus.homologyFunctor _ j).mapIso i)).hasPointwiseWeights Set.self_mem_Iic

/-- A constant sheaf of rank one has the weight of the Frobenius automorphism. -/
theorem isPure_rankOneSheaf {v : ℤ} (h : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    Adic.IsPure v (Adic.rankOneSheaf (braidStack w k) F u) := by
  obtain ⟨K, ⟨i⟩, rfl⟩ := exists_rankOneSystem_iso (w := w) (k := k) (F := F) (u := u)
  exact (add_zero v) ▸ isPure_ofLattice_constant h i

variable (w k F u) in
theorem not_isZero_weilRankOneSheaf : ¬ IsZero (Weil.rankOneSheaf (braidStack w k) F u) := fun h ↦ by
  have h' (d : ℤ) := (shiftFunctor _ d).map_isZero h
  exact absurd (Weil.eq_of_nonempty_rankOneSheaf_iso ⟨(h' 0).iso (h' 1)⟩).2 (by simp)

/-- If a constant sheaf of rank one has a finite filtration with pure graded pieces, then the
Frobenius automorphism acts by a Weil number. -/
theorem exists_isWeilNumber_of_graded
    {W : SpectralObject (Adic.RationalComplex (braidStack w k) F E) EInt}
    (e : W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ Adic.rankOneSheaf _ F u)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (h : ∀ i, ∃ v, Adic.HasWeightLE v (W.graded i)) : ∃ v, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  have hP := mt (isZero_of_isZeroAt (braidStack.isAtlas_universalPoint w k))
    (not_isZero_weilRankOneSheaf w k F u)
  simp only [IsZeroAt, not_forall] at hP
  obtain ⟨P, r, f, hr, j, x, hx, hx'⟩ := hP
  have := flat_algebraicClosure (E := E)
  let G := toWeilRational (braidStack w k) F E
  let H := toLarge (braidStack w k) F E ⋙ largeCohomology f j
  have : H.IsHomological := inferInstance
  let A : Set (AlgebraicClosure ℚ_[ℓ]) := {α | ∃ v, IsWeilNumber (Nat.card k ^ r) v α}
  have hg (l : ℤ) : IsKilledBy A ((G ⋙ H).obj (W.graded l)) := by
    obtain ⟨v, hv⟩ := h l
    obtain ⟨p, hp, hp', h'⟩ := isKilledBy_of_hasWeightLE (hasWeightLE_toWeilRational hv) f hr j
    exact ⟨p, hp, fun α hα ↦ have ⟨v, _, hv⟩ := hp' α hα; ⟨v, hv⟩, h'⟩
  obtain ⟨_, ⟨v, hα⟩, rfl, -⟩ := ((IsKilledBy A).prop_of_iso ((G ⋙ H).mapIso e ≪≫
    H.mapIso (Adic.toWeilRankOneIso _ F u)) (isKilledBy_quotient G H W hW hg)).exists_mem
      (Weil.eigenvalues_rankOneSheaf f j).2 hx' hx
  exact ⟨v, Weil.isWeilNumber_of_algebraMap_pow hr hα⟩

/-- On the stack of a closed braid, a lower bound for the weights of a complex is at most an upper
bound, if the complex is not zero and a shift makes it perverse. -/
theorem le_of_hasWeightGE {K : Adic.RationalComplex (braidStack w k) F E} (hK : ¬ IsZero K) {d : ℤ}
    (hd : Adic.IsPerverse (K⟦d⟧)) {a b : ℤ} (ha : Adic.HasWeightGE a K)
    (hb : Adic.HasWeightLE b K) : a ≤ b := by
  obtain ⟨V, hV⟩ := exists_openPart_eq_top (braidStack w k)
  let G := toWeilRational (braidStack w k) F E
  exact le_of_hasWeight (braidStack.isAtlas_universalPoint w k)
    (wellFounded_openPart_braidStack w k)
    (fun U hU ↦ exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1)
    (fun U hU ↦ exists_hasDualStalks_braidStack F E fun h ↦ hU.1 (top_le_iff.1 (hV ▸ h)))
    (mt (IsZero.of_full_of_faithful_of_isZero G K) hK)
    ((Weil.HasLattice _).prop_of_iso ((G.commShiftIso d).app _)
      (hasPerverseDegrees_toWeilRational hd))
    (hasDualWeights_toWeilRational ha) (hasWeightLE_toWeilRational hb)

/-- The weight of a constant sheaf of rank one is that of the Frobenius automorphism. -/
theorem isPure_rankOneSheaf_iff {v : ℤ} : Adic.IsPure v (Adic.rankOneSheaf (braidStack w k) F u) ↔
    IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  refine ⟨fun h ↦ ?_, isPure_rankOneSheaf⟩
  let G := toWeilRational (braidStack w k) F E
  let i : G.obj (Adic.rankOneSheaf _ F u) ≅ Weil.rankOneSheaf _ F u := Adic.toWeilRankOneIso _ F u
  obtain ⟨a, ha, ha'⟩ := Weil.hasWeight_rankOneSheaf_iff.1.1
    ((Weil.HasLattice _).prop_of_iso i (hasWeightLE_toWeilRational h.1))
  obtain ⟨d, hd⟩ := exists_isPerverse_rankOneSheaf (w := w) (k := k) (F := F) (u := u)
  have := le_of_hasWeightGE (fun h ↦ not_isZero_weilRankOneSheaf w k F u
    ((G.map_isZero h).of_iso i.symm)) hd h.2 (isPure_rankOneSheaf ha').1
  obtain rfl : a = v := by lia
  exact ha'

end FurtherNotions.WebsterWilliamson
