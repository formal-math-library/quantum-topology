import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.GenericStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AtlasStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenDegree
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Pairings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenUnions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Cones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks

/-!
# Maps between the steps of two weight filtrations

Let `f` be a map between steps of two weight filtrations of one complex. If a shift makes all graded
pieces perverse, then the cone of `f` has stalks in one degree only near a general point of an
irreducible closed substack. The weights of these stalks are bounded by those of the steps. They are
also bounded by those of the dual complexes of the next graded pieces. So the cone is zero.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasGenericDuals F E d v`: the degrees and weights of the stalks of
  the dual complex near such points.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_of_hasGenericBounds`: the cone is zero.
-/

open CategoryTheory DerivedCategory Idempotents Limits Pretriangulated WebsterWilliamson
open QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable [S.IsAlgebraic] [NeZero (ℓ : k)] {T : Type} [CommRing T] [Algebra k T]
  [Algebra.FiniteType k T] {x : S.Points T}

/-- Let `C` have no stalks on `U`, and stalks in degree `e` only on `V`. -/
theorem HasDualStalks.exists_hasEigenvaluesIn (hx : IsAtlas x) {U V : OpenPart S} {c : ℕ}
    (h : HasDualStalks F E U c) (hU : Adic.IsIrreducibleComplement U) (hVU : ¬ V.1 ≤ U.1)
    {C : Weil.RationalComplex S F E} {e : ℤ}
    (hC : ∀ P : GeometricPoint S F, P.point ∈ V.1 F → P.point ∈ U.1 F →
      IsZeroAt P ((toLarge _ F E).obj C))
    (hC' : ∀ P : GeometricPoint S F, P.point ∈ V.1 F →
      ∀ (s : ℕ) (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → ∀ j ≠ e,
        ∀ v : (largeCohomology φ j).obj ((toLarge _ F E).obj C),
          ((largeCohomology φ j).obj ((toLarge _ F E).obj C)).ρ (1, .ofAdd 1) v = v → v = 0) :
    ∃ V' : OpenPart S, V'.1 ≤ V.1 ∧ ¬ V'.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F, P.point ∈ V'.1 F →
      P.point ∉ U.1 F → ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) {B},
        HasEigenvaluesIn B ((largeDual E φ (2 * c - e)).obj ((toLarge _ F E).obj C)).unop →
          HasEigenvaluesIn {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ c}
            ((largeCohomology φ e).obj ((toLarge _ F E).obj C)) := by
  obtain ⟨W, hW, hW', h₀, ⟨t⟩⟩ := exists_retract_largeOpen hx hC hC'
  obtain ⟨V₁, hV₁, h⟩ := h.exists_openPart W hW hW' h₀
  obtain ⟨V', hV, hV', hVU'⟩ := exists_le_of_isIrreducibleComplement hU hVU hV₁
  refine ⟨V', hV, hVU', fun P hP hPU s φ B hB ↦ ?_⟩
  have hPV := hV _ _ _ hP
  obtain ⟨i⟩ := nonempty_largeOpen_largeDual_iso φ hPV E (2 * c - e)
  exact ((((h P (hV' _ _ _ hP) hPU φ).2.2 e).of_retract t).comp.of_iso i.symm
    (largeOpenStalkIso E φ hPV e).symm).hasEigenvaluesIn
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ Nat.card_pos.ne'))) hB

variable (F E) in
/-- The degrees and weights of the stalks of the dual complex, on an open part of every irreducible
closed substack. -/
def HasGenericDuals (d v : ℤ) : ObjectProperty (Weil.RationalComplex S F E) := fun X ↦
  ∀ (U : OpenPart S) (m c : ℕ), Adic.IsIrreducibleComplement U → Adic.IsComplementDim U m →
    HasDualStalks F E U c → ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint S F,
      P.point ∈ V.1 F → P.point ∉ U.1 F → HasDualBounds P (2 * c + m - d) v X

section

variable {v : ℤ} {X X' M A A' C : Weil.RationalComplex S F E} {f : X ⟶ X'} {p : X' ⟶ C}
  {q : C ⟶ X⟦(1 : ℤ)⟧} (hf : Triangle.mk f p q ∈ distTriang _) {g : X ⟶ M} {g₁ : M ⟶ A}
  {g₂ : A ⟶ X⟦(1 : ℤ)⟧} (hg : Triangle.mk g g₁ g₂ ∈ distTriang _) {g' : X' ⟶ M} {g₁' : M ⟶ A'}
  {g₂' : A' ⟶ X'⟦(1 : ℤ)⟧} (hg' : Triangle.mk g' g₁' g₂' ∈ distTriang _) (h : f ≫ g' = g)
  (hb : HasDualWeights (v + 1) A)

include hf hg hg' h hb

/-- At a point where the cone has stalks in one degree only, they have no invariants by their
weights, for the Frobenius isomorphisms that come from schemes. -/
theorem eq_zero_of_dual {P : GeometricPoint S F} {e t : ℤ} {c : ℕ} (hX : HasStalkBounds P e v X)
    (hX' : HasStalkBounds P e v X') (hb' : HasDualBounds P t (v + 1) A') (ht : t ≤ 2 * c - e)
    {s : ℕ} {φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint} (hs : s ≠ 0)
    (hφ : IsFromScheme (IntegerRing E) φ)
    (hC : ∀ j ≠ e, ∀ y : (largeCohomology φ j).obj ((toLarge S F E).obj C),
      ((largeCohomology φ j).obj ((toLarge S F E).obj C)).ρ (1, .ofAdd 1) y = y → y = 0)
    (hw : ∀ {B}, HasEigenvaluesIn B ((largeDual E φ (2 * c - e)).obj ((toLarge _ F E).obj C)).unop →
      HasEigenvaluesIn {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ c}
        ((largeCohomology φ e).obj ((toLarge _ F E).obj C))) (j : ℤ)
    (y : (largeCohomology φ j).obj ((toLarge S F E).obj C))
    (hy : ((largeCohomology φ j).obj ((toLarge S F E).obj C)).ρ (1, .ofAdd 1) y = y) : y = 0 := by
  obtain rfl | hj := eq_or_ne j e
  · have h₁ := hw (hasEigenvaluesIn_largeDual_of_distTriang hf hg hg' h hb' hs ht
      (hb.hasEigenvaluesIn hs hφ _))
    exact (isKilledBy_of_distTriang hf hX hX' φ hs).map_eq_zero h₁
      (disjoint_isWeilNumber (one_lt_pow₀ Finite.one_lt_card hs) (by omega)) (𝟙 _) hy
  · exact hC j hj y hy

end

section

variable {d v : ℤ} (hx : IsAtlas x)
  (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
  (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
  (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c)
  {X X' M A A' C : Weil.RationalComplex S F E} {f : X ⟶ X'} {p : X' ⟶ C} {q : C ⟶ X⟦(1 : ℤ)⟧}
  (hf : Triangle.mk f p q ∈ distTriang _) {g : X ⟶ M} {g₁ : M ⟶ A} {g₂ : A ⟶ X⟦(1 : ℤ)⟧}
  (hg : Triangle.mk g g₁ g₂ ∈ distTriang _) {g' : X' ⟶ M} {g₁' : M ⟶ A'} {g₂' : A' ⟶ X'⟦(1 : ℤ)⟧}
  (hg' : Triangle.mk g' g₁' g₂' ∈ distTriang _) (h : f ≫ g' = g)
  (hX : HasGenericBounds S F E d v X) (hX' : HasGenericBounds S F E d v X')
  (hA : Weil.HasLattice (HasPerverseDegrees ℓ) (A⟦d⟧))
  (hA' : Weil.HasLattice (HasPerverseDegrees ℓ) (A'⟦d⟧))
  (hb : HasDualWeights (v + 1) A) (hb' : HasGenericDuals F E d (v + 1) A')

include hx hS hd hG hg hg' h hX hX' hA hA' hb hb'

include hf in
/-- The cone is zero, by induction on the open parts. -/
theorem isZero_of_hasGenericBounds : IsZero C := by
  obtain ⟨U, hU, hU'⟩ := OpenPart.exists_union {V : OpenPart S | ∀ P : GeometricPoint S F,
    P.point ∈ V.1 F → IsZeroAt P ((toLarge S F E).obj C)}
  replace hU' (P : GeometricPoint S F) (hP : P.point ∈ U.1 F) :
      IsZeroAt P ((toLarge S F E).obj C) := by
    obtain ⟨V, hV, h⟩ := hU' F P.point hP
    exact hV P h
  by_cases hUT : U.1 = ⊤
  · exact isZero_of_isZeroAt hx fun P ↦ hU' P (hUT ▸ trivial)
  exfalso
  obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top S
  obtain ⟨U', V₁, hI, h₁, -, h₃, h₄⟩ := exists_isIrreducibleComplement hS (U := U) (V := V₀)
    fun h ↦ hUT (top_le_iff.1 (hV₀ ▸ h))
  obtain ⟨m, hm⟩ := hd U' hI
  obtain ⟨c, hc⟩ := hG U' hI
  obtain ⟨V₂, h₅, hX⟩ := hX U' m hI hm
  obtain ⟨V₃, h₆, hX'⟩ := hX' U' m hI hm
  obtain ⟨V₄, h₇, hA⟩ := exists_isZero_largeSupport hI hm hA
  obtain ⟨V₅, h₈, hA'⟩ := exists_isZero_largeSupport hI hm
    (hasPerverseDegrees_shift hA' (a := -1) (neg_add_cancel_comm_assoc 1 d))
  obtain ⟨V₆, h₉, hb'⟩ := hb' U' m c hI hm hc
  obtain ⟨W, hW₁, hW₂, h₁₀⟩ := exists_le_of_isIrreducibleComplement hI h₃ h₅
  obtain ⟨W', hW', hW₃, h₁₁⟩ := exists_le_of_isIrreducibleComplement hI h₁₀ h₆
  obtain ⟨W'', hW'', hW₄, h₁₂⟩ := exists_le_of_isIrreducibleComplement hI h₁₁ h₇
  obtain ⟨V, hV, hW₅, h₁₃⟩ := exists_le_of_isIrreducibleComplement hI h₁₂ h₈
  have hVW := (hV.trans hW'').trans hW'
  have hV₁ := (inf_le_inf_right U'.1 (hVW.trans hW₁)).trans h₄
  -- at the points outside `U'` the cone has stalks in degree `d - m` only
  have hC (P : GeometricPoint S F) (hP : P.point ∈ V.1 F) (hPU : P.point ∈ U'.1 F) :
      IsZeroAt P ((toLarge S F E).obj C) :=
    hU' P (hV₁ _ _ _ ⟨hP, hPU⟩)
  have hC' (P : GeometricPoint S F) (hP : P.point ∈ V.1 F) (s : ℕ)
      (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (hs : s ≠ 0) (j : ℤ) (hj : j ≠ d - m)
      (y : (largeCohomology φ j).obj ((toLarge S F E).obj C))
      (hy : ((largeCohomology φ j).obj ((toLarge S F E).obj C)).ρ (1, .ofAdd 1) y = y) :
      y = 0 := by
    by_cases hPU : P.point ∈ U'.1 F
    · exact hC P hP hPU s φ hs j y hy
    exact eq_zero_of_isZero (isZero_largeCohomology_of_distTriang hf hg hg' h
      (isZero_largeOpen hx hU') (hX P (hVW.trans hW₂ _ _ _ hP) hPU)
      (hX' P ((hV.trans hW'').trans hW₃ _ _ _ hP) hPU) φ (fun hj ↦ hA' V U hW₅ h₁ hV₁ P hP φ
        ((Int.lt_add_one_of_le hj).trans_eq (add_sub_right_comm ..).symm))
      (fun hj ↦ hA V U (hV.trans hW₄) h₁ hV₁ P hP φ hj) hj) y
  obtain ⟨V', hV', h₁₄, hw⟩ := hc.exists_hasEigenvaluesIn hx hI h₁₃ hC hC'
  obtain ⟨V'', hV'', hW₆, h₁₅⟩ := exists_le_of_isIrreducibleComplement hI h₁₄ h₉
  refine h₁₅ ((hU V'' fun P hP ↦ isZeroAt_of_isFromScheme hx fun Q hQ _ φ hs hφ ↦ ?_).trans h₁)
  replace hP := (hQ V'').2 hP
  have hQV := hV' _ _ _ (hV'' _ _ _ hP)
  by_cases hQU : Q.point ∈ U'.1 F
  · exact hC Q hQV hQU _ φ hs
  have h₁₆ := hX Q (hVW.trans hW₂ _ _ _ hQV) hQU
  have h₁₇ := hX' Q ((hV.trans hW'').trans hW₃ _ _ _ hQV) hQU
  have h₁₈ := hb' Q (hW₆ _ _ _ hP) hQU
  have h₁₉ {B} := hw Q (hV'' _ _ _ hP) hQU φ (B := B)
  with_reducible
    exact eq_zero_of_dual hf hg hg' h hb h₁₆ h₁₇ h₁₈ (by lia) hs hφ (hC' Q hQV _ φ hs) h₁₉

end

end FurtherNotions.WebsterWilliamson
