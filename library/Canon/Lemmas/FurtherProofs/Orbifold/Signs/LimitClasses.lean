/-
The linearised equations with given limits at the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldDifference
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitOperators

/-!
# The linearised equations with given limits

On a four-orbifold with ends the linearised equations at the connections which tend to given
critical connections lie in one class of operators: their limits at the ends are the linearised
equations at these critical connections.  These classes are glued from each other and from operators
over the cylinders over the ends.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.limitLine N B`: the linearised equation on the cylinder
  at the constant connection `B`.
* `FurtherProofs.Orbifold.SliceDatum.limitLines N ε B C`: the operators over the cylinder
  with the limits `B` and `C`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.limitClass W P l B`: the operators over the
  orbifold with the limits `B`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.operator_mem_limitClass`: the linearised
  equations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasEnds`: **the operators for all limits**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal BoundedContinuousFunction
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace approximable)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (AreEndCuts HasCylinder HasEnds ImaginaryForm add_mem_endClass_of_approximable
  corner endClass imaginary imaginaryPair imaginarySymbol isFredholm_comp_inr
  isOperatorClass_of_isFredholm pairsIn self_mem_comparable sub_mem_of_mem_comparable valuesIn)
open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable (N : SliceDatum J)

set_option maxSynthPendingDepth 3

/-- The linearised equation on the cylinder over `N` at the constant connection `B`. -/
def limitLine (B : {B // N.term.IsCritical B}) : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  N.line (.const ℝ (N.term.limitTerm B.2.1))

/-- The operators over the cylinder over an end of the sign `ε` with the limits `B` and `C`. -/
def limitLines (ε : ℝ) (B C : {B // N.term.IsCritical B}) :
    Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.lines ε (N.term.limitTerm B.2.1) (N.term.limitTerm C.2.1)

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε)

section Lines

set_option maxSynthPendingDepth 3

variable (k : κ)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

omit [I.Boundaryless] in
/-- The operators over the cylinder over an end. -/
theorem line_eq (b : ℝ →ᵇ (N k).ZeroTerm) : (N k).line b =
    (N k).bundle.imaginaryPairs.lineOperator (Ψ := (W.toEnd k).toEnd)
      (N k).bundle.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b := by
  unfold SliceDatum.line MetricBundle.lineOperator
  rfl

omit [I.Boundaryless] in
/-- Operators with limits over the cylinder over an end. -/
theorem lines_eq (b b' : (N k).ZeroTerm) : (N k).lines (ε k) b b' =
    (N k).bundle.imaginaryPairs.lineOperators (Ψ := (W.toEnd k).toEnd)
      (N k).bundle.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
      b b' := by
  unfold SliceDatum.lines MetricBundle.lineOperators SliceDatum.line MetricBundle.lineOperator
  rfl

omit [I.Boundaryless] in
private theorem limitOperator_eq (B : {B // (N k).term.IsCritical B}) :
    (W.toEnd k).limitOperator B = (N k).limitLine B :=
  (W.line_eq k (.const ℝ ((N k).term.limitTerm B.2.1))).symm

omit [I.Boundaryless] in
include W in
/-- **A connection** on the cylinder over an end with given limits. -/
theorem exists_operator_mem_limitLines {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] (B C : {B // (N k).term.IsCritical B}) :
    ∃ A : ℝ × (N k).Slice → FormSpace, (N k).bundle.cylinder.theory.IsField A ∧
      (∀ t y, ε k * t < -1 → A (t, y) = liftForm (B.1 y)) ∧
      (∀ t y, 1 < ε k * t → A (t, y) = liftForm (C.1 y)) ∧
      ∀ l : Λ, ((N k).family Λ).operator l A ∈ (N k).limitLines (ε k) B C := by
  obtain ⟨A, hA, h₁, h₂, h⟩ := W.exists_operator_mem_limitOperators (Λ := Λ) k B C
  refine ⟨A, hA, h₁, h₂, fun l => ?_⟩
  rw [SliceDatum.limitLines, lines_eq W k]
  exact h l

/-- **The operators over the cylinder over an end**, for any family of terms. -/
theorem hasCylinder_line [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {𝓛 : Type*} {β : 𝓛 → (N k).ZeroTerm} (hβ : ∀ s, ((N k).line (.const ℝ (β s))).IsInvertible) :
    HasCylinder atTop (W.pieces k) (fun a => (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)))
      (fun s => (N k).line (.const ℝ (β s))) fun s t => (N k).lines (ε k) (β s) (β t) := by
  simp only [line_eq W k, lines_eq W k] at hβ ⊢
  exact W.isEndSystem.hasCylinder (Φ := fun k => (W.toEnd k).toEnd) (k := k)
    (F := (N k).bundle.imaginaryPairs) (F' := (N k).bundle.cylinder.imaginaryForms)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _) hβ

end Lines

end QuaternionBundle.Ends

namespace SliceDatum

variable (N : SliceDatum J)

/-- The linearised equation at a constant connection, critical or not. -/
theorem operator_const_eq_line {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.bundle.IsConnection B) (l : Λ) : (N.family Λ).operator l (fun p => liftForm (B p.2)) =
      N.line (.const ℝ (N.term.limitTerm hB)) :=
  (N.cylinder.operator_eq_lineOperator (.inr 0) hB.path (isField_constant hB).2 (fun _ => rfl)
    l).trans (N.cylinder.line_eq (.inr 0) (.const ℝ (N.term.limitTerm hB))).symm

theorem operator_eq_limitLine {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] (B : {B // N.term.IsCritical B}) (l : Λ) :
    (N.family Λ).operator l (fun p => liftForm (B.1 p.2)) = N.limitLine B :=
  N.operator_const_eq_line B.2.1 l

variable {N} in
theorem isInvertible_limitLine (hN : N.term.IsRegular) (B : {B // N.term.IsCritical B}) :
    (N.limitLine B).IsInvertible :=
  N.cylinder.limitOperator_eq (.inr 0) B ▸ N.cylinder.isInvertible_limitOperator (.inr 0) hN B

end SliceDatum

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) [T2Space X]

/-- **The operators over the cylinder over an end.** -/
theorem hasCylinder (k : κ) (hN : (N k).term.IsRegular) :
    HasCylinder atTop (W.pieces k) (fun a => (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)))
      (N k).limitLine ((N k).limitLines (ε k)) := by
  exact W.hasCylinder_line k fun B => SliceDatum.isInvertible_limitLine hN B

/-- The ends are cut at places which move away. -/
theorem areEndCuts : AreEndCuts atTop W.pieces fun k a =>
    (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)) :=
  have := sigmaCompactSpace_quotient I X
  W.isEndSystem.areEndCuts (W := ImaginaryForm 4) (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _)

variable [Fintype κ] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  (P : Family F Λ) (l : Λ) (B : ∀ k, {B // (N k).term.IsCritical B})

/-- The operators over the orbifold whose limits at the ends are the linearised equations at the
connections `B` on the slices. -/
def limitClass : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :=
  endClass atTop W.pieces (P.operator l 0) fun k => (N k).limitLine (B k)

variable {W P l B} {A : X → FormSpace}

/-- Limits of operators of finite rank do not change the limits at the ends. -/
theorem add_mem_endClass {D U C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {K : ∀ k, (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (hU : U ∈ endClass atTop W.pieces D K) (hC : C ∈ approximable _ _) :
    U + C ∈ endClass atTop W.pieces D K :=
  have := sigmaCompactSpace_quotient I X
  add_mem_endClass_of_approximable hU hC fun k => W.isEndSystem.isSplitting_of_isSmallFarOut
    (Φ := fun k => (W.toEnd k).toEnd) (F' := (N k).bundle.cylinder.imaginaryForms)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _) (isSmallFarOut_of_mem_approximable _ hC)

omit [FiniteDimensional ℝ Λ] in
theorem add_mem_limitClass {U C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hU : U ∈ W.limitClass P l B) (hC : C ∈ approximable _ _) : U + C ∈ W.limitClass P l B :=
  add_mem_endClass hU hC

/-- **The linearised equations** at connections which tend to given connections of the slices,
critical or not. -/
theorem operator_mem_endClass (hP : P.IsCylindrical W) (hA : F.theory.IsField A)
    {b : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ k, (N k).bundle.IsConnection (b k)) {A₀ : X → FormSpace} (hA₀ : F.IsConnection A₀)
    (hn : T.IsNear A A₀) {R : ℝ}
    (h : ∀ k t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (b k y)) :
    P.operator l A ∈ endClass atTop W.pieces (P.operator l 0) fun k =>
      (N k).line (.const ℝ ((N k).term.limitTerm (hb k))) := by
  have := sigmaCompactSpace_quotient I X
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have h₀ : F.theory.IsField A₀ :=
    ⟨hA₀, W.isEndSystem.exists_norm_le_of_isConnection (Φ := W.toEnd) hA₀ hb h⟩
  have h1 : P.operator l A₀ ∈ endClass atTop W.pieces (P.operator l 0) fun k =>
      (N k).line (.const ℝ ((N k).term.limitTerm (hb k))) := by
    refine ⟨.of_forall fun a => ?_, fun k => ?_⟩
    · obtain ⟨U, hU⟩ := P.exists_operator_sub_eq l (A := 0) ⟨F.isConnection_zero, 0, by simp⟩ h₀ hC
      rw [hU]
      exact W.isEndSystem.comp_core_mem (Φ := fun k => (W.toEnd k).toEnd)
        (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
        (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
        (fun k => (W.endAt k).isIdentification.forms.restrict _ _) U a
    · beta_reduce
      rw [← (N k).operator_const_eq_line (hb k) ()]
      exact isSplitting_constant hP h₀ (hb k) (h k) l
  have h2 := add_mem_endClass h1 (P.operator_sub_mem l h₀ hA hn.memLp_four hC)
  rwa [add_sub_cancel] at h2

/-- **The linearised equations** at connections which tend to `B` have the limits `B`. -/
theorem operator_mem_limitClass (hP : P.IsCylindrical W) (hA : F.theory.IsField A)
    (hB : A ∈ W.near B) : P.operator l A ∈ W.limitClass P l B :=
  let ⟨_, _, hA₀, hn, h⟩ := hB
  operator_mem_endClass hP hA (fun k => (B k).2.1) hA₀ hn h

/-- The linearised equations at connections with given limits are Fredholm operators. -/
theorem isFredholm_operator_of_mem_withLimits (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (hl : ∀ x, IsStraight ((P.metric l).toFun x))
    (hA : F.theory.IsField A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) :
    IsFredholm (P.operator l A) := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hx
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨L, hL, -⟩ := P.exists_operator_eq l hA hC
  obtain ⟨L', hL', h2, -⟩ := W.hasDimension hP.isAdapted hN hA₀ h (W.exists_norm_le hA₀ h) hC hA hn
    hl (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) ⟨L, hL⟩
  have h3 : P.operator l A = .fst ℝ _ Unit ∘L L' ∘L .inr ℝ Λ _ := hL'.fieldOperator_eq hA
  rw [h3]
  exact (FloerAnalysis.isFredholm_equiv_comp (isFredholm_comp_inr h2) (.refl ℝ _)
    (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1

/-- The linearised equations are Fredholm operators. -/
theorem isFredholm_operator (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, IsStraight ((P.metric l).toFun x)) (hA : F.theory.IsField A) (hB : A ∈ W.near B) :
    IsFredholm (P.operator l A) :=
  let ⟨A₀, R, hA₀, hn, h⟩ := hB
  isFredholm_operator_of_mem_withLimits hP hN hl hA (x := fun k => ⟦B k⟧)
    ⟨A₀, R, hA₀, .of_isNear hn, fun k => ⟨B k, rfl, h k⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [Fintype κ] in
variable (W B) in
/-- Some connections are constant far out. -/
theorem exists_mem_constant : ∃ A, A ∈ W.constant B :=
  (W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd) fun k => (B k).2.1).imp
    fun _ h => ⟨h.1, 1, h.2⟩

omit [T2Space X] [Fintype κ] [J.Boundaryless] [I.Boundaryless] in
theorem constant_subset_near : W.constant B ⊆ W.near B := fun A ⟨hA, R, h⟩ =>
  ⟨A, R, hA, .refl _ _, h⟩

variable [DecidableEq κ] (hN : ∀ k, (N k).term.IsRegular)
include hN

omit [FiniteDimensional ℝ Λ] in
/-- One operator with limits gives all others. -/
private theorem hasEnds_of_mem {p q : ℕ} {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} (hS : corner S ∈ W.limitClass P l B)
    (hi : S.IsInvertible) :
    HasEnds atTop W.pieces (fun k a => (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)))
      (W.limitClass P l) fun k => (N k).limitLines (ε k) := by
  refine AreEndCuts.hasEnds (D := P.operator l 0) (K := fun k => (N k).limitLine)
    (𝒟₀ := fun k => (N k).limitLines (ε k)) W.areEndCuts (fun k => ?_) (x := B) hS hi
  exact W.hasCylinder k (hN k)

/-- **The operators with limits** are glued from each other and from those over the cylinders. -/
theorem hasEnds (hP : P.IsCylindrical W) (hl : ∀ x, IsStraight ((P.metric l).toFun x)) :
    HasEnds atTop W.pieces (fun k a => (N k).cuts (ε k) (W.sign_mul_self k) (a : Ioi (0 : ℝ)))
      (W.limitClass P l) fun k => (N k).limitLines (ε k) := by
  rcases isEmpty_or_nonempty (∀ k, {B // (N k).term.IsCritical B}) with _ | ⟨⟨B⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · obtain ⟨A, hA⟩ := W.exists_mem_constant B
    have hf := isFredholm_operator hP hN hl (isField_of_mem_constant hA) (constant_subset_near hA)
    obtain ⟨p, q, S, hS, hi⟩ := (isOperatorClass_of_isFredholm sub_mem_of_mem_comparable
      (self_mem_comparable (P.operator l A)) hf).exists_corner_eq (self_mem_comparable _)
    refine hasEnds_of_mem (B := B) hN ?_ hi
    rw [hS]
    exact operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
