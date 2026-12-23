/-
Signs of the linearised equations with given limits over orbifolds exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldCorners
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses

/-!
# Signs for given limits over orbifolds

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isNear_of_mem_near`: connections with the same
  limits are near.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.line_mem_near`: the line through two connections
  with the same limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreSigns`: the signs `σ` are the orientations `o`
  of the linearised equations at the connections which tend to `B`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_areSigns`: an orientation gives signs of
  each class of operators which contains the linearised equation at a connection with the given
  limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.orientsMoving_of_areSigns`: the orientations for
  all parameters.
* `FurtherProofs.Orbifold.SliceDatum.limitPair`: the limits `B` and `C` on the cylinder over `N`.
* `FurtherProofs.Orbifold.SliceDatum.mem_near_of_forall`: connections with the limits `B` and `C`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orientsMoving`: the signs for all
  parameters.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreSigns.eq_sign_nearSigns`: the signs at all
  connections with the given limits are their orientations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_areSigns_limitClass`: the signs for given
  limits.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsOperatorClass Orients OrientsMoving comparable
  corner isMoving_comparable isOperatorClass_of_isFredholm mem_comparable self_mem_comparable
  sub_mem_of_mem_comparable)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

section Near

variable {W : F.Ends N ε} {A A' : X → FormSpace} {B : ∀ k, {B // (N k).term.IsCritical B}}

omit [J.Boundaryless] in
/-- Connections with the same limits are near. -/
theorem isNear_of_mem_near (hA : A ∈ W.near B) (hA' : A' ∈ W.near B) : T.IsNear A A' := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hA
  obtain ⟨A₀', R', hA₀', hn', h'⟩ := hA'
  refine hn.trans (.trans ?_ hn'.symm)
  have key (x : X) (hx : max (max R R') 1 < W.time x) : A₀ x - A₀' x = 0 := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq
      (one_pos.trans ((le_max_right _ _).trans_lt hx))
    rw [W.isEndSystem.apply_map k p hp, max_lt_iff, max_lt_iff] at hx
    exact sub_eq_zero.2 ((h k p.1 p.2 hx.1.1).trans (h' k p.1 p.2 hx.1.2).symm)
  refine W.isNear_of_far hA₀ hA₀' (C := 0) (fun x hx => (norm_eq_zero.2 (key x hx)).le) ?_
  refine (memLp_congr_ae ?_).2 MemLp.zero
  exact (ae_restrict_mem (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).measurableSet).mono key

omit [J.Boundaryless] in
/-- The line through two connections with the same limits. -/
theorem line_mem_near (hA : A ∈ W.near B) (hA' : A' ∈ W.near B) (t : ℝ) :
    A + t • (A' - A) ∈ W.near B := by
  have h1 := isNear_of_mem_near hA' hA
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hA
  obtain ⟨C, hC⟩ := h1.exists_norm_le
  refine ⟨A₀, R, hA₀, .trans ⟨?_, |t| * C, fun x => ?_⟩ hn, h⟩
  · simpa [Pi.smul_def] using h1.memLp_two.const_smul t
  · simpa [norm_smul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg t)

end Near

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- The signs `σ` are the orientations `o` of the linearised equations at the connections which tend
to `B`. -/
def AreSigns (W : F.Ends N ε) (o : ∀ x, P.Signs (W.withLimits x)) (l : Λ)
    (B : ∀ k, {B // (N k).term.IsCritical B})
    (σ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) : Prop :=
  ∀ ⦃A : X → FormSpace⦄ (_ : F.theory.IsField A) (hB : A ∈ W.near B) ⦃p q : ℕ⦄
    (R : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
    corner R = P.operator l A → R.IsInvertible → σ R = (o fun k => ⟦B k⟧).sign
      (⟨(l, A), W.near_subset B hB⟩ : T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B k⟧}) R

variable [FiniteDimensional ℝ Λ] {W : F.Ends N ε} {l : Λ}

/-- **An orientation** gives signs of each class of operators which contains the linearised equation
at a connection with the given limits. -/
theorem exists_areSigns [Finite κ] (o : ∀ x, P.Signs (W.withLimits x)) (l : Λ)
    {B : ∀ k, {B // (N k).term.IsCritical B}}
    {𝒟 : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    (h𝒟 : IsOperatorClass 𝒟) {A₀ : X → FormSpace} (hA₀ : F.theory.IsField A₀) (hB : A₀ ∈ W.near B)
    (h : P.operator l A₀ ∈ 𝒟) : ∃ σ, Orients 𝒟 σ ∧ W.AreSigns o l B σ := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I X
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨σ, hσ, h1⟩ := (o fun k => ⟦B k⟧).exists_orients l (W.near_subset B) hC
    (fun A hA A' hA' => ⟨isNear_of_mem_near hA' hA, line_mem_near hA hA'⟩) h𝒟 hA₀ hB h
  exact ⟨σ, hσ, fun A hA hB p q R => h1 hA hB R⟩

/-- The orientations for all parameters. -/
theorem orientsMoving_of_areSigns [Finite κ] {o : ∀ x, P.Signs (W.withLimits x)}
    {B : ∀ k, {B // (N k).term.IsCritical B}} {A₀ : X → FormSpace} (hA₀ : F.theory.IsField A₀)
    (hB : A₀ ∈ W.near B) (hF : ∀ l, IsFredholm (P.operator l A₀))
    {σ : Λ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : ∀ l, Orients (comparable (P.operator l A₀)) (σ l)) (hσ' : ∀ l, W.AreSigns o l B (σ l)) :
    OrientsMoving (fun l => P.operator l A₀) (fun l => comparable (P.operator l A₀)) σ := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  let f (l : Λ) : T.FieldSpace {z : Λ × (X → FormSpace) | z.2 ∈ W.withLimits fun k => ⟦B k⟧} :=
    ⟨(l, A₀), W.near_subset B hB⟩
  have hf : LipschitzWith 1 f := fun l l' => by
    change max (edist l l') (T.sectionDist A₀ A₀) ≤ _
    simp [T.sectionDist_self]
  exact (isMoving_comparable (P.continuous_operator hA₀ hC) hF).orientsMoving
    (fun l => self_mem_comparable _) ((o fun k => ⟦B k⟧).comap (f := f) hf.continuous) hσ
    fun l _ _ R hR hi => hσ' l hA₀ hB R hR hi

end QuaternionBundle.Ends

namespace SliceDatum

variable {N : SliceDatum J}

/-- The limits `B` and `C` on the cylinder over `N`. -/
def limitPair (B C : {B // N.term.IsCritical B}) (k : Fin 1 ⊕ Fin 1) :
    {B // (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsCritical B} :=
  match k with
  | .inl _ => B
  | .inr _ => C

omit [J.Boundaryless] in
/-- Connections with the limits `B` and `C`. -/
theorem mem_near_of_forall {A : ℝ × N.Slice → FormSpace} {B C : {B // N.term.IsCritical B}}
    (hA : N.bundle.cylinder.IsConnection A) {R : ℝ}
    (h₁ : ∀ t y, t < -R → A (t, y) = liftForm (B.1 y))
    (h₂ : ∀ t y, R < t → A (t, y) = liftForm (C.1 y)) : A ∈ N.cylinder.near (limitPair B C) := by
  refine ⟨A, R + 1, hA, .refl _ _, fun k => ?_⟩
  rcases k with k | k
  · exact fun t y ht => h₁ (t + -1) y (by linarith [show R + 1 < -1 * t from ht])
  · exact fun t y ht => h₂ (t + 1) y (by linarith [show R + 1 < 1 * t from ht])

end SliceDatum

namespace QuaternionBundle.Ends

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {W : F.Ends N ε} {l : Λ} [Fintype κ] [DecidableEq κ] {k : κ}
  {B : ∀ k, {B // (N k).term.IsCritical B}} {C : {B // (N k).term.IsCritical B}}
  {L : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) i).term.IsCritical B}}

omit [DecidableEq κ] in
/-- **The signs for all parameters.** -/
theorem exists_orientsMoving (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hm : ∀ l x, IsStraight ((P.metric l).toFun x)) (o : ∀ x, P.Signs (W.withLimits x))
    {A : X → FormSpace} (hA : F.theory.IsField A) (hB : A ∈ W.near B) :
    ∃ σ, OrientsMoving (fun l => P.operator l A) (fun l => comparable (P.operator l A)) σ ∧
      ∀ l, W.AreSigns o l B (σ l) := by
  have hF l := isFredholm_operator hP hN (hm l) hA hB
  choose σ hσ hσ' using fun l => exists_areSigns o l (isOperatorClass_of_isFredholm
    sub_mem_of_mem_comparable (self_mem_comparable _) (hF l)) hA hB (self_mem_comparable _)
  exact ⟨σ, orientsMoving_of_areSigns hA hB hF hσ hσ', hσ'⟩

omit [DecidableEq κ] in
/-- **The signs at all connections** with the given limits are their orientations. -/
theorem AreSigns.eq_sign_nearSigns {o : ∀ x, P.Signs (W.withLimits x)} {A : X → FormSpace}
    (hA : F.theory.IsField A) (hB : A ∈ W.near B)
    {σ : Λ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : ∀ l, W.AreSigns o l B (σ l)) {U : Set Λ}
    (z : T.FieldSpace {z : Λ × (X → FormSpace) | z.1 ∈ U ∧ z.2 ∈ W.near B}) {p q : ℕ}
    (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ))
    (hS : corner S = (P.problem fun _ _ => ()).fieldOperator z.1) (hi : S.IsInvertible) :
    corner S ∈ comparable (P.operator z.1.1 A) ∧ σ z.1.1 S = (W.nearSigns o U B).sign z S := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have hz := P.isField_of_isInvertible hS hi
  exact ⟨mem_of_eq_of_mem hS (mem_comparable.2 (P.operator_sub_mem _ hA hz
    (isNear_of_mem_near z.2.2 hB).memLp_four hC)), hσ _ hz z.2.2 S hS hi⟩

/-- **The signs for given limits.** -/
theorem exists_areSigns_limitClass (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, IsStraight ((P.metric l).toFun x)) (o : ∀ x, P.Signs (W.withLimits x))
    (B : ∀ k, {B // (N k).term.IsCritical B}) :
    ∃ σ, Orients (W.limitClass P l B) σ ∧ W.AreSigns o l B σ := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  exact exists_areSigns o l ((hasEnds hN hP hl).isOperatorClass B) (isField_of_mem_constant hA)
    (constant_subset_near hA)
    (operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA))

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
