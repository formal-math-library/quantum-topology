/-
Coherent signs on a four-orbifold with ends are unique.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimitSigns

/-!
# Coherent signs over orbifolds are unique

Let the linearised equations on a four-orbifold with ends be oriented in two ways, for all limits at
the ends.  For given limits the two orientations agree up to a sign.  If both are coherent with the
same orientations over the ends, this sign does not change with the limits.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.exists_isMultiple`: **coherent
  orientations are unique** up to one common sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm IsSplitting Orientation carried corner eq_of_update isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {P : Family F Unit} {A : M → FormSpace}

namespace QuaternionBundle.Ends

variable {W : F.Ends N ε}

omit [T2Space M] in
/-- A bounded connection with the limits `x` has a transform which tends to critical connections of
these classes. -/
theorem exists_gaugeTransform_mem_near [Finite κ] {x : ∀ k, (N k).CriticalClass}
    (hA : F.theory.IsField A) (hx : A ∈ W.withLimits x) :
    ∃ (B : ∀ k, {B // (N k).term.IsCritical B}) (g : F.boundedGaugeGroup), (fun k => ⟦B k⟧) = x ∧
      F.theory.IsField (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A) ∧
        F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A ∈ W.near B := by
  obtain ⟨A₀, R, hA₀, ⟨u, hu, hn⟩, h⟩ := hx
  choose B hB hB' using h
  obtain ⟨C, hC⟩ := hn.exists_norm_le
  obtain ⟨K, hK⟩ := (isField_of_mem_constant (W := W) (B := B) ⟨hA₀, R, hB'⟩).2
  have h1 : F.theory.IsField (F.gaugeTransform u A) := ⟨hA.1.gaugeTransform hu, C + K, fun x =>
    (norm_le_norm_sub_add _ (A₀ x)).trans (add_le_add (hC x) (hK x))⟩
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup hA h1 ⟨u, hu, rfl⟩
  have h2 : F.gaugeTransform (fun y => (g⁻¹.1.1 y)⁻¹) A = F.gaugeTransform u A :=
    (congrArg (F.gaugeTransform · A) (funext fun y => inv_inv _)).trans hg
  exact ⟨B, g⁻¹, funext hB, h2 ▸ h1, h2 ▸ ⟨A₀, R, hA₀, hn, hB'⟩⟩

include W in
/-- The linearised equation at a gauge transform. -/
private theorem operator_gaugeTransform [Finite κ] (hA : F.theory.IsField A)
    (g : F.boundedGaugeGroup) (v : F.imaginaryForms.jets) :
    P.operator () (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A) (conjugateJets g v) =
      conjugateLp g.1 (P.operator () A v) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq () hA hC
  have h1 := hL.gaugeTransform (P.isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ())) hA g
  refine (DFunLike.congr_fun (h1.fieldOperator_eq (isField_gaugeTransform g⁻¹ hA)) _).trans ?_
  rw [h]
  exact congrArg (fun v => conjugateLp g.1 (L v).1)
    ((Problem.conjugateVariation Unit g).symm_apply_apply ((), v))

/-- At the connections which tend to `B` the orientation `o'` is `e` times the orientation `o`. -/
private def IsMultipleAt (o o' : ∀ x, P.Signs (W.withLimits x))
    (B : ∀ k, {B // (N k).term.IsCritical B}) (e : ℤˣ) : Prop :=
  ∀ ⦃A : M → FormSpace⦄ (_ : F.theory.IsField A) (hB : A ∈ W.near B) ⦃p q : ℕ⦄
    (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)),
    corner S = P.operator () A → S.IsInvertible →
      (o' fun k => ⟦B k⟧).sign (⟨((), A), W.near_subset B hB⟩ :
        T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B k⟧}) S =
      e * (o fun k => ⟦B k⟧).sign (⟨((), A), W.near_subset B hB⟩ :
        T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B k⟧}) S

/-- Operators which are split on an end, in the other order. -/
private theorem isSplitting_piecesSwap {k : κ}
    {U : Ioi (0 : ℝ) → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {U₁ : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {U₂ : (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (h : IsSplitting atTop (W.pieces k) U (U₁.prodMap U₂)) :
    IsSplitting atTop (W.piecesSwap k) U (U₂.prodMap U₁) := fun δ hδ => (h δ hδ).mono fun r hr => by
  have h1 : W.piecesSwap k r = (W.pieces k r).swap := W.isEndSystem.piecesSwap_eq _ _ _ r
  rw [h1]
  exact hr.swap

section Change

variable [Fintype κ] (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
include hP hN

/-- For given limits two orientations agree up to a sign. -/
private theorem exists_isMultipleAt (o o' : ∀ x, P.Signs (W.withLimits x))
    (B : ∀ k, {B // (N k).term.IsCritical B}) : ∃ e, IsMultipleAt o o' B e := by
  classical
  obtain ⟨σ, hσ, h⟩ := exists_areSigns_limitClass (l := ()) hP hN (hP.isStraight ()) o B
  obtain ⟨σ', hσ', h'⟩ := exists_areSigns_limitClass (l := ()) hP hN (hP.isStraight ()) o' B
  obtain ⟨c, hc, hm⟩ := hσ.exists_isMultiple hσ'
    ((hasEnds hN hP (hP.isStraight ())).isOperatorClass B)
  refine ⟨.mkOfMulEqOne c c hc, fun A hA hB p q S hS hi => ?_⟩
  rw [← h hA hB S hS hi, ← h' hA hB S hS hi]
  exact hm S (hS ▸ operator_mem_limitClass hP hA hB) hi

variable {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o o' : ∀ x, P.Signs (W.withLimits x)} (ho : W.IsCoherent r d o₀ P o)
  (ho' : W.IsCoherent r d o₀ P o') {B : ∀ k, {B // (N k).term.IsCritical B}} {k : κ}
  {C : {B // (N k).term.IsCritical B}} {e e' : ℤˣ}
include ho ho'

open Classical in
/-- A change of the limit at an incoming end. -/
private theorem eq_of_incoming (h₁ : IsMultipleAt o o' B e)
    (h₂ : IsMultipleAt o o' (update B k C) e') (hk : ε k = -1) : e' = e := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  obtain ⟨A₂, hA₂, k₁, k₂, h₃⟩ := W.exists_operator_mem_limitLines (Λ := Unit) k (B k) C
  obtain ⟨A', hA', hs⟩ := exists_isSplitting_joined hP hA () hA₂ k₁ k₂
  have he := hasEnds hN hP (hP.isStraight ())
  obtain ⟨_, _, S₁, hS₁, i₁⟩ := (he.isOperatorClass B).exists_corner_eq
    (operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA))
  obtain ⟨_, _, S₂, hS₂, i₂⟩ := (he.isGlueing B k C).second.exists_corner_eq (h₃ ())
  obtain ⟨U, hU, h⟩ := ho.incoming () B C hk
  obtain ⟨U', hU', h'⟩ := ho'.incoming () B C hk
  obtain rfl : U = univ := eq_univ_of_forall fun _ => mem_of_mem_nhds hU
  obtain rfl : U' = univ := eq_univ_of_forall fun _ => mem_of_mem_nhds hU'
  have h4 := h.eq_mul h' (W.isEndSystem.isExhausting_pieces k _ _ _)
    (z := fun r => ⟨((), A' r), trivial, constant_subset_near (hA' r)⟩)
    (z₁ := ⟨((), A), trivial, constant_subset_near hA⟩)
    (z₂ := ⟨((), A₂), trivial, SliceDatum.mem_near_of_forall hA₂.1 (R := 1)
      (fun t y ht => k₂ t y (by rw [hk]; linarith)) fun t y ht => k₁ t y (by rw [hk]; linarith)⟩)
    hs hS₁ hS₂ i₁ i₂ (e := e') (e₁ := e) (e₂ := 1)
    (fun r _ _ R => h₂ (isField_of_mem_constant (hA' r)) (constant_subset_near (hA' r)) R)
    (h₁ (isField_of_mem_constant hA) (constant_subset_near hA) S₁ hS₁ i₁) (one_mul _).symm
  rwa [mul_one] at h4

open Classical in
/-- A change of the limit at an outgoing end. -/
private theorem eq_of_outgoing (h₁ : IsMultipleAt o o' B e)
    (h₂ : IsMultipleAt o o' (update B k C) e') (hk : ε k = 1) : e' = e := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  obtain ⟨A₂, hA₂, k₁, k₂, h₃⟩ := W.exists_operator_mem_limitLines (Λ := Unit) k (B k) C
  obtain ⟨A', hA', hs⟩ := exists_isSplitting_joined hP hA () hA₂ k₁ k₂
  have he := hasEnds hN hP (hP.isStraight ())
  obtain ⟨_, _, S₁, hS₁, i₁⟩ := (he.isOperatorClass B).exists_corner_eq
    (operator_mem_limitClass hP (isField_of_mem_constant hA) (constant_subset_near hA))
  obtain ⟨_, _, S₂, hS₂, i₂⟩ := (he.isGlueing B k C).second.exists_corner_eq (h₃ ())
  obtain ⟨U, hU, h⟩ := ho.outgoing () B C hk
  obtain ⟨U', hU', h'⟩ := ho'.outgoing () B C hk
  obtain rfl : U = univ := eq_univ_of_forall fun _ => mem_of_mem_nhds hU
  obtain rfl : U' = univ := eq_univ_of_forall fun _ => mem_of_mem_nhds hU'
  have h4 := h.eq_mul h' (W.isEndSystem.isExhausting_piecesSwap k _ _ _)
    (z := fun r => ⟨((), A' r), trivial, constant_subset_near (hA' r)⟩)
    (z₁ := ⟨((), A₂), trivial, SliceDatum.mem_near_of_forall hA₂.1 (R := 1)
      (fun t y ht => k₁ t y (by rw [hk]; linarith)) fun t y ht => k₂ t y (by rw [hk]; linarith)⟩)
    (z₂ := ⟨((), A), trivial, constant_subset_near hA⟩)
    (isSplitting_piecesSwap hs) hS₂ hS₁ i₂ i₁ (e := e') (e₁ := 1) (e₂ := e)
    (fun r _ _ R => h₂ (isField_of_mem_constant (hA' r)) (constant_subset_near (hA' r)) R)
    (one_mul _).symm (h₁ (isField_of_mem_constant hA) (constant_subset_near hA) S₁ hS₁ i₁)
  rwa [one_mul] at h4

end Change

/-- **Coherent orientations are unique** up to one common sign. -/
theorem IsCoherent.exists_isMultiple [Finite κ] {r : κ → ℕ}
    {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    {o o' : ∀ x, P.Signs (W.withLimits x)} (ho : W.IsCoherent r d o₀ P o)
    (ho' : W.IsCoherent r d o₀ P o') (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular) :
    ∃ e : ℤˣ, ∀ x, (o x).IsMultiple e (o' x) := by
  have := Fintype.ofFinite κ
  classical
  choose c hc using exists_isMultipleAt hP hN o o'
  have h1 (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ) (C : {B // (N k).term.IsCritical B}) :
      c (update B k C) = c B := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
    · exact eq_of_outgoing hP hN ho ho' (hc B) (hc _) hk
    · exact eq_of_incoming hP hN ho ho' (hc B) (hc _) hk
  obtain ⟨e, he⟩ : ∃ e, ∀ B, c B = e := by
    rcases isEmpty_or_nonempty (∀ k, {B // (N k).term.IsCritical B}) with _ | ⟨⟨B₀⟩⟩
    · exact ⟨1, isEmptyElim⟩
    · exact ⟨c B₀, fun B => eq_of_update h1 B B₀⟩
  refine ⟨e, fun x z p q S hS hi => ?_⟩
  have hA := P.isField_of_isInvertible hS hi
  obtain ⟨B, g, rfl, hA', hB⟩ := exists_gaugeTransform_mem_near hA z.2
  have h2 : corner (carried (conjugateJets g) (conjugateLp g.1).toContinuousLinearEquiv S) =
      P.operator () (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) z.1.2) :=
    Orientation.corner_carried_eq (D := fun _ : Unit => P.operator () z.1.2)
      (D' := fun _ : Unit => P.operator () (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) z.1.2))
      (z := ()) (z' := ()) (operator_gaugeTransform (W := W) hA g) hS
  have h3 := hc B hA' hB _ h2 (isInvertible_carried hi)
  rw [he] at h3
  exact ((ho'.isInvariant _ g z _ hA rfl hS hi).symm.trans h3).trans
    (congrArg ((e : ℤ) * ·) (ho.isInvariant _ g z _ hA rfl hS hi))

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
