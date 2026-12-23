/-
Systems of signs in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoincidingSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Regular

/-!
# Signs in other frames

A family of metrics and perturbations may be given in the frames of another metric, which is changed
on a compact set only.  Then its linearised equations have the signs which they have in the given
frames.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.stretch`: **the signs in the
  frames of another metric**.

## Main results

* `FurtherProofs.InstantonKnot.Family.isRegularTo_stretch_iff`: regular solutions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.isCoherent_stretch`: the signs are
  coherent.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.number_stretch`: they count the
  same solutions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.sign_stretch_eq`: families which
  agree at connections.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

section

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] {M₀ : Type*} [TopologicalSpace M₀]
  [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [MeasurableSpace M₀] [BorelSpace M₀]
  [SigmaCompactSpace M₀] [T2Space M₀] {T₀ : MetricFrame I₀ M₀ 4} {F₀ : QuaternionBundle T₀}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {j : OpenPartialHomeomorph M₀ M} {V : M₀ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M₀}

omit [J.Boundaryless] in
/-- Regular solutions with given parameters. -/
private theorem isRegularTo_iff {h : F₀.IsEquivalence F j V K} {P : Problem F.theory Λ Φ}
    {P' : Problem F₀.theory Λ Φ} (hP : h.IsImage P P')
    (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
    (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {W₀ : F₀.Ends N ε}
    (hj : ∀ k t y, 0 < ε k * t → j ((W₀.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {x : ∀ k, (N k).CriticalClass} {U : Set Λ} {k : ℤ} :
    P'.IsRegularTo {z | z.2 ∈ W₀.withLimits x ∧ z.1 ∈ U} k ↔
      P.IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} k := by
  have h1 : (hP.transfer hc hc').isomorphism.pairs ⁻¹' {z | z.2 ∈ W₀.withLimits x ∧ z.1 ∈ U} =
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} :=
    ext fun z => and_congr_left' (h.carry_mem_withLimits hj)
  rw [← h1]
  exact (hP.transfer hc hc').isomorphism.isRegularTo_iff

end

namespace QuaternionBundle.Ends.SignSystem

variable (σ : W.SignSystem Q r d o₀) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q) {G : T.Stretch} {K : Set M}
  (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) (hW : ∀ x, 0 < W.time x → G.toFun x = 1)

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [J.Boundaryless] in
private theorem map_eq (k : κ) (t : ℝ) (y : (N k).Slice) (_ : 0 < ε k * t) :
    OpenPartialHomeomorph.refl M (((W.stretch le_rfl hW).endAt k).map (t, y)) =
      (W.endAt k).map (t, y) := by
  refine (W.stretch_map le_rfl hW k (t, y)).trans ?_
  rw [mul_zero, add_zero]

omit [FiniteDimensional ℝ Λ] in
variable (P) in
private theorem turnAlong_eq (l l' : Λ) (x : M) :
    ((P.stretch hK hG).metric l).turnAlong (P.metric l) (OpenPartialHomeomorph.refl M) x =
      ((P.stretch hK hG).metric l').turnAlong (P.metric l') (OpenPartialHomeomorph.refl M) x :=
  (P.turnAlong_stretch hK hG l x).trans (P.turnAlong_stretch hK hG l' x).symm

omit [FiniteDimensional ℝ Λ] in
variable (P) in
private theorem isImage : (F.isEquivalence_stretch hK hG).IsImage (P.problem fun _ _ => ())
    ((P.stretch hK hG).problem fun _ _ => ()) :=
  P.isImage_stretch hK hG fun _ _ => rfl

omit [FiniteDimensional ℝ Λ] [J.Boundaryless] in
variable (P) in
/-- **Regular solutions** do not depend on the frames. -/
theorem _root_.FurtherProofs.InstantonKnot.Family.isRegularTo_stretch_iff
    {x : ∀ k, (N k).CriticalClass} {U : Set Λ} {k : ℤ} :
    ((P.stretch hK hG).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ (W.stretch le_rfl hW).withLimits x ∧ z.1 ∈ U} k ↔
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} k :=
  isRegularTo_iff (isImage P hK hG) P.continuous_metric (P.stretch hK hG).continuous_metric
    (map_eq hW)

/-- **The signs in the frames of the metric `G`.** -/
def stretch (x : ∀ k, (N k).CriticalClass) :
    (P.stretch hK hG).Signs ((W.stretch le_rfl hW).withLimits x) :=
  ((isImage P hK hG).isMatching_symm (map_eq hW) (turnAlong_eq P hK hG) 0).signs (σ.signs hP) x

/-- The signs in the frames of the metric `G` are coherent. -/
theorem isCoherent_stretch :
    (W.stretch le_rfl hW).IsCoherent r d o₀ (P.stretch hK hG) (σ.stretch hP hK hG hW) :=
  ((isImage P hK hG).isMatching_symm (map_eq hW) (turnAlong_eq P hK hG) 0).isCoherent_signs
    (σ.isCoherent hP)

/-- **The numbers of solutions** do not depend on the frames. -/
theorem number_stretch (U : Set Λ) (x : ∀ k, (N k).CriticalClass) :
    ((P.stretch hK hG).problem fun _ _ => ()).number
      {z | z.2 ∈ (W.stretch le_rfl hW).withLimits x ∧ z.1 ∈ U} (σ.stretch hP hK hG hW x).sgn =
        σ.number hP U x :=
  (isImage P hK hG).number_signs (map_eq hW) (turnAlong_eq P hK hG) (σ.isCoherent hP) 0 x U

variable {Λ₁ : Type} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [FiniteDimensional ℝ Λ₁]
  {P₁ : Family F Λ₁}

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ₁] in
variable (P P₁) in
/-- The values of the linearised equations are carried in the same way. -/
private theorem values_eq (l : Λ) (l₁ : Λ₁) :
    ((isImage P hK hG).transfer P.continuous_metric
        (P.stretch hK hG).continuous_metric).values l =
      ((isImage P₁ hK hG).transfer P₁.continuous_metric
        (P₁.stretch hK hG).continuous_metric).values l₁ := by
  refine ContinuousLinearEquiv.ext (funext fun f => Lp.ext ?_)
  filter_upwards [((isImage P hK hG).transfer P.continuous_metric
      (P.stretch hK hG).continuous_metric).coeFn_values l f,
    ((isImage P₁ hK hG).transfer P₁.continuous_metric
      (P₁.stretch hK hG).continuous_metric).coeFn_values l₁ f] with x h1 h2
  exact toForm.injective ((h1.trans (P.formMap_valueTurn_stretch hK hG l x _)).trans
    (h2.trans (P₁.formMap_valueTurn_stretch hK hG l₁ x _)).symm)

/-- **The signs** for two families which agree at connections. -/
theorem sign_stretch_eq [Finite κ] (hP₁ : P₁.IsOver W Q) {l : Λ} {l₁ : Λ₁}
    (h : P.CoincidesAt l P₁ l₁) {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace}
    (hA : A ∈ (W.stretch le_rfl hW).withLimits x) {p q : ℕ}
    {S : (F.stretch G).imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T.stretch G).volume × (Fin q → ℝ)}
    (hS : corner S = (P.stretch hK hG).operator l A) (hi : S.IsInvertible) :
    (σ.stretch hP hK hG hW x).sign ⟨(l, A), hA⟩ S =
      (σ.stretch hP₁ hK hG hW x).sign ⟨(l₁, A), hA⟩ S := by
  have h1 := (isImage P hK hG).isMatching_symm (map_eq hW) (turnAlong_eq P hK hG) 0
  have h2 := σ.sign_eq_of_coincidesAt hP hP₁ h (h1.mem_withLimits hA)
    (Orientation.corner_carried_eq (h1.fieldOperator_apply (l, A)) hS) (isInvertible_carried hi)
  exact h2.trans (congrArg (fun b => (σ.signs hP₁ x).sign _ (carried _
    (ContinuousLinearEquiv.symm b) S)) (values_eq P hK hG P₁ 0 0))

end QuaternionBundle.Ends.SignSystem

end FurtherProofs.InstantonKnot
