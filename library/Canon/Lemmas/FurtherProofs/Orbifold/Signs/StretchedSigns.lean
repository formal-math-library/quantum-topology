/-
Systems of signs over orbifolds in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoincidingSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular

/-!
# Signs over orbifolds in other frames

A family of metrics and perturbations may be given in the frames of another metric, which is changed
on a compact set only.  Then its linearised equations have the signs which they have in the given
frames.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.stretch`: **the signs in the
  frames of another metric**.

## Main results

* `FurtherProofs.Orbifold.Family.isRegularTo_stretch_iff`: regular solutions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.isCoherent_stretch`: the signs are
  coherent.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.number_stretch`: they count the
  same solutions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.sign_stretch_eq`: families which
  agree at connections.
-/

open scoped Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation carried corner formMap
  isInvertible_carried toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

namespace QuaternionBundle.Ends.SignSystem

variable (σ : W.SignSystem Q r d o₀) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q) {G : T.Stretch} {K : Set M}
  (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) (hW : ∀ x, 0 < W.time x → G.toFun x = 1)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E] [BorelSpace E] [J.Boundaryless] in
private theorem map_eq (k : κ) (t : ℝ) (y : (N k).Slice) (_ : 0 < ε k * t) :
    OpenPartialHomeomorph.refl M (((W.stretch le_rfl hW).endAt k).map (t, y)) =
      (W.endAt k).map (t, y) := by
  refine (W.stretch_map le_rfl hW k (t, y)).trans ?_
  rw [mul_zero, add_zero]

omit [FiniteDimensional ℝ Λ] in
variable (P) in
private theorem turn_eq (l l' : Λ) (x : M) (hx : lift (I := I) x ∈ regular) :
    (F.isEquivalence_stretch hK hG).turn ((P.stretch hK hG).metric l) (P.metric l) x =
      (F.isEquivalence_stretch hK hG).turn ((P.stretch hK hG).metric l') (P.metric l') x :=
  (P.turn_stretch hK hG l hx).trans (P.turn_stretch hK hG l' hx).symm

omit [FiniteDimensional ℝ Λ] in
variable (P) in
/-- **Regular solutions** do not depend on the frames. -/
theorem _root_.FurtherProofs.Orbifold.Family.isRegularTo_stretch_iff
    {x : ∀ k, (N k).CriticalClass} {U : Set Λ} {k : ℤ} :
    ((P.stretch hK hG).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ (W.stretch le_rfl hW).withLimits x ∧ z.1 ∈ U} k ↔
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} k :=
  (P.isImage_stretch hK hG).isRegularTo_inter_iff P.continuous_metric
    (P.stretch hK hG).continuous_metric (map_eq hW)

/-- **The signs in the frames of the metric `G`.** -/
def stretch (x : ∀ k, (N k).CriticalClass) :
    (P.stretch hK hG).Signs ((W.stretch le_rfl hW).withLimits x) :=
  ((P.isImage_stretch hK hG).isMatching_symm (map_eq hW) (turn_eq P hK hG) 0).signs (σ.signs hP) x

/-- The signs in the frames of the metric `G` are coherent. -/
theorem isCoherent_stretch :
    (W.stretch le_rfl hW).IsCoherent r d o₀ (P.stretch hK hG) (σ.stretch hP hK hG hW) :=
  ((P.isImage_stretch hK hG).isMatching_symm (map_eq hW) (turn_eq P hK hG) 0).isCoherent_signs
    (σ.isCoherent hP)

/-- **The numbers of solutions** do not depend on the frames. -/
theorem number_stretch (U : Set Λ) (x : ∀ k, (N k).CriticalClass) :
    ((P.stretch hK hG).problem fun _ _ => ()).number
      {z | z.2 ∈ (W.stretch le_rfl hW).withLimits x ∧ z.1 ∈ U} (σ.stretch hP hK hG hW x).sgn =
        σ.number hP U x :=
  (P.isImage_stretch hK hG).number_signs (map_eq hW) (turn_eq P hK hG) (σ.isCoherent hP) 0 x U

variable {Λ₁ : Type} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [FiniteDimensional ℝ Λ₁]
  {P₁ : Family F Λ₁}

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ₁] in
variable (P P₁) in
/-- The values of the linearised equations are carried in the same way. -/
private theorem values_eq (l : Λ) (l₁ : Λ₁) :
    ((P.isImage_stretch hK hG).transfer P.continuous_metric
        (P.stretch hK hG).continuous_metric).values l =
      ((P₁.isImage_stretch hK hG).transfer P₁.continuous_metric
        (P₁.stretch hK hG).continuous_metric).values l₁ := by
  refine ContinuousLinearEquiv.ext (funext fun f => Lp.ext ?_)
  have h0 : ∀ᵐ x ∂(T.stretch G).volume, lift (I := I) x ∈ regular :=
    (T.stretch G).ae_volume_iff.2 ((measure_eq_zero_iff_ae_notMem.1
      (T.stretch G).volume_cover_compl_regular).mono
        fun y hy => lift_mem_regular_iff.2 (not_not.1 hy))
  filter_upwards [h0, ((P.isImage_stretch hK hG).transfer P.continuous_metric
      (P.stretch hK hG).continuous_metric).coeFn_values l f,
    ((P₁.isImage_stretch hK hG).transfer P₁.continuous_metric
      (P₁.stretch hK hG).continuous_metric).coeFn_values l₁ f] with x h0 h1 h2
  exact toForm.injective (h1.trans (Eq.trans (congrArg (fun B => formMap (valueTurn B) _ _)
    ((P.turn_stretch hK hG l h0).trans (P₁.turn_stretch hK hG l₁ h0).symm)) h2.symm))

/-- **The signs** for two families which agree at connections. -/
theorem sign_stretch_eq [Finite κ] (hP₁ : P₁.IsOver W Q) {l : Λ} {l₁ : Λ₁}
    (h : P.CoincidesAt l P₁ l₁) {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace}
    (hA : A ∈ (W.stretch le_rfl hW).withLimits x) {p q : ℕ}
    {S : (F.stretch G).imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T.stretch G).volume × (Fin q → ℝ)}
    (hS : corner S = (P.stretch hK hG).operator l A) (hi : S.IsInvertible) :
    (σ.stretch hP hK hG hW x).sign ⟨(l, A), hA⟩ S =
      (σ.stretch hP₁ hK hG hW x).sign ⟨(l₁, A), hA⟩ S := by
  have h1 := (P.isImage_stretch hK hG).isMatching_symm (map_eq hW) (turn_eq P hK hG) 0
  have h2 := σ.sign_eq_of_coincidesAt hP hP₁ h (h1.mem_withLimits hA)
    (Orientation.corner_carried_eq (h1.fieldOperator_apply (l, A)) hS) (isInvertible_carried hi)
  exact h2.trans (congrArg (fun b => (σ.signs hP₁ x).sign _ (carried _
    (ContinuousLinearEquiv.symm b) S)) (values_eq P hK hG P₁ 0 0))

end QuaternionBundle.Ends.SignSystem

end FurtherProofs.Orbifold
