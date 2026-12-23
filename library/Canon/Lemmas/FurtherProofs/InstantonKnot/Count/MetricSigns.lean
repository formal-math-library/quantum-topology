/-
The signs of linearised equations when only the metric changes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SameMetric

/-!
# Signs for metrics which change where there are perturbations

In a family the metric only moves where there are no perturbations.  If it also moves elsewhere,
the linearised equations still form a continuous family, and their signs are constant along
invertible operators.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.sign_eq_mul_sign`: the signs of
  two families for the same metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.sign_eq_of_continuousOn`: the
  signs do not change with the metric.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace approximable)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Signs along a continuous family of invertible operators `S z` which are comparable with oriented
operators `D z`. -/
private theorem Orientation.eq_of_continuous {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace Z] {D : Z → X →L[ℝ] Y} (o : Orientation D)
    (hD : Continuous D) {p q : ℕ} {S : Z → X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)}
    (hS : Continuous S) (hi : ∀ z, (S z).IsInvertible) (hc : ∀ z, corner (S z) ∈ comparable (D z))
    {s : Z → ℤ} (hs : ∀ z {p' q' : ℕ} {U : X × (Fin p' → ℝ) →L[ℝ] Y × (Fin q' → ℝ)},
      corner U = D z → U.IsInvertible → s z = o.sign z U * InstantonKnot.sign U (S z))
    (z z' : Z) : s z = s z' := by
  have hF (z : Z) : (D z).IsFredholm := by
    have h1 : (corner (S z) + -(corner (S z) - D z)).IsFredholm :=
      (FloerAnalysis.isFredholm_add_compact (PropertyP.isFredholm_of_prod (hi z)).1
        (PropertyP.isCompactOperator_of_mem_approximable (neg_mem (hc z)))).1
    rwa [neg_sub, add_sub_cancel] at h1
  obtain ⟨τ, hτ, hτo⟩ := (isMoving_comparable hD hF).exists_orientsMoving_eq
    (fun z => self_mem_comparable (D z)) o
  have h1 (z : Z) : s z = τ z (S z) := by
    obtain ⟨p', q', U, hU, i⟩ := exists_corner_eq (hF z)
    rw [hs z hU i, (hτ.orients z).eq_mul_sign (hU ▸ self_mem_comparable _) (hc z) i (hi z),
      hτo hU i]
  rw [h1, h1, hτ.eq_of_continuous hS hc hi z z']

namespace QuaternionBundle.Ends.SignSystem

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q r d o₀)
  {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {C : ℝ≥0}
  {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace} (hA : F.theory.IsField A)
  (hC : F.imaginaryForms.IsEmbedded C) (hAx : A ∈ W.withLimits x)

/-- The orientations of a family at one connection, for a set of parameters. -/
private def orientationAt {P : Family F Λ} (hP : P.IsOver W Q) (Z : Set Λ) :
    Orientation fun l : Z => P.operator l A :=
  (σ.signs hP x).comap (f := fun l : Z => ⟨(l, A), hAx⟩) <| Isometry.continuous fun _ _ =>
    (congrArg (max _) (T.sectionDist_self A)).trans (max_eq_left zero_le)

include hA hC in
/-- **The signs of two families for the same metric** are compared by relative signs. -/
theorem sign_eq_mul_sign {P : Family F Λ} (hP : P.IsOver W Q) {P' : Family F Λ'}
    (hP' : P'.IsOver W Q) {l : Λ} {l' : Λ'} (hG : P.metric l = P'.metric l')
    {p q p' q' : ℕ} {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    {S' : F.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q' → ℝ)} (hS : corner S = P.operator l A)
    (hS' : corner S' = P'.operator l' A) (hi : S.IsInvertible) (hi' : S'.IsInvertible) :
    (σ.signs hP' x).sign ⟨(l', A), hAx⟩ S' =
      (σ.signs hP x).sign ⟨(l, A), hAx⟩ S * InstantonKnot.sign S S' := by
  obtain ⟨R, hR, h0, h1, h2⟩ := Family.exists_path_of_means hP hP' l l'
  have hRG (s : ℝ) : R.metric s = P.metric l := by
    obtain ⟨a, -, h3⟩ := (h2 s).1
    refine MetricFrame.Stretch.ext (funext fun y => ?_)
    rw [h3, ← hG, ← add_smul, sub_add_cancel, one_smul]
  have : PreconnectedSpace (univ : Set ℝ) := Subtype.preconnectedSpace isPreconnected_univ
  rw [σ.sign_eq hP hR (h0 0 le_rfl).symm, σ.sign_eq hP' hR (h1 1 le_rfl).symm]
  exact (orientationAt σ hAx hR univ).sign_eq_mul_sign
    ((R.continuous_operator hA hC).comp continuous_subtype_val)
    (fun s s' => Family.operator_sub_mem_of_metric_eq hA hC ((hRG s).trans (hRG s').symm) rfl)
    (z := ⟨0, mem_univ 0⟩) (z' := ⟨1, mem_univ 1⟩) (hS.trans ((h0 0 le_rfl).operator_eq hA hC).symm)
    (hS'.trans ((h1 1 le_rfl).operator_eq hA hC).symm) hi hi'

include hA hC in
/-- **The signs do not change with the metric.**  The metrics `P₀.metric l` may change where there
are perturbations, so that the data `P l` are no family.  Nevertheless the signs are constant along
continuous families of invertible operators with these linearised equations. -/
theorem sign_eq_of_continuousOn {P₀ : Family F Λ} (hP₀ : P₀.IsOver W Q)
    {P : Λ → Family F Λ'} (hP : ∀ l, (P l).IsOver W Q) {m : Λ → Λ'}
    (hmetric : ∀ l, (P l).metric (m l) = P₀.metric l) {p q : ℕ}
    {S : Λ → F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} {Z : Set Λ} (hZ : IsPreconnected Z)
    (hS : ContinuousOn S Z) (hSP : ∀ l ∈ Z, corner (S l) = (P l).operator (m l) A)
    (hi : ∀ l ∈ Z, (S l).IsInvertible) {l l' : Λ} (hl : l ∈ Z) (hl' : l' ∈ Z) :
    (σ.signs (hP l) x).sign ⟨(m l, A), hAx⟩ (S l) =
      (σ.signs (hP l') x).sign ⟨(m l', A), hAx⟩ (S l') := by
  have : PreconnectedSpace Z := Subtype.preconnectedSpace hZ
  refine (orientationAt σ hAx hP₀ Z).eq_of_continuous
    ((P₀.continuous_operator hA hC).comp continuous_subtype_val)
    (continuousOn_iff_continuous_domRestrict.1 hS) (fun l => hi l l.2) (fun l => ?_)
    (s := fun l => (σ.signs (hP l) x).sign ⟨(m l, A), hAx⟩ (S l)) (fun l _ _ _ hU i =>
      σ.sign_eq_mul_sign hA hC hAx hP₀ (hP l) (hmetric l).symm hU (hSP l l.2) i (hi l l.2))
        ⟨l, hl⟩ ⟨l', hl'⟩
  exact (hSP l l.2).symm ▸ Family.operator_sub_mem_of_metric_eq hA hC (hmetric l).symm
    (hP₀.fixedTerm_eq.trans (hP l).fixedTerm_eq.symm)

end QuaternionBundle.Ends.SignSystem

end FurtherProofs.InstantonKnot
