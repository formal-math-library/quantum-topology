/-
Sheets of parametrised pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SameLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SolutionPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MovedCharts

/-!
# Sheets of parametrised pairs of solutions

If the neck has several components, a pair of solutions on the halves can be glued in several ways:
there are several matched pairs of transforms, one for each class of signs on the components.  The
same transformations give all matched pairs near them, if the solutions near them are parametrised
with gauge fixing.

## Main results

* `FurtherProofs.InstantonKnot.exists_hasGap_of_isAsymptotic`: the limits of solutions.
* `FurtherProofs.InstantonKnot.exists_sheets`: the transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- Gauge transformations which carry a pair to a jointly equivalent one do so with each pair, if
the first pair is fixed by signs only. -/
theorem isJointlyEquivalent_gaugeTransform {a a₁ : L → FormSpace} {b b₁ : R → FormSpace}
    {g : L → ℍ[ℝ]} {h : R → ℍ[ℝ]} (hg : g ∈ F'.gaugeGroup) (hh : h ∈ F''.gaugeGroup)
    (ha : ∀ u ∈ F'.gaugeGroup, F'.gaugeTransform u a = F'.gaugeTransform g a →
      ∃ σ : L → ℤˣ, IsLocallyConstant σ ∧ u = fun x => σ x • g x)
    (hb : ∀ u ∈ F''.gaugeGroup, F''.gaugeTransform u b = F''.gaugeTransform h b →
      ∃ σ : R → ℤˣ, IsLocallyConstant σ ∧ u = fun x => σ x • h x)
    (H : W'.IsJointlyEquivalent W'' (a, b) (F'.gaugeTransform g a, F''.gaugeTransform h b)) :
    W'.IsJointlyEquivalent W'' (a₁, b₁) (F'.gaugeTransform g a₁, F''.gaugeTransform h b₁) := by
  obtain ⟨G, hG, G', hG', hGG', h1, h2⟩ := H
  obtain ⟨σ, hσ, rfl⟩ := ha G hG h1
  obtain ⟨τ, hτ, rfl⟩ := hb G' hG' h2
  exact ⟨_, hG, _, hG', hGG', gaugeTransform_sign_smul hσ hg, gaugeTransform_sign_smul hτ hh⟩

variable [J.Boundaryless] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L] [T2Space L]

section Half

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F'.Ends N ε}
  {P : Perturbation F'} {x : ∀ k, (N k).CriticalClass} {k : ℕ} (hN : ∀ k, (N k).IsMorse)
  (hP : (P.family Unit).IsCylindrical W)
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hN hP

/-- The limits of transforms of solutions have gaps. -/
theorem exists_hasGap_of_isAsymptotic (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    {A : L → FormSpace} (hA : F'.IsGaugeEquivalent z.field A)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic A B) (k : κ) :
    ∃ C, (N k).bundle.HasGap (B k) C := by
  obtain ⟨-, B', hB', -⟩ := Ends.exists_isCritical_of_isSolution hP
    (F'.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hN z.isSolution z.mem.1 hA hB
  exact hB' k ▸ (hN k).isRegular.exists_hasGap (B' k).2

include hL in
/-- Only locally constant signs fix a solution. -/
theorem exists_sign_of_isAsymptotic (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic z.field B)
    {u v : L → ℍ[ℝ]} (hu : u ∈ F'.gaugeGroup) (hv : v ∈ F'.gaugeGroup)
    (h : F'.gaugeTransform u z.field = F'.gaugeTransform v z.field) :
    ∃ σ : L → ℤˣ, IsLocallyConstant σ ∧ u = fun x => σ x • v x := by
  have (e : κ) : ConnectedSpace (N e).Slice := (hN e).connectedSpace
  exact hB.exists_sign z.isSolution.isField.1 (exists_hasGap_of_isAsymptotic hN hP z (.refl _) hB)
    (W.exists_mem_target hL) hu hv h

/-- A transform of a solution which has limits is a solution. -/
theorem exists_smul_field_eq (z : P.problem.SolutionSpace (W.ofDimension P.problem x k))
    {A : L → FormSpace} (hA : F'.IsGaugeEquivalent z.field A)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : W.IsAsymptotic A B) :
    ∃ g : F'.boundedGaugeGroup, (g • z).field = A := by
  obtain ⟨h1, -⟩ := Ends.exists_isCritical_of_isSolution hP
    (F'.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hN z.isSolution z.mem.1 hA hB
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup z.isSolution.isField h1.isField hA
  exact ⟨g⁻¹, (congrArg (F'.gaugeTransform · z.field) (funext fun x => inv_inv _)).trans hg⟩

omit hN hP in
/-- The solutions of a parametrisation with gauge fixing have the same limits. -/
theorem IsSliceChart.isAsymptotic [SigmaCompactSpace L] {r : ℝ}
    {j : EuclideanSpace ℝ (Fin k) → F'.imaginaryForms.jets}
    {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace (W.ofDimension P.problem x k)}
    (h : IsSliceChart r j γ) {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W.IsAsymptotic (γ 0).field B) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 r) :
    W.IsAsymptotic (γ s).field B := by
  obtain ⟨w, hw, hγ, hf⟩ := h.exists_isJet hs
  rw [hγ]
  exact hB.of_fixing_eq_zero (γ 0).isSolution hw (hγ ▸ (γ s).isSolution) hf

end Half

variable [SigmaCompactSpace L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  [Finite η] [Finite κ] [Finite κ']
  {P' : Perturbation F'} {P'' : Perturbation F''} {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass} {u : ∀ k, (K k).CriticalClass} {k' k'' : ℕ} {r : ℝ}
  {j' : EuclideanSpace ℝ (Fin k') → F'.imaginaryForms.jets}
  {j'' : EuclideanSpace ℝ (Fin k'') → F''.imaginaryForms.jets}
  {γ' : EuclideanSpace ℝ (Fin k') → P'.problem.SolutionSpace
    (W'.ofDimension P'.problem (Sum.rec u x) k')}
  {γ'' : EuclideanSpace ℝ (Fin k'') → P''.problem.SolutionSpace
    (W''.ofDimension P''.problem (Sum.rec u y) k'')}

/-- **The sheets over a pair of parametrised solutions.** -/
theorem exists_sheets (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hP' : (P'.family Unit).IsCylindrical W') (hP'' : (P''.family Unit).IsCylindrical W'')
    (hγ' : IsSliceChart r j' γ') (hγ'' : IsSliceChart r j'' γ'')
    (hj : W'.CanBeJoined W'' (γ' 0).field (γ'' 0).field) :
    ∃ (g : (η → ℤˣ) ⧸ W'.neckSigns W'' → F'.boundedGaugeGroup)
      (h : (η → ℤˣ) ⧸ W'.neckSigns W'' → F''.boundedGaugeGroup),
      ∀ s ∈ ball 0 r, ∀ t ∈ ball 0 r,
        (∀ d, W'.AreMatched W'' (g d • γ' s).field (h d • γ'' t).field) ∧
        ∀ d d', W'.IsJointlyEquivalent W'' ((g d • γ' s).field, (h d • γ'' t).field)
          ((g d' • γ' s).field, (h d' • γ'' t).field) → d = d' := by
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  obtain ⟨θ, hθ, hθ', -⟩ := LongNeck.haveMatchedPairs hK hN hN' hL hR hP' hP'' (γ' 0).isSolution
    (γ' 0).mem.1 (γ'' 0).isSolution (γ'' 0).mem.1 hj
  choose B B' hB hB' hBB' using fun d => (hθ d).2.2
  choose g hg using fun d => exists_smul_field_eq hKN hP' (γ' 0) (hθ d).1 (hB d)
  choose h hh using fun d => exists_smul_field_eq hKN' hP'' (γ'' 0) (hθ d).2.1 (hB' d)
  refine ⟨g, h, fun s hs t ht => ?_⟩
  have h1 (d) : W'.IsAsymptotic (g d • γ' s).field (B d) :=
    (hγ'.smul (g d)).isAsymptotic (by rw [hg]; exact hB d) hs
  have h2 (d) : W''.IsAsymptotic (h d • γ'' t).field (B' d) :=
    (hγ''.smul (h d)).isAsymptotic (by rw [hh]; exact hB' d) ht
  have h3 (d d') (v) : (g d' • γ' v).field =
      F'.gaugeTransform (fun x => ((g d' * (g d)⁻¹).1.1 x)⁻¹) (g d • γ' v).field := by
    rw [← Problem.SolutionSpace.field_smul, smul_smul, inv_mul_cancel_right]
  have h4 (d d') (v) : (h d' • γ'' v).field =
      F''.gaugeTransform (fun x => ((h d' * (h d)⁻¹).1.1 x)⁻¹) (h d • γ'' v).field := by
    rw [← Problem.SolutionSpace.field_smul, smul_smul, inv_mul_cancel_right]
  refine ⟨fun d => ⟨B d, B' d, h1 d, h2 d, hBB' d⟩, fun d d' H => hθ' d d' ?_⟩
  have h5 : θ d = ((g d • γ' 0).field, (h d • γ'' 0).field) := Prod.ext (hg d).symm (hh d).symm
  have h6 : θ d' = ((g d' • γ' 0).field, (h d' • γ'' 0).field) := Prod.ext (hg d').symm (hh d').symm
  rw [h3 d d', h4 d d'] at H
  rw [h5, h6, h3 d d', h4 d d']
  exact isJointlyEquivalent_gaugeTransform (inv_mem_gaugeGroup (g d' * (g d)⁻¹).1.2)
    (inv_mem_gaugeGroup (h d' * (h d)⁻¹).1.2)
    (fun v hv hvv => exists_sign_of_isAsymptotic hKN hP' hL (g d • γ' s) (h1 d) hv
      (inv_mem_gaugeGroup (g d' * (g d)⁻¹).1.2) hvv)
    (fun v hv hvv => exists_sign_of_isAsymptotic hKN' hP'' hR (h d • γ'' t) (h2 d) hv
      (inv_mem_gaugeGroup (h d' * (h d)⁻¹).1.2) hvv) H

end FurtherProofs.InstantonKnot
