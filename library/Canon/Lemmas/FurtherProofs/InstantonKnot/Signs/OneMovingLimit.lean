/-
Signs of operators over a cylinder when one of their limits moves.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits

/-!
# Signs when one limit moves

If one of the two limits of an operator over a cylinder moves, and the operator stays invertible,
then its sign changes by a factor which does not depend on the other limit.

## Main results

* `FurtherProofs.InstantonKnot.AreLineSigns.mul_eq_mul_of_continuous`
* `FurtherProofs.InstantonKnot.AreLineSigns.mul_eq_mul_of_hasSign`: signs of one border.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory UniformSpace
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)} {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}

/-- **Signs when one limit moves** change by a factor which does not depend on the other limit. -/
theorem AreLineSigns.mul_eq_mul_of_continuous (hσ : AreLineSigns γ L L' hF' β σ) {Z : Type*}
    [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] {A : Z → 𝓛}
    (hA : Continuous fun z => β (A z)) {t t' : 𝓛} {p q p' q' : ℕ}
    {S : Z → F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin q → ℝ)}
    {S' : Z → F'.jets × (Fin p' → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin q' → ℝ)}
    (hS : Continuous S) (hSA : ∀ z, corner (S z) ∈ F.lineOperators F' γ L L' (β (A z)) (β t))
    (hSi : ∀ z, (S z).IsInvertible) (hS' : Continuous S')
    (hSA' : ∀ z, corner (S' z) ∈ F.lineOperators F' γ L L' (β (A z)) (β t'))
    (hSi' : ∀ z, (S' z).IsInvertible) (x y : Z) :
    σ (A x) t (S x) * σ (A y) t (S y) = σ (A x) t' (S' x) * σ (A y) t' (S' y) := by
  let X (p : Option Bool) (z : Z) : 𝓛 := p.elim (A z) fun q => cond q t t'
  have hX (p : Option Bool) : Continuous fun z => β (X p z) := by
    cases p with
    | none => exact hA
    | some q => exact continuous_const (y := β (cond q t t'))
  obtain ⟨ρ, hρ, h⟩ := exists_eq_mul_of_continuous (x := X)
    (𝒟₀ := fun s t => F.lineOperators F' γ L L' (β s) (β t))
    (fun p q => MetricBundle.exists_isMoving_lineOperators (hX p) (hX q) fun z =>
      MetricBundle.isOperatorClass_lineOperators hF' (hσ.isInvertible _) (hσ.isInvertible _))
    ⟨4, .of_forall fun c => (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono
      fun _ h => MetricFrame.End.isBoundedBy_laterPieces W hF' c h⟩
    (fun r s t => .of_forall fun c =>
      MetricBundle.isGlueing_lineOperators hF' hσ.isInvertible c r s t)
    hσ.orients hσ.multiplies y x
  -- the other limits have the same factor
  have h1 : ρ (some true) = ρ (some false) := by
    obtain ⟨m, n, R, hR, hi⟩ := (MetricBundle.isOperatorClass_lineOperators hF' (γ := γ) (L := L)
      (L' := L') (hσ.isInvertible t) (hσ.isInvertible t')).exists_isInvertible
    have h1 := h (some true) (some false) (S := fun _ => R) continuous_const (fun _ => hR)
      fun _ => hi
    have h2 := (hσ.orients t t').mul_self hR hi
    change σ t t' R = ρ (some true) * ρ (some false) * σ t t' R at h1
    linear_combination -ρ (some false) * σ t t' R * h1 + (ρ (some false) - ρ (some true)) * h2 -
      ρ (some true) * (σ t t' R * σ t t' R) * hρ (some false)
  have h2 := h none (some true) hS hSA hSi
  have h3 := h none (some false) hS' hSA' hSi'
  have h4 := (hσ.orients (A y) t).mul_self (hSA y) (hSi y)
  have h5 := (hσ.orients (A y) t').mul_self (hSA' y) (hSi' y)
  change σ (A x) t (S x) = ρ none * ρ (some true) * σ (A y) t (S y) at h2
  change σ (A x) t' (S' x) = ρ none * ρ (some false) * σ (A y) t' (S' y) at h3
  rw [h2, h3, mul_assoc, h4, mul_assoc (_ * _), h5, h1]

/-- **Signs of a border when one limit moves** change by this factor, too. -/
theorem AreLineSigns.mul_eq_mul_of_hasSign (hσ : AreLineSigns γ L L' hF' β σ) {X : Type*}
    [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
    {P : WeakSpaces U F'.jets (Lp W 2 Ψ.frame.cylinder.volume)} {Q₀ : Set (X → ℝ)}
    {D : ℝ → X → X} {K : ℝ → F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (h : P.RealisesFamily Q₀ (Icc 0 1) D K) {b : Border X X}
    (hb : ∀ z ∈ Icc (0 : ℝ) 1, b.IsFraming (D z) U U Q₀) {A : ℝ → 𝓛}
    (hA : ContinuousOn (fun z => β (A z)) (Icc 0 1)) {t t' : 𝓛}
    (hK : ∀ z ∈ Icc (0 : ℝ) 1, K z ∈ F.lineOperators F' γ L L' (β (A z)) (β t)) {p q : ℕ}
    {S : ℝ → F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin q → ℝ)}
    (hS : ContinuousOn S (Icc 0 1))
    (hSA : ∀ z ∈ Icc (0 : ℝ) 1, corner (S z) ∈ F.lineOperators F' γ L L' (β (A z)) (β t'))
    (hSi : ∀ z ∈ Icc (0 : ℝ) 1, (S z).IsInvertible) {s s' : ℤ}
    (hs : P.HasSign (K 0) (σ (A 0) t) b s) (hs' : P.HasSign (K 1) (σ (A 1) t) b s') :
    s * s' = σ (A 0) t' (S 0) * σ (A 1) t' (S 1) := by
  choose! θ hθ using fun z (hz : z ∈ Icc (0 : ℝ) 1) =>
    (h.realises z hz).exists_hasSign (h.isFredholm z hz) (hb z hz) (σ (A z) t)
  have h1 : ContinuousOn (fun z => θ z * σ (A z) t' (S z)) (Icc 0 1) := fun z₀ hz₀ => by
    obtain ⟨J, hJ, hJI, -, R, hR, hR'⟩ := h.exists_isContinuousFraming hz₀ (hb z₀ hz₀)
    obtain ⟨ε, hε, hJ'⟩ := Metric.mem_nhdsWithin_iff.1 hJ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hε)] with z hz
    -- the segment from `z₀` to `z`
    let ℓ (x : ℝ) : ℝ := AffineMap.lineMap z₀ z (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    have hℓ : Continuous ℓ :=
      AffineMap.lineMap_continuous.comp (continuous_subtype_val.comp continuous_projIcc)
    have hℓI (x : ℝ) : ℓ x ∈ Metric.ball z₀ ε ∩ Icc 0 1 :=
      ((convex_ball z₀ ε).inter (convex_Icc 0 1)).lineMap_mem ⟨Metric.mem_ball_self hε, hz₀⟩
        ⟨hz.2, hz.1⟩ (projIcc (0 : ℝ) 1 zero_le_one x).2
    have h0 : ℓ 0 = z₀ := by simp [ℓ]
    have h1 : ℓ 1 = z := by simp [ℓ]
    have h2 := hσ.mul_eq_mul_of_continuous (A := fun x => A (ℓ x)) (t := t) (t' := t')
      (S := fun x => R (ℓ x)) (S' := fun x => S (ℓ x))
      (hA.comp_continuous hℓ fun x => (hℓI x).2) (hR.comp_continuous hℓ fun x => hJ' (hℓI x))
      (fun x => (hR' _ (hJ' (hℓI x))).toHasVectors.corner_eq ▸ hK _ (hℓI x).2)
      (fun x => (hR' _ (hJ' (hℓI x))).isInvertible) (hS.comp_continuous hℓ fun x => (hℓI x).2)
      (fun x => hSA _ (hℓI x).2) (fun x => hSi _ (hℓI x).2) 0 1
    rw [h0, h1] at h2
    have h3 (z) (hz : z ∈ Metric.ball z₀ ε ∩ Icc 0 1) : θ z = σ (A z) t (R z) :=
      (hθ z hz.2).unique ⟨R z, hR' z (hJ' hz), rfl⟩ (h.realises z hz.2) (hσ.orients _ _) (hK z hz.2)
    rw [← h3 _ ⟨Metric.mem_ball_self hε, hz₀⟩, ← h3 _ ⟨hz.2, hz.1⟩] at h2
    have h4 := (hθ z hz.1).mul_self (hσ.orients _ _) (hK z hz.1)
    have h5 := (hσ.orients _ _).mul_self (hSA z₀ hz₀) (hSi z₀ hz₀)
    linear_combination σ (A z₀) t' (S z₀) * θ z * h2 - θ z₀ * σ (A z₀) t' (S z₀) * h4 +
      θ z * σ (A z) t' (S z) * h5
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h2 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h3 := isPreconnected_Icc.constant h1 h0 h2
  rw [(hθ 0 h0).unique hs (h.realises 0 h0) (hσ.orients _ _) (hK 0 h0),
    (hθ 1 h2).unique hs' (h.realises 1 h2) (hσ.orients _ _) (hK 1 h2)] at h3
  have h4 := hs'.mul_self (hσ.orients _ _) (hK 1 h2)
  have h5 := (hσ.orients _ _).mul_self (hSA 0 h0) (hSi 0 h0)
  linear_combination s' * σ (A 0) t' (S 0) * h3 - s * s' * h5 +
    σ (A 0) t' (S 0) * σ (A 1) t' (S 1) * h4

end FurtherProofs.InstantonKnot
