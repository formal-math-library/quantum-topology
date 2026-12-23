/-
Data over orbifolds with a long neck, in the frames of other metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LongerFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedHalf

/-!
# Long necks in other frames over orbifolds

The metric and the perturbation of an orbifold with a long neck are those of the halves.  This stays
so if they are written in the frames of a metric which is changed on the right half only.  The neck
may have any length.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsHalfAt.stretchRight`,
  `FurtherProofs.Orbifold.LongNeck.IsHalfAt.stretchRight_swap`: the data of both halves.
* `FurtherProofs.Orbifold.LongNeck.IsLengthOf.stretchRight`: the data for one length of the neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open FurtherProofs.InstantonKnot (Slab)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r} {G : T.Stretch} {G' : T''.Stretch}
  (hX : X.IsStretchedRight G G') {C : Set M} (hC : IsCompact C) (hG : ∀ x ∉ C, G.toFun x = 1)

section Halves

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {P : Family F Λ} {l : Λ} {l' : Λ'} {c : ℝ} (hc : 0 ≤ c) (hcr : c < r)
include hc hcr

/-- **The left half** does not feel that the metric changes on the right one. -/
theorem IsHalfAt.stretchRight [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
    [BorelSpace L] {P' : Family F' Λ'} (h : X.IsHalfAt c P l P' l') :
    hX.neck.IsHalfAt c (P.stretch hC hG) l P' l' where
  metric_eq {x} hx := by
    have h1 : x ∈ X.left.source := X.isNeckHalf_left.source_eq.ge (hx.trans_le (by linarith))
    show (P.metric l).toFun (X.left x) * (G.toFun (X.left x))⁻¹ = _
    rw [hX.left x h1, inv_one, mul_one, h.metric_eq hx]
  term_eq {A A' x} hA hA' hx hAA' := by
    rw [← G.components_components_inv A] at hA hAA' ⊢
    rw [P.term_stretch hC hG]
    refine h.term_eq ((F.isConnection_components G).1 hA) hA' hx fun y hy => ?_
    have h1 : y ∈ X.left.source := X.isNeckHalf_left.source_eq.ge <|
      ((le_max_right _ _).trans_eq hy).trans_lt (max_lt (by linarith) (by linarith))
    exact (G.components_of_eq_one _ (hX.left y h1)).symm.trans (hAA' y hy)

/-- **The right half**, where the metric changes. -/
theorem IsHalfAt.stretchRight_swap [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
    [BorelSpace R] [T2Space R] {P' : Family F'' Λ'} (h : X.swap.IsHalfAt c P l P' l') {C' : Set R}
    (hC' : IsCompact C')
    (hG' : ∀ x ∉ C', G'.toFun x = 1) :
    hX.neck.swap.IsHalfAt c (P.stretch hC hG) l (P'.stretch hC' hG') l' where
  metric_eq {x} hx := by
    have h1 : x ∈ X.right.source := X.isNeckHalf_right.source_eq.ge (hx.trans_le (by linarith))
    exact congrArg₂ (fun B B' : Matrix (Fin 4) (Fin 4) ℝ => B * B'⁻¹) (h.metric_eq hx)
      (hX.right x h1)
  term_eq {A A'' x} hA hA'' hx hAA'' := by
    rw [← G.components_components_inv A] at hA hAA'' ⊢
    rw [← G'.components_components_inv A''] at hA'' hAA'' ⊢
    rw [P.term_stretch hC hG, P'.term_stretch hC' hG']
    refine h.term_eq ((F.isConnection_components G).1 hA) ((F''.isConnection_components G').1 hA'')
      hx fun y hy => ?_
    have h1 : y ∈ X.right.source := X.isNeckHalf_right.source_eq.ge <|
      ((le_max_right _ _).trans_eq hy).trans_lt (max_lt (by linarith) (by linarith))
    have h2 := hAA'' y hy
    rw [G.components_components_inv, G'.components_components_inv] at h2
    exact congrArg₂ (fun (B : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) =>
      (WithLp.toLp 2 fun i => ∑ j, B⁻¹ i j • a j : FormSpace)) (hX.right y h1) h2

end Halves

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} (hW : X.JoinsEnds F W' W'')
  (hG' : ∀ x, 0 < W''.time x → G'.toFun x = 1) {S : Slab r} {a : ℝ} (ha : 0 ≤ a)
include hW hG' ha

/-- **The metric of a longer neck** does not change with the frames. -/
theorem IsStretchedRight.longer_eq (y : M) :
    (hX.neck.longer S a).toFun y = (X.longer S a).toFun y := by
  rw [hW.longer_eq S ha, (hW.stretchRight hX hG').longer_eq S ha]
  rfl

/-- **The data for one length of the neck** in the frames of the other metric. -/
theorem IsLengthOf.stretchRight [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] {G₀ : T.Stretch} {τ : (M → FormSpace) → M → FormSpace}
    {p : Family F Unit} (hp : X.IsLengthOf S G₀ τ a p) :
    hX.neck.IsLengthOf S (G.relative G₀) (fun A => τ (G.inv.components A)) a
      (p.stretch hC hG) where
  metric_eq := MetricFrame.Stretch.ext <| funext fun y => by
    show (p.metric ()).toFun y * (G.toFun y)⁻¹ = _ * (G₀.toFun y * (G.toFun y)⁻¹)
    rw [IsStretchedRight.longer_eq hX hW hG' ha, hp.metric_eq, MetricFrame.Stretch.mul_toFun,
      Matrix.mul_assoc]
  term_eq {A} hA := by
    rw [← G.components_components_inv A] at hA ⊢
    rw [p.term_stretch hC hG, hp.term_eq ((F.isConnection_components G).1 hA), G.components_inv]

end FurtherProofs.Orbifold.LongNeck
