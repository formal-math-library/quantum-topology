/-
Necks which become longer, in the frames of other metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HoledPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedHalf

/-!
# Longer necks in other frames

The metrics of a manifold with a neck of any length are written in the frames of one of them, or in
those of a metric which is changed on the right half only.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHoled.metric_stretch`: the frames of one length.
* `FurtherProofs.InstantonKnot.LongNeck.IsHoled.stretchRight`: other metrics on the right half.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r a : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {X : LongNeck T' s T'' s' T r}
  (hX : X.JoinsEnds F W' W'') {S : Slab r} {G : T.Stretch} {τ : (M → FormSpace) → M → FormSpace}
  {ρ c ℓ : ℝ → ℝ} {P : Family F ℝ} {p : Family F Unit}

section Lengthened

variable (ha : 0 ≤ a) (hP : X.IsHoled S G τ a ρ c ℓ P) (hp : X.IsLengthOf S G τ a p) {C : Set M}
  (hC : IsCompact C) (hG : ∀ x ∉ C, (X.longer S a).toFun x = 1)
include hX ha hP hp

/-- The metrics of a path with a hole in the frames of the longer neck. -/
theorem IsHoled.metric_stretch (hℓ : ∀ t, 0 ≤ ℓ t) (t : ℝ) (y : M) :
    ((P.stretch hC hG).metric t).toFun y =
      ((hX.lengthened S ha).longer (S.lengthened ha) (ℓ t)).toFun y *
        ((p.stretch hC hG).metric ()).toFun y := by
  show (P.metric t).toFun y * ((X.longer S a).toFun y)⁻¹ =
    _ * ((p.metric ()).toFun y * ((X.longer S a).toFun y)⁻¹)
  rw [hP.metric_eq, hp.metric_eq, MetricFrame.Stretch.mul_toFun, MetricFrame.Stretch.mul_toFun,
    ← hX.longer_add S ha (hℓ t)]
  simp only [Matrix.mul_assoc]

omit hX ha in
/-- The terms of a path with a hole in other frames. -/
theorem IsHoled.term_stretch {G' : T.Stretch} {C : Set M} (hC : IsCompact C)
    (hG : ∀ x ∉ C, G'.toFun x = 1) (t : ℝ) {A : M → FormSpace} (hA : (F.stretch G').IsConnection A)
    (y : M) : (P.stretch hC hG).term t A y =
      (1 - c t * ρ (S.flow a (X.time y + r))) • (p.stretch hC hG).term () A y := by
  rw [← G'.components_components_inv A] at hA ⊢
  have h1 := (F.isConnection_components G').1 hA
  rw [P.term_stretch hC hG, p.term_stretch hC hG, hP.term_eq t y h1, hp.term_eq h1]

end Lengthened

section StretchedRight

variable {G₁ : T.Stretch} {G₂ : T''.Stretch} (h : X.IsStretchedRight G₁ G₂)
  (hG₂ : ∀ x, 0 < W''.time x → G₂.toFun x = 1)
include hX hG₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- **The metric of a longer neck** does not change with the frames. -/
theorem IsStretchedRight.longer_eq (ha : 0 ≤ a) (y : M) :
    (h.neck.longer S a).toFun y = (X.longer S a).toFun y := by
  rw [hX.longer_eq S ha, (hX.stretchRight h hG₂).longer_eq S ha]
  rfl

variable {C : Set M} (hC : IsCompact C) (hG₁ : ∀ x ∉ C, G₁.toFun x = 1)

theorem IsLengthOf.stretchRight (ha : 0 ≤ a) (hp : X.IsLengthOf S G τ a p) :
    h.neck.IsLengthOf S (G₁.relative G) (fun A => τ (G₁.inv.components A)) a
      (p.stretch hC hG₁) where
  metric_eq := MetricFrame.Stretch.ext <| funext fun y => by
    show (p.metric ()).toFun y * (G₁.toFun y)⁻¹ = _ * (G.toFun y * (G₁.toFun y)⁻¹)
    rw [IsStretchedRight.longer_eq hX h hG₂ ha, hp.metric_eq, MetricFrame.Stretch.mul_toFun,
      Matrix.mul_assoc]
  term_eq {A} hA := by
    rw [← G₁.components_components_inv A] at hA ⊢
    rw [p.term_stretch hC hG₁, hp.term_eq ((F.isConnection_components G₁).1 hA), G₁.components_inv]

theorem IsHoled.stretchRight (ha : 0 ≤ a) (hℓ : ∀ t, 0 ≤ ℓ t) (hP : X.IsHoled S G τ a ρ c ℓ P) :
    h.neck.IsHoled S (G₁.relative G) (fun A => τ (G₁.inv.components A)) a ρ c ℓ
      (P.stretch hC hG₁) where
  metric_eq t := MetricFrame.Stretch.ext <| funext fun y => by
    show (P.metric t).toFun y * (G₁.toFun y)⁻¹ = _ * (G.toFun y * (G₁.toFun y)⁻¹)
    rw [IsStretchedRight.longer_eq hX h hG₂ (add_nonneg ha (hℓ t)), hP.metric_eq,
      MetricFrame.Stretch.mul_toFun, Matrix.mul_assoc]
  term_eq t A y hA := by
    rw [← G₁.components_components_inv A] at hA ⊢
    rw [P.term_stretch hC hG₁, hP.term_eq t y ((F.isConnection_components G₁).1 hA),
      G₁.components_inv]
    rfl

end StretchedRight

end FurtherProofs.InstantonKnot.LongNeck
