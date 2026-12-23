/-
The fibres of the product of a surface and a torus, as surfaces in a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.FibreSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.NeckNumbers
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fibres over a torus in a long neck

The surfaces `B × {q}` in the product of a closed surface and a torus are homologous to surfaces in
the slices of a long neck which goes round the torus.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isNeckSurface`: the homology.
-/

open scoped Manifold ContDiff Real Topology
open Set Manifold Filter
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [CompactSpace B] [T2Space B] [MeasurableSpace (B × FlatTorus 2)] [BorelSpace (B × FlatTorus 2)]
  {T₂ : MetricFrame I B 2} {T₀ T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **The surfaces `B × {q}`** are homologous to the fibres of `θ` in the slices of a neck, if the
neck goes round the second circle of the torus. -/
theorem JoinsEnds.isNeckSurface (hX : X.JoinsEnds F W' W'')
    (hT₀ : T₀.frame = (T₂.prod squareTorus).frame) {κ₀ : B × FlatTorus 2 → ℝ}
    (hκ : T₀.HasPlaneFactor κ₀) (hT : T₀.IsPositive T (.refl _)) {k : η}
    {Φ : B × FlatTorus 1 → (K k).Slice} (hΦ : Function.Surjective Φ) {ℓ s₀ : ℝ}
    (h : ∀ t p, 0 < t → X.left ((W'.endAt (.inl k)).map (t, Φ p)) =
      (p.1, torusPoint p.2 ((s₀ - t / ℓ : ℝ) : AddCircle (1 : ℝ))))
    {θ : (K k).Slice → ℂ} {b : Circle} (hθ : ∀ p, θ (Φ p) = b * AddCircle.toCircle (p.2 0))
    {a a₁ : ℝ} (ha : 3 ≤ a) (ha₁ : a₁ ≤ a) (h₁ : a < ℓ / 12) (h₂ : 5 * ℓ / 12 < 2 * r + 6 - a)
    (h₃ : 2 * r + 6 - a ≤ ℓ) :
    X.IsNeckSurface W' a₁ (k := k)
      (fun y => dualForm ((K k).frame.formComponents (angularForm J θ) y))
      (T₀.carryBivector T fun _ => surfaceBivector (1 / π)) where
  isClosedBivector := (hκ.isClosedBivector (1 / π)).carryBivector hT
  exists_isTrivector := by
    have h1 := hX.source_neck ha k
    have h2 : (K k).frame.cylinder.IsIdentification T (X.neck W' a k) :=
      (((W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left).restrOpen
        (isOpen_Ioo.prod isOpen_univ)).toIsIdentification
    have h0 (t : ℝ) (p : B × FlatTorus 1) (ht : 0 < t) : X.neck W' a k (t, Φ p) =
        (p.1, ![p.2 0, ((s₀ - t / ℓ : ℝ) : AddCircle (1 : ℝ))]) := by
      refine (h t p ht).trans (Prod.ext rfl (funext fun (i : Fin 2) => ?_))
      fin_cases i <;> first | rfl | simp [torusPoint]
    obtain ⟨ρ, h3, h4, h5, h6, ζ, h7, h8⟩ := exists_isTrivector_torus hT₀ hκ hT h2 h1
      (le_trans (by norm_num) ha) h₁ h₂ h₃ hΦ
          (fun t ht p => h0 t p ((le_trans (by norm_num) ha).trans_lt ht.1)) hθ
    exact ⟨ρ, h3, h4, h5.trans (Ioo_subset_Ioo ha₁ (sub_le_sub le_rfl ha₁)), h6, ζ, h7, fun c hc =>
      (h8 c hc).trans (congrArg (fun D : B × FlatTorus 2 →
        PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ => _ + ∫ x, ∑ i, ∑ m, D x i m * c x i m
          ∂T.volume) rfl)⟩

end FurtherProofs.InstantonKnot.LongNeck
