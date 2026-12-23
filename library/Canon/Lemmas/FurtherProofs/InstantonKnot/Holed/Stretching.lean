/-
Closed products of a surface and a torus with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.CylindricalZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Closed
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# Closed products with longer and longer necks

The product of a closed surface and the torus has metrics with a neck of any length.  The equation
without terms over them is that of the two halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isGluedProblem_zero`: the equation without terms.
* `FurtherProofs.InstantonKnot.IsJoined.exists_isStretching`: longer and longer necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric TopologicalSpace Filter
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

/-- **The equation without terms** is made of those of the halves. -/
theorem LongNeck.isGluedProblem_zero
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hr : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right) :
    X.IsGluedProblem (((0 : Perturbation F).family (Unit × Unit)).problem fun _ _ => ((), ()))
      (((0 : Perturbation F').family Unit).problem fun _ _ => ())
        (((0 : Perturbation F'').family Unit).problem fun _ _ => ()) where
  left := ⟨hl, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  right := ⟨hr, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end Zero

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n} {r : ℝ}
  {N N' : Empty → SliceDatum ((𝓡 1).prod (𝓡 2))} {ε' ε'' : Empty → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type*}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [MeasurableSpace (B × FlatTorus 2)]
  [BorelSpace (B × FlatTorus 2)] [MeasurableSpace (holedSurface c i × FlatTorus 2)]
  [BorelSpace (holedSurface c i × FlatTorus 2)] [MeasurableSpace (holedSurface d j × FlatTorus 2)]
  [BorelSpace (holedSurface d j × FlatTorus 2)]
  {S : HoledMetric c i r 1} {S' : HoledMetric d j r (-1)}
  {a : holedSurface c i → B} {a' : holedSurface d j → B} {γ : ℝ × FlatTorus 1 → B}
  {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g}
  {P : B × FlatTorus 2 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ}
  {T' : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) 4}
  {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim (fun _ : Unit => lineSlice hg) N) (Sum.elim (fun _ => 1) ε')}
  {T'' : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) 4}
  {F'' : QuaternionBundle T''}
  {W'' : F''.Ends (Sum.elim (fun _ : Unit => lineSlice hg) N') (Sum.elim (fun _ => -1) ε'')}

/-- **Longer and longer necks** on the closed manifold, with the equation without terms. -/
theorem IsJoined.exists_isStretching
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ)
    (hP : IsLineField (I.prod (𝓡 2)) P)
    (hneck : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y q,
      P (γ (t, y), q) = tensorLine (.single (0 : Fin 2) 0 1) (g q))
    (hT' : T'.frame = (S.frame.prod squareTorus).frame)
    (hF' : F'.ConsistsOf fun p => P (a p.1, p.2))
    (hW' : ∀ t y q, 0 < t → (W'.endAt (.inl ())).map (t, y, q) = (S.map (t, y), q))
    (hT'' : T''.frame = (S'.frame.prod squareTorus).frame)
    (hF'' : F''.ConsistsOf fun p => P (a' p.1, p.2))
    (hW'' : ∀ t y q, t < 0 → (W''.endAt (.inl ())).map (t, y, q) = (S'.map (t, y), q)) :
    ∃ (s : holedSurface c i × FlatTorus 2 → ℝ) (s' : holedSurface d j × FlatTorus 2 → ℝ)
      (T : ℕ → MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4) (F : ∀ n, QuaternionBundle (T n))
      (X : ∀ n : ℕ, LongNeck T' s T'' s' (T n) (n + 1))
      (W : ∀ n, (F n).Ends (Sum.elim N N') (Sum.elim ε' ε'')),
      LongNeck.IsStretching atTop X W' W'' W ((0 : Perturbation F').family Unit)
        ((0 : Perturbation F'').family Unit)
        (fun n => (0 : Perturbation (F n)).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ())
        (fun _ _ _ => ((), ())) ∧ ∀ n, (F n).ConsistsOf P ∧
          (∃ T₃ : MetricFrame I B 2, (T n).frame = (T₃.prod squareTorus).frame ∧
            T₃.HasNeck (unitTorus 1) γ (2 * n + 8)) ∧
          (∀ p, p.1 ∉ S.map '' {p | 0 < p.1} →
            p ∈ (X n).left.source ∧ (X n).left p = (a p.1, p.2)) ∧
          (∀ p, p.1 ∉ S'.map '' {p | p.1 < 0} →
            p ∈ (X n).right.source ∧ (X n).right p = (a' p.1, p.2)) ∧
          ∀ κ₁ κ₂, T'.HasPlaneFactor κ₁ → T''.HasPlaneFactor κ₂ → ∃ κ, (T n).HasPlaneFactor κ := by
  obtain ⟨s, hs⟩ := W'.isEndSystem.exists_isEndTime (K := Unit) fun k => Sum.inl k
  obtain ⟨s', hs'⟩ := W''.isEndSystem.exists_isEndTime (K := Unit) fun k => Sum.inl k
  have h1 (n : ℕ) := h.exists_joinsEnds_of_consistsOf hP hneck hT' hF' hW' hT'' hF'' hW'' hs hs'
    (ℓ := n + 1) (by positivity)
  choose T₃ T F X hX hF hT hn hl hr hκ using h1
  have h2 (n : ℕ) := (hX n).exists_hasOuterEnds
  choose W hW using h2
  exact ⟨s, s', T, F, X, W,
    { tendsto := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      joinsEnds := hX
      hasOuterEnds := hW
      isGluedProblem := fun n =>
        LongNeck.isGluedProblem_zero (hX n).isIdentification_left (hX n).isIdentification_right
      isCylindrical_left := W'.isCylindrical_zero (by rintro (_ | ⟨⟨⟩⟩); rfl)
      isCylindrical_right := W''.isCylindrical_zero (by rintro (_ | ⟨⟨⟩⟩); rfl)
      isCondition_left := F'.theory.isCondition_of_subsingleton _
      isCondition_right := F''.theory.isCondition_of_subsingleton _
      isCondition := fun n => (F n).theory.isCondition_of_subsingleton _ },
    fun n => ⟨hF n, ⟨_, hT n, (by ring : 2 * ((n : ℝ) + 1) + 6 = 2 * n + 8) ▸ hn n⟩, hl n, hr n,
      hκ n⟩⟩

end FurtherProofs.InstantonKnot
