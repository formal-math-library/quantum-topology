/-
Monopoles which differ from a given field by pairs of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.TranslateChart

/-!
# Monopoles near a given one as sums

Consider the monopoles which differ from a given field by a pair of class `L²_2`.  Near one of them
the others are, up to gauge transformations, its sums with the small zeros of the slice map.

## Main result

* `FurtherProofs.MonopoleKnot.eventually_exists_isGaugeEquivalent`: the zeros.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A property of near parameters and vectors holds near a point. -/
private theorem eventually_of_forall_norm {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {y : X × Y} {p : X → Prop} {q : X × Y → Prop} {D δ : ℝ≥0} (hδ : 0 < δ)
    (hp : ∀ᶠ x in 𝓝 y.1, p x)
    (h : ∀ y', p y'.1 → ‖y'.2 - y.2‖ ≤ 1 → D * ‖y'.2 - y.2‖ₑ ≤ δ → q y') : ∀ᶠ y' in 𝓝 y, q y' := by
  have h1 : Continuous fun y' : X × Y => ‖y'.2 - y.2‖ := by fun_prop
  have h2 : Continuous fun y' : X × Y => (D : ℝ≥0∞) * ‖y'.2 - y.2‖ₑ :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (by fun_prop)
  have h3 : ∀ᶠ y' in 𝓝 y, ‖y'.2 - y.2‖ < 1 :=
    h1.continuousAt.eventually_lt continuousAt_const (by simp)
  have h4 : ∀ᶠ y' in 𝓝 y, (D : ℝ≥0∞) * ‖y'.2 - y.2‖ₑ < δ :=
    h2.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [continuous_fst.continuousAt.eventually hp, h3, h4] with y' h5 h6 h7
  exact h y' h5 h6.le h7.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {e : κ → T.End J} {C : ℝ≥0} {K : Set M}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Fields with near jets are near. -/
private theorem exists_distance_le {C' : ℝ≥0} (hC : PropertyP.IsSobolevPiece I T.frame univ C')
    {v a : M → PairSpace} {J₀ : S.pairs.secondJets} (ha : S.pairs.IsSecondJet J₀.1 a)
    (hz : S.pairs.IsBounded (v + a)) : ∃ D : ℝ≥0, ∀ (J : S.pairs.secondJets) a',
      S.pairs.IsSecondJet J.1 a' → ‖J - J₀‖ ≤ 1 → S.distance (v + a') (v + a) ≤ D * ‖J - J₀‖ₑ := by
  obtain ⟨D, hD⟩ := SpincBundle.exists_distance_le hz hC
  refine ⟨D, fun J a' h h1 => ?_⟩
  have h2 : v + a' = v + a + (a' - a) := by abel
  have h3 : v + a = v + a + 0 := (add_zero _).symm
  exact (congrArg₂ S.distance h2 h3).trans_le ((hD (a' - a) 0 (J - J₀) 0 (h.sub ha) .zero h1
    (norm_zero.trans_le zero_le_one)).trans_eq (congrArg (fun K => D * ‖K‖ₑ) (sub_zero (J - J₀))))

/-- Monopoles with near parameters and near jets are sums with small zeros of the slice map. -/
private theorem exists_forall_isGaugeEquivalent (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    {v a : M → PairSpace} {l₀ : Λ} {J₀ : S.pairs.secondJets} (ha : S.pairs.IsSecondJet J₀.1 a)
    (hz : S.pairs.IsBounded (v + a)) (hC : HasPhaseGap T (fun x => ((v + a) x).snd) C)
    (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => ((v + a) x).snd))
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSliceMap S.targets (l₀, v + a) Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D δ : ℝ≥0, 0 < δ ∧ ∀ᶠ l in 𝓝 l₀, ∀ (J : S.pairs.secondJets) a', ‖J - J₀‖ ≤ 1 →
      D * ‖J - J₀‖ₑ ≤ δ → S.pairs.IsSecondJet J.1 a' → P.IsSolution (l, v + a') →
        ∃ K : S.pairs.secondJets, ‖K‖ < ε ∧ Ψ (l - l₀, K) = 0 ∧ ∃ w,
          S.pairs.IsSecondJet K.1 w ∧ IsGaugeEquivalent T (v + a') (v + a + w) :=
  (exists_forall_eq_zero hE he hG hK h1 hP (z := (l₀, v + a)) hz hC hb h hε).elim fun δ h2 =>
    he.exists_isSobolevPiece_univ.elim fun _ hC' => (exists_distance_le hC' ha hz).elim fun D hD =>
      ⟨D, δ, h2.1, h2.2.mono fun l h2 J a' h3 h4 h5 h6 =>
        (h2 (l, v + a') rfl h6 (v + a') ((equivalence_isGaugeEquivalent T).refl _)
          ((hD J a' h5 h3).trans h4)).elim fun K h7 => h7.elim fun w h7 =>
            ⟨K, h7.1, h7.2.2.1, w, h7.2.1, h7.2.2.2⟩⟩

/-- **Monopoles near a given one** are sums with small zeros of the slice map, up to gauge
transformations. -/
theorem eventually_exists_isGaugeEquivalent (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    {v a : M → PairSpace} {y : Λ × S.pairs.secondJets} (ha : S.pairs.IsSecondJet y.2.1 a)
    (hz : S.pairs.IsBounded (v + a)) (hC : HasPhaseGap T (fun x => ((v + a) x).snd) C)
    (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => ((v + a) x).snd))
    {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (h : P.IsSecondSliceMap S.targets (y.1, v + a) Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y' in 𝓝 y, ∀ a', S.pairs.IsSecondJet y'.2.1 a' → P.IsSolution (y'.1, v + a') →
      ∃ K : S.pairs.secondJets, ‖K‖ < ε ∧ Ψ (y'.1 - y.1, K) = 0 ∧ ∃ w,
        S.pairs.IsSecondJet K.1 w ∧ IsGaugeEquivalent T (v + a') (v + a + w) :=
  (exists_forall_isGaugeEquivalent hE he hG hK h1 hP ha hz hC hb h hε).elim fun _ h2 =>
    h2.elim fun _ h2 => eventually_of_forall_norm h2.1 h2.2 fun y' h3 h4 h5 a' => h3 y'.2 a' h4 h5

end FurtherProofs.MonopoleKnot
