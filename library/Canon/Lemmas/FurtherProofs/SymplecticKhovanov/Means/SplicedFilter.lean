/-
The discs close to two discs put far apart.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.BoundaryEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Moved
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Runner
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RunningCentre

/-!
# Discs close to two discs put far apart

A disc stays where it is while another one moves off.  The discs close to the two at a late time are
a filter.  If conditions that run along with the second disc complete the conditions that cut out a
set of discs, then along this filter they give the order of the set.

## Main definition and results

* `SeidelSmith.splicedDiscs`: the filter.
* `SeidelSmith.IsCutOut.eventually_order`: the order.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt splice)

noncomputable section

namespace SeidelSmith

section Filter

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] {e : X → E}
  {M : Set C(closedBall (0 : ℂ) 1, X)} {q r : C(closedBall (0 : ℂ) 1, X)} {σ : ℝ}
  {P : ℝ × C(closedBall (0 : ℂ) 1, X) → Prop}

/-- The discs of `M` close to the disc `q` and, at a late time, the disc `r`, with this time, which
is counted in the direction `σ`. -/
def splicedDiscs (e : X → E) (M : Set C(closedBall (0 : ℂ) 1, X)) (σ : ℝ)
    (q r : C(closedBall (0 : ℂ) 1, X)) : Filter (ℝ × C(closedBall (0 : ℂ) 1, X)) where
  sets := {s | ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ w ∈ M,
    IsSplicedAt (signedCurve e σ q) (signedCurve e σ r) ε 0 T (signedCurve e σ w) → (T, w) ∈ s}
  univ_sets := ⟨1, one_pos, 0, fun _ _ _ _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨ε, hε, T₀, h⟩ hst =>
    ⟨ε, hε, T₀, fun T hT w hw hs => hst (h T hT w hw hs)⟩
  inter_sets := fun ⟨ε, hε, T₀, h⟩ ⟨ε', hε', T₀', h'⟩ =>
    ⟨min ε ε', lt_min hε hε', max T₀ T₀', fun T hT w hw hs =>
      ⟨h T ((le_max_left _ _).trans_lt hT) w hw (hs.mono (lt_min hε hε') (min_le_left _ _)),
        h' T ((le_max_right _ _).trans_lt hT) w hw (hs.mono (lt_min hε hε') (min_le_right _ _))⟩⟩

/-- What is true for the discs close to two discs far apart. -/
theorem eventually_splicedDiscs : (∀ᶠ p in splicedDiscs e M σ q r, P p) ↔
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ w ∈ M, IsSplicedAt (signedCurve e σ q) (signedCurve e σ r) ε 0 T
      (signedCurve e σ w) → P (T, w) :=
  Iff.rfl

/-- What is true for these discs is true near each of them. -/
theorem eventually_eventually_splicedDiscs (he : Continuous e)
    (h : ∀ᶠ p in splicedDiscs e M σ q r, P p) :
    ∀ᶠ p in splicedDiscs e M σ q r, ∀ᶠ w in 𝓝[M] p.2, P (p.1, w) := by
  obtain ⟨ε, hε, T₀, h⟩ := eventually_splicedDiscs.1 h
  refine eventually_splicedDiscs.2 ⟨ε / 2, half_pos hε, T₀, fun T hT w hw hs => ?_⟩
  have h1 := (ContinuousMap.continuous_postcomp (⟨e, he⟩ : C(X, E))).tendsto w
    (ball_mem_nhds _ (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with w' hw' h2
  refine h T hT w' hw' ⟨(inv_anti₀ (half_pos hε) (half_le_self hε.le)).trans_lt hs.1, fun s t => ?_⟩
  have h3 : dist (signedCurve e σ w' s t) (signedCurve e σ w s t) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist (f := (⟨e, he⟩ : C(X, E)).comp w')
      (g := (⟨e, he⟩ : C(X, E)).comp w) (GLUB.stripPointIn s (σ * t))).trans_lt h2
  have h4 := dist_triangle (signedCurve e σ w' s t) (signedCurve e σ w s t)
    (splice (signedCurve e σ q) (signedCurve e σ r) 0 T s t)
  exact h4.trans (by linarith [hs.2 s t])

/-- On a part of the strip these discs are close to the two. -/
theorem eventually_splicedDiscs_dist_le (hσ : σ = 1 ∨ σ = -1) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∀ᶠ p in splicedDiscs e M σ q r, ∀ s t, |t| ≤ R →
      dist (stripCurve e p.2 s t) (stripCurve e q s t) ≤ ε ∧
        dist (stripCurve e (translate (σ * p.1) p.2) s t) (stripCurve e r s t) ≤ ε := by
  refine eventually_splicedDiscs.2 ⟨min ε (2 * (|R| + 1))⁻¹, by positivity, 0,
    fun T _ w _ hs s t ht => ?_⟩
  have hR : 2 * (|R| + 1) ≤ (min ε (2 * (|R| + 1))⁻¹)⁻¹ := by
    have h1 := inv_anti₀ (by positivity) (min_le_right ε (2 * (|R| + 1))⁻¹)
    rwa [inv_inv] at h1
  have h1 : ∀ s t, |t| ≤ R → dist (signedCurve e σ w s (0 + t)) (signedCurve e σ q s t) ≤ ε :=
    fun s t ht => by
      have h1 := hs.2 s (0 + t)
      rw [GLUB.splice_add_left _ _ (by linarith [hs.1, le_abs_self R, (abs_le.1 ht).2])] at h1
      exact h1.trans (min_le_left _ _)
  have h2 : ∀ s t, |t| ≤ R → dist (signedCurve e σ w s (T + t)) (signedCurve e σ r s t) ≤ ε :=
    fun s t ht => (forall_dist_le_of_isSplicedAt hs (by linarith [le_abs_self R]) s ht).trans
      (min_le_left _ _)
  have h3 := dist_stripCurve_translate_le hσ h1 s ht
  rw [mul_zero, translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id] at h3
  exact ⟨h3, dist_stripCurve_translate_le hσ h2 s ht⟩

end Filter

section Core

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : WhitneyClass Tα Tβ (a : X) a'}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin (k + l) → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}

/-- **The order of the times.**  Let the discs of a filter be cut out by conditions of which the
last ones run along the strip, and let these with one more be conditions `A` that run along.  Then
the further condition, times the sign of all, orders the discs as a positive coordinate does. -/
theorem IsCutOut.eventually_order (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J χ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + l + 1))
    {L : Filter (ℝ × C(closedBall (0 : ℂ) 1, X))}
    (hL : ∀ {Q : ℝ × C(closedBall (0 : ℂ) 1, X) → Prop}, (∀ᶠ p in L, Q p) →
      ∀ᶠ p in L, ∀ᶠ w in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' χ] p.2, Q (p.1, w))
    {f : MeanCondition d X k} {h : MeanCondition d X l} {g : MeanCondition d X 1}
    {A : MeanCondition d X (l + 1)} {c : ℝ → ℝ}
    (hdef : ∀ᶠ p in L, f.IsDefinedAt (stripForm p.2) ∧
      (h.moved (c p.1)).IsDefinedAt (stripForm p.2) ∧
      (g.moved (c p.1)).IsDefinedAt (stripForm p.2) ∧ (A.moved (c p.1)).IsDefinedAt (stripForm p.2))
    (hA : ∀ᶠ p in L, (A.moved (c p.1)).value (stripForm p.2) = Fin.append
      ((h.moved (c p.1)).value (stripForm p.2)) ((g.moved (c p.1)).value (stripForm p.2)))
    (hGf : ∀ᶠ p in L, G p.2 =
      Fin.append (f.value (stripForm p.2)) ((h.moved (c p.1)).value (stripForm p.2)))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ᶠ p in L, HasFieldSign o J χ p.2 (fun κ => Fin.append (f.slope (stripForm p.2) κ)
      ((A.moved (c p.1)).slope (stripForm p.2) κ)) ε) :
    ∀ᶠ p in L, ∀ hpS : p.2 ∈ S, ∃ x ∈ positiveCoordinates o J χ G S, (⟨p.2, hpS⟩ : S) ∈ x.1 ∧
      ∀ᶠ w : S in 𝓝 ⟨p.2, hpS⟩,
        (ε * (g.moved (c p.1)).value (stripForm p.2) 0 <
          ε * (g.moved (c p.1)).value (stripForm w.1) 0 → x.2 ⟨p.2, hpS⟩ < x.2 w) ∧
        (ε * (g.moved (c p.1)).value (stripForm w.1) 0 <
          ε * (g.moved (c p.1)).value (stripForm p.2) 0 → x.2 w < x.2 ⟨p.2, hpS⟩) := by
  filter_upwards [hdef, hs, hL hA, hL hGf] with ⟨T, w⟩ ⟨hf, hh, hg, hA'⟩ hs hA hGf hwS
  have hw := hG.subset hwS
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 χ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw.2.1 hw.2.2.2
  obtain ⟨H, hH⟩ := hG.exists_isGermAt w hwS
  have h1 : HasFieldSign o J χ w (fun κ => Fin.append (H.slope (stripForm w) κ)
      ((g.moved (c T)).slope (stripForm w) κ)) ε := by
    refine HasFieldSign.congr hT hJ hS hc hw hξ hs fun κ hκ => ?_
    rw [hH.slope_append hT hJ hS hc hw hξ (hreg w hwS) hf hh hGf hκ,
      MeanCondition.IsGermAt.slope_append hT hJ hS hc hw hξ (hreg w hwS) (G := fun w =>
        (A.moved (c T)).value (stripForm w)) ⟨hA', .of_forall fun _ => rfl⟩ hh hg hA hκ]
    exact Fin.append_assoc _ _ _
  obtain ⟨x, hx, N, hN, hNx, -, hord⟩ := hG.exists_positiveCoordinate_order hp hp' hα hβ hT hJ hF h𝒥
    ⟨w, hwS⟩ (hreg w hwS) hH (f := fun u => (g.moved (c T)).value (stripForm u) 0)
    (g := g.moved (c T)) ⟨hg, .of_forall fun u => funext fun i => by rw [Subsingleton.elim i 0]⟩
    hε h1
  exact ⟨x, hx, hNx (mem_of_mem_nhds hN), eventually_of_mem hN fun u hu =>
    ⟨(hord _ (mem_of_mem_nhds hN) _ hu).1, (hord _ hu _ (mem_of_mem_nhds hN)).1⟩⟩

end Core

end SeidelSmith
