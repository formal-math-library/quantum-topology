/-
Maps of twisted curves near a pair of two stories are curves near a broken curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenApproximation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenEuler

/-!
# Late twisted curves near a pair

Tautological maps of embedded curves of a class for the glued twists that get ever nearer maps of
two stories moved to the ends of the neck are those of curves whose translates approximate both,
that have over the neck values near every crossing of the generator between them, and whose sources
have the Euler characteristic of the glued source: what is needed for their sources to be the broken
one.

## Main results

* `BorderedFloer.Isotopy.exists_late_of_isNearPair`: the curves and these properties.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric HeegaardFloer FloerAnalysis AlgebraicTopology

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- Maps near a pair of maps moved to the ends of long necks converge, moved back, to each of the
two off one end of the disc, and over the necks to their common value at the facing ends. -/
private theorem tendsto_of_isNearPair {Y G : Type*} [TopologicalSpace Y] [MetricSpace G] {e : Y → G}
    (he : Topology.IsEmbedding e) {w₁ w₂ : C(closedBall (0 : ℂ) 1, Y)}
    {w : ℕ → C(closedBall (0 : ℂ) 1, Y)} {s ε : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (hnear : let _ := he.comapMetricSpace
      ∀ j, Orbits.IsNearPair w₁ w₂ (-s j) (s j) (ε j) (w j))
    (htop : w₁ StripPath.topPoint = w₂ StripPath.bottomPoint) :
    (∀ p : closedBall (0 : ℂ) 1, Complex.I * p ∈ closedBall (0 : ℂ) 1 \ {-1} →
      Tendsto (fun a : ℕ × closedBall (0 : ℂ) 1 => translate (-s a.1) (w a.1) a.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (w₁ p))) ∧
    (∀ p : closedBall (0 : ℂ) 1, Complex.I * p ∈ closedBall (0 : ℂ) 1 \ {1} →
      Tendsto (fun a : ℕ × closedBall (0 : ℂ) 1 => translate (s a.1) (w a.1) a.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (w₂ p))) ∧
    ∀ O ∈ 𝓝 (w₁ StripPath.topPoint), ∃ R : ℝ, ∀ᶠ j in atTop, ∀ (r : I) (t : ℝ), -s j + R ≤ t →
      t ≤ s j - R → w j (StripPath.stripPoint (t, r)) ∈ O := by
  let := he.comapMetricSpace
  have hlow : ∀ δ > 0, ∀ᶠ j in atTop, ∀ (r : I) (t : ℝ), t ≤ 0 →
      dist (w j (StripPath.stripPoint (t, r))) (w₁ (StripPath.stripPoint (t - -s j, r))) ≤ δ :=
    fun δ hδ => (hε.eventually (eventually_le_nhds hδ)).mono fun j hj r t ht =>
      ((hnear j r t).1 (by linarith)).trans hj
  have hhigh : ∀ δ > 0, ∀ᶠ j in atTop, ∀ (r : I) (t : ℝ), 0 ≤ t →
      dist (w j (StripPath.stripPoint (t, r))) (w₂ (StripPath.stripPoint (t - s j, r))) ≤ δ :=
    fun δ hδ => (hε.eventually (eventually_le_nhds hδ)).mono fun j hj r t ht =>
      ((hnear j r t).2 (by linarith)).trans hj
  refine ⟨fun p hp => StripPath.tendsto_translate_of_near_below (c := fun j => -s j)
      (m := fun _ => 0) (by simpa using hs) hlow (z := p) fun h => hp.2 ?_,
    fun p hp => StripPath.tendsto_translate_of_near_above (m := fun _ => 0)
      (by simpa using hs) hhigh (z := p) fun h => hp.2 ?_,
    fun O hO => StripPath.exists_radius_between htop hlow hhigh hO⟩
  · rw [h]
    simp [StripPath.topPoint]
  · rw [h]
    simp [StripPath.bottomPoint]

variable {k : ℕ} {Z : PointedMatchedCircle k} {S : TwoStories Z}
  {X₁ : Type} [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 2) X₁]
  {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {J : S.StructureFamily} {x y z : S.Generator} {n n₁ n₂ : S.Surface → ℤ}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {N : Set S.Surface} {V : S.Surface → ℂ}
  {Pm₁ Pp₁ E₁ : Set X₁} {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ}
  {Pm₂ Pp₂ E₂ : Set X₂} {u₂ : X₂ → S.Surface} {v₂ : X₂ → ℂ}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace S.Surface S.genus → G}

/-- **Late curves near a pair.** -/
theorem exists_late_of_isNearPair (hN : N ∈ 𝓝 S.puncture) (hV₁ : IsAngularField S.first V)
    (hV₂ : IsAngularField S.second V) (hV : ∀ s, IsAngularField (S.glued s) V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface) ∈ S.structuresSplitOver N)
    (h₁ : S.first.IsCurve J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁) (hw₁ : IsTautological S.1 Pm₁ Pp₁ u₁ v₁ w₁)
    (hn₁ : S.first.IsDomain Pm₁ Pp₁ u₁ v₁ n₁)
    (h₂ : S.second.IsCurve J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂)
    (hw₂ : IsTautological S.1 Pm₂ Pp₂ u₂ v₂ w₂) (hn₂ : S.second.IsDomain Pm₂ Pp₂ u₂ v₂ n₂)
    (hsum : EqOn n (n₁ + n₂) (S.alphaSet ∪ S.betaSet)ᶜ) (he : Topology.IsEmbedding e)
    {s ε : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (w : ∀ j, tautMaps (S.glued (s j)) J x y n (ρs₁ ++ ρs₂))
    (hnear : let _ := he.comapMetricSpace
      ∀ j, Orbits.IsNearPair w₁ w₂ (-s j) (s j) (ε j) (w j).1) :
    ∃ (Xn : ℕ → Type) (_ : ∀ j, TopologicalSpace (Xn j))
      (_ : ∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xn j)) (Pmn Ppn En : ∀ j, Set (Xn j))
      (un : ∀ j, Xn j → S.Surface) (vn : ∀ j, Xn j → ℂ),
      (∀ j, (S.glued (s j)).IsCurve J x y (ρs₁ ++ ρs₂) (Pmn j) (Ppn j) (En j) (un j) (vn j) ∧
        IsTautological S.1 (Pmn j) (Ppn j) (un j) (vn j) (w j).1) ∧
      IsEmbeddedApproximationOn (S.firstSequence hs) (closedBall 0 1 \ {-1}) J (fun _ => J) x z ρs₁
        x y (ρs₁ ++ ρs₂) Pm₁ Pp₁ E₁ u₁ v₁ w₁ Pmn Ppn En un
        (fun j q => vn j q - (-s j : ℝ) * Complex.I) ∧
      IsEmbeddedApproximationOn (S.secondSequence hs) (closedBall 0 1 \ {1}) J (fun _ => J) z y ρs₂
        x y (ρs₁ ++ ρs₂) Pm₂ Pp₂ E₂ u₂ v₂ w₂ Pmn Ppn En un
        (fun j q => vn j q - s j * Complex.I) ∧
      (∀ O : S.Surface → Set S.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) → ∃ R : ℝ, ∀ᶠ j in atTop,
        ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → -s j + R ≤ c.im → c.im ≤ s j - R →
          ∀ a ∈ z.1, ∃ q, q ∉ Pmn j ∪ Ppn j ∧ vn j q = c ∧ un j q ∈ O a) ∧
      ∀ j, eulerCharacteristic (Xn j) =
        eulerCharacteristic X₁ + eulerCharacteristic X₂ - S.genus := by
  choose hn Xn tX cX Pmn Ppn En un vn hc hw using fun j => (w j).2
  obtain ⟨htop, hz⟩ := apply_topPoint_eq_bottomPoint (isSimpleCurve_of_isCurve h₁) hw₁
    (isSimpleCurve_of_isCurve h₂) hw₂
  obtain ⟨hlim₁, hlim₂, hmid⟩ := tendsto_of_isNearPair he hs hε hnear htop
  exact ⟨Xn, tX, cX, Pmn, Ppn, En, un, vn, fun j => ⟨hc j, hw j⟩,
    isEmbeddedApproximationOn_translate (H := S.firstSequence hs) (c := fun j => -s j) h₁ hw₁
      (fun j => by simpa [sub_eq_add_neg] using (hc j).translate (s j)) hw tendsto_const_nhds
      sdiff_subset hlim₁,
    isEmbeddedApproximationOn_translate (H := S.secondSequence hs) (c := s) h₂ hw₂
      (fun j => by simpa [sub_eq_add_neg] using (hc j).translate (-s j)) hw tendsto_const_nhds
      sdiff_subset hlim₂,
    exists_radius_crossings (s := s) (Jn := fun _ => J) (fun j => isSimpleCurve_of_isCurve (hc j))
      hw hz hmid,
    fun j => eulerCharacteristic_add hN hV₁ hV₂ (hV _) hJ hJ h₁ h₂ (hc j) hn₁ hn₂
      ⟨_, hw j, hn j⟩ hsum⟩

end BorderedFloer.Isotopy
