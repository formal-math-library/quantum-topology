/-
The cells in which the tuples of a twisted curve of a birth are away from few heights.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Cells
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitPuncture
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.QuietHeights
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Basic

/-!
# Quiet cells of twisted curves

Away from boundedly many heights the twist is static and the moving tuples of a tautological map are
nearly constant across the strip, so they are near crossings of the α-curves with the β-circles or,
far down, with the moved ones.  The latter crossings are off the support of the twist, so in either
case the tuples themselves are near crossings of the diagram.

## Main results

* `BorderedFloer.Isotopy.IsCurveMap.mem_betaSet`: the edge at zero.
* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_quiet_cells`: off few heights the tuples are
  near crossings.
* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_quiet_cells_below`: far down they are near
  crossings that the twist does not move.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- If the values of a map of the interval at nearby points are matched closely, all are matched. -/
private theorem isMatched_of_near {H : AnalyticBorderedDiagram Z} {G : Type*}
    [NormedAddCommGroup G] {e : H.Surface → G}
    {F : ℝ → SymmetricProductSpace H.Surface H.genus} {δ ε : ℝ} {N : ℕ} (hδ : 0 < δ)
    (hN : 1 / δ < N) (hF : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |a - b| < δ →
      IsMatched e (ε / N) (F a) (F b)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IsMatched e ε (F a) (F b) := by
  have hN0 : 0 < (N : ℝ) := (one_div_pos.2 hδ).trans hN
  set c : ℕ → ℝ := fun i => a + (i / N : ℝ) * (b - a)
  have hcI : ∀ i ≤ N, c i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb
      ⟨by positivity, (div_le_one hN0).2 (Nat.cast_le.2 hi)⟩
  have key : ∀ i ≤ N, IsMatched e (i * (ε / N)) (F (c 0)) (F (c i)) := fun i hi => by
    induction i with
    | zero => exact IsMatched.refl (by simp) _
    | succ i ih =>
      rw [Nat.cast_succ, add_one_mul]
      refine (ih (by omega)).trans (hF (c i) (hcI i (by omega)) (c (i + 1)) (hcI _ hi) ?_)
      rw [show c i - c (i + 1) = (a - b) / N by simp only [c]; push_cast; field_simp; ring,
        abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
      have h1 : |a - b| ≤ 1 :=
        abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
      rw [div_lt_iff₀ hδ] at hN
      nlinarith
  have := key N le_rfl
  rwa [mul_div_cancel₀ ε hN0.ne', show c 0 = a by simp [c],
    show c N = b by simp [c, div_self hN0.ne']] at this

variable {H : TwistedDiagram Z} {J : H.StructureFamily} {M : ℕ}

/-- Over the edge at zero the points of a curve are on β-circles. -/
theorem IsCurveMap.mem_betaSet {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap H J x y ρs M w) (t : ℝ) {a : H.Surface}
    (ha : a ∈ SymmetricProductSpace.points (stripForm w (0, t))) : a ∈ H.betaSet := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  have hs := isSimpleCurve_of_isCurve h
  obtain ⟨w', hw', hpts, -⟩ := hs.exists_isTautological
  rw [hT.unique hw', hpts (0, t) (by simp)] at ha
  obtain ⟨q, hq, hv, rfl⟩ := ha
  exact hs.toIsCurveData.mem_betaSet hq (by simp [hv])

/-- **Quiet cells.**  For every neighbourhood `O` of the tuples of crossings, and `O'` of those off
the support of the twist, there is a number such that every tautological map of a twisted curve of a
birth has at most that many heights farther than two from which its tuples lie in `O`, and in `O'`
too below the top of the moving part. -/
theorem TwistedDiagram.IsBirth.exists_quiet_cells_below (hH : H.IsBirth) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (M : ℕ)
    {O O' : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hF : crossingTuples H.1 ⊆ O) (hO' : IsOpen O')
    (hF' : {Q ∈ crossingTuples H.1 | ∀ a ∈ SymmetricProductSpace.points Q, a ∉ H.twist.support} ⊆
      O') :
    ∃ K : ℕ, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ p ∈ closedStrip,
        (∀ t ∈ T, 2 ≤ |p.2 - t|) →
          stripForm w p ∈ O ∧ (p.2 < H.twist.height → stripForm w p ∈ O') := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := H.Surface)
  obtain ⟨L, e, he, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  have he1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) 1 e := he.of_le (by simp)
  -- far down the twist is carried back
  set T := H.twist.bot
  set O₁ : Set (SymmetricProductSpace H.Surface H.genus) :=
    {s | ∀ a ∈ Icc (0 : ℝ) 1, SymmetricProductSpace.map (T.inv a) s ∈ O ∩ O'}
  have hO₁ : IsOpen O₁ := isOpen_iff_mem_nhds.2 fun s hs =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha =>
      ((SymmetricProductSpace.continuous_map_family (T.contMDiff_inv.continuous)).comp
        (((Complex.continuous_ofReal.comp continuous_snd).prodMk continuous_fst))
          ).continuousAt.eventually ((hO.inter hO').mem_nhds (hs a ha))
  have hF₁ : crossingTuples H.lower ⊆ O₁ := fun Q hQ a _ => by
    have hoff : ∀ b ∈ SymmetricProductSpace.points Q, b ∉ H.twist.support := fun b hb =>
      H.free_below b (hQ b hb).1 (H.betaSet_lower ▸ (hQ b hb).2)
    have h1 : SymmetricProductSpace.map (T.inv a) Q = Q :=
      (SymmetricProductSpace.map_congr (g := fun b => b) fun b hb =>
        T.symm.toFun_of_notMem a b (hoff b hb)).trans (SymmetricProductSpace.map_id' Q)
    have h2 : Q ∈ crossingTuples H.1 := fun b hb => ⟨(hQ b hb).1,
      (T.mem_image_iff (hoff b hb)).1 (H.betaSet_lower ▸ (hQ b hb).2)⟩
    rw [h1]
    exact ⟨hF h2, hF' ⟨h2, hoff⟩⟩
  obtain ⟨ε₁, hε₁, hcell⟩ := exists_matched_cell (H := H.1) he.continuous hemb.injective hO hF
  obtain ⟨ε₂, hε₂, hcell'⟩ :=
    exists_matched_cell (H := H.lower) he.continuous hemb.injective hO₁ hF₁
  obtain ⟨δ, hδ, hall⟩ := hH.exists_quiet_matched hg hJ he1 hemb.injective M
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < (N : ℝ) := (one_div_pos.2 hδ).trans hN
  obtain ⟨K, hK⟩ := hall (min ε₁ ε₂ / N) (div_pos (lt_min hε₁ hε₂) hN0)
  refine ⟨K, fun x y ρs w hw => ?_⟩
  obtain ⟨S, hSK, hS⟩ := hK x y ρs w hw
  refine ⟨S, hSK, fun p hp hpS => ?_⟩
  -- the moving tuples across the strip
  set F : ℝ → SymmetricProductSpace H.Surface H.genus := fun a =>
    SymmetricProductSpace.map (H.twist (a + p.2 * Complex.I)) (stripForm w (a, p.2))
  have hchain : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IsMatched e (min ε₁ ε₂) (F a) (F b) :=
    fun a ha b hb => isMatched_of_near hδ hN (fun a ha b hb hab =>
      (hS (a, p.2) ⟨ha, mem_univ _⟩ hpS).2 (b, p.2) ⟨hb, mem_univ _⟩
        (by simpa [Prod.dist_eq, Real.dist_eq] using hab)) ha hb
  have hmono : ∀ {ε : ℝ} {s s' : SymmetricProductSpace H.Surface H.genus}, min ε₁ ε₂ ≤ ε →
      IsMatched e (min ε₁ ε₂) s s' → IsMatched e ε s s' :=
    fun h ⟨P, P', h1, h2, h3⟩ => ⟨P, P', h1, h2, fun i => (h3 i).trans h⟩
  have h1 : F 1 = stripForm w (1, p.2) :=
    (SymmetricProductSpace.map_congr (g := fun b => b) fun b _ =>
      H.twist.toFun_right _ (by simp; norm_num) b).trans (SymmetricProductSpace.map_id' _)
  have hα : ∀ a ∈ SymmetricProductSpace.points (F 1), a ∈ H.alphaSet := fun a ha =>
    hw.mem_alphaSet (z := 1 + p.2 * Complex.I) (by simp) (by
      show a ∈ SymmetricProductSpace.points
        (stripForm w ((1 + p.2 * Complex.I : ℂ).re, (1 + p.2 * Complex.I : ℂ).im))
      rwa [show ((1 + p.2 * Complex.I : ℂ).re, (1 + p.2 * Complex.I : ℂ).im) =
        ((1 : ℝ), p.2) by simp, ← h1])
  have hh := le_abs_self H.twist.height
  rcases le_abs.1 (hS p hp hpS).1 with hp2 | hp2
  · -- far up
    have hFa : ∀ a, F a = stripForm w (a, p.2) := fun a =>
      (SymmetricProductSpace.map_congr (g := fun b => b) fun b _ => by
        rw [H.twist.apply_eq_top (by simp; linarith)]
        exact hH.top_apply _ b).trans (SymmetricProductSpace.map_id' _)
    have h2 := hcell (F 0) (F p.1) (F 1) (fun a ha => hw.mem_betaSet p.2 (hFa 0 ▸ ha)) hα
      (hmono (min_le_left _ _) (hchain 0 (by simp) p.1 hp.1))
      (hmono (min_le_left _ _) (hchain p.1 hp.1 1 (by simp)))
    exact ⟨hFa p.1 ▸ h2, fun h3 => absurd h3 (by linarith)⟩
  · -- far down
    have hFa : ∀ a, F a = SymmetricProductSpace.map (T a) (stripForm w (a, p.2)) := fun a =>
      SymmetricProductSpace.map_congr fun b _ => by
        rw [H.twist.apply_eq_bot (by simp; linarith)]
        simp [T, Twist.bot, Twist.slice]
    have h2 := hcell' (F 0) (F p.1) (F 1) (fun a ha => by
        rw [hFa, SymmetricProductSpace.points_map, Multiset.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        rw [H.betaSet_lower]
        exact ⟨b, hw.mem_betaSet p.2 hb, by rw [Complex.ofReal_zero]⟩) hα
      (hmono (min_le_right _ _) (hchain 0 (by simp) p.1 hp.1))
      (hmono (min_le_right _ _) (hchain p.1 hp.1 1 (by simp))) p.1 hp.1
    rw [hFa, SymmetricProductSpace.map_map, show T.inv p.1 ∘ T p.1 = fun b => b from
      funext (T.inv_toFun _), SymmetricProductSpace.map_id'] at h2
    exact ⟨h2.1, fun _ => h2.2⟩

/-- **Quiet cells at all heights.**  For every neighbourhood of the tuples of crossings there is a
number such that every tautological map of a twisted curve of a birth has at most that many heights
farther than two from which its tuples lie in the neighbourhood. -/
theorem TwistedDiagram.IsBirth.exists_quiet_cells (hH : H.IsBirth) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (M : ℕ)
    {O : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hF : crossingTuples H.1 ⊆ O) :
    ∃ K : ℕ, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ p ∈ closedStrip,
        (∀ t ∈ T, 2 ≤ |p.2 - t|) → stripForm w p ∈ O := by
  obtain ⟨K, hK⟩ := hH.exists_quiet_cells_below hJ M hO hF isOpen_univ (subset_univ _)
  exact ⟨K, fun x y ρs w hw => (hK x y ρs w hw).imp fun T hT =>
    ⟨hT.1, fun p hp hpT => (hT.2 p hp hpT).1⟩⟩

end BorderedFloer.Isotopy
