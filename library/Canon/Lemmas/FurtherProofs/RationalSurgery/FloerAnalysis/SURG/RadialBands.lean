/-
Positive bands in which transverse circles are radii, thin enough to miss the far data.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.FloerAnalysis.SURG.FarExtend
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCircles

/-!
# Radial bands and far data

A positive band about a circle which crosses given disjoint circles is straightened to a positive
band in which they are radii.  Far data of the circles and the cores are made to hold two points
of a radius beside a core, once the bands are thin enough to miss their compact set.

## Main results

* `FloerAnalysis.Surgery.exists_positive_straighten`: the straightened band.
* `FloerAnalysis.Surgery.exists_strips_notMem`: thin strips miss a closed set off the cores.
* `FloerAnalysis.Surgery.exists_radius_farData`: far points on a thin radius.
* `FloerAnalysis.Surgery.exists_thin_farData`: the far data and the width.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Bands with the same core have the same core circle. -/
theorem graphCircle_zero_congr {G G' : ℝ × ℝ → S} (h : ∀ s, G' (s, 0) = G (s, 0)) :
    graphCircle G' 0 = graphCircle G 0 :=
  congrArg Manifold.circleDescent (funext h)

/-- The core circle at an angle. -/
theorem graphCircle_zero_exp {G : ℝ × ℝ → S} (hG : IsBand G) (s : ℝ) :
    graphCircle G 0 (Circle.exp s) = G (s, 0) :=
  Manifold.circleDescent_exp (hG.periodic_graph fun _ => rfl) s

/-- A point of a core is in its band at height zero. -/
theorem exists_graphCircle_zero_eq {G : ℝ × ℝ → S} (hG : IsBand G) (u : Circle) :
    ∃ s, u = Circle.exp s ∧ graphCircle G 0 u = G (s, 0) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  exact ⟨s, rfl, graphCircle_zero_exp hG s⟩

variable [RiemannSurface S]

/-- Along the core the velocity is the first unit vector of the band. -/
theorem velocity_graphCircle_zero {G : ℝ × ℝ → S} (hG : IsBand G) (s : ℝ) :
    velocity (graphCircle G 0) (Circle.exp s) = bandDeriv G (s, 0) (1, 0) :=
  hG.velocity_eq
    (((hG.isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
      fun _ => abs_zero.trans_lt one_pos).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
    (Eventually.of_forall (graphCircle_zero_exp hG))

/-- **A positive band in which transverse circles are radii.** -/
theorem exists_positive_straighten [CompactSpace S] {G : ℝ × ℝ → S} (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))))
    {ι : Type*} [Finite ι] {c : ι → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (huniq : ∀ i j s, G (s, 0) ∈ range (c i) → G (s, 0) ∈ range (c j) → i = j)
    (htr : ∀ i u v, c i u = graphCircle G 0 v →
      ((starRingEnd ℂ) (velocity (c i) u) * velocity (graphCircle G 0) v).im ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ (σ : ℝ × ℝ → ℝ) (G' : ℝ × ℝ → S), IsBand G' ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv G' p ((1 : ℝ), (0 : ℝ))) (bandDeriv G' p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ s, G' (s, 0) = G (s, 0)) ∧ ContDiff ℝ ∞ σ ∧
      (∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π) ∧ (∀ s, σ (s, 0) = s) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G' p = G (σ p, η * p.2)) ∧
      IsRadialFamily G' c fun i => {s | G (s, 0) ∈ range (c i)} := by
  obtain ⟨η, hη, hη1, G', hG', hG0, ⟨σ, hσ, hσ2, hσ0, hσG⟩, hrad⟩ :=
    hG.exists_straighten hc huniq fun i u s hus => by
      rw [← velocity_graphCircle_zero hG]
      exact htr i u _ (hus.trans (graphCircle_zero_exp hG s).symm)
  exact ⟨η, hη, hη1, σ, G', hG', signedArea_pos_of_change hG hG' hη hσ hσ0 hσG hpos, hG0, hσ,
    hσ2, hσ0, hσG, hrad⟩

omit [RiemannSurface S] in
/-- **Thin strips miss a closed set off the cores**: some `w` makes the strips of height at most
`w r` miss it. -/
theorem exists_strips_notMem {d : ℕ} {B : Fin d → ℝ × ℝ → S} (hB : ∀ j, IsBand (B j)) {K : Set S}
    (hK : IsClosed K) {r : ℝ} (hr : 0 < r) (hcore : ∀ j s, B j (s, 0) ∉ K) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ r → B j (p.1, w * p.2) ∉ K := by
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ j, ∀ s ∈ Icc 0 (2 * π), B j (s, v) ∉ K := by
    refine eventually_all.2 fun j =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine ((hB j).contMDiff.continuous.comp continuous_swap).continuousAt.eventually
      (hK.isOpen_compl.mem_nhds fun h => ?_)
    exact hcore j s h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / (2 * r)) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun j p hp => ?_⟩
  set w := min (ε / (2 * r)) (1 / 2)
  obtain ⟨y, hy, e⟩ := Periodic.exists_mem_Ico₀ (f := fun s => B j (s, w * p.2))
    (fun s => (hB j).periodic s _) Real.two_pi_pos p.1
  rw [e]
  refine hball ?_ j y (Ico_subset_Icc_self hy)
  have hw : 0 ≤ w := le_min (by positivity) (by norm_num)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hw]
  calc w * |p.2| ≤ ε / (2 * r) * r := mul_le_mul (min_le_left _ _) hp (abs_nonneg _) (by positivity)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

omit [RiemannSurface S] in
/-- A radius off `a` of one of disjoint bands is, off height zero, off `a` and the cores. -/
theorem radius_notMem {d : ℕ} {a : Fin d → Circle → S} {B : Fin d → ℝ × ℝ → S}
    {L : Fin d → Fin d → Set ℝ} (hB : ∀ j, IsBand (B j))
    (hdis : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j)
    (hrad : ∀ j, IsRadialFamily (B j) a (L j)) {μ : Fin d} {s₀ : ℝ} (hs₀ : ∀ i, s₀ ∉ L μ i)
    {v : ℝ} (hv : |v| < 1) (hv0 : v ≠ 0) :
    B μ (s₀, v) ∈ univ \ (circleSet a ∪ circleSet fun j => graphCircle (B j) 0) := by
  refine ⟨trivial, ?_⟩
  rintro (h | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hs₀ i (((hrad μ).mem_iff i (s₀, v) hv).1 hi)
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (hB j) u
    simp only at hu
    rw [hs] at hu
    obtain rfl := hdis j μ (s, 0) (s₀, v) (by simp) hv hu
    exact hv0 ((hB j).injective (s, 0) (s₀, v) (by simp) hv hu).1.symm

omit [RiemannSurface S] in
/-- **Far points on a thin radius.**  If far data of circles `a` and the cores have the points of
height `± 1 / 2` on a radius off `a` and miss the strips of height at most `w / 2`, with the parts
of the radius from height `± 3 w / 4` they have these two points too. -/
theorem exists_radius_farData {d : ℕ} {a : Fin d → Circle → S}
    {B : Fin d → ℝ × ℝ → S} {L : Fin d → Fin d → Set ℝ} (hB : ∀ j, IsBand (B j))
    (hdis : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j)
    (hrad : ∀ j, IsRadialFamily (B j) a (L j)) {μ : Fin d} {s₀ : ℝ} (hs₀ : ∀ i, s₀ ∉ L μ i)
    {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hF : HS.IsFarData a (fun j => graphCircle (B j) 0) Q K circ lo hi ch q)
    (hQ₁ : B μ (s₀, -(1 / 2)) ∈ Q) (hQ₂ : B μ (s₀, 1 / 2) ∈ Q) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1 / 2) (hK : ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → B j (p.1, w * p.2) ∉ K) :
    ∃ Q' K' : Set S, HS.IsFarData a (fun j => graphCircle (B j) 0) Q' K' circ lo hi ch q ∧
      Q ⊆ Q' ∧ B μ (s₀, w * -(3 / 4)) ∈ Q' ∧ B μ (s₀, w * (3 / 4)) ∈ Q' ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → B j (p.1, w * p.2) ∉ K' := by
  have hoff : ∀ v : ℝ, |v| < 1 → v ≠ 0 →
      B μ (s₀, v) ∈ univ \ (circleSet a ∪ circleSet fun j => graphCircle (B j) 0) :=
    fun _ hv hv0 => radius_notMem hB hdis hrad hs₀ hv hv0
  -- the radius between the far points and the two new ones
  set σ₁ : Set S := (fun v => B μ (s₀, v)) '' Icc (-(1 / 2)) (w * -(3 / 4)) with hσ₁
  set σ₂ : Set S := (fun v => B μ (s₀, v)) '' Icc (w * (3 / 4)) (1 / 2) with hσ₂
  have hrc : Continuous fun v => B μ (s₀, v) := (hB μ).contMDiff.continuous.comp (by fun_prop)
  have hsub₁ : σ₁ ⊆ univ \ (circleSet a ∪ circleSet fun j => graphCircle (B j) 0) := by
    rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
    exact hoff v (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
  have hsub₂ : σ₂ ⊆ univ \ (circleSet a ∪ circleSet fun j => graphCircle (B j) 0) := by
    rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
    exact hoff v (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
  have hF₁ := hF.extend (σ := σ₁) (x := B μ (s₀, -(1 / 2))) (y := B μ (s₀, w * -(3 / 4)))
    (isCompact_Icc.image hrc) (isPreconnected_Icc.image _ hrc.continuousOn) hsub₁
    ⟨_, left_mem_Icc.2 (by linarith), rfl⟩ hQ₁
    ⟨_, right_mem_Icc.2 (by linarith), rfl⟩
  have hF₂ := hF₁.extend (σ := σ₂) (x := B μ (s₀, 1 / 2)) (y := B μ (s₀, w * (3 / 4)))
    (isCompact_Icc.image hrc) (isPreconnected_Icc.image _ hrc.continuousOn) hsub₂
    ⟨_, right_mem_Icc.2 (by linarith), rfl⟩
    (mem_insert_of_mem _ hQ₂)
    ⟨_, left_mem_Icc.2 (by linarith), rfl⟩
  refine ⟨_, _, hF₂, (subset_insert _ _).trans (subset_insert _ _),
    mem_insert_of_mem _ (mem_insert _ _), mem_insert _ _, fun j p hp => ?_⟩
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have hmem : ∀ v : ℝ, |v| < 1 → w / 2 < |v| → B μ (s₀, v) ≠ B j (p.1, w * p.2) := by
    intro v hv hv' e
    have hwp : |w * p.2| ≤ w / 2 := by
      rw [abs_mul, abs_of_pos hw]
      nlinarith
    obtain rfl := hdis μ j (s₀, v) (p.1, w * p.2) hv (by simp only; linarith) e
    have h2 : v = w * p.2 :=
      ((hB μ).injective (s₀, v) (p.1, w * p.2) hv (by simp only; linarith) e).1
    exact hv'.not_ge (h2 ▸ hwp)
  rintro ((h | ⟨v, ⟨h1, h2⟩, e⟩) | ⟨v, ⟨h1, h2⟩, e⟩)
  · exact hK j p hp h
  · refine hmem v (abs_lt.2 ⟨by linarith, by linarith⟩) ?_ e
    rw [abs_of_neg (by linarith)]
    linarith
  · refine hmem v (abs_lt.2 ⟨by linarith, by linarith⟩) ?_ e
    rw [abs_of_pos (by linarith)]
    linarith

/-- **Far data beside a thin band.**  Circles `a` which are radii in disjoint bands `B` and the
cores have far data whose compact set misses the strips of height at most `w / 2` and whose far
points include the two points of height `± 3 w / 4` on a radius off `a`. -/
theorem exists_thin_farData [CompactSpace S] {d : ℕ} {a : Fin d → Circle → S}
    {B : Fin d → ℝ × ℝ → S} {L : Fin d → Fin d → Set ℝ} (hB : ∀ j, IsBand (B j))
    (hdis : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j)
    (hrad : ∀ j, IsRadialFamily (B j) a (L j)) (ha : CurveFamily.IsCurveFamily a)
    (hc : CurveFamily.IsCurveFamily fun j => graphCircle (B j) 0)
    (hcross : CurveFamily.Crosses a fun j => graphCircle (B j) 0) {μ : Fin d} {s₀ : ℝ}
    (hs₀ : ∀ i, s₀ ∉ L μ i) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ ∃ (Q K : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData a (fun j => graphCircle (B j) 0) Q K circ lo hi ch q ∧
      B μ (s₀, w * -(3 / 4)) ∈ Q ∧ B μ (s₀, w * (3 / 4)) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → B j (p.1, w * p.2) ∉ K := by
  have : Nonempty (Fin d) := ⟨μ⟩
  have hoff : ∀ v : ℝ, |v| < 1 → v ≠ 0 →
      B μ (s₀, v) ∈ univ \ (circleSet a ∪ circleSet fun j => graphCircle (B j) 0) :=
    fun _ hv hv0 => radius_notMem hB hdis hrad hs₀ hv hv0
  obtain ⟨Q, K, circ, lo, hi, ch, q, hEQ, hF⟩ := HS.exists_farData ha hc hcross
    (E := {B μ (s₀, -(1 / 2)), B μ (s₀, 1 / 2)}) (toFinite _)
    (insert_subset (hoff _ (by norm_num) (by norm_num))
      (singleton_subset_iff.2 (hoff _ (by norm_num) (by norm_num))))
  -- thin strips miss the compact set
  obtain ⟨w, hw, hw1, hK⟩ := exists_strips_notMem hB hF.isCompact.isClosed
    (by norm_num : (0 : ℝ) < 1 / 2)
    fun j s hs => disjoint_left.1 hF.disjoint hs (mem_iUnion.2 ⟨j, Circle.exp s, by
      exact graphCircle_zero_exp (hB j) s⟩)
  obtain ⟨Q', K', hF', -, h1, h2, hK'⟩ := exists_radius_farData hB hdis hrad hs₀ hF
    (hEQ (mem_insert _ _)) (hEQ (mem_insert_of_mem _ rfl)) hw hw1 hK
  exact ⟨w, hw, hw1, Q', K', circ, lo, hi, ch, q, hF', h1, h2, hK'⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
