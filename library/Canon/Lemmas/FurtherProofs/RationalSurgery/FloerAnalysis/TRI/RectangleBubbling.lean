/-
The limit of rectangles without small squares.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoreLimit
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Bubbling

/-!
# Bubbling of rectangles

Holomorphic rectangles of bounded energy and of heights converging to a positive number whose
small squares do not carry uniformly little energy have a subsequence that converges off points of
concentration to a rectangle and, in windows at the four vertices, to discs, some of which join the
corners and carry the turns of given maps to the circle; at one of these limits there is a point of
concentration, and near each the rectangles meet every small open set in the region of a basepoint.
The windows at a middle vertex are those of the rectangles composed with the automorphism of the
disc that reads the vertex at `-i`.

## Main results

* `FloerAnalysis.HasSmallSquares.of_forall_eventually`: small squares in varying domains.
* `FloerAnalysis.MultiAnalyticData.exists_rectangle_bubbling`: the limit.
-/

open Bundle Complex Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- Small squares in one domain give them in domains that eventually, with a margin, lie in it. -/
theorem HasSmallSquares.of_forall_eventually {X W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : X → W} {D : ℕ → Set (ℝ × ℝ)} {D₀ : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {A : ℝ}
    (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    (hD : ∀ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z d ⊆ D n → closedBall z (d / 2) ⊆ D₀)
    (h : HasSmallSquares e (fun _ => D₀) v) : HasSmallSquares e D v := by
  intro η hη d hd
  obtain ⟨ρ₀, hρ₀, hv⟩ := h η hη (d / 2) (half_pos hd)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hD d hd)
  choose r hr hsmall using fun n => exists_forall_squareIntegral_le
    ((hA n).trans_lt ENNReal.ofReal_lt_top).ne hη
  set ρ := min ρ₀ ((Finset.range (M + 1)).inf' Finset.nonempty_range_add_one r)
  refine ⟨ρ, lt_min hρ₀ ((Finset.lt_inf'_iff _).2 fun n _ => hr n), fun n z hz s hs hzD => ?_⟩
  rcases le_total M n with hn | hn
  · exact hv n z hz s (hs.trans (min_le_left _ _)) (hM n hn z hz hzD)
  · exact hsmall n z s (hs.trans ((min_le_right _ _).trans
      (Finset.inf'_le r (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))))

/-- With a margin the times off the middle vertices vary continuously with the height. -/
theorem eventually_subset_rectangleTimes {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z d ⊆ rectangleTimes (h n) → closedBall z (d / 2) ⊆ rectangleTimes h₀ := by
  filter_upwards [hh.eventually (closedBall_mem_nhds h₀ (half_pos hd))] with n hn z hz hzD p hp
  rcases hzD (closedBall_subset_closedBall (by linarith) hp) with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  rcases lt_or_ge 0 p.1 with h3 | h3
  · exact Or.inl h3
  refine Or.inr ⟨h1, fun h4 => ?_⟩
  have hq : ((p.1, h n) : ℝ × ℝ) ∈ closedBall z d := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp ⊢
    refine ⟨hp.1.trans (by linarith), ?_⟩
    calc dist (h n) z.2 ≤ dist (h n) h₀ + dist h₀ z.2 := dist_triangle _ _ _
      _ ≤ d / 2 + d / 2 := add_le_add (mem_closedBall.1 hn) (h4 ▸ hp.2)
      _ = d := by ring
  rcases hzD hq with h5 | ⟨-, h5⟩
  · exact absurd h5 (not_lt.2 h3)
  · exact h5 rfl

/-- With a margin the times before a vertex vary continuously with the height and the shift. -/
theorem eventually_subset_vertexTimes {h δ : ℕ → ℝ} {h₀ δ₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀))
    (hh₀ : 0 < h₀) (hδ : Tendsto δ atTop (𝓝 δ₀)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z d ⊆ vertexTimes (h n) (δ n) → closedBall z (d / 2) ⊆ vertexTimes h₀ δ₀ := by
  have h1 : Real.exp (-(π * h₀)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 : 0 < |δ₀| + 2 / (1 - Real.exp (-(π * h₀))) :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos two_pos (sub_pos.2 h1))
  have hlim : Tendsto (fun n => (|δ n| + 2 / (1 - Real.exp (-(π * h n)))) * Real.exp (π * (d / 2)))
      atTop (𝓝 ((|δ₀| + 2 / (1 - Real.exp (-(π * h₀)))) * Real.exp (π * (d / 2)))) :=
    (hδ.abs.add (tendsto_const_nhds.div (tendsto_const_nhds.sub
      ((Real.continuous_exp.tendsto _).comp ((hh.const_mul π).neg)))
      (sub_pos.2 h1).ne')).mul_const _
  filter_upwards [hlim.eventually_const_lt (lt_mul_of_one_lt_right h2
    (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos (half_pos hd))))] with n hn z hz hzD p hp
  have hp2 : p.2 ≤ z.2 + d / 2 := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
    linarith [(abs_le.1 ((Real.dist_eq _ _).symm.trans_le hp.2)).2]
  have h3 := hzD (show ((z.1, z.2 + d) : ℝ × ℝ) ∈ closedBall z d by
    simp [mem_closedBall, Prod.dist_eq, abs_of_pos hd, hd.le])
  show |δ₀| + 2 / (1 - Real.exp (-(π * h₀))) < Real.exp (-(π * p.2))
  calc |δ₀| + 2 / (1 - Real.exp (-(π * h₀)))
      < (|δ n| + 2 / (1 - Real.exp (-(π * h n)))) * Real.exp (π * (d / 2)) := hn
    _ < Real.exp (-(π * (z.2 + d))) * Real.exp (π * (d / 2)) :=
        mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
    _ ≤ Real.exp (-(π * p.2)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

namespace MultiAnalyticData

open _root_.FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

variable {Δ} in
/-- The bubbled rectangle of a subsequence. -/
theorem IsBubbledRectangle.comp_subseq {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {h₀ : ℝ}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {F : Set (closedBall (0 : ℂ) 1)} (hb : Δ.IsBubbledRectangle e u h₀ U F) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : Δ.IsBubbledRectangle e (fun n => u (χ n)) h₀ U F where
  finite := hb.finite
  notMem_vertex := hb.notMem_vertex
  tendsto V hV z hz := (hb.tendsto V hV z hz).imp fun _ ht =>
    ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩
  meets z hz := (hb.meets z hz).imp fun _ h => MeetsNear.comp_tendsto Δ h hχ.tendsto_atTop

variable {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)
  {i j k l : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) (hik : i ≠ k)
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) (h n) (fun z => J (h n, z))
    (diskExtension (u n)))
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)

include hJ hij hh hh₀ hu he hA in
omit [FiniteDimensional ℝ W] in
/-- **Centres.**  Rectangles without small squares have a subsequence with a fixed amount of
energy in shrinking squares about points at a distance from the boundary of one of the three
charts of the limit height. -/
theorem exists_concentration_of_not_small_rectangle
    (hnot : ¬ HasSmallRectangleSquares e h (fun n => δ (h n)) u) :
    ∃ η > (0 : ℝ), ∃ d > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ((∀ n, closedBall (z n) d ⊆ rectangleTimes h₀ ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm 1 (diskExtension (u (σ n)))) (z n) (ρ n)) ∨
        (∀ n, closedBall (z n) d ⊆ vertexTimes h₀ 0 ∧ ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm 1 (diskExtension ((u (σ n)).comp (vertexMove 0 0)))) (z n) (ρ n)) ∨
        ∀ n, closedBall (z n) d ⊆ vertexTimes h₀ (δ h₀) ∧ ENNReal.ofReal η < squareIntegral
          (e ∘ cornerForm 1 (diskExtension
            ((u (σ n)).comp (vertexMove (h (σ n)) (δ (h (σ n))))))) (z n) (ρ n)) := by
  obtain ⟨A', hA'⟩ := exists_dirichletIntegral_rectangle_le hij hu G he hA
  have hδ : Tendsto (fun n => δ (h n)) atTop (𝓝 (δ h₀)) :=
    ((hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀)).tendsto).comp hh
  have key : ∀ {D₀ : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
      {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      (∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A') →
      (∀ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        closedBall z d ⊆ Dn n → closedBall z (d / 2) ⊆ D₀) →
      ¬ HasSmallSquares e Dn v →
      ∃ η > (0 : ℝ), ∃ d > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono σ ∧
        Tendsto ρ atTop (𝓝 0) ∧ (∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
        ∀ n, closedBall (z n) d ⊆ D₀ ∧
          ENNReal.ofReal η < squareIntegral (e ∘ v (σ n)) (z n) (ρ n) := fun hAv hsub hns => by
    obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz⟩ := exists_concentration_of_not_small
      (f := fun n => e ∘ _) hAv fun hs => hns (HasSmallSquares.of_forall_eventually hAv hsub hs)
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, fun n => (hz n).1, fun n => (hz n).2⟩
  by_cases h1 : HasSmallSquares e (fun n => rectangleTimes (h n))
      fun n => cornerForm 1 (diskExtension (u n))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ :=
      key (fun n => (hA' n).1) (fun d hd => eventually_subset_rectangleTimes hh hd) h1
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inl hc⟩
  by_cases h2 : HasSmallSquares e (fun n => vertexTimes (h n) 0)
      fun n => cornerForm 1 (diskExtension ((u n).comp (vertexMove 0 0)))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ := key (fun n => (hA' n).2 0 0)
      (fun d hd => eventually_subset_vertexTimes hh hh₀ tendsto_const_nhds hd) h2
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inr (Or.inl hc)⟩
  by_cases h3 : HasSmallSquares e (fun n => vertexTimes (h n) (δ (h n)))
      fun n => cornerForm 1 (diskExtension ((u n).comp (vertexMove (h n) (δ (h n)))))
  swap
  · obtain ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, hc⟩ := key (fun n => (hA' n).2 _ _)
      (fun d hd => eventually_subset_vertexTimes hh hh₀ hδ hd) h3
    exact ⟨η, hη, d, hd, σ, z, ρ, hσ, hρ, hz, Or.inr (Or.inr hc)⟩
  exact absurd ⟨h1, h2.congr fun n => (cornerForm_comp_vertexMove (u n) 0 0).symm,
    h3.congr fun n => (cornerForm_comp_vertexMove (u n) _ _).symm⟩ hnot

set_option maxHeartbeats 1600000 in
include hJ hij hjk hkl hil hik hP hh hh₀ hu he hA in
/-- **Bubbling.**  Rectangles of bounded energy with fixed vertices, whose small squares do not
carry uniformly little, have a subsequence with a limit rectangle, windows with chains of discs at
the four vertices and a point of concentration. -/
theorem exists_rectangle_bubbling {κ : Type*} [Finite κ]
    (g : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) {x : D.Generator i j}
    {y : D.Generator j k} {z : D.Generator k l} {v : D.Generator i l}
    (hval : ∀ n m, u n (rectangleVertex (h n) m) = ![x.1, y.1, z.1, v.1] m)
    (hnot : ¬ HasSmallRectangleSquares e h (fun n => δ (h n)) u) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j k) (z' : D.Generator k l)
      (v' : D.Generator i l)
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (F : Set (closedBall (0 : ℂ) 1))
      (L₁ : Δ.EndBreaking (range D.w) g e (P 0) 1 (-1) (fun n => u (φ n)) x x')
      (L₂ : Δ.EndBreaking (range D.w) g e (P 1) 1 (-1)
        (fun n => (u (φ n)).comp (vertexMove 0 0)) y y')
      (L₃ : Δ.EndBreaking (range D.w) g e (P 2) 1 (-1)
        (fun n => (u (φ n)).comp (vertexMove (h (φ n)) (δ (h (φ n))))) z z')
      (L₄ : Δ.EndBreaking (range D.w) g e (P 3) 1 1 (fun n => u (φ n)) v' v),
      StrictMono φ ∧
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h₀ (fun w => J (h₀, w))
        (diskExtension U) ∧
      (∀ m, U (rectangleVertex h₀ m) = ![x'.1, y'.1, z'.1, v'.1] m) ∧
      Δ.IsBubbledRectangle e (fun n => u (φ n)) h₀ U F ∧
      (F.Nonempty ∨ (∃ a, (L₁.points a).Nonempty) ∨ (∃ a, (L₂.points a).Nonempty) ∨
        (∃ a, (L₃.points a).Nonempty) ∨ ∃ a, (L₄.points a).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨η, hη, d, hd, σ₀, zc, ρ, hσ₀, hρ, hzS, hcase⟩ :=
    Δ.exists_concentration_of_not_small_rectangle hJ hij hh hh₀ hu G he hA hnot
  -- thresholds of the vertex charts near the height
  obtain ⟨t₁, ht₁, htimes₁⟩ := vertexTimes_eq_endDomain hh₀ 0
  obtain ⟨t₂, ht₂, htimes₂⟩ := vertexTimes_eq_endDomain hh₀ (δ h₀)
  have hexp : ∀ t, Real.exp (π * t) < Real.exp (π * (t + d / 4)) := fun t =>
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos)
  have hδc : ContinuousAt δ h₀ :=
    hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀)
  have hKc : ContinuousAt (fun r : ℝ => 2 / (1 - Real.exp (-(π * r)))) h₀ := by
    refine continuousAt_const.div (by fun_prop) (sub_pos.2 ?_).ne'
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  rw [abs_zero, zero_add] at ht₁
  obtain ⟨e₀, he₀, hKe⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (hKc.eventually_lt continuousAt_const (ht₁.trans_lt (hexp t₁)))
    ((hδc.abs.add hKc).eventually_lt continuousAt_const (ht₂.trans_lt (hexp t₂))))
  obtain ⟨ε₀, hε₀, hε₀e, hε₀d, hε₀h⟩ :
      ∃ ε₀ > 0, ε₀ ≤ e₀ ∧ ε₀ ≤ d / 8 ∧ ε₀ < h₀ :=
    ⟨min e₀ (min (d / 8) (h₀ / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hh₀)⟩
  have hIe : ∀ r ∈ Icc (h₀ - ε₀) (h₀ + ε₀), r ∈ closedBall h₀ e₀ := fun r hr => by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hτ₁ : ∀ r ∈ Icc (h₀ - ε₀) (h₀ + ε₀),
      2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * (t₁ + d / 4)) :=
    fun r hr => (hKe (hIe r hr)).1.le
  have hτ₂ : ∀ r ∈ Icc (h₀ - ε₀) (h₀ + ε₀),
      |δ r| + 2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * (t₂ + d / 4)) :=
    fun r hr => (hKe (hIe r hr)).2.le
  -- the centres converge
  obtain ⟨τ, hτ, htime⟩ := exists_subseq_tendsto_trichotomy fun n => (zc n).2
  obtain ⟨s, hs, θ, hθ, hspace⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    fun n => (hzS (τ n)).1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((hh.comp hσ₀.tendsto_atTop).comp
    (hτ.comp hθ).tendsto_atTop).eventually (Icc_mem_nhds (a := h₀ - ε₀) (b := h₀ + ε₀)
      (by linarith) (by linarith)))
  set idx : ℕ → ℕ := fun n => τ (θ (n + M)) with hidx
  have hidxm : StrictMono idx := (hτ.comp hθ).comp (strictMono_id.add_const M)
  set ν : ℕ → ℕ := fun n => σ₀ (idx n) with hν
  have hνm : StrictMono ν := hσ₀.comp hidxm
  have hI : ∀ n, h (ν n) ∈ Icc (h₀ - ε₀) (h₀ + ε₀) := fun n => hM _ (Nat.le_add_left M n)
  set u' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun n => u (ν n)
  set zz : ℕ → ℝ × ℝ := fun n => zc (idx n) with hzz
  have hρ' : Tendsto (fun n => ρ (idx n)) atTop (𝓝 0) := hρ.comp hidxm.tendsto_atTop
  obtain ⟨A', hA'⟩ := exists_dirichletIntegral_rectangle_le hij (fun n => hu (ν n)) G he
    fun n => hA (ν n)
  -- the core
  obtain ⟨φ, x', y', z', v', U, F, ε, q, hφ, -, hε, hεε₀, hrect, hUval, hbub, hcore, ⟨B₁, hP₁, hF₁⟩,
      ⟨B₂, hP₂, hF₂⟩⟩ :=
    Δ.exists_subseq_rectangle_limit hJ hij hjk hkl hil hik hP (hh.comp hνm.tendsto_atTop) hh₀
      (u := u') (fun n => hu (ν n)) G he (fun n => hA (ν n)) hε₀ hε₀h (μ := d / 4) (by linarith)
      hτ₁ hτ₂
  obtain ⟨B₀, hP₀, -⟩ := hcore 0
  obtain ⟨B₃, hP₃, -⟩ := hcore 2
  obtain ⟨Ct, hCt, hgood⟩ := Δ.exists_taming_rectangle_moved hJ hP G (a := h₀ - ε₀)
    (b := h₀ + ε₀) (by linarith)
  obtain ⟨A₁, -, hpath⟩ := hJ.exists_path_time (a := h₀ - ε₀) (b := h₀ + ε₀) (by linarith)
  -- how far out the ends begin
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_snd_lt
    (hP₀.finite.union (hP₁.finite.union (hP₂.finite.union hP₃.finite)))
  set R : ℝ := |A₁| + |M₁| + |t₁| + |t₂| + d + h₀ + 3 * ε₀ + 3 with hR
  obtain ⟨hRA, hRM, hRt₁, hRt₂, hRh, hR1⟩ : A₁ < R ∧ M₁ < R ∧ t₁ + d / 2 + 1 < R ∧
      t₂ + d / 2 + 1 < R ∧ h₀ + 2 * ε₀ + 1 < R ∧ 1 + ε < R := by
    have := le_abs_self A₁
    have := le_abs_self M₁
    have := le_abs_self t₁
    have := le_abs_self t₂
    have := abs_nonneg A₁
    have := abs_nonneg M₁
    have := abs_nonneg t₁
    have := abs_nonneg t₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hball : ∀ {a b : ℝ × ℝ}, b ∈ closedBall a 1 → |b.2 - a.2| ≤ 1 := fun hb =>
    (le_max_right _ _).trans (mem_closedBall.1 hb)
  have hfarB : ∀ {p : ℝ × ℝ}, R < |p.2| → p ∉ B₀ ∪ (B₁ ∪ (B₂ ∪ B₃)) := fun hp hB => by
    linarith [hM₁ _ hB]
  have hbot : ∀ {a : closedBall (0 : ℂ) 1}, (a : ℂ) = 1 * (((-1 : ℝ) : ℂ) * I) →
      (a : ℂ) = -I := fun ha => by rw [ha]; push_cast; ring
  have hv0 : ∀ {hr : ℝ} {a : closedBall (0 : ℂ) 1}, (a : ℂ) = -I → a = rectangleVertex hr 0 :=
    fun ha => Subtype.ext (by simp [rectangleVertex, endVertex, ha])
  have hv3 : ∀ {hr : ℝ} {a : closedBall (0 : ℂ) 1},
      (a : ℂ) = 1 * (((1 : ℝ) : ℂ) * I) → a = rectangleVertex hr 3 :=
    fun ha => Subtype.ext (by simp [rectangleVertex, endVertex, ha])
  -- the windows at `-i`
  obtain ⟨φ₁, L₁, hφ₁, hne₁⟩ := Δ.exists_endBreaking hij (hP 0) (he i j hij) g norm_one
    (Or.inr rfl) (R := R) (O := lowerDomain)
    (fun w _ hw p hp => Or.inr (show p.2 < 0 by linarith [(abs_le.1 (hball hp)).2]))
    (S := fun n p => J (h (ν n), discChart 1 (p.1 + p.2 * I)))
    (fun n => (hu (ν n)).isStripSolution_lower)
    (fun n p hp hpR => ((hpath _ (hI n) p hp).1 (by linarith)).1)
    hCt (fun n τ' p hp => (hgood _ (hI n) (hu _) τ' p hp).1) (fun n => (hA' n).1) hφ hP₀
    (fun p hp => ⟨⟨Or.inr (show p.2 < -ε by linarith [hp.1.out]), hp.2⟩, fun hB =>
      hfarB (p := p) (by rw [abs_of_neg (by linarith [hp.1.out])]; linarith [hp.1.out])
        (Or.inl hB)⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => by rw [hv0 (hr := h (ν n)) (hbot ha)]; exact hval _ 0)
    (fun a ha => by rw [hv0 (hr := h₀) (hbot ha)]; exact hUval 0)
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ' : StrictMono fun n => φ (φ₁ n) := hφ.comp hφ₁
  -- the windows at the middle vertices
  obtain ⟨φ₂, L₂, hφ₂, hne₂⟩ := Δ.exists_endBreaking hjk (hP 1) (he j k hjk) g norm_one
    (Or.inr rfl) (R := R) (O := endDomain (t₁ + d / 4))
    (fun w _ hw p hp => show p.2 < -(t₁ + d / 4) by linarith [(abs_le.1 (hball hp)).2])
    (u := fun n => (u' n).comp (vertexMove 0 0)) (U := U.comp (vertexMove 0 0))
    (S := fun n p => J (h (ν n), vertexChart 0 0 (p.1 + p.2 * I)))
    (fun n => ((hu (ν n)).isStripSolution_vertex_first (δ := 0) (by linarith [(hI n).1])
      (by rw [abs_zero, zero_add]; exact hτ₁ _ (hI n))).congr_strip
        ((cornerForm_comp_vertexMove _ _ _).mono inter_subset_right))
    (fun n p hp hpR => ((hpath _ (hI n) p hp).1 (by linarith)).2.1)
    hCt (fun n τ' p hp => (hgood _ (hI n) (hu _) τ' p hp).2 0 0) (fun n => (hA' n).2 0 0) hφ'
    (hP₁.comp_subseq hφ₁ le_rfl)
    (fun p hp => ⟨⟨show p.2 < -(t₁ + d / 4 + d / 4) by linarith [hp.1.out], hp.2⟩, fun hB =>
      hfarB (p := p) (by rw [abs_of_neg (by linarith [hp.1.out])]; linarith [hp.1.out])
        (Or.inr (Or.inl hB))⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => by
      rw [ContinuousMap.comp_apply, vertexMove_bottom 0 0 (hbot ha)]
      exact hval (ν n) 1)
    (fun a ha => by
      rw [ContinuousMap.comp_apply, vertexMove_bottom 0 0 (hbot ha)]
      exact hUval 1)
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ'' : StrictMono fun n => φ (φ₁ (φ₂ n)) := hφ'.comp hφ₂
  obtain ⟨φ₃, L₃, hφ₃, hne₃⟩ := Δ.exists_endBreaking hkl (hP 2) (he k l hkl) g norm_one
    (Or.inr rfl) (R := R) (O := endDomain (t₂ + d / 4))
    (fun w _ hw p hp => show p.2 < -(t₂ + d / 4) by linarith [(abs_le.1 (hball hp)).2])
    (u := fun n => (u' n).comp (vertexMove (h (ν n)) (δ (h (ν n)))))
    (U := U.comp (vertexMove h₀ (δ h₀)))
    (S := fun n p => J (h (ν n), vertexChart (h (ν n)) (δ (h (ν n))) (p.1 + p.2 * I)))
    (fun n => ((hu (ν n)).isStripSolution_vertex_second (by linarith [(hI n).1])
      (hτ₂ _ (hI n))).congr_strip ((cornerForm_comp_vertexMove _ _ _).mono inter_subset_right))
    (fun n p hp hpR => ((hpath _ (hI n) p hp).1 (by linarith)).2.2)
    hCt (fun n τ' p hp => (hgood _ (hI n) (hu _) τ' p hp).2 _ _) (fun n => (hA' n).2 _ _) hφ''
    (hP₂.comp_subseq (hφ₁.comp hφ₂) le_rfl)
    (fun p hp => ⟨⟨show p.2 < -(t₂ + d / 4 + d / 4) by linarith [hp.1.out], hp.2⟩, fun hB =>
      hfarB (p := p) (by rw [abs_of_neg (by linarith [hp.1.out])]; linarith [hp.1.out])
        (Or.inr (Or.inr (Or.inl hB)))⟩)
    (x := z) (x' := z') (x₀ := z) (x₁ := z')
    (fun n a ha => by
      rw [ContinuousMap.comp_apply, vertexMove_bottom _ _ (hbot ha)]
      exact hval (ν n) 2)
    (fun a ha => by
      rw [ContinuousMap.comp_apply, vertexMove_bottom _ _ (hbot ha)]
      exact hUval 2)
    (Or.inr ⟨rfl, rfl, rfl⟩) zz hρ' hη
  have hφ₃' : StrictMono fun n => φ (φ₁ (φ₂ (φ₃ n))) := hφ''.comp hφ₃
  -- the windows at `i`
  obtain ⟨φ₄, L₄, hφ₄, hne₄⟩ := Δ.exists_endBreaking hil (hP 3) (he i l hil) g norm_one
    (Or.inl rfl) (R := R) (O := aboveDomain (h₀ + ε₀))
    (fun w _ hw p hp => Or.inr (show h₀ + ε₀ < p.2 by linarith [(abs_le.1 (hball hp)).1]))
    (S := fun n p => J (h (ν n), discChart 1 (p.1 + p.2 * I)))
    (fun n => (hu (ν n)).isStripSolution_above (hI n).2)
    (fun n p hp hpR => (hpath _ (hI n) p hp).2 (by linarith))
    hCt (fun n τ' p hp => (hgood _ (hI n) (hu _) τ' p hp).1) (fun n => (hA' n).1) hφ₃'
    (hP₃.comp_subseq ((hφ₁.comp hφ₂).comp hφ₃) le_rfl)
    (fun p hp => ⟨⟨Or.inr (show h₀ + 2 * ε < p.2 by linarith [hp.1.out]), hp.2⟩, fun hB =>
      hfarB (p := p) (by rw [abs_of_pos (by linarith [hp.1.out])]; linarith [hp.1.out])
        (Or.inr (Or.inr (Or.inr hB)))⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => by rw [hv3 (hr := h (ν n)) ha]; exact hval _ 3)
    (fun a ha => by rw [hv3 (hr := h₀) ha]; exact hUval 3)
    (Or.inl ⟨rfl, rfl, rfl⟩) zz hρ' hη
  set Φ : ℕ → ℕ := fun n => φ (φ₁ (φ₂ (φ₃ (φ₄ n)))) with hΦ
  have hΦm : StrictMono Φ := hφ₃'.comp hφ₄
  refine ⟨fun n => ν (Φ n), x', y', z', v', U, F,
    ((L₁.compSubseq hφ₂).compSubseq hφ₃).compSubseq hφ₄,
    (L₂.compSubseq hφ₃).compSubseq hφ₄, L₃.compSubseq hφ₄, L₄, hνm.comp hΦm, hrect, hUval,
    hbub.comp_subseq ((hφ₁.comp hφ₂).comp (hφ₃.comp hφ₄)), ?_⟩
  -- where the energy stays
  have hzlim : ∀ {a : ℝ}, Tendsto (fun n => (zc (τ n)).2) atTop (𝓝 a) →
      Tendsto zz atTop (𝓝 (s, a)) := fun ha =>
    (hspace.prodMk_nhds (ha.comp hθ.tendsto_atTop)).comp (tendsto_add_atTop_nat M)
  have htime' : ∀ {l' : Filter ℝ}, Tendsto (fun n => (zc (τ n)).2) atTop l' → ∀ {ψ : ℕ → ℕ},
      StrictMono ψ → Tendsto (fun n => (zz (ψ n)).2) atTop l' := fun ha ψ hψ =>
    (ha.comp (hθ.tendsto_atTop.comp (tendsto_add_atTop_nat M))).comp hψ.tendsto_atTop
  have hup : ∀ {t : ℝ} {a : ℝ}, Tendsto (fun n => (zc (τ n)).2) atTop (𝓝 a) →
      (∀ n, closedBall (zc n) d ⊆ endDomain t) → a < -(t + d / 4 + d / 4) := fun {t a} ha hsub => by
    have hle : a ≤ -t - d := le_of_tendsto ha (Eventually.of_forall fun n => by
      have : (zc (τ n)).2 + d < -t := hsub (τ n)
        (show (((zc (τ n)).1, (zc (τ n)).2 + d) : ℝ × ℝ) ∈ closedBall (zc (τ n)) d by
          simp [mem_closedBall, Prod.dist_eq, abs_of_pos hd, hd.le])
      linarith)
    linarith
  have hnotTop : ∀ {t : ℝ}, Tendsto (fun n => (zc (τ n)).2) atTop atTop →
      (∀ n, closedBall (zc n) d ⊆ endDomain t) → False := fun {t} ha hsub => by
    obtain ⟨n, hn⟩ := (ha.eventually_gt_atTop (-t)).exists
    have : (zc (τ n)).2 < -t := hsub (τ n) (mem_closedBall_self hd.le)
    linarith
  rcases hcase with hc | hc | hc
  · rcases htime with ha | ha | ⟨a, ha⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (hne₄ ⟨?_, fun n => ⟨hzS _, (hc _).2⟩⟩))))
      simpa [one_mul] using htime' ha hφ₃'
    · refine Or.inr (Or.inl (EndBreaking.exists_nonempty_points hφ₄
        (EndBreaking.exists_nonempty_points hφ₃ (EndBreaking.exists_nonempty_points hφ₂
          (hne₁ ⟨?_, fun n => ⟨hzS _, (hc _).2⟩⟩)))))
      simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (htime' ha hφ)
    · have hlim : Tendsto (fun n => zz (φ n)) atTop (𝓝 (s, a)) :=
        (hzlim ha).comp hφ.tendsto_atTop
      have hp : ((s, a) : ℝ × ℝ) ∈ S := ⟨hs, mem_univ _⟩
      have hsub : closedBall ((s, a) : ℝ × ℝ) (d / 2) ⊆ rectangleTimes h₀ := fun p hp => by
        obtain ⟨n, hn⟩ := (hlim.eventually (closedBall_mem_nhds _ (half_pos hd))).exists
        refine (hc (idx (φ n))).1 (mem_closedBall.2 ?_)
        linarith [dist_triangle p ((s, a) : ℝ × ℝ) (zz (φ n)), mem_closedBall.1 hp,
          mem_closedBall'.1 hn]
      obtain ⟨m, hm⟩ : ∃ m, ((s, a) : ℝ × ℝ) ∈ coreRegion h₀ ε m := by
        rcases mem_coreRegion_or_near h₀ ε hp with h1 | h1 | h1
        · exact h1
        · have := hsub (mem_closedBall'.2 (h1.trans (show 2 * ε ≤ d / 2 by linarith)))
          simp [rectangleTimes] at this
        · have := hsub (mem_closedBall'.2 (h1.trans (show 2 * ε ≤ d / 2 by linarith)))
          simp [rectangleTimes] at this
      obtain ⟨B, hB, hBF⟩ := hcore m
      exact Or.inl (hBF ⟨_, hB.mem_of_eventually ⟨hm, hp⟩ hη fun r hr =>
        eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ.tendsto_atTop) hlim
          (fun n => (hc _).2) hr⟩)
  · rcases htime with ha | ha | ⟨a, ha⟩
    · exact (hnotTop ha fun n => (hc n).1.trans htimes₁.le).elim
    · refine Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points hφ₄
        (EndBreaking.exists_nonempty_points hφ₃ (hne₂ ⟨?_, fun n => ⟨hzS _, (hc _).2⟩⟩)))))
      simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (htime' ha hφ')
    · exact Or.inl (hF₁ ⟨_, hP₁.mem_of_eventually
        (z := (s, a)) ⟨hup ha fun n => (hc n).1.trans htimes₁.le, hs, mem_univ _⟩ hη fun r hr =>
        eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ.tendsto_atTop)
          ((hzlim ha).comp hφ.tendsto_atTop) (fun n => (hc _).2) hr⟩)
  · rcases htime with ha | ha | ⟨a, ha⟩
    · exact (hnotTop ha fun n => (hc n).1.trans htimes₂.le).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points hφ₄
        (hne₃ ⟨?_, fun n => ⟨hzS _, (hc _).2⟩⟩)))))
      simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (htime' ha hφ'')
    · exact Or.inl (hF₂ ⟨_, hP₂.mem_of_eventually
        (z := (s, a)) ⟨hup ha fun n => (hc n).1.trans htimes₂.le, hs, mem_univ _⟩ hη fun r hr =>
        eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ.tendsto_atTop)
          ((hzlim ha).comp hφ.tendsto_atTop) (fun n => (hc _).2) hr⟩)

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
