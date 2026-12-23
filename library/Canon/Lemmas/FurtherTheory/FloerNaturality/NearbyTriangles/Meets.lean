/-
Concentration of solutions for nearby complex structures meets the divisors of a basepoint.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Meets
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.SmallSquares

/-!
# Concentration near a parameter

Let solutions for a pair of tori be tamed on surfaces `T (τ n)` that tend to the fixed one.  Near a
point at which their Dirichlet integral concentrates, the solutions, followed by the comparison
maps, meet along a subsequence every nonempty open set in the region of one of the basepoints.  For
one surface this is `FloerAnalysis.MultiAnalyticData.exists_subseq_meetsNear_of_concentration`.

## Main results

* `FurtherTheory.FloerNaturality.exists_subseq_meetsNear_comparison`: the region.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)
  {a b : Fin N} (hne : a ≠ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, E) ∞ e) {τ : ℕ → P} (hτ : Tendsto τ atTop (𝓝 a₀))
  {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {O : ℕ → Set (ℝ × ℝ)}
  {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
    (v n)) {C : ℝ} (hC : 0 < C)
  (hgood : ∀ᶠ n in atTop, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    IsTamedAt (g' (τ n)) C (fun w => Φ (τ n) (v n w)) z ∧
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points (Φ (τ n) (v n w))).Nodup)
  {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
  (hwin : ∀ᶠ n in atTop, closedBall z δ₀ ⊆ O n) {q : ℝ} (hq : 0 < q)
  (hconc : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (e ∘ v n) z r)

include hF hWV hne he hτ hv hC hgood hz hδ₀ hwin hq hconc

/-- Near a point of concentration the divisors eventually meet one of any choice of open sets in
the regions of the basepoints. -/
theorem eventually_exists_meets_comparison {Q : Fin D.k → Set D.Surface} (hQo : ∀ m, IsOpen (Q m))
    (hQ : ∀ m, (connectedComponentIn (⋃ c, familySet D.curve c)ᶜ (D.w m) ∩ Q m).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ m, ∃ y ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ p ∈ Q m, p ∈ SymmetricProductSpace.points (comparisonMap h Φ (τ n) (v n y)) := by
  set δ' := min δ δ₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδ₀
  have hwN : ∀ i : Fin (D.pair a b hne).k, (connectedComponentIn
      ((⋃ k, range ((D.pair a b hne).lower k)) ∪ ⋃ k, range ((D.pair a b hne).upper k))ᶜ
        ((D.pair a b hne).w i) ∩ ⋃ m, Q m).Nonempty := fun i => by
    refine (hQ i).mono (inter_subset_inter (connectedComponentIn_mono _
      (compl_subset_compl.2 ?_)) (subset_iUnion Q i))
    rintro p (hp | hp) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    · exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩
    · exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨k, hk⟩⟩
  obtain ⟨O', lamA, lamB, C₂, hC₂, hlA, hlB, hbA, hbB, htA, htB, hNO⟩ :=
    (Δ.pairData a b hne).exists_primitives (isOpen_iUnion hQo) hwN
  have hdis : ∀ i, Disjoint (torus (range ∘ D.curve i)) W := fun i =>
    (((Δ.disjoint_closure i).mono_left subset_closure).mono_left hWV).symm
  obtain ⟨r, hr, hmain⟩ := exists_eventually_small_squares hF Δ.data_conditions.2.2.2
    (a := range ∘ D.curve a) (b := range ∘ D.curve b) (hdis a) (hdis b)
    (fun k => ((D.pair a b hne).isClosed_circles k).1)
    (fun k => ((D.pair a b hne).isClosed_circles k).2) (D.pair a b hne).lower_disjoint
    (D.pair a b hne).upper_disjoint hlA hlB hC₂ hbA hbB htA htB he hC (half_pos hq)
    (half_pos hδ'0)
  filter_upwards [hwin, hconc r hr, hτ.eventually hmain, hgood] with n hn hn' hsq hn''
  by_contra hno
  push Not at hno
  have hsub : ball z δ' ⊆ O n := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (min_le_right _ _))).trans hn
  have h := hsq isOpen_ball ((hv n).contMDiffOn.mono (inter_subset_inter_left _ hsub))
    (fun w hw p hp => hNO p fun hpQ => (mem_iUnion.1 hpQ).elim fun m hm =>
      hno m w ⟨closedBall_subset_closedBall (min_le_left _ _)
        (ball_subset_closedBall hw.1), hw.2⟩ p hm hp)
    (fun t ht => (hv n).edge_zero t (hsub ht)) (fun t ht => (hv n).edge_one t (hsub ht))
    (fun w hw => hn'' w hw.2) z hz (closedBall_subset_ball (half_lt_self hδ'0)) r le_rfl
  exact absurd (hn'.trans h) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hq).2 (half_lt_self hq)))

/-- **Concentration meets the region of a basepoint.**  Along a subsequence the solutions, followed
by the comparison maps, meet near a point of concentration every nonempty open set in the region of
one basepoint. -/
theorem exists_subseq_meetsNear_comparison :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ m, Δ.MeetsNear (D.w m)
      (fun n y => comparisonMap h Φ (τ (σ n)) (v (σ n) y)) z := by
  obtain ⟨σ, hσ, m, hm⟩ := exists_subseq_eventually_of_forall
    (π := fun m => {Q : Set D.Surface // IsOpen Q ∧
      (connectedComponentIn (⋃ c, familySet D.curve c)ᶜ (D.w m) ∩ Q).Nonempty} ×
      {δ : ℝ // 0 < δ})
    (Q := fun m p n => ∃ y ∈ closedBall z p.2.1 ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      ∃ x ∈ p.1.1, x ∈ SymmetricProductSpace.points (comparisonMap h Φ (τ n) (v n y))) fun f => by
    obtain ⟨δ, hδf, hδ⟩ := ((eventually_all.2 fun m =>
      Iio_mem_nhds (f m).2.2).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    refine (eventually_exists_meets_comparison hF hWV hne he hτ hv hC hgood hz hδ₀ hwin hq hconc
      (fun m => (f m).1.2.1) (fun m => (f m).1.2.2) hδ).mono fun n ⟨m, y, hy, h⟩ =>
        ⟨m, y, ⟨closedBall_subset_closedBall (hδf m).le hy.1, hy.2⟩, h⟩
  exact ⟨σ, hσ, m, fun Q hQo hQ δ hδ => hm (⟨Q, hQo, hQ⟩, ⟨δ, hδ⟩)⟩

end FurtherTheory.FloerNaturality
