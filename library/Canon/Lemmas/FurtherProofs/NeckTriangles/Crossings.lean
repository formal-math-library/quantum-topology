/-
Crossings of the limits of a sequence with a divisor.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.WindowCount

/-!
# Crossings of limits

An isolated crossing of the limit of a sequence of maps with the divisor of a point is approached by
crossings of the maps, when these are holomorphic near the limit value.  So the crossings of a limit
triangle and of the discs in windows at its vertices are no more than those of the maps.

## Main results

* `FurtherProofs.NeckTriangles.eventually_exists_mem_points_of_limit`: crossings are approached.
* `FurtherProofs.NeckTriangles.sum_ncard_le_of_vertex_windows`: the count.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- **Crossings are approached.**  Where maps converge near a point at which the limit meets the
divisor of `q` in isolation, with a value in `V`, and the maps are holomorphic at the points of
`O n` with values in `V`, they meet this divisor near the point and in `O n`. -/
theorem eventually_exists_mem_points_of_limit {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {W : Type*} [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V) {v : ℕ → ℂ → SymmetricProductSpace S d}
    {g : ℂ → SymmetricProductSpace S d} {Q : Set ℂ} {z₀ : ℂ} (hQ : Q ∈ 𝓝 z₀)
    (hg : ContinuousOn g Q)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (v n z)) (fun z => e (g z)) atTop Q) {q : S}
    (hq : q ∈ points (g z₀)) (hgV : g z₀ ∈ V) (hiso : ∀ᶠ z in 𝓝 z₀, q ∈ points (g z) → z = z₀)
    {O : ℕ → Set ℂ} {s : ℝ} (hs : 0 < s) (hO : ∀ᶠ n in atTop, closedBall z₀ s ⊆ O n)
    (hhol : ∀ n, ∀ z ∈ O n, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v n) z ∧
      (v n z ∈ V → planeDeriv (v n) z I = I • planeDeriv (v n) z 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ ρ, z ∈ O n ∧ q ∈ points (v n z) := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hQ hiso) (closedBall_mem_nhds z₀ (lt_min hρ hs)))
  have hrQ : closedBall z₀ r ⊆ Q := fun z hz => (hsub hz).1.1
  have key := Bubble.eventually_exists_mem_points (l := atTop) (f := v) (g := g) (q := fun _ => q)
    hV hr hgV hq (fun z hz h => (hsub hz).1.2 h) (hg.mono hrQ) (fun z hz => by
      rw [he.tendsto_nhds_iff]
      exact (((he.continuous.tendsto _).comp ((hg.mono hrQ) z hz)).comp
        tendsto_snd).congr_uniformity (tendstoLocallyUniformlyOn_iff_forall_tendsto.1
          (hlim.mono hrQ) z hz)) tendsto_const_nhds
    (hO.mono fun n hn z hz => hhol n z (hn (closedBall_subset_closedBall (min_le_right _ _)
      (hsub (ball_subset_closedBall hz)).2)))
  filter_upwards [key, hO] with n ⟨z, hz, hqz⟩ hn
  have hz' := (hsub (ball_subset_closedBall hz)).2
  exact ⟨z, closedBall_subset_closedBall (min_le_left _ _) hz',
    hn (closedBall_subset_closedBall (min_le_right _ _) hz'), hqz⟩

/-- **The count.**  Let windows drift apart and move to the three vertices.  Finite sets in the
windows and in the fixed part whose points are approached by points of sets of the disc with at most
`b` elements have at most `b` elements in all. -/
theorem sum_ncard_le_of_vertex_windows {m₁ m₂ m₃ : ℕ} {s₁ : ℕ → Fin m₁ → ℝ} {s₂ : ℕ → Fin m₂ → ℝ}
    {s₃ : ℕ → Fin m₃ → ℝ}
    (hd₁ : ∀ a a', a ≠ a' → Tendsto (fun k => |s₁ k a - s₁ k a'|) atTop atTop)
    (hd₂ : ∀ a a', a ≠ a' → Tendsto (fun k => |s₂ k a - s₂ k a'|) atTop atTop)
    (hd₃ : ∀ a a', a ≠ a' → Tendsto (fun k => |s₃ k a - s₃ k a'|) atTop atTop)
    (hm₁ : ∀ a, Tendsto (fun k => -1 * s₁ k a) atTop atTop)
    (hm₂ : ∀ a, Tendsto (fun k => -1 * s₂ k a) atTop atTop)
    (hm₃ : ∀ a, Tendsto (fun k => 1 * s₃ k a) atTop atTop)
    {Z : ℕ → Set ℂ} {b : ℕ} (hZ : ∀ k, (Z k).Finite ∧ (Z k).ncard ≤ b)
    {A : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂ → Set (ℝ × ℝ)} (hA : ∀ q, (A q).Finite)
    (hAΩ : ∀ q, A q ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hnear : ∀ q, ∀ z ∈ A q, ∀ r > 0, ∀ᶠ k in atTop, ∃ y ∈ closedBall z r,
      discChart (windowTurn q) (y.1 + (y.2 + windowTime (s₁ k) (s₂ k) (s₃ k) q : ℝ) * I) ∈ Z k) :
    ∑ q, (A q).ncard ≤ b := by
  classical
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hΩ
  -- small disjoint squares about the points
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, ∀ z ∈ A q, closedBall z r ⊆ Ω :=
    eventually_all.2 fun q => (eventually_all_finite (hA q)).2 fun z hz => by
      obtain ⟨r₀, hr₀, hsub⟩ := nhds_basis_closedBall.mem_iff.1
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hAΩ q hz))
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr using
        (closedBall_subset_closedBall hr.2.le).trans hsub
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, ∀ z ∈ A q, ∀ z' ∈ A q, z ≠ z' → 2 * r < dist z z' :=
    eventually_all.2 fun q => (eventually_all_finite (hA q)).2 fun z _ =>
      (eventually_all_finite (hA q)).2 fun z' _ => by
        by_cases hne : z = z'
        · exact Eventually.of_forall fun r h => absurd hne h
        · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hne))] with r hr _
          linarith [hr.2]
  obtain ⟨r, ⟨hrΩ, hsep⟩, hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hev := eventually_card_le_of_vertex_windows hd₁ hd₂ hd₃ hm₁ hm₂ hm₃ hZ
    (K := fun q => ⋃ z ∈ A q, closedBall z r)
    (fun q => (hA q).isCompact_biUnion fun z _ => isCompact_closedBall z r) fun h => by
      obtain ⟨z, hz, h0⟩ := mem_iUnion₂.1 h
      exact lt_irrefl _ (hrΩ _ z hz h0).1.1
  obtain ⟨k, hk, hne⟩ := (hev.and (eventually_all.2 fun q => (eventually_all_finite (hA q)).2
    fun z hz => hnear q z hz r hr)).exists
  choose! y hy hyZ using hne
  set I : Finset (Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ) :=
    Finset.univ.sigma fun q => (hA q).toFinset with hI
  have hmem : ∀ a ∈ I, a.2 ∈ A a.1 := fun a ha => (hA _).mem_toFinset.1 (Finset.mem_sigma.1 ha).2
  have hinj : InjOn (fun a : Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ =>
      (⟨a.1, y a.1 a.2⟩ : Σ _ : Option (Fin m₁ ⊕ Fin m₃) ⊕ Fin m₂, ℝ × ℝ)) I := by
    rintro ⟨q, z⟩ hz ⟨q', z'⟩ hz' h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨rfl, h⟩ := h
    by_contra hne
    have hzz := hsep q z (hmem _ hz) z' (hmem _ hz') fun h => hne (by rw [h])
    have ha := mem_closedBall.1 (hy q z (hmem _ hz))
    have hb := mem_closedBall.1 (hy q z' (hmem _ hz'))
    rw [← h] at hb
    linarith [dist_triangle_left z z' (y q z)]
  have hcard : ∑ q, (A q).ncard = I.card := by
    rw [hI, Finset.card_sigma]
    exact Finset.sum_congr rfl fun q _ => ncard_eq_toFinset_card _ (hA q)
  rw [hcard, ← Finset.card_image_of_injOn hinj]
  refine hk _ fun a ha => ?_
  obtain ⟨⟨q, z⟩, hz, rfl⟩ := Finset.mem_image.1 ha
  have hzA := hmem _ hz
  exact ⟨⟨mem_iUnion₂.2 ⟨z, hzA, hy q z hzA⟩, hrΩ q z hzA (hy q z hzA)⟩, hyZ q z hzA⟩

end FurtherProofs.NeckTriangles

end
