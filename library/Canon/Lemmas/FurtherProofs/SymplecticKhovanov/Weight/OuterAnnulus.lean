/-
Strips near two points of the edges, uniformly in the structures and in the radii.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterEnergy

/-!
# Strips near two points, uniformly

Let maps of the strip solve Floer's equation off small squares about the points `0` and `1` of the
edges, for structures near a given one.  Outside the squares they are near a disc of that structure.
So on half annuli about the two points they are short and near a value of the disc, with one size of
the squares for all structures near the given one.

## Main results

* `SeidelSmith.IsConfinedPair.exists_forall_annulus`: the values on the half annuli.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ}

/-- **Near the two points the strips are near a disc**, for all structures near `J` and squares of
one size. -/
theorem IsConfinedPair.exists_forall_annulus [FiniteDimensional ℝ W]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K) {deg : X → ℤ} (hdeg : ∀ x y u,
      IsDiscBetween Tα Tβ J x y u → (∃ z z', u z ≠ u z') → deg y < deg x)
    {Q : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} [FirstCountableTopology Q]
    (hQ : ∀ J' ∈ Q, IsTamedPath Tα Tβ J') (hJ : J ∈ Q) {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {C : Set (T × X)} (hC : IsClosed C) (t : T)
    {D : Set ((ℝ × ℝ) × X)} (hD : IsClosed D) (N : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ r > 0, ∀ᶠ a : T × Q in 𝓝 (t, ⟨J, hJ⟩), ∀ v x y s,
      IsStripSolution Tβ Tα (fun z => a.2.1 z.1) (outerPart r) v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, v z ∈ K ∧ (z, v z) ∈ D) →
      x ∈ Tα ∩ Tβ → y ∈ Tα ∩ Tβ → deg x - deg y ≤ N →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε) →
      (a.1, v (1 / 2, s)) ∈ C →
      ∃ p q u, IsDiscBetween Tα Tβ J p q u ∧
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, (z, stripForm u z) ∈ D) ∧
        (deg p - deg q ≤ N ∧ (∃ s', (t, stripForm u (1 / 2, s')) ∈ C) ∨ ∃ p' q' u',
          IsDiscBetween Tα Tβ J p' q' u' ∧ deg p - deg q + (deg p' - deg q') ≤ N ∧
            (t, stripForm u' (1 / 2, 0)) ∈ C) ∧
        ∀ b ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ρ / 2 ≤ dist z b → dist z b ≤ ρ → dist (e (v z)) (e (stripForm u b)) ≤ ε ∧
            ρ * ‖fderivWithin ℝ (fun z => e (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ ε := by
  obtain ⟨ρ₀, hρ₀, key⟩ := h.exists_annulus_of_tendsto hdeg hC hD N hε
  refine ⟨min ρ₀ (1 / 2), by positivity, fun ρ hρ => ?_⟩
  have hρ' : ρ ≤ 1 / 2 := hρ.2.trans (min_le_right _ _)
  by_contra hbad
  simp only [not_exists, not_and] at hbad
  -- solutions that are not near a disc, off smaller and smaller squares
  obtain ⟨U, hU⟩ := (𝓝 (t, (⟨J, hJ⟩ : Q))).exists_antitone_basis
  set r : ℕ → ℝ := fun n => ρ / 8 * (1 / ((n : ℝ) + 1)) with hrdef
  have hr (n : ℕ) : 0 < r n := mul_pos (by linarith [hρ.1]) (by positivity)
  have hr' (n : ℕ) : r n ≤ ρ / 8 := mul_le_of_le_one_right (by linarith [hρ.1])
    ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  choose a ha haU using fun n =>
    ((not_eventually.1 (hbad _ (hr n))).and_eventually (hU.mem n)).exists
  simp only [not_forall, exists_prop] at ha
  choose v x y s hv hvK hx hy hN hbot htop hs hne using ha
  have hlim := hU.tendsto haU
  have hlimJ := (continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  obtain ⟨A, hA⟩ := h.exists_isStripIn_outer (fun n => hQ _ (a n).2.2) hlimJ
  obtain ⟨M, hM⟩ := eventually_atTop.1 hA
  choose v' hvv' hv' using fun n => hM (n + M) (Nat.le_add_left M n) _ (hr _) _ (hv _)
    fun z hz => (hvK _ z hz).1
  have hmem {n : ℕ} {z : ℝ × ℝ} (h0 : ρ / 4 < dist z (0, 0)) (h1 : ρ / 4 < dist z (1, 0)) :
      z ∈ outerPart (2 * r (n + M)) := by
    have := hr' (n + M)
    rintro (h | h)
    · linarith [mem_closedBall.1 h]
    · linarith [mem_closedBall.1 h]
  have hdist (z : ℝ × ℝ) (b : ℝ) : |z.2| ≤ dist z (b, 0) := by
    rw [Prod.dist_eq, Real.dist_0_eq_abs]
    exact le_max_right _ _
  have hfar {n : ℕ} {z : ℝ × ℝ} (h : 1 ≤ |z.2|) : v' n z = v (n + M) z :=
    hvv' n (hmem (by linarith [hdist z 0]) (by linarith [hdist z 1]))
  have hM' : Tendsto (fun n => n + M) atTop atTop := tendsto_add_atTop_nat M
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [hrdef] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ρ / 8)
  obtain ⟨n, p, q, u, hu, huD, hdot, hann⟩ := key ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩
    (fun n => hQ _ (a (n + M)).2.2) (hlimJ.comp hM') (by simpa using (hr0.comp hM').const_mul 2)
      (((continuous_fst.tendsto _).comp hlim).comp hM') hv' (fun n z hz hz' => by
        rw [hvv' n hz']
        exact (hvK _ z ⟨hz, fun h => hz' (h.imp (fun h => closedBall_subset_closedBall
          (by linarith [hr (n + M)]) h) fun h => closedBall_subset_closedBall
            (by linarith [hr (n + M)]) h)⟩).2)
      (fun n => hx (n + M)) (fun n => hy (n + M)) (fun n => hN (n + M)) (fun n ε hε => by
        obtain ⟨R, hR⟩ := hbot (n + M) ε hε
        refine ⟨max R 1, fun z hz => ?_⟩
        have h1 : z.2 ≤ -max R 1 := hz.2
        rw [hfar (le_abs.2 (.inr (by linarith [le_max_right R 1])))]
        exact hR z ⟨hz.1, h1.trans (neg_le_neg (le_max_left R 1))⟩) (fun n ε hε => by
        obtain ⟨R, hR⟩ := htop (n + M) ε hε
        refine ⟨max R 1, fun z hz => ?_⟩
        have h1 : max R 1 ≤ z.2 := hz.2
        rw [hfar (le_abs.2 (.inl (by linarith [le_max_right R 1])))]
        exact hR z ⟨hz.1, (le_max_left R 1).trans h1⟩) (s := fun n => s (n + M)) fun n => by
        have h1 (b : ℝ) : |1 / 2 - b| ≤ dist (1 / 2, s (n + M)) (b, (0 : ℝ)) := by
          rw [Prod.dist_eq, Real.dist_eq]
          exact le_max_left _ _
        have h2 := h1 0
        have h3 := h1 1
        rw [hvv' n (hmem (by norm_num at h2; linarith) (by norm_num at h3; linarith))]
        exact hs (n + M)
  refine hne (n + M) ⟨p, q, u, hu, huD, hdot, fun b hb z hz h1 h2 => ?_⟩
  have h3 : dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by simp [Prod.dist_eq]
  have hzO : z ∈ outerPart (2 * r (n + M)) := by
    have h4 := dist_triangle_left ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) z
    have h5 := hρ.1
    rcases hb with rfl | rfl <;> exact hmem (by linarith) (by linarith)
  have h4 := hann b hb z hz h1 h2
  have h5 : (fun z => e (v' n z)) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] z] fun z => e (v (n + M) z) :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset ((isOpen_outerPart _).mem_nhds hzO)
      fun z hz => congrArg e (hvv' n hz))
  rwa [hvv' n hzO, h5.fderivWithin_eq (congrArg e (hvv' n hzO))] at h4

end SeidelSmith
