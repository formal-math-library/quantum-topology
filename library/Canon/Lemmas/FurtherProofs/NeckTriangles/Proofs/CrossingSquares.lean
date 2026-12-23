/-
Small balls about the crossings of a map with the divisor of a point.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.InnerRegion

/-!
# Balls about crossings

Let a map of a metric space, such as the closed disc or the strip, into a symmetric product meet the
divisor of the centre of a coordinate at finitely many interior times, at tuples with a region.
Then small balls about these times are apart, avoid a given finite set but at their centres and are
mapped into the regions, and off the balls of half the size the points of the map are outside some
radius.

## Main results

* `FurtherProofs.NeckTriangles.isOpen_setOf_forall_lt`: tuples outside a radius.
* `FurtherProofs.NeckTriangles.exists_crossing_balls`: the balls.
* `FurtherProofs.NeckTriangles.exists_crossing_squares`: the squares of the strip.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}
  {c₀ : BoundaryCoordinates X 1}

/-- The tuples whose points are outside the closed disc of radius `r` form an open set. -/
theorem isOpen_setOf_forall_lt (hc₀ : (c₀.coord 0).target = ball 0 4) {r : ℝ} (hr : r < 4) :
    IsOpen {v : SymmetricProductSpace X d |
      ∀ a ∈ points v, a ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 a‖} := by
  have hK : IsClosed ((c₀.coord 0).symm '' closedBall 0 r) :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn ((c₀.coord 0).continuousOn_symm.mono
      (hc₀ ▸ closedBall_subset_ball hr))).isClosed
  have h : {v : SymmetricProductSpace X d |
      ∀ a ∈ points v, a ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 a‖} =
      {v | ∀ a ∈ points v, a ∈ ((c₀.coord 0).symm '' closedBall 0 r)ᶜ} := by
    ext v
    refine forall₂_congr fun a _ => ⟨fun h => ?_, fun h ha => ?_⟩
    · rintro ⟨ζ, hζ, rfl⟩
      have hζt : ζ ∈ (c₀.coord 0).target := hc₀ ▸ closedBall_subset_ball hr hζ
      have := h ((c₀.coord 0).map_target hζt)
      rw [(c₀.coord 0).right_inv hζt] at this
      exact this.not_ge (mem_closedBall_zero_iff.1 hζ)
    · exact not_le.1 fun hle => h ⟨_, mem_closedBall_zero_iff.2 hle, (c₀.coord 0).left_inv ha⟩
  rw [h]
  exact SymmetricProductSpace.isOpen_setOf_forall_mem hK.isOpen_compl

/-- **The balls.**  About the times of the open part `Ω` at which a map meets the divisor of the
centre there are small balls, free of the points of a finite set but at their centres, in given
neighbourhoods and mapped into the regions of the crossing tuples, and a radius outside of which the
points of the map are off the balls of half the size. -/
theorem exists_crossing_balls (hc₀ : (c₀.coord 0).target = ball 0 4)
    {O : Set (SymmetricProductSpace X d)} {α : Type*} [MetricSpace α]
    {w : α → SymmetricProductSpace X d} {A Ω : Set α} (hw : ContinuousOn w A) (hΩ : IsOpen Ω)
    (hΩA : Ω ⊆ A) {C : Finset α} (hCΩ : ∀ a ∈ C, a ∈ Ω)
    (hCR : ∀ a ∈ C, ∃ W L, w a ∈ W ∧ IsCrossingRegion c₀ O W L)
    (hfree : ∀ z ∈ A, c₀.point 0 ∈ points (w z) → z ∈ C) {Q₀ : Set α} (hQ₀ : IsCompact Q₀)
    (hQA : Q₀ ⊆ A) (hR : ∀ z ∈ A \ Q₀, ∀ b ∈ points (w z),
      b ∈ (c₀.coord 0).source → 3 < ‖c₀.coord 0 b‖)
    {B : Set α} (hB : B.Finite) {G : α → Set α} (hG : ∀ a ∈ C, G a ∈ 𝓝 a) :
    ∃ ρ r : ℝ, 0 < ρ ∧ 0 < r ∧ r ≤ 1 / 4 ∧
      (∀ a ∈ C, closedBall a (2 * ρ) ⊆ Ω ∩ G a ∧
        (∀ z ∈ sphere a ρ, z ∉ B ∧ ∀ b ∈ C, ρ / 2 ≤ dist z b) ∧
        ∃ W L, (∀ z ∈ closedBall a (2 * ρ), w z ∈ W) ∧ IsCrossingRegion c₀ O W L) ∧
      ∀ z ∈ A, (∀ a ∈ C, ρ / 2 ≤ dist z a) →
        ∀ b ∈ points (w z), b ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 b‖ := by
  classical
  set p := c₀.point 0 with hp
  choose! W L hWm hWL using hCR
  -- a small radius of the balls
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ C,
      closedBall a (2 * ρ) ⊆ Ω ∩ G a ∧ (∀ z ∈ closedBall a (2 * ρ), w z ∈ W a) ∧
      closedBall a (2 * ρ) ∩ B ⊆ {a} ∧ ∀ b ∈ C, b ≠ a → 4 * ρ < dist a b := by
    have key : ∀ a ∈ C, ∀ᶠ ρ : ℝ in 𝓝 0,
        closedBall a (2 * ρ) ⊆ Ω ∩ G a ∧ (∀ z ∈ closedBall a (2 * ρ), w z ∈ W a) ∧
        closedBall a (2 * ρ) ∩ B ⊆ {a} ∧ ∀ b ∈ C, b ≠ a → 4 * ρ < dist a b := by
      intro a ha
      have hΩa := hΩ.mem_nhds (hCΩ a ha)
      have hnbhd : Ω ∩ G a ∩ w ⁻¹' W a ∩ (B \ {a})ᶜ ∈ 𝓝 a :=
        inter_mem (inter_mem (inter_mem hΩa (hG a ha)) ((hw.continuousAt
          (mem_of_superset hΩa hΩA)).preimage_mem_nhds ((hWL a ha).isOpen.mem_nhds (hWm a ha))))
          ((hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
      obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnbhd
      have hlt : ∀ {f : ℝ}, 0 < f → ∀ {m : ℝ}, ∀ᶠ ρ : ℝ in 𝓝 0, m * ρ < f := fun hf m =>
        ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const hf
      have hsep : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ b ∈ C, b ≠ a → 4 * ρ < dist a b :=
        (Finset.eventually_all C).2 fun b _ => eventually_imp_distrib_left.2 fun hba =>
          hlt (dist_pos.2 (Ne.symm hba))
      exact (((hlt hs (m := 2)).mono fun ρ h =>
        (closedBall_subset_closedBall h.le).trans hsub).and hsep).mono fun ρ ⟨h, h'⟩ =>
          ⟨fun z hz => (h hz).1.1, fun z hz => (h hz).1.2,
            fun z hz => by_contra fun hza => (h hz.1).2 ⟨hz.2, hza⟩, h'⟩
    obtain ⟨ρ, hρ, h⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioi (0 : ℝ)).and
      (eventually_nhdsWithin_of_eventually_nhds ((Finset.eventually_all C).2 key))).exists
    exact ⟨ρ, hρ, h⟩
  -- the radius
  set U₀ : ℝ → Set (SymmetricProductSpace X d) := fun r =>
    {v | ∀ b ∈ points v, b ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 b‖} with hU
  set Q : Set α := Q₀ \ ⋃ a ∈ C, ball a (ρ / 2) with hQ
  have hQc : IsCompact Q := hQ₀.diff (isOpen_biUnion fun a _ => isOpen_ball)
  have hQT : Q ⊆ A := fun z hz => hQA hz.1
  have hpQ : ∀ z ∈ Q, ∀ b ∈ points (w z), b ≠ p := by
    rintro z hz b hb rfl
    exact hz.2 (mem_iUnion₂.2 ⟨z, hfree z (hQT hz) hb, mem_ball_self (by linarith)⟩)
  obtain ⟨r, hr, hr4, hrQ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ z ∈ Q, w z ∈ U₀ r := by
    have hmem : ∀ z ∈ Q, ∃ m : ℕ, w z ∈ U₀ (1 / (m + 4)) := fun z hz => by
      have hev : ∀ᶠ m : ℕ in atTop, ∀ b ∈ (points (w z)).toFinset,
          b ∈ (c₀.coord 0).source → 1 / ((m : ℝ) + 4) < ‖c₀.coord 0 b‖ := by
        refine (Finset.eventually_all _).2 fun b hb => eventually_imp_distrib_left.2 fun hbs => ?_
        have hpos : 0 < ‖c₀.coord 0 b‖ := norm_pos_iff.2 fun h0 =>
          hpQ z hz b (Multiset.mem_toFinset.1 hb) ((c₀.coord 0).injOn hbs (c₀.point_mem 0)
            (h0.trans (c₀.coord_point 0).symm))
        exact (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
          tendsto_natCast_atTop_atTop)).eventually_lt_const hpos
      obtain ⟨m, hm⟩ := hev.exists
      exact ⟨m, fun b hb => hm b (Multiset.mem_toFinset.2 hb)⟩
    obtain ⟨s, hs⟩ := (hQc.image_of_continuousOn (hw.mono hQT)).elim_finite_subcover
      (fun m : ℕ => U₀ (1 / (m + 4))) (fun m => isOpen_setOf_forall_lt hc₀ (by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]))
      (image_subset_iff.2 fun z hz => mem_iUnion.2 (hmem z hz))
    refine ⟨1 / ((s.sup id : ℕ) + 4), by positivity, ?_, fun z hz => ?_⟩
    · gcongr
      linarith [((s.sup id).cast_nonneg : (0 : ℝ) ≤ (s.sup id : ℕ))]
    · obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 (hs (mem_image_of_mem w hz))
      exact fun b hb hbs => lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by gcongr; exact Finset.le_sup (f := id) hm)) (hwm b hb hbs)
  refine ⟨ρ, r, hρ, hr, hr4, fun a ha => ?_, fun z hz hzC b hb hbs => ?_⟩
  · obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hρC a ha
    refine ⟨hb₁, fun z hz => ?_, W a, L a, hb₂, hWL a ha⟩
    rw [mem_sphere] at hz
    refine ⟨fun hzB => ?_, fun b hb => ?_⟩
    · obtain rfl : z = a := hb₃ ⟨mem_closedBall.2 (by linarith), hzB⟩
      rw [dist_self] at hz
      linarith
    · by_cases hba : b = a
      · subst hba; linarith
      · linarith [hb₄ b hb hba, dist_triangle a z b, dist_comm a z]
  · by_cases hzQ : z ∈ Q₀
    · exact hrQ z ⟨hzQ, fun h => by
        obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
        exact (hzC a ha).not_gt (mem_ball.1 hza)⟩ b hb hbs
    · exact lt_of_lt_of_le (by linarith) (hR z ⟨hz, hzQ⟩ b hb hbs).le

/-- **The squares.**  The same for a map of the strip: about the times at which it meets the divisor
of the centre there are small squares, and off the squares of half the size the points of the map
are outside some radius. -/
theorem exists_crossing_squares (hc₀ : (c₀.coord 0).target = ball 0 4)
    {O : Set (SymmetricProductSpace X d)} {w : ℝ × ℝ → SymmetricProductSpace X d}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ univ)) {C : Finset (ℝ × ℝ)}
    (hCΩ : ∀ a ∈ C, a ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hCR : ∀ a ∈ C, ∃ W L, w a ∈ W ∧ IsCrossingRegion c₀ O W L)
    (hfree : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), c₀.point 0 ∈ points (w z) → z ∈ C) {R : ℝ}
    (hR : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| → ∀ b ∈ points (w z),
      b ∈ (c₀.coord 0).source → 3 < ‖c₀.coord 0 b‖)
    {B : Set (ℝ × ℝ)} (hB : B.Finite) :
    ∃ ρ r : ℝ, 0 < ρ ∧ 0 < r ∧ r ≤ 1 / 4 ∧
      (∀ a ∈ C, closedBall a (2 * ρ) ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        (∀ z ∈ sphere a ρ, z ∉ B ∧ ∀ b ∈ C, ρ / 2 ≤ dist z b) ∧
        ∃ W L, (∀ z ∈ closedBall a (2 * ρ), w z ∈ W) ∧ IsCrossingRegion c₀ O W L) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ / 2 ≤ dist z a) →
        ∀ b ∈ points (w z), b ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 b‖ := by
  have h := exists_crossing_balls hc₀ hw (isOpen_Ioo.prod isOpen_univ)
    (prod_mono Ioo_subset_Icc_self Subset.rfl) hCΩ hCR hfree
    (isCompact_Icc.prod (isCompact_Icc (a := -R) (b := R))) (prod_mono Subset.rfl (subset_univ _))
    (fun z hz => hR z hz.1 (le_of_not_ge fun h => hz.2 ⟨hz.1.1, abs_le.1 h⟩)) hB
    (G := fun _ => univ) fun _ _ => univ_mem
  simpa only [inter_univ] using h

end FurtherProofs.NeckTriangles

end
