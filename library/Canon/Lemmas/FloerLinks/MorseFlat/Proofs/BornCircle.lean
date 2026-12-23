/-
The circle born at a birth step, and drawings of the two ends of the step.
-/
import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.CircleDrawing
import Canon.Lemmas.FloerLinks.MorseFlat.DrawnAway
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# The circle of a birth

Over the disc of a birth step the levels are round circles whose squared radius is continuous from
the time of the birth on and vanishes there.  The first link is drawn away from the disc, and the
last one by the same drawing with a diamond more in it.

## Main definitions

* `FloerLinks.MorseFlat.IsBornCircle`: the circle of a birth in coordinates.

## Main results

* `FloerLinks.MorseFlat.exists_isBornCircle`: every birth step has one.
* `FloerLinks.MorseFlat.exists_draws_ends`: the drawings of the ends.
-/

open Set FoamCat Knot
open FoamCat.RoundCircle
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- Over the disc about `c` of radius `r`, which the first link misses, the cobordism is from the
time `τ` on a circle of squared radius `ρ t` at height `z` and empty before; elsewhere it rests. -/
structure IsBornCircle {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (E : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r z τ : ℝ) (ρ : ℝ → ℝ) : Prop where
  /-- The disc has interior points. -/
  radius_pos : 0 < r
  /-- The birth is inside the slab. -/
  time_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- The first link misses the disc. -/
  missed : ∀ i θ, planeProj (L₀ i θ) ∉ roundDisc c r
  /-- Outside the disc the cobordism rests. -/
  outside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc c r →
    ((x, t) ∈ E.carrier ↔ x ∈ L₀.carrier)
  /-- Over the disc the level is a circle. -/
  inside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ roundDisc c r →
    ((x, t) ∈ E.carrier ↔
      x 2 = z ∧ ((planeProj x).1 - c.1) ^ 2 + ((planeProj x).2 - c.2) ^ 2 = ρ t)
  /-- At the birth the circle is a point. -/
  rho_time : ρ τ = 0
  /-- From then on the radius is continuous. -/
  continuousOn_rho : ContinuousOn ρ (Icc τ 1)
  /-- The circle lies in the disc. -/
  rho_mem : ∀ t ∈ Icc τ 1, 0 ≤ ρ t ∧ ρ t < r ^ 2
  /-- After the birth it is not a point. -/
  rho_pos : ∀ t ∈ Ioc τ 1, 0 < ρ t
  /-- Before the birth there is none. -/
  rho_neg : ∀ t ∈ Ico 0 τ, ρ t < 0

/-- Every birth step has its circle. -/
theorem exists_isBornCircle (hs : IsBirthStep F G E s) :
    ∃ (c : ℝ × ℝ) (r z τ : ℝ) (ρ : ℝ → ℝ), IsBornCircle E c r z τ ρ := by
  obtain ⟨c, r, z, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  have hcyl := mem_vertCylinder_closedBall_iff (c := c) hr.le
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have himg : ∀ x, x ∈ F.link.toPeriodOne.image ↔ x ∈ F.link.carrier := fun x => by
    rw [F.link.image_toPeriodOne]
  have hmiss : ∀ x ∈ F.link.carrier, planeProj x ∉ FoamCat.roundDisc (Diagram.coordPairL c) r :=
    fun x hx hd => by
      have h0 := ((hin 0 h00 x ((hcyl x).2 hd)).1
        ((mem_image_zero_iff E x).1 ((himg x).2 hx))).2
      linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 0 h00).1 hτ0]
  have hS : Canon.LinkCobordism.IsCircleShape E.toSlab F.link.toPeriodOne.image
      (Diagram.coordPairL c) r z τ 1 ρ :=
    ⟨hr, ⟨hτ0, hτ1⟩, .inl rfl, F.link.toPeriodOne.isClosed_image,
      fun x hx => hmiss x ((himg x).1 hx),
      fun t ht x hx => by
        rw [mem_toSlab_iff E ht, himg]
        exact hout t ht x fun hm => hx ((hcyl x).1 hm),
      fun t ht x hx => by
        rw [mem_toSlab_iff E ht, hin t ht x ((hcyl x).2 hx), norm_vertProj_sub_sq],
      fun t ht ht' => (hρ t ht).2 (by linarith),
      fun t ht ht' => (hρ t ht).1 (by linarith)⟩
  have htimes : ∀ t ∈ Icc τ 1, t ∈ Canon.LinkCobordism.IsCircleShape.times τ 1 := fun t ht =>
    ⟨⟨hτ0.le.trans ht.1, ht.2⟩, by linarith [ht.1]⟩
  refine ⟨Diagram.coordPairL c, r, z, τ, ρ, hr, ⟨hτ0, hτ1⟩,
    fun i θ => hmiss _ (mem_iUnion.2 ⟨i, θ, rfl⟩),
    fun t ht x hx => hout t ht x fun hm => hx ((hcyl x).1 hm),
    fun t ht x hx => ?_, hS.rho_time, hS.continuousOn_rho.mono htimes,
    fun t ht => hS.rho_mem (htimes t ht),
    fun t ht => ((hρ t ⟨hτ0.le.trans ht.1.le, ht.2⟩).2 ht.1).1,
    fun t ht => (hρ t ⟨ht.1, ht.2.le.trans hτ1.le⟩).1 ht.2⟩
  rw [hin t ht x ((hcyl x).2 hx), norm_vertProj_sub_sq]
  rfl

/-- The cobordism rests outside a smaller disc, too. -/
theorem IsBornCircle.exists_rest {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {E : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r z τ : ℝ} {ρ : ℝ → ℝ} (hC : IsBornCircle E c r z τ ρ) :
    ∃ r₀ ∈ Ico 0 r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ L₀.carrier) := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hC.time_mem.2.le)
    hC.continuousOn_rho
  refine ⟨√(ρ u), ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' hC.radius_pos).2 (hC.rho_mem u hu).2⟩,
    fun t ht x hx => ?_⟩
  by_cases hd : planeProj x ∈ roundDisc c r
  · refine iff_of_false (fun h => hx ?_) fun h => ?_
    · have h := ((hC.inside t ht x hd).1 h).2
      have hτ : τ ≤ t := not_lt.1 fun hlt => by
        linarith [hC.rho_neg t ⟨ht.1, hlt⟩, sq_nonneg ((planeProj x).1 - c.1),
          sq_nonneg ((planeProj x).2 - c.2)]
      show _ ≤ √(ρ u) ^ 2
      rw [h, Real.sq_sqrt (hC.rho_mem u hu).1]
      exact hmax ⟨hτ, ht.2⟩
    · obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 h
      exact hC.missed i θ hd
  · exact hC.outside t ht x hd

/-- The ends of a birth are drawn by a diagram away from the disc and by the same with a diamond
more, placed by the move of the diamond onto the circle. -/
theorem exists_draws_ends (hs : IsBirthStep F G E s) {c : ℝ × ℝ} {r z τ : ℝ} {ρ : ℝ → ℝ}
    (hC : IsBornCircle E c r z τ ρ) {l : ℝ} (hl : 0 < l) (hOK : RadiiOK r l √(ρ 1)) :
    ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ccw : Bool)
      (hDl : MissesDisc D (roundDisc c l)),
      D.IsUncoloured ∧ CrossingsApart D ∧ MissesDisc D (roundDisc c r) ∧
        EqOn h id (roundDisc c r) ∧ Draws D F.link h ∧
        Draws (addDiamond c l D ccw hl hDl) G.link ((moveAt c hOK).trans h) := by
  obtain ⟨D, h, hu, ha, hdraw, hDr, hfix⟩ := exists_draws_missesDisc F.isProjectionOf hC.missed
  obtain ⟨c', R', r', eC, j₀, φ, hR', hRr', hfar, -, hφ, hlink, hall, hrange⟩ :=
    hs.exists_planeData
  have hDl : MissesDisc D (roundDisc c l) := hDr.mono fun p hp =>
    le_trans (α := ℝ) hp (pow_le_pow_left₀ hl.le hOK.lt_left.le 2)
  have hne : ∀ i, eC i ≠ j₀ := fun i e => by
    have hmem : G.diagram j₀ (φ i 0) ∈ Metric.sphere c' R' := hrange ▸ mem_range_self _
    rw [G.isProjectionOf.1, ← e, hlink, ← F.isProjectionOf.1, Metric.mem_sphere,
      dist_eq_norm] at hmem
    linarith [hfar i 0]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcirc : ∀ t, G.link j₀ t 2 = z ∧ eucl (planeProj (G.link j₀ t) - c) = √(ρ 1) := fun t => by
    have hG : (G.link j₀ t, (1 : ℝ)) ∈ E.carrier :=
      (E.mem_carrier_one _).2 (mem_iUnion.2 ⟨j₀, t, rfl⟩)
    by_cases hd : planeProj (G.link j₀ t) ∈ roundDisc c r
    · obtain ⟨hz, he⟩ := (hC.inside 1 h1 _ hd).1 hG
      exact ⟨hz, (eucl_sub_eq_sqrt_iff (hC.rho_mem 1 ⟨hC.time_mem.2.le, le_rfl⟩).1).2 he⟩
    · obtain ⟨i, u, hi⟩ := mem_iUnion.1 ((hC.outside 1 h1 _ hd).1 hG)
      exact absurd (G.link.injective (i := eC i) (j := j₀) (s := φ i u) (t := t)
        ((hlink i u).trans hi)).1 (hne i)
  obtain ⟨ccw, hB⟩ :=
    exists_draws_addDiamond hOK hl hDl hDr hdraw hfix G.isProjectionOf hφ hlink hall hcirc
  exact ⟨D, h, ccw, hDl, hu, ha, hDr, hfix, hdraw, hB⟩

end FloerLinks.MorseFlat

end
