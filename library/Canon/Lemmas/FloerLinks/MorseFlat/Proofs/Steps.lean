/-
The elementary cobordisms of births and deaths have maps of movies.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.BornCircle
import Canon.Lemmas.FloerLinks.MorseFlat.Retime
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly

/-!
# Births and deaths are flat events

With the time of the birth moved to the height of the apex of the piece of foam, the levels of
the piece, scaled diamonds, are carried by the radial moves onto the circles of the birth.  The
death is the same read backwards.

## Main definitions

* `FloerLinks.MorseFlat.BirthDrawing`: drawings of the ends of a birth.

## Main results

* `FloerLinks.MorseFlat.exists_flatBirth`, `FloerLinks.MorseFlat.exists_flatDeath`: one flat
  map gives the maps of a birth or of a death over all rings.
* `FloerLinks.MorseFlat.hasStepMaps_birth`: births have maps.
* `FloerLinks.MorseFlat.hasStepMaps_death`: deaths have maps.
-/

open Set FoamCat Knot
open FoamCat.RoundCircle
open FloerLinks.MovieExist (HasStepMaps)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

variable {N : ℕ} {k : Type} [CommRing k] {c : ℝ × ℝ} {r z : ℝ}

/-- Circles in a disc, the images of diamonds that are the levels of a piece of foam, make a flat
event with the map of this piece. -/
theorem isFlatEvent_of_circles {X Y : DrawnLink} {E : LinkCobordism X.link Y.link}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {A B : ℝ → ℝ} (hAB : ∀ t, RadiiOK r (A t) (B t)) (hA : Continuous A)
    (hB : Continuous B) {T : LocalTerm N} {d : ℤ} {F : GradedChainMap N X.diagram Y.diagram d}
    (hF : IsFlatMap (roundDisc c r) T F) (hfix : EqOn h id (roundDisc c r))
    (hX : ∀ q, X.chart q = h (moveAt c (hAB 0) q)) (hY : ∀ q, Y.chart q = h (moveAt c (hAB 1) q))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc c r →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    {W : Set ℝ} (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ roundDisc c r →
      ((x, t) ∈ E.carrier ↔ x 2 = z ∧ t ∈ W ∧ eucl (planeProj x - c) = B t))
    (hT : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, (q, t) ∈ T.support ↔ t ∈ W ∧ taxi (q - c) = A t) :
    IsFlatEvent N k X Y E (((AlgebraicTopology.eulerCharacteristic E.surface + X.numComponents -
      Y.numComponents) / 2).negOnePow • F.homologyMap k) := by
  have himg : X.chart '' roundDisc c r = roundDisc c r := Set.ext fun p => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hX, hfix ((moveAt_mem_iff _).2 hq)]
      exact (moveAt_mem_iff _).2 hq
    · exact fun hp => ⟨(moveAt c (hAB 0)).symm p, (moveAt_symm_mem_iff _).2 hp, by
        rw [hX, Homeomorph.apply_symm_apply, hfix hp, id]⟩
  refine ⟨roundDisc c r, T, d, F, z, fun t => (moveAt c (hAB t)).trans h, hF, rfl,
    fun q hq => ?_, h.continuous.comp (continuous_moveAt hA hB hAB), fun t _ q hq => ?_,
    fun q _ => (hX q).symm, fun q _ => (hY q).symm, fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · rw [hX, hY, moveAt_of_notMem _ hq, moveAt_of_notMem _ hq]
  · show h (moveAt c (hAB t) q) = _
    rw [hX, moveAt_of_notMem _ hq, moveAt_of_notMem _ hq]
  · rw [himg] at hx
    exact hout t ht x hx
  · rw [himg] at hx
    rw [hin t ht x hx]
    refine and_congr_right fun _ => ⟨fun ⟨hW, he⟩ => ?_, ?_⟩
    · refine ⟨(moveAt c (hAB t)).symm (planeProj x), (moveAt_symm_mem_iff _).2 hx, ?_,
        (hT _ t ht).2 ⟨hW, (taxi_moveAt_symm_iff _ _).2 he⟩⟩
      show h (moveAt c (hAB t) _) = _
      rw [Homeomorph.apply_symm_apply, hfix hx, id]
    · rintro ⟨q, hq, hqx, hqT⟩
      obtain ⟨hW, ht'⟩ := (hT q t ht).1 hqT
      refine ⟨hW, (taxi_moveAt_symm_iff (hAB t) _).1 ?_⟩
      rw [← hqx, show ((moveAt c (hAB t)).trans h) q = h (moveAt c (hAB t) q) from rfl,
        hfix ((moveAt_mem_iff _).2 hq), id, Homeomorph.symm_apply_apply, ht']

/-- A clamped level and the root of a squared radius are admissible radii. -/
theorem radiiOK_level {l x y : ℝ} (hl : 0 < l) (hlr : l < r) (hy : 0 ≤ y) (hyr : y < r ^ 2)
    (h0 : x ≤ 0 ↔ y = 0) : RadiiOK r (l * max 0 (min 1 x)) √y := by
  refine ⟨mul_nonneg hl.le (le_max_left _ _), Real.sqrt_nonneg _,
    (mul_le_of_le_one_right hl.le (max_le zero_le_one (min_le_left _ _))).trans_lt hlr,
    (Real.sqrt_lt' (hl.trans hlr)).2 hyr, ?_⟩
  rw [mul_eq_zero_iff_left hl.ne', Real.sqrt_eq_zero hy, ← h0, max_eq_left_iff, min_le_iff]
  exact or_iff_right (by norm_num)

/-- Drawings of two links of which the second one has a circle more: a diagram that misses a disc
and the same with a diamond in the disc, placed by homeomorphisms that agree outside the disc and
map it onto itself. -/
structure BirthDrawing {m n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The diagram of the first link. -/
  diagram : GlFoam.DrawnDiagram
  uncoloured : diagram.IsUncoloured
  apart : CrossingsApart diagram
  /-- The centre of the disc. -/
  centre : ℝ × ℝ
  /-- The radius of the disc. -/
  radius : ℝ
  /-- The distance of the corners of the diamond from the centre. -/
  size : ℝ
  /-- Whether the diamond runs anticlockwise. -/
  ccw : Bool
  size_pos : 0 < size
  size_lt : size < radius
  missesDisc : MissesDisc diagram (roundDisc centre radius)
  missesDiamond : MissesDisc diagram (roundDisc centre size)
  /-- The placement of the first diagram. -/
  chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  /-- The placement of the diagram with the diamond. -/
  chart' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  eqOn_chart : EqOn chart chart' (interior (roundDisc centre radius))ᶜ
  image_disc : chart '' roundDisc centre radius = roundDisc centre radius
  draws : Draws diagram L chart
  draws' : Draws (addDiamond centre size diagram ccw size_pos missesDiamond) L' chart'

namespace BirthDrawing

variable {m n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (B : BirthDrawing L L')

/-- The first link with its drawing. -/
abbrev before : DrawnLink :=
  ⟨B.diagram, B.uncoloured, B.apart, m, L, B.chart, B.draws⟩

/-- The second link with its drawing. -/
abbrev after : DrawnLink :=
  ⟨addDiamond B.centre B.size B.diagram B.ccw B.size_pos B.missesDiamond,
    isUncoloured_addDiamond B.size_pos B.missesDiamond B.uncoloured,
    crossingsApart_addDiamond B.size_pos B.missesDiamond B.apart, n, L', B.chart', B.draws'⟩

/-- The disc. -/
abbrev disc : Set (ℝ × ℝ) :=
  roundDisc B.centre B.radius

theorem isFlatStep_birth : IsFlatStep B.before.diagram B.after.diagram B.disc
    (diamondPolygon B.centre B.size B.ccw) B.centre :=
  isFlatStep_addDiamond B.size_pos B.size_lt B.missesDiamond B.missesDisc B.uncoloured

theorem isFlatStep_death : IsFlatStep B.after.diagram B.before.diagram B.disc
    (diamondPolygon B.centre B.size (!B.ccw)) B.centre :=
  isFlatStep_removeDiamond B.size_pos B.size_lt B.missesDiamond B.missesDisc B.uncoloured

theorem image_disc' : B.chart' '' B.disc = B.disc := by
  have h := image_congr (B.eqOn_chart.mono (compl_subset_compl.2 interior_subset))
  rw [image_compl_eq B.chart.bijective, image_compl_eq B.chart'.bijective, compl_inj_iff] at h
  exact h.symm.trans B.image_disc

end BirthDrawing

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

variable (N) in
/-- **The flat map of a birth.**  One flat map, up to one sign, gives the map of the birth over all
rings. -/
theorem exists_flatBirth (hs : IsBirthStep F G E s) :
    ∃ (B : BirthDrawing F.link G.link) (T : LocalTerm N)
      (Φ : GradedChainMap N B.before.diagram B.after.diagram (1 - (N : ℤ))) (ε : ℤˣ),
      IsFlatMap B.disc T Φ ∧
      (∀ q, Φ.component q (B.isFlatStep_birth.state q) =
        GlFoam.StateSpace.foamMap N ℤ (B.isFlatStep_birth.stepBetween q)) ∧
      (∃ r₀ ∈ Ico 0 B.radius, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc B.centre r₀ →
        ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
      ∀ (k : Type) [CommRing k], IsMovieMap N k B.before B.after E (ε • Φ.homologyMap k) := by
  obtain ⟨c, r, z, τ, ρ, hC⟩ := exists_isBornCircle hs
  obtain ⟨E', θ, hiso, hθc, hθm, hθ0, hθ1, hθa, hE'⟩ :=
    exists_retimed E (a := 5 / 8) (by norm_num) hC.time_mem
  have hl : 0 < r / 2 := half_pos hC.radius_pos
  have hlr : r / 2 < r := half_lt_self hC.radius_pos
  have hρ1 := hC.rho_mem 1 ⟨hC.time_mem.2.le, le_rfl⟩
  have hOK : RadiiOK r (r / 2) √(ρ 1) :=
    ⟨hl.le, Real.sqrt_nonneg _, hlr, (Real.sqrt_lt' hC.radius_pos).2 hρ1.2,
      iff_of_false hl.ne' (Real.sqrt_pos.2 (hC.rho_pos 1 ⟨hC.time_mem.2, le_rfl⟩)).ne'⟩
  obtain ⟨D, h, ccw, hDl, hu, ha, hDr, hfix, hdF, hdG⟩ := exists_draws_ends hs hC hl hOK
  obtain ⟨w, T, Φ, hw, hw8, hΦ, hcomp, hT, -⟩ :=
    exists_isFlatMap_birth (N := N) (ccw := ccw) hl hlr hDl hDr hu
  refine ⟨⟨D, hu, ha, c, r, r / 2, ccw, hl, hlr, hDr, hDl, h, (moveAt c hOK).trans h,
    fun q hq => congrArg h (moveAt_of_notMem _ hq).symm, (image_congr hfix).trans (image_id _), hdF,
    hdG⟩, T, Φ, ((AlgebraicTopology.eulerCharacteristic E'.surface + F.n - G.n) / 2).negOnePow, hΦ,
    hcomp, hC.exists_rest, fun k _ => .event (.inr (.inr ?_)) hiso⟩
  -- the times of the circle
  set clamp : ℝ → ℝ := fun t => max (5 / 8) (min 1 t) with hclamp
  have hmem : ∀ t, θ (clamp t) ∈ Icc τ 1 := fun t =>
    ⟨hθa ▸ hθm.monotone (le_max_left _ _),
      hθ1 ▸ hθm.monotone (max_le (by norm_num) (min_le_left _ _))⟩
  have hcl : ∀ t ≤ 5 / 8, clamp t = 5 / 8 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans ht)
  have hid : ∀ t ∈ Icc (5 / 8 : ℝ) 1, clamp t = t := fun t ht => by
    rw [hclamp]
    simp only [min_eq_right ht.2, max_eq_right ht.1]
  have hAB : ∀ t, RadiiOK r (r / 2 * max 0 (min 1 ((t - 5 / 8) / w))) √(ρ (θ (clamp t))) := by
    refine fun t => radiiOK_level hl hlr (hC.rho_mem _ (hmem t)).1 (hC.rho_mem _ (hmem t)).2
      ⟨fun ht => ?_, fun h0 => not_lt.1 fun ht => ?_⟩
    · rw [hcl t (by rw [div_le_iff₀ hw] at ht; linarith), hθa, hC.rho_time]
    · rw [lt_div_iff₀ hw, zero_mul] at ht
      refine (hC.rho_pos _ ⟨?_, (hmem t).2⟩).ne' h0
      exact hθa ▸ hθm (lt_max_of_lt_right (lt_min (by norm_num) (by linarith)))
  refine isFlatEvent_of_circles (z := z) (h := h) (W := Ici (5 / 8)) hAB (by fun_prop)
    (Real.continuous_sqrt.comp (hC.continuousOn_rho.comp_continuous
      (hθc.comp (by fun_prop)) hmem)) hΦ hfix (fun q => ?_) (fun q => ?_)
    (fun t ht x hx => ?_) (fun t ht x hx => ?_) fun q t ht => ?_
  · have e : max (0 : ℝ) (min 1 ((0 - 5 / 8) / w)) = 0 := max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hw.le))
    show h q = _
    simp only [moveAt_apply, e, mul_zero, hcl 0 (by norm_num), hθa, hC.rho_time, Real.sqrt_zero]
    rw [← moveAt_apply (⟨le_rfl, le_rfl, hC.radius_pos, hC.radius_pos, Iff.rfl⟩ : RadiiOK r 0 0),
      moveAt_zero]
  · have e : max (0 : ℝ) (min 1 ((1 - 5 / 8) / w)) = 1 := by
      rw [min_eq_left ((one_le_div hw).2 (by linarith)), max_eq_right zero_le_one]
    show h (moveAt c hOK q) = _
    simp only [moveAt_apply, e, mul_one, hid 1 ⟨by norm_num, le_rfl⟩, hθ1]
  · rw [hE', hC.outside (θ t) ⟨hθ0 ▸ hθm.monotone ht.1, hθ1 ▸ hθm.monotone ht.2⟩ x hx]
  · rw [hE', hC.inside (θ t) ⟨hθ0 ▸ hθm.monotone ht.1, hθ1 ▸ hθm.monotone ht.2⟩ x hx]
    refine and_congr_right fun _ => ⟨fun he => ?_, fun ⟨ht', he⟩ => ?_⟩
    · have ht' : 5 / 8 ≤ t := not_lt.1 fun hlt => by
        have := hC.rho_neg (θ t) ⟨hθ0 ▸ hθm.monotone ht.1, hθa ▸ hθm hlt⟩
        linarith [sq_nonneg ((planeProj x).1 - c.1), sq_nonneg ((planeProj x).2 - c.2)]
      refine ⟨ht', (eucl_sub_eq_sqrt_iff (hC.rho_mem _ (hmem t)).1).2 ?_⟩
      rwa [hid t ⟨ht', ht.2⟩]
    · have := (eucl_sub_eq_sqrt_iff (hC.rho_mem _ (hmem t)).1).1 he
      rwa [hid t ⟨ht', ht.2⟩] at this
  · rw [hT]
    refine ⟨fun ⟨h₀, _, e⟩ => ⟨h₀, ?_⟩, fun ⟨h₀, e⟩ => ⟨h₀, ht.2, ?_⟩⟩ <;>
      simpa [max_eq_right (le_min zero_le_one (div_nonneg (sub_nonneg.2 h₀) hw.le))] using e

variable (N) in
/-- **The flat map of a death.**  One flat map, up to one sign, gives the map of the death over all
rings. -/
theorem exists_flatDeath (hs : IsDeathStep F G E s) :
    ∃ (B : BirthDrawing G.link F.link) (T : LocalTerm N)
      (Φ : GradedChainMap N B.after.diagram B.before.diagram (1 - (N : ℤ))) (ε : ℤˣ),
      IsFlatMap B.disc T Φ ∧
      (∀ q, Φ.component q (B.isFlatStep_death.state q) =
        GlFoam.StateSpace.foamMap N ℤ (B.isFlatStep_death.stepBetween q)) ∧
      (∃ r₀ ∈ Ico 0 B.radius, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc B.centre r₀ →
        ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
      ∀ (k : Type) [CommRing k], IsMovieMap N k B.after B.before E (ε • Φ.homologyMap k) := by
  obtain ⟨c, r, z, τ, ρ, hC⟩ := exists_isBornCircle hs.reverse
  have hrest : ∃ r₀ ∈ Ico 0 r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier) := by
    obtain ⟨r₀, h₀, h⟩ := hC.exists_rest
    refine ⟨r₀, h₀, fun t ht x hx => ?_⟩
    rw [← E.reverse.mem_carrier_one, h 1 (right_mem_Icc.2 zero_le_one) x hx,
      ← h (1 - t) (one_sub_mem_Icc ht) x hx, LinkCobordism.mem_reverse_carrier, sub_sub_cancel]
  obtain ⟨E', θ, hiso, hθc, hθm, hθ0, hθ1, hθa, hE'⟩ :=
    exists_retimed E (a := 5 / 8) (b := 1 - τ) (by norm_num)
      ⟨sub_pos.2 hC.time_mem.2, by linarith [hC.time_mem.1]⟩
  have hl : 0 < r / 2 := half_pos hC.radius_pos
  have hlr : r / 2 < r := half_lt_self hC.radius_pos
  have hρ1 := hC.rho_mem 1 ⟨hC.time_mem.2.le, le_rfl⟩
  have hOK : RadiiOK r (r / 2) √(ρ 1) :=
    ⟨hl.le, Real.sqrt_nonneg _, hlr, (Real.sqrt_lt' hC.radius_pos).2 hρ1.2,
      iff_of_false hl.ne' (Real.sqrt_pos.2 (hC.rho_pos 1 ⟨hC.time_mem.2, le_rfl⟩)).ne'⟩
  obtain ⟨D, h, ccw, hDl, hu, ha, hDr, hfix, hdG, hdF⟩ := exists_draws_ends hs.reverse hC hl hOK
  obtain ⟨w, T, Φ, hw, hw8, hΦ, hcomp, hT, -⟩ :=
    exists_isFlatMap_death (N := N) (ccw := ccw) hl hlr hDl hDr hu
  refine ⟨⟨D, hu, ha, c, r, r / 2, ccw, hl, hlr, hDr, hDl, h, (moveAt c hOK).trans h,
    fun q hq => congrArg h (moveAt_of_notMem _ hq).symm, (image_congr hfix).trans (image_id _), hdG,
    hdF⟩, T, Φ, ((AlgebraicTopology.eulerCharacteristic E'.surface + F.n - G.n) / 2).negOnePow, hΦ,
    hcomp, hrest, fun k _ => .event (.inr (.inr ?_)) hiso⟩
  -- the times of the circle
  set clamp : ℝ → ℝ := fun t => max 0 (min (5 / 8) t) with hclamp
  have hmem : ∀ t, 1 - θ (clamp t) ∈ Icc τ 1 := fun t => by
    have h₁ := hθm.monotone (max_le (by norm_num) (min_le_left _ t) : clamp t ≤ 5 / 8)
    have h₂ := hθm.monotone (le_max_left _ _ : (0 : ℝ) ≤ clamp t)
    exact ⟨by linarith, by linarith⟩
  have hcl : ∀ t, 5 / 8 ≤ t → clamp t = 5 / 8 := fun t ht => by
    rw [hclamp]
    simp only [min_eq_left ht, max_eq_right (show (0 : ℝ) ≤ 5 / 8 by norm_num)]
  have hid : ∀ t ∈ Icc (0 : ℝ) (5 / 8), clamp t = t := fun t ht => by
    rw [hclamp]
    simp only [min_eq_right ht.2, max_eq_right ht.1]
  have hAB : ∀ t, RadiiOK r (r / 2 * max 0 (min 1 ((5 / 8 - t) / w))) √(ρ (1 - θ (clamp t))) := by
    refine fun t => radiiOK_level hl hlr (hC.rho_mem _ (hmem t)).1 (hC.rho_mem _ (hmem t)).2
      ⟨fun ht => ?_, fun h0 => not_lt.1 fun ht => ?_⟩
    · rw [hcl t (by rw [div_le_iff₀ hw] at ht; linarith), hθa, sub_sub_cancel, hC.rho_time]
    · rw [lt_div_iff₀ hw, zero_mul] at ht
      have := hθm (max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith)) :
        clamp t < 5 / 8)
      exact (hC.rho_pos _ ⟨by linarith, (hmem t).2⟩).ne' h0
  have hrev : ∀ t ∈ Icc (0 : ℝ) 1, 1 - θ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    one_sub_mem_Icc ⟨hθ0 ▸ hθm.monotone ht.1, hθ1 ▸ hθm.monotone ht.2⟩
  have hE : ∀ t x, (x, t) ∈ E'.carrier ↔ (x, 1 - θ t) ∈ E.reverse.carrier := fun t x => by
    rw [hE', LinkCobordism.mem_reverse_carrier, sub_sub_cancel]
  refine isFlatEvent_of_circles (z := z) (h := h) (W := Iic (5 / 8)) hAB (by fun_prop)
    (Real.continuous_sqrt.comp (hC.continuousOn_rho.comp_continuous
      (continuous_const.sub (hθc.comp (by fun_prop))) hmem)) hΦ hfix (fun q => ?_) (fun q => ?_)
    (fun t ht x hx => ?_) (fun t ht x hx => ?_) fun q t ht => ?_
  · have e : max (0 : ℝ) (min 1 (5 / 8 / w)) = 1 := by
      rw [min_eq_left ((one_le_div hw).2 (by linarith)), max_eq_right zero_le_one]
    show h (moveAt c hOK q) = _
    simp only [moveAt_apply, e, mul_one, hid 0 ⟨le_rfl, by norm_num⟩, hθ0, sub_zero]
  · have e : max (0 : ℝ) (min 1 ((5 / 8 - 1) / w)) = 0 := max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hw.le))
    show h q = _
    simp only [moveAt_apply, e, mul_zero, hcl 1 (by norm_num), hθa, sub_sub_cancel, hC.rho_time,
      Real.sqrt_zero]
    rw [← moveAt_apply (⟨le_rfl, le_rfl, hC.radius_pos, hC.radius_pos, Iff.rfl⟩ : RadiiOK r 0 0),
      moveAt_zero]
  · rw [hE, hC.outside _ (hrev t ht) x hx,
      ← hC.outside 1 (right_mem_Icc.2 zero_le_one) x hx, E.reverse.mem_carrier_one]
  · rw [hE, hC.inside _ (hrev t ht) x hx]
    refine and_congr_right fun _ => ⟨fun he => ?_, fun ⟨ht', he⟩ => ?_⟩
    · have ht' : t ≤ 5 / 8 := not_lt.1 fun hlt => by
        have := hC.rho_neg (1 - θ t) ⟨(hrev t ht).1, by linarith [hθm hlt]⟩
        linarith [sq_nonneg ((planeProj x).1 - c.1), sq_nonneg ((planeProj x).2 - c.2)]
      refine ⟨ht', (eucl_sub_eq_sqrt_iff (hC.rho_mem _ (hmem t)).1).2 ?_⟩
      rwa [hid t ⟨ht.1, ht'⟩]
    · have := (eucl_sub_eq_sqrt_iff (hC.rho_mem _ (hmem t)).1).1 he
      rwa [hid t ⟨ht.1, ht'⟩] at this
  · rw [hT]
    refine ⟨fun ⟨_, h₀, e⟩ => ⟨h₀, ?_⟩, fun ⟨h₀, e⟩ => ⟨ht.1, h₀, ?_⟩⟩ <;>
      simpa [max_eq_right (le_min zero_le_one (div_nonneg (sub_nonneg.2 h₀) hw.le))] using e

/-- **Births have maps of movies.** -/
theorem hasStepMaps_birth : HasStepMaps N k .birth := by
  intro X Y F G E s hk hs _
  have hs' : IsBirthStep F G E s := by simpa [MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨B, T, Φ, ε, -, -, -, h⟩ := exists_flatBirth N hs'
  exact ⟨B.before, B.after, E, LinkCobordism.SameFrames.refl E, _, h k⟩

/-- **Deaths have maps of movies.** -/
theorem hasStepMaps_death : HasStepMaps N k .death := by
  intro X Y F G E s hk hs _
  have hs' : IsDeathStep F G E s := by simpa [MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨B, T, Φ, ε, -, -, -, h⟩ := exists_flatDeath N hs'
  exact ⟨B.after, B.before, E, LinkCobordism.SameFrames.refl E, _, h k⟩

end FloerLinks.MorseFlat

end
