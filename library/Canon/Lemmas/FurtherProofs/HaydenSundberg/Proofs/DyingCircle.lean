/-
Deaths in the shell of the four-ball.
-/
import Canon.Lemmas.Knot.Cobordism.HandleSteps
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ReachingBottom
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Motion
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.PolarDisc

/-!
# A death adds a flat disc

The surface of a death consists of the product of the link that remains and of circles that shrink
to a point.  With a cone as cap of this link it is the cone and a flat disc.

## Main results

* `FurtherProofs.HaydenSundberg.n_eq_of_isDeathStep`: the number of components.
* `FurtherProofs.HaydenSundberg.exists_carries_of_isDeathStep`: the cone and the flat disc.
-/

open Set Metric Function Topology Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The similarity that moves `p` to the origin and the sphere of radius `r` to the unit sphere. -/
private def recentre (p : E3) {r : ℝ} (hr : r ≠ 0) : E3 ≃ₜ E3 :=
  (Homeomorph.subRight p).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr))

private theorem norm_recentre_sq (p : E3) {r : ℝ} (hr : r ≠ 0) (x : E3) :
    ‖recentre p hr x‖ ^ 2 =
      (Canon.sqDistTo (p 0, p 1) (x 0, x 1) + (x 2 - p 2) ^ 2) / r ^ 2 := by
  rw [norm_sq_eq_sum_three]
  simp [recentre, Canon.sqDistTo]
  field_simp

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A death takes away one component. -/
theorem n_eq_of_isDeathStep (hs : IsDeathStep F G E s) : F.n = G.n + 1 := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : ∀ x, (x, 0) ∈ E.carrier ↔ x ∈ F.link.carrier := fun x => by
    obtain ⟨ε, hε, h⟩ := E.bottom'
    exact (h 0 hε).1 x
  have h1 : ∀ x, (x, 1) ∈ E.carrier ↔ x ∈ G.link.carrier := fun x => by
    obtain ⟨ε, hε, h⟩ := E.top'
    exact (h 1 (by linarith)).1 x
  obtain ⟨hρ0, hρr⟩ := (hρ 0 i0).1 hτ0
  have hd : ∀ x ∈ G.link.carrier, x ∉ vertCylinder (closedBall c r) := fun x hx hc => by
    have := ((hin 1 i1 x hc).1 ((h1 x).2 hx)).2
    linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 1 i1).2 hτ1]
  have hc : ∀ x, ‖Diagram.vertProj x - c‖ = Real.sqrt (ρ 0) → x ∈ vertCylinder (closedBall c r) :=
    fun x hx => by
      show Diagram.vertProj x ∈ closedBall c r
      rw [mem_closedBall_iff_norm, hx]
      exact ((Real.sqrt_lt' hr).2 hρr).le
  have hF : F.link.carrier = G.link.carrier ∪
      {x | x 2 = h ∧ ‖Diagram.vertProj x - c‖ = Real.sqrt (ρ 0)} := by
    ext x
    by_cases hx : x ∈ vertCylinder (closedBall c r)
    · rw [← h0, hin 0 i0 x hx, mem_union, or_iff_right fun h => hd x h hx]
      refine and_congr_right fun _ => ?_
      rw [eq_comm (b := Real.sqrt (ρ 0)), Real.sqrt_eq_iff_eq_sq hρ0.le (norm_nonneg _), eq_comm]
    · rw [mem_union, or_iff_left fun h => hx (hc x h.2), ← h1, hout 1 i1 x hx]
  exact Link.eq_add_one_of_carrier_eq_union_circle G.link F.link c (Real.sqrt_pos.2 hρ0) hF
    (disjoint_left.2 fun x hx hx' => hd x hx (hc x hx'.2))

/-- **Deaths.** -/
theorem exists_carries_of_isDeathStep (hs : IsDeathStep F G E s) :
    ∃ β : S3 ≃ₜ S3, (∀ u ∈ β '' (stereoInv '' G.link.carrier), 0 < (u : E4) 3) ∧
      Carries β (attach (shell E.carrier) (radialCone (stereoInv '' G.link.carrier)))
        (radialCone (β '' (stereoInv '' G.link.carrier)) ∪ lowerDisc) := by
  obtain ⟨c, r, h, τ, ρ, hS⟩ := exists_isCircleShape_of_isDeathStep hs
  have hr := hS.radius_pos
  obtain ⟨hτ0, hτ1⟩ := hS.time_mem
  set p : E3 := !₂[c.1, c.2, h] with hp
  obtain ⟨ψ, hψ, hψp⟩ := exists_homeomorph_sphere_stereoInv (recentre p hr.ne')
  let a : unitInterval → ℝ := fun s => Real.sqrt (ρ (min (2 - 2 * s) τ)) / r
  have ht : ∀ s : unitInterval, min (2 - 2 * (s : ℝ)) τ ∈
      Canon.LinkCobordism.IsCircleShape.times τ (-1) := fun s =>
    ⟨⟨le_min (by linarith [s.2.2]) hτ0.le, (min_le_right _ _).trans hτ1.le⟩, by
      linarith [min_le_right (2 - 2 * (s : ℝ)) τ]⟩
  have ha : IsPolarProfile (1 - τ / 2) a := by
    refine ⟨by linarith, by linarith, ?_, fun s => ⟨by positivity, ?_⟩, fun s => ?_⟩
    · exact (Real.continuous_sqrt.comp (hS.continuousOn_rho.comp_continuous (by fun_prop)
        ht)).div_const r
    · rw [div_lt_one hr, Real.sqrt_lt' hr]
      exact (hS.rho_mem (ht s)).2
    · rw [div_eq_zero_iff, or_iff_left hr.ne', Real.sqrt_eq_zero (hS.rho_mem (ht s)).1]
      constructor
      · intro h0
        by_contra hn
        have h1 : min (2 - 2 * (s : ℝ)) τ < τ := (min_le_left _ _).trans_lt (by linarith)
        linarith [(hS.after _ (ht s).1 (by linarith)).1]
      · intro h0
        rw [min_eq_right (by linarith), hS.rho_time]
  have hcarrier : G.link.toPeriodOne.image = G.link.carrier := G.link.image_toPeriodOne
  have hG : ∀ x ∈ G.link.carrier, 1 < ‖recentre p hr.ne' x‖ := fun x hx => by
    have h1 := hS.missed x (hcarrier ▸ hx)
    rw [Canon.mem_roundDisc_iff, not_le] at h1
    have h2 := norm_recentre_sq p hr.ne' x
    rw [eq_div_iff (by positivity)] at h2
    have h3 : r ^ 2 < ‖recentre p hr.ne' x‖ ^ 2 * r ^ 2 := by
      rw [h2]
      exact h1.trans_le (le_add_of_nonneg_right (sq_nonneg _))
    exact (one_lt_sq_iff₀ (norm_nonneg _)).1 ((lt_mul_iff_one_lt_left (by positivity)).1 h3)
  have hK : ∀ u ∈ ψ '' (stereoInv '' G.link.carrier), 0 < (u : E4) 3 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hψ, stereoInv_apply]
    have h1 := hG x hx
    show 0 < (‖recentre p hr.ne' x‖ ^ 2 - 1) / (‖recentre p hr.ne' x‖ ^ 2 + 1)
    exact div_pos (by nlinarith) (by positivity)
  have h1 := carries_attach_polarDisc (A := shell E.carrier) (K := stereoInv '' G.link.carrier)
    (r₀ := 1 - τ / 2) (a := a) (by linarith) ψ fun u s hs => by
      obtain ⟨z, rfl⟩ := onePointHomeomorphSphere.surjective u
      induction z with
      | infty =>
        have h1 : ∀ x, stereoInv x ≠ onePointHomeomorphSphere OnePoint.infty := fun x hx =>
          OnePoint.coe_ne_infty x (onePointHomeomorphSphere.injective hx)
        refine iff_of_false (fun ⟨x, hx, _⟩ => h1 x hx) ?_
        rintro (⟨x, _, hx⟩ | ⟨_, y, _, hy⟩)
        · exact h1 x hx
        · exact h1 y (hy.trans hψp)
      | coe x =>
        rw [onePointHomeomorphSphere_coe, hψ, polarCircle, stereoInv_injective.mem_set_image,
          stereoInv_injective.mem_set_image, stereoInv_mem_shell]
        have hI : 2 - 2 * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith⟩
        have h2 := norm_recentre_sq p hr.ne' x
        rw [eq_div_iff (by positivity)] at h2
        have h3 : recentre p hr.ne' x 2 = 0 ↔ x 2 = h := by
          simp [recentre, p, hr.ne', sub_eq_zero]
        have h4 : x 2 = h → ‖recentre p hr.ne' x‖ ^ 2 * r ^ 2 = Canon.sqDistTo c (x 0, x 1) :=
          fun h4 => by
            rw [h2, h4]
            simp [p]
        rw [← mem_toSlab_iff E hI]
        by_cases hd : (x 0, x 1) ∈ Canon.roundDisc c r
        · rw [hS.inside _ hI x hd, or_iff_right fun hx => hS.missed x (hcarrier ▸ hx) hd]
          have h5 : 1 - τ / 2 ≤ s → (‖recentre p hr.ne' x‖ = a s ↔
              ‖recentre p hr.ne' x‖ ^ 2 * r ^ 2 = ρ (2 - 2 * s)) := fun h5 => by
            have h6 := (hS.rho_mem (ht s)).1
            show _ = Real.sqrt (ρ (min (2 - 2 * s) τ)) / r ↔ _
            rw [min_eq_left (by linarith)] at h6 ⊢
            rw [eq_div_iff hr.ne', ← mul_pow, eq_comm,
              Real.sqrt_eq_iff_eq_sq h6 (mul_nonneg (norm_nonneg _) hr.le), eq_comm]
          constructor
          · rintro ⟨h6, h7⟩
            have h8 : 1 - τ / 2 ≤ s := by
              by_contra hn
              linarith [hS.before _ hI (by linarith), Canon.sqDistTo_nonneg c (x 0, x 1)]
            exact ⟨h8, (h5 h8).2 ((h4 h6).trans h7), h3.2 h6⟩
          · rintro ⟨h8, h6, h7⟩
            exact ⟨h3.1 h7, (h4 (h3.1 h7)).symm.trans ((h5 h8).1 h6)⟩
        · rw [hS.outside _ hI x hd, hcarrier, or_iff_left]
          rintro ⟨-, h5, h6⟩
          refine hd (Canon.mem_roundDisc_iff.2 ?_)
          rw [← h4 (h3.1 h6), h5]
          exact mul_le_of_le_one_left (by positivity)
            (pow_le_one₀ (ha.mem_Ico s).1 (ha.mem_Ico s).2.le)
  obtain ⟨β, hβ, h2⟩ := exists_carries_lowerDisc ha hK
  have h3 : (ψ.trans β) '' (stereoInv '' G.link.carrier) = ψ '' (stereoInv '' G.link.carrier) := by
    show (fun u => β (ψ u)) '' _ = _
    rw [← image_image β ψ]
    exact (image_congr hβ).trans (image_id _)
  exact ⟨ψ.trans β, h3 ▸ hK, h3 ▸ h1.trans h2⟩

end FurtherProofs.HaydenSundberg
