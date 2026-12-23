/-
Two cobordisms with a sphere and a birth, of which one or the other comes first.
-/
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.SphereTurned
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.TimeStretch

/-!
# A sphere before or after a birth

Beside a link a circle is born and dies again, and another circle is born and stays.  In one
cobordism the first circle comes early, in the other one late.  A change of the time, which moves
the points over one disc forwards and those over another disc backwards, carries the first cobordism
to the second.  Away from the sphere the orientations then agree, as each component of the rest
reaches the bottom or the top; the sphere itself can be turned over.

## Main results

* `FurtherNotions.isPreconnected_levels`: the surface of circles around a point is connected.
* `FurtherNotions.isotopicOver_of_delayed`: two cobordisms with a sphere and a birth, one of which shows
  the sphere first and the other one the birth, are isotopic.
-/

open Diagram Knot Set
open scoped Manifold ContDiff Topology

namespace FurtherNotions

/-! ### The levels of a cap -/

/-- If the function ends at the value `a`, nothing jumps afterwards. -/
theorem continuous_thenStill {a : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (h : f 1 = a) (n : ℕ) :
    Continuous (thenStill n a f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (continuous_inTurn hf continuous_const h) (by norm_num [inTurn])

/-- The cap is there from some time on. -/
theorem ordConnected_bornTime : OrdConnected {t | 0 ≤ capProfile (bornTime t)} :=
  ⟨fun a ha _ _ b hb => by
    have h1 : 11 / 32 ≤ a := by
      by_contra h
      exact (capProfile_neg (bornTime_lt (not_le.1 h))).not_ge ha
    rcases (h1.trans hb.1).eq_or_lt with h | h
    · exact (le_antisymm hb.1 (h ▸ h1)) ▸ ha
    · exact (capProfile_pos (lt_bornTime h)).le⟩

/-- The surface whose level at the time `t` is a flat round circle of squared radius `q t` around
the point `v` is connected if the circles are there for an interval of times. -/
theorem isPreconnected_levels {q : ℝ → ℝ} (hq : Continuous q) (hT : IsPreconnected {t | 0 ≤ q t})
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsPreconnected {p : EuclideanSpace ℝ (Fin 3) × ℝ | IsLevel (q p.2) (p.1 - v)} := by
  set σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun y =>
    (!₂[√(q y.1) * Real.cos y.2, √(q y.1) * Real.sin y.2, 0] + v, y.1) with hσ
  have hσc : Continuous σ := by
    have hs : Continuous fun y : ℝ × ℝ => √(q y.1) := (hq.comp continuous_fst).sqrt
    refine Continuous.prodMk (Continuous.add ?_ continuous_const) continuous_fst
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hs.mul (Real.continuous_cos.comp continuous_snd)
    · exact hs.mul (Real.continuous_sin.comp continuous_snd)
    · exact continuous_const
  convert (hT.prod isPreconnected_univ).image σ hσc.continuousOn using 1
  refine subset_antisymm ?_ ?_
  · rintro ⟨x, t⟩ hp
    obtain ⟨h2, h3⟩ : (x - v) 2 = 0 ∧ (x - v) 0 ^ 2 + (x - v) 1 ^ 2 = q t := hp
    have hz : √(q t) = ‖(⟨(x - v) 0, (x - v) 1⟩ : ℂ)‖ := by
      rw [← h3, Complex.norm_def, Complex.normSq_mk]
      ring_nf
    refine ⟨(t, Complex.arg ⟨(x - v) 0, (x - v) 1⟩),
      ⟨(add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq h3, mem_univ _⟩, Prod.ext ?_ rfl⟩
    refine eq_sub_iff_add_eq.1 ?_
    ext i
    fin_cases i
    · change √(q t) * Real.cos (Complex.arg ⟨(x - v) 0, (x - v) 1⟩) = (x - v) 0
      rw [hz, Complex.norm_mul_cos_arg]
    · change √(q t) * Real.sin (Complex.arg ⟨(x - v) 0, (x - v) 1⟩) = (x - v) 1
      rw [hz, Complex.norm_mul_sin_arg]
    · exact h2.symm
  · rintro _ ⟨⟨t, a⟩, ⟨ht, -⟩, rfl⟩
    have h1 : !₂[√(q t) * Real.cos a, √(q t) * Real.sin a, 0] + v - v =
        (!₂[√(q t) * Real.cos a, √(q t) * Real.sin a, 0] : EuclideanSpace ℝ (Fin 3)) :=
      add_sub_cancel_right _ _
    change IsLevel (q t) (_ + v - v)
    rw [h1]
    refine ⟨rfl, ?_⟩
    change (√(q t) * Real.cos a) ^ 2 + (√(q t) * Real.sin a) ^ 2 = q t
    rw [mul_pow, mul_pow, Real.sq_sqrt ht, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- A cap around the point `c` lies over the disc of radius `2` around `c`. -/
theorem IsLevel.mem_vertCylinder_sub {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    {c : EuclideanSpace ℝ (Fin 2)} (h : IsLevel (capProfile t) (x - toR3 c)) :
    x ∈ vertCylinder (Metric.closedBall c 2) := by
  have h1 : vertProj (x - toR3 c) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    h.mem_vertCylinder (capProfile_le t)
  rw [mem_closedBall_zero_iff, vertProj_sub_flat] at h1
  change vertProj x ∈ Metric.closedBall c 2
  rwa [mem_closedBall_iff_norm]

/-! ### The isotopy -/

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S S' : LinkCobordism L₀ L₁}

/-- Above the top an orientation is that of the cobordism if it is that of another cobordism between
the same links. -/
theorem orientationTurn_eq_false_of_top
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (x, 2) ∈ S.carrier) (htop : c (x, 2) = S'.coframe (x, 2)) :
    orientationTurn S.carrier S.coframe c (x, 2) = false := by
  refine orientationTurn_turnCoframe S.exists_chart' hx ?_
  obtain ⟨ε, hε, hb⟩ := S.top'
  obtain ⟨ε', hε', hb'⟩ := S'.top'
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (((hb 2 (by linarith)).1 x).1 hx)
  rw [htop, (hb' 2 (by linarith)).2 i s]
  exact ((hb 2 (by linarith)).2 i s).symm

/-- Let `S` show a sphere beside a link and afterwards the birth of a circle, and let `S'` show the
birth first and the sphere afterwards, at the same places.  Then `S` and `S'` are isotopic. -/
theorem isotopicOver_of_delayed
    (hL : ∀ x ∈ L₀.carrier, x ∉ vertCylinder (Metric.closedBall 0 10))
    (hS : HasTwoLevels L₀ S !₂[5, 0] (thenStill 3 0 sphereTime) bornTime)
    (hS' : HasTwoLevels L₀ S' !₂[5, 0] sphereTime (thenStill 6 1 bornTime)) :
    IsotopicOver (Metric.closedBall 0 10) S S' := by
  set c : EuclideanSpace ℝ (Fin 2) := !₂[5, 0] with hc
  have hc5 : ‖c‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hc]
  have h0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ Metric.closedBall 0 10 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h5 : Metric.closedBall c 2 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 :=
    Metric.closedBall_subset_closedBall' (by rw [dist_zero_right, hc5]; norm_num)
  -- the two circles lie over discs that do not meet
  have h05 : ∀ x ∈ vertCylinder (Metric.closedBall 0 2),
      x ∉ vertCylinder (Metric.closedBall c 2) := by
    intro x hx hx'
    have h1 : vertProj x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := hx
    have h2 : vertProj x ∈ Metric.closedBall c 2 := hx'
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_closedBall_iff_norm'] at h2
    have h3 := norm_le_norm_add_norm_sub' c (vertProj x)
    linarith
  obtain ⟨ψ, hψ, hψ0, hfix, hfst, hsph, hcap⟩ := exists_timeMotion
  -- the change of the time carries the points of the first cobordism to those of the second
  have hmem : ∀ x t, (x, t) ∈ S.carrier ↔ (x, (ψ 1 (x, t)).2) ∈ S'.carrier := by
    intro x t
    rw [hS, hS']
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · by_cases hx : x ∈ vertCylinder (Metric.closedBall 0 2)
      · exact hsph x hx t
      · exact iff_of_false (fun h => hx (h.mem_vertCylinder (capProfile_le _)))
          fun h => hx (h.mem_vertCylinder (capProfile_le _))
    · by_cases hx : x ∈ vertCylinder (Metric.closedBall c 2)
      · exact hcap x hx t
      · exact iff_of_false (fun h => hx h.mem_vertCylinder_sub) fun h => hx h.mem_vertCylinder_sub
  have hmem' : ∀ p, ψ 1 p ∈ S'.carrier ↔ p ∈ S.carrier := fun p => by
    have e : ψ 1 p = (p.1, (ψ 1 p).2) := Prod.ext (hfst 1 p) rfl
    rw [e]
    exact (hmem p.1 p.2).symm
  have himg : ψ 1 '' S.carrier = S'.carrier := by
    ext p
    refine ⟨?_, fun hp => ⟨(ψ 1).symm p, (hmem' _).1 ?_, (ψ 1).apply_symm_apply p⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hmem' p).2 hp
    · rwa [(ψ 1).apply_symm_apply]
  -- the orientation of the second cobordism, carried back
  set d : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) := fun p =>
    ((S'.coframe (ψ 1 p)).1.comp (fderiv ℝ (ψ 1) p),
      (S'.coframe (ψ 1 p)).2.comp (fderiv ℝ (ψ 1) p)) with hdd
  have hd : ∀ p ∈ S.carrier, ∃ W ξ, IsPositiveChart S.carrier d W ξ ∧ p ∈ ξ '' W :=
    exists_chart_pullback (ψ 1) himg S'.exists_chart'
  have hstill : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ, p.2 < 0 ∨ 1 < p.2 → d p = S'.coframe p := by
    intro p hp
    have hev : ψ 1 =ᶠ[𝓝 p] id := by
      rcases hp with hp | hp
      · filter_upwards [continuous_snd.continuousAt.eventually_lt_const hp] with y hy
        exact hfix 1 y fun h => (h.2.1.trans hy).false
      · filter_upwards [continuous_snd.continuousAt.eventually_const_lt hp] with y hy
        exact hfix 1 y fun h => (h.2.2.trans hy).false
    have hdv : fderiv ℝ (ψ 1) p = .id ℝ _ := ((hasFDerivAt_id _).congr_of_eventuallyEq hev).fderiv
    simp only [hdd, hdv, hev.self_of_nhds, id]
    rfl
  -- the two orientations are equal except on the sphere
  have hturn : ∀ p ∈ S.carrier, p.1 ∉ vertCylinder (Metric.closedBall 0 2) →
      orientationTurn S.carrier S.coframe d p = false := by
    rintro ⟨x, t⟩ hp hx
    rcases (hS x t).1 hp with h | h | h
    · exact orientationTurn_eq_false_of_rest hd h (fun u => (hS x u).2 (.inl h))
        (hstill _ (.inl (by norm_num))) t
    · exact absurd (h.mem_vertCylinder (capProfile_le _)) hx
    · have hI := isPreconnected_levels (contDiff_capProfile.continuous.comp continuous_bornTime)
        ordConnected_bornTime.isPreconnected (toR3 c)
      have hIS : {p : EuclideanSpace ℝ (Fin 3) × ℝ | IsLevel (capProfile (bornTime p.2))
          (p.1 - toR3 c)} ⊆ S.carrier := fun p hp => (hS p.1 p.2).2 (.inr (.inr hp))
      have h2 : (!₂[√(capProfile (bornTime 2)), 0, 0] + toR3 c, 2) ∈
          {p : EuclideanSpace ℝ (Fin 3) × ℝ | IsLevel (capProfile (bornTime p.2))
            (p.1 - toR3 c)} := by
        have h1 : 0 < capProfile (bornTime 2) := capProfile_pos (lt_bornTime (by norm_num))
        change IsLevel (capProfile (bornTime 2)) (_ + toR3 c - toR3 c)
        rw [add_sub_cancel_right]
        refine ⟨rfl, ?_⟩
        change √(capProfile (bornTime 2)) ^ 2 + 0 ^ 2 = _
        rw [Real.sq_sqrt h1.le]
        ring
      exact (hI.constant ((continuousOn_orientationTurn S.exists_chart' hd).mono hIS) h h2).trans
        (orientationTurn_eq_false_of_top (hIS h2) (hstill _ (.inr (by norm_num))))
  -- the sphere can be turned over
  obtain ⟨χ, hχ, hχ0, hχfix, hχimg, hχch⟩ := exists_isotopy_of_sphere_turned
    (q := fun t => capProfile (thenStill 3 0 sphereTime t)) (t₁ := 11 / 2048) (t₂ := 11 / 256)
    (contDiff_capProfile.continuous.comp
      (continuous_thenStill continuous_sphereTime (by norm_num [sphereTime, inTurn]) 3))
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => capProfile_neg (by
      rw [thenStill_succ]
      norm_num1
      split_ifs
      · refine sphereTime_lt fun h => ht ⟨?_, ?_⟩ <;> linarith [h.1, h.2]
      · norm_num))
    (fun t ht => capProfile_pos (by
      rw [thenStill_succ]
      norm_num1
      rw [if_pos (by linarith [ht.2])]
      refine lt_sphereTime ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2]))
    two_pos (fun t => by linarith [capProfile_le (thenStill 3 0 sphereTime t)]) S.exists_chart' hd
    (fun x hx t => (hS x t).trans ((or_iff_right fun h => hL x h (h0 hx)).trans
      (or_iff_left fun h => h05 x hx h.mem_vertCylinder_sub))) hturn
  refine ⟨fun x hx t => (hS x t).trans (or_iff_left ?_), fun u => (χ u).trans (ψ u),
    hψ.comp (contDiff_fst.prodMk hχ), fun p => ?_, fun u p hp => ?_, ?_, fun V φ hφ => ?_⟩
  · rintro (h | h)
    · exact hx (h0 (h.mem_vertCylinder (capProfile_le _)))
    · exact hx (h5 h.mem_vertCylinder_sub)
  · change ψ 0 (χ 0 p) = p
    rw [hχ0, hψ0]
  · change ψ u (χ u p) = p
    rw [hχfix u p fun h => hp ⟨h0 h.1, h.2⟩, hfix u p hp]
  · change (ψ 1 ∘ χ 1) '' _ = _
    rw [image_comp, hχimg, himg]
  · have h := hχch V φ hφ
    exact himg ▸ h.comp_homeomorph (ψ 1).toHomeomorph (ψ 1).contMDiff.contDiff (c' := S'.coframe)
      fun x hx => h.wedge_pos hx

end FurtherNotions
