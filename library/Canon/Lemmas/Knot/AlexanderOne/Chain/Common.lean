/-
Where the cores of a system of chains meet.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Sphere

/-!
# Common points of the cores of chains

Chains with one height function, axes far apart and starts that do not meet at equal height have
common core points only where two branches of movies cross while they move.

## Main definitions

* `Knot.AlexanderOne.Chain.ChainSystem`

## Main results

* `Knot.AlexanderOne.Chain.ChainSystem.point_eq_point`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- Finitely many chains with one height, axes at horizontal distances above two, and starts
disjoint at equal height. -/
structure ChainSystem where
  /-- The number of chains. -/
  count : ℕ
  /-- The chains. -/
  chain : Fin count → MovieChain
  /-- They have one height at time zero. -/
  base_eq : ∀ i j, (chain i).base = (chain j).base
  /-- They have one slope. -/
  slope_eq : ∀ i j, (chain i).slope = (chain j).slope
  /-- Their axes are far apart. -/
  far : ∀ i j, i ≠ j → 2 < ‖flatPart ((chain i).axis - (chain j).axis)‖
  /-- Their starts are disjoint at equal height. -/
  static : ∀ i j (p : Fin (chain i).pieces) (q : Fin (chain j).pieces) (a b s t : ℝ),
    |a| ≤ 1 → |b| ≤ 1 →
    height (chain i).base (chain i).slope ((chain i).raise p) (cos (π * a)) =
      height (chain j).base (chain j).slope ((chain j).raise q) (cos (π * b)) →
    (chain i).curve p 0 s + a • (chain i).field p 0 s =
      (chain j).curve q 0 t + b • (chain j).field q 0 t →
    i = j ∧ (p : ℕ) = q ∧ a = b ∧ (s : Real.Angle) = t

namespace MovieChain

variable (Q : MovieChain)

/-- The core near a movie. -/
theorem point_zero_of_near {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {p : Fin Q.pieces}
    (hp : |Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1) :
    Q.point (u, 0) =
      (branch (Q.curve p) (Q.field p) (Q.perturb p)
          (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ))
          (levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)))
          (toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg,
        height Q.base Q.slope (Q.raise p)
          (levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)))) := by
  rw [Q.point_eq_stripMap (x := (u, 0)) hp]
  simp [stripMap, polarMap, stripAt, StripData.map, StripData.core, StripData.place,
    StripData.level, StripData.sheet, MovieChain.level]

/-- The core up to time `-3/8`. -/
theorem point_zero_of_le {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) ≤ -3 / 8) :
    Q.point (u, 0) =
      (Q.axis + Q.cap.factor ((u : EuclideanSpace ℝ (Fin 3)) 2) •
          flatPart (u : EuclideanSpace ℝ (Fin 3)) +
          Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) • vert,
        Q.base + Q.slope * levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2))) := by
  set z := (u : EuclideanSpace ℝ (Fin 3)) 2
  have hu := norm_eq_of_mem_sphere u
  by_cases h : ∃ p : Fin Q.pieces, |Q.level z - 2 * (p : ℝ)| < 1
  · obtain ⟨p, hp⟩ := h
    rw [Q.point_zero_of_near hp, branch_of_le hc, Q.curve_one, Q.field_one,
      height_of_le (by linarith)]
    refine Prod.ext ?_ rfl
    have hr := Q.abs_lt_reach hp
    have hne := Q.planePart_ne_zero hu hp
    have hρ := norm_pos_iff.2 hne
    have hn := norm_planePart hu
    have hpol := exists_polarPoint_eq hne
    set t := (toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg
    have h0 : ‖planePart (u : EuclideanSpace ℝ (Fin 3))‖ * cos t =
        (u : EuclideanSpace ℝ (Fin 3)) 0 := by
      simpa [polarPoint, planePart_apply, t] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hpol
    have h1 : ‖planePart (u : EuclideanSpace ℝ (Fin 3))‖ * sin t =
        (u : EuclideanSpace ℝ (Fin 3)) 1 := by
      simpa [polarPoint, planePart_apply, t] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hpol
    have hfac : Q.cap.factor z = ‖planePart (u : EuclideanSpace ℝ (Fin 3))‖⁻¹ := by
      rw [CapData.factor, capFactor_of_abs_le Q.cap.reach_nonneg Q.cap.reach_lt_turn hr.le, hn]
    rw [hfac, flatPart_apply, ← h0, ← h1, axisCircle]
    ext i
    fin_cases i <;> simp [vert, circleCurve, hρ.ne']
    ring
  · rw [point, dif_neg h]
    simp [CapData.map, MovieChain.level, CapData.level, MovieChain.cap, z]

/-- A point of the tube is within one of its axis. -/
theorem norm_factor_smul_le (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖Q.cap.factor ((u : EuclideanSpace ℝ (Fin 3)) 2) •
      flatPart (u : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
  set z := (u : EuclideanSpace ℝ (Fin 3)) 2
  have hz : z ^ 2 ≤ 1 := by nlinarith [MovieChain.abs_coord_le u, sq_abs z, abs_nonneg z]
  have hn : ‖flatPart (u : EuclideanSpace ℝ (Fin 3))‖ = √(1 - z ^ 2) := by
    rw [← norm_planePart (norm_eq_of_mem_sphere u), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      flatPart_apply, planePart_apply]
    simp [Fin.sum_univ_three, Fin.sum_univ_two]
  have hpos := capFactor_radicand_pos Q.cap.reach_nonneg Q.cap.reach_lt_turn Q.cap.turn_lt_one z
  rw [norm_smul, hn, Real.norm_eq_abs, CapData.factor,
    abs_of_pos (capFactor_pos Q.cap.reach_nonneg Q.cap.reach_lt_turn Q.cap.turn_lt_one z),
    capFactor, inv_mul_le_iff₀ (sqrt_pos.2 hpos), mul_one]
  refine sqrt_le_sqrt ?_
  nlinarith [mul_le_of_le_one_right (sq_nonneg z) (smoothTransition.le_one
    ((Q.cap.turn ^ 2 - z ^ 2) / (Q.cap.turn ^ 2 - Q.cap.reach ^ 2)))]

/-- The time of the core point is the time of its height up to `1 / 2`. -/
theorem point_zero_snd_of_le {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) ≤ 1 / 2) :
    (Q.point (u, 0)).2 =
      Q.base + Q.slope * levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) := by
  rcases le_or_gt (levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2))) (-3 / 8) with h | h
  · rw [Q.point_zero_of_le h]
  · obtain ⟨p, hp⟩ := Q.exists_near (abs_coord_le u) h.le
    rw [Q.point_zero_of_near hp, height_of_le hc]

/-- The height of a core point after time `1 / 2`. -/
theorem lt_point_zero_snd {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : 1 / 2 < levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2))) :
    Q.base + Q.slope / 2 < (Q.point (u, 0)).2 := by
  obtain ⟨p, hp⟩ := Q.exists_near (abs_coord_le u) (by linarith)
  rw [Q.point_zero_of_near hp]
  have := mul_lt_mul_of_pos_left hc Q.slope_pos
  have := mul_nonneg (Q.raise_nonneg p)
    (smoothTransition.nonneg (2 * levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) - 1))
  simp only [height]
  linarith

/-- Two points of the unit sphere with the same third coordinate and angle are one. -/
theorem eq_of_coord_eq {u u' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hz : (u : EuclideanSpace ℝ (Fin 3)) 2 = (u' : EuclideanSpace ℝ (Fin 3)) 2)
    (hne : planePart (u : EuclideanSpace ℝ (Fin 3)) ≠ 0)
    (ht : ((toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg : Real.Angle) =
      (toComplex (planePart (u' : EuclideanSpace ℝ (Fin 3)))).arg) : u = u' := by
  have hn : ‖planePart (u : EuclideanSpace ℝ (Fin 3))‖ =
      ‖planePart (u' : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [norm_planePart (norm_eq_of_mem_sphere u), norm_planePart (norm_eq_of_mem_sphere u'), hz]
  have hne' : planePart (u' : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
    rw [h, norm_zero, norm_eq_zero] at hn
    exact hne hn
  have hc := Real.Angle.cos_coe ((toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg)
  have hs := Real.Angle.sin_coe ((toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg)
  rw [ht, Real.Angle.cos_coe] at hc
  rw [ht, Real.Angle.sin_coe] at hs
  have hp : planePart (u : EuclideanSpace ℝ (Fin 3)) =
      planePart (u' : EuclideanSpace ℝ (Fin 3)) := by
    rw [← exists_polarPoint_eq hne, ← exists_polarPoint_eq hne', polarPoint, polarPoint, hn, hc,
      hs]
  rw [planePart_apply, planePart_apply] at hp
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hp
  · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hp
  · exact hz

end MovieChain

namespace ChainSystem

variable (S : ChainSystem)

/-- **Common core points** are equal, or lie on two movies at one time while these move. -/
theorem point_eq_point {i j : Fin S.count} {u u' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : (S.chain i).point (u, 0) = (S.chain j).point (u', 0)) :
    (i = j ∧ u = u') ∨
      ∃ (p : Fin (S.chain i).pieces) (q : Fin (S.chain j).pieces),
        |(S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1 ∧
        |(S.chain j).level ((u' : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (q : ℝ)| < 1 ∧
        levelTime ((S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2)) =
          levelTime ((S.chain j).level ((u' : EuclideanSpace ℝ (Fin 3)) 2)) ∧
        levelTime ((S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2)) ∈
          Ioo (-3 / 8 : ℝ) (-1 / 8) := by
  set c := levelTime ((S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2)) with hcdef
  set c' := levelTime ((S.chain j).level ((u' : EuclideanSpace ℝ (Fin 3)) 2)) with hcdef'
  have hsnd := congrArg Prod.snd h
  -- up to time `1/2` the time is the same
  have htime : c ≤ 1 / 2 → c' = c := fun hc => by
    rw [(S.chain i).point_zero_snd_of_le hc, S.base_eq i j, S.slope_eq i j] at hsnd
    rcases le_or_gt c' (1 / 2) with hc' | hc'
    · rw [(S.chain j).point_zero_snd_of_le hc'] at hsnd
      exact (mul_left_cancel₀ (S.chain j).slope_pos.ne' (add_left_cancel hsnd)).symm
    · have h1 := (S.chain j).lt_point_zero_snd hc'
      have h2 := mul_le_mul_of_nonneg_left hc (S.chain j).slope_pos.le
      rw [← hcdef] at hsnd
      linarith
  rcases le_or_gt c (-3 / 8) with hc | hc
  · have hc' : c' ≤ -3 / 8 := (htime (by linarith)).trans_le hc
    rw [(S.chain i).point_zero_of_le hc, (S.chain j).point_zero_of_le hc'] at h
    set wi := (S.chain i).cap.factor ((u : EuclideanSpace ℝ (Fin 3)) 2) •
      flatPart (u : EuclideanSpace ℝ (Fin 3)) with hwi
    set wj := (S.chain j).cap.factor ((u' : EuclideanSpace ℝ (Fin 3)) 2) •
      flatPart (u' : EuclideanSpace ℝ (Fin 3)) with hwj
    have h1 := congrArg Prod.fst h
    simp only at h1
    have hflat : ∀ x : EuclideanSpace ℝ (Fin 3), flatPart (flatPart x) = flatPart x := fun x => by
      rw [flatPart_apply, flatPart_apply]; simp
    have hvert : flatPart vert = 0 := by
      rw [flatPart_apply]; ext k; fin_cases k <;> simp [vert]
    have hh := congrArg flatPart h1
    simp only [map_add, map_smul, hwi, hwj, hflat, hvert, smul_zero, add_zero] at hh
    have hij : i = j := by
      by_contra hij
      have h2 := S.far i j hij
      rw [map_sub, show flatPart (S.chain i).axis - flatPart (S.chain j).axis = wj - wi by
        rw [hwi, hwj, sub_eq_sub_iff_add_eq_add, hh]; abel] at h2
      linarith [norm_sub_le wj wi, (S.chain i).norm_factor_smul_le u,
        (S.chain j).norm_factor_smul_le u']
    subst hij
    refine .inl ⟨rfl, ?_⟩
    have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
    simp [hwi, hwj, flatPart_apply, vert] at e2
    have hz : (u : EuclideanSpace ℝ (Fin 3)) 2 = (u' : EuclideanSpace ℝ (Fin 3)) 2 := by
      simp only [MovieChain.level, add_left_inj] at e2
      exact mul_left_cancel₀ (by positivity) e2
    have hpl : flatPart (u : EuclideanSpace ℝ (Fin 3)) =
        flatPart (u' : EuclideanSpace ℝ (Fin 3)) := by
      rw [hz] at hh
      exact smul_right_injective _ (capFactor_pos (S.chain i).cap.reach_nonneg
        (S.chain i).cap.reach_lt_turn (S.chain i).cap.turn_lt_one _).ne' (add_left_cancel hh)
    rw [flatPart_apply, flatPart_apply] at hpl
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hpl
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hpl
    · exact hz
  · have hc' : -3 / 8 < c' := by
      by_contra hle
      push Not at hle
      rw [(S.chain j).point_zero_snd_of_le (by linarith), ← hcdef', ← S.base_eq i j,
        ← S.slope_eq i j] at hsnd
      rcases le_or_gt c (1 / 2) with h2 | h2
      · linarith [htime h2]
      · have h1 := (S.chain i).lt_point_zero_snd h2
        have h3 := mul_le_mul_of_nonneg_left hle (S.chain i).slope_pos.le
        have := (S.chain i).slope_pos
        linarith
    obtain ⟨p, hp⟩ := (S.chain i).exists_near (MovieChain.abs_coord_le u) hc.le
    obtain ⟨q, hq⟩ := (S.chain j).exists_near (MovieChain.abs_coord_le u') hc'.le
    by_cases hmove : c < -1 / 8
    · exact .inr ⟨p, q, hp, hq, (htime (by linarith)).symm, hc, hmove⟩
    · push Not at hmove
      have hmove' : -1 / 8 ≤ c' := by
        rcases le_or_gt c (1 / 2) with h2 | h2
        · rw [htime h2]; exact hmove
        · by_contra hlt
          push Not at hlt
          rw [(S.chain j).point_zero_snd_of_le (by linarith), ← hcdef', ← S.base_eq i j,
            ← S.slope_eq i j] at hsnd
          have h1 := (S.chain i).lt_point_zero_snd h2
          have := (S.chain i).slope_pos
          have := mul_lt_mul_of_pos_left hlt (S.chain i).slope_pos
          linarith
      rw [(S.chain i).point_zero_of_near hp, (S.chain j).point_zero_of_near hq,
        branch_of_ge hmove, branch_of_ge hmove'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have hcos : ∀ (x : ℝ) (k : ℕ), cos (π * (x - 2 * (k : ℝ))) = levelTime x := fun x k => by
        rw [levelTime, show π * (x - 2 * (k : ℝ)) = π * x - (k : ℕ) * (2 * π) by ring,
          cos_sub_nat_mul_two_pi]
      obtain ⟨hij, hpq, hab, hst⟩ := S.static i j p q _ _ _ _ hp.le hq.le
        (by rw [hcos, hcos]; exact h2) h1
      subst hij
      rw [Fin.ext hpq] at hab hp
      refine .inl ⟨rfl, MovieChain.eq_of_coord_eq ?_
        ((S.chain i).planePart_ne_zero (norm_eq_of_mem_sphere u) hp) hst⟩
      simp only [sub_left_inj, MovieChain.level, add_left_inj] at hab
      exact mul_left_cancel₀ (by positivity) hab

end ChainSystem

end Knot.AlexanderOne.Chain
