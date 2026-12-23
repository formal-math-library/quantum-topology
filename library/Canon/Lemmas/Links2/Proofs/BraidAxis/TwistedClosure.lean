/-
Closed strands with full twists, together with their axis, and the official closed braids.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.LiftedTubes
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TwistedTubes
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.Windings
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Published2.BraidAxis

/-!
# Closed strands with their axis

The proofs close up a family of strands in the 3-sphere, with `a` full twists, and add the axis in
one of its two directions: `FloerLinks.GrigsbyNi.IsTwistedClosure`.  The strands may turn back.
Officially the strands form a braid, and an oriented link consists of the axis and of the closed
braid with `a` full twists, `Published2.BraidAxis.IsAxisWithClosure`, whatever the order and the
parameters of its components.

## Main results

* `Published2.Links.BraidAxis.isAxisWithClosure_iff`: a link of the proofs is an official one
  exactly when the strands form a braid.
* `Published2.Links.BraidAxis.isAxisWithClosure_iff_exists`: for a braid the official links are
  those of the proofs, up to the order and the parameters of the components.
-/

open Set Filter Topology Knot Braid.ClosedBraid FloerLinks.GrigsbyNi
open scoped Manifold ContDiff Real

namespace Published2.Links.BraidAxis

/-- A continuous function increases strictly if its multiple by `2π` is equal, up to multiples of
`2π`, to a function that increases strictly. -/
theorem strictMono_of_angle {h θ : ℝ → ℝ} (hh : Continuous h) (hθ : StrictMono θ)
    (hk : ∀ s, ∃ k : ℤ, θ s = 2 * π * (h s + k)) : StrictMono h := by
  choose k hk using hk
  have hkh : ∀ s, (k s : ℝ) = θ s / (2 * π) - h s := fun s => by
    rw [hk]
    field_simp
    ring
  intro u v huv
  by_contra hvu
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ Ico u v, ∀ x ∈ Icc u v, h x ≤ h m := by
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv.le) hh.continuousOn
    rcases hm.2.eq_or_lt with rfl | hlt
    · exact ⟨u, ⟨le_rfl, huv⟩, fun x hx => (hmax hx).trans (not_lt.1 hvu)⟩
    · exact ⟨m, ⟨hm.1, hlt⟩, fun x hx => hmax hx⟩
  have hlim : Tendsto (fun s => (k s : ℝ)) (𝓝[>] m)
      (𝓝 (Function.rightLim θ m / (2 * π) - h m)) := by
    simp only [hkh]
    exact ((hθ.monotone.tendsto_rightLim m).div_const _).sub
      (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hev := hlim.eventually (Metric.ball_mem_nhds _ (half_pos one_pos))
  obtain ⟨w, hw, hwk⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (inter_mem hev (Ioo_mem_nhdsGT hm.2))
  have hinc : ∀ x ∈ Ioo m w, ∀ y ∈ Ioo m w, x < y → h x < h y := fun x hx y hy hxy => by
    have e : k x = k y := by
      have h1 := dist_triangle_right (k x : ℝ) (k y) _ |>.trans_lt
        (add_lt_add (hwk hx).1 (hwk hy).1)
      rw [add_halves, Real.dist_eq] at h1
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h1))
    have h2 := hθ hxy
    rw [hk, hk, e] at h2
    have := lt_of_mul_lt_mul_left h2 Real.two_pi_pos.le
    linarith
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 (show m < w from hw)
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hy.1
  have hx' : x ∈ Ioo m w := ⟨hx.1, hx.2.trans hy.2⟩
  have h1 : h m ≤ h x := le_of_tendsto (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT hx.1) fun z hz =>
      (hinc z ⟨hz.1, hz.2.trans hx'.2⟩ x hx' hz.2).le)
  have h3 := (hwk hy).2
  exact absurd (hmax y ⟨hm.1.trans h3.1.le, h3.2.le⟩)
    (not_le.2 (h1.trans_lt (hinc x hx' y hy hx.2)))

/-- Positive multiples of two points of the unit circle agree only if the angles differ by whole
turns. -/
theorem exists_eq_add_of_polar {r r' θ φ : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hc : r * Real.cos θ = r' * Real.cos φ) (hs : r * Real.sin θ = r' * Real.sin φ) :
    ∃ k : ℤ, θ = φ + 2 * π * k := by
  have h : r = r' := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    linear_combination (r * Real.cos θ + r' * Real.cos φ) * hc +
      (r * Real.sin θ + r' * Real.sin φ) * hs - r ^ 2 * Real.sin_sq_add_cos_sq θ +
        r' ^ 2 * Real.sin_sq_add_cos_sq φ
  subst h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' hc) (mul_left_cancel₀ hr.ne' hs))
  exact ⟨k, by linarith⟩

/-- The points of the official closed braid with `k` full twists are those of the braid, read by the
`k` times twisted tube. -/
theorem mem_twistedClosure_iff {k : ℤ} {X : Set (ℂ × unitInterval)} {x : Canon.SphereThree} :
    x ∈ Published2.BraidAxis.twistedClosure k X ↔ ∃ p ∈ X, torusProj k (p.1, p.2) = x := by
  have key : ∀ p : ℂ × unitInterval, torusProj k (p.1, p.2) = x ↔
      √(1 + ‖Circle.exp (2 * π * k * p.2) * p.1‖ ^ 2) • (x : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (2 * π * p.2), Real.sin (2 * π * p.2),
          (Circle.exp (2 * π * k * p.2) * p.1).re, (Circle.exp (2 * π * k * p.2) * p.1).im] := by
    intro p
    have h1 : SphereTube.twist k (2 * π * p.2, p.1) = Circle.exp (2 * π * k * p.2) * p.1 := by
      rw [SphereTube.twist, Circle.coe_exp]
      congr 2
      push_cast
      ring
    have h2 : SphereTube.rho (2 * π * p.2, p.1) =
        √(1 + ‖(Circle.exp (2 * π * k * p.2) : ℂ) * p.1‖ ^ 2) := by
      rw [norm_mul, Circle.norm_coe, one_mul]
      rfl
    rw [Subtype.ext_iff, ← h2, ← h1]
    exact (inv_smul_eq_iff₀ (SphereTube.rho_pos _).ne').trans eq_comm
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    exact ⟨p, hp, (key p).2 h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, ⟨p, hp, rfl⟩, (key p).1 h⟩

variable {n : ℕ} (E : StrandFamily n)

/-- The strands at the time `0`, as a set of points of `ℂ × [0, 1]`. -/
def strands : Set (ℂ × unitInterval) :=
  {p | ∃ i s, E.curve 0 i s = (p.1, (p.2 : ℝ))}

/-- The official closed braid of the strands consists of the points of all strands, read by the
twisted tube. -/
theorem mem_twistedClosure_strands_iff {a : ℤ} {x : Canon.SphereThree} :
    x ∈ Published2.BraidAxis.twistedClosure a (strands E) ↔
      ∃ i s, torusProj a (E.curve 0 i s) = x := by
  rw [mem_twistedClosure_iff]
  constructor
  · rintro ⟨p, ⟨i, s, h⟩, rfl⟩
    exact ⟨i, s, by rw [h]⟩
  · rintro ⟨i, s, rfl⟩
    have hs : Int.fract s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    have hh := E.height_mem 0 ((E.next ^ ⌊s⌋) i) _ hs
    refine ⟨(_, ⟨_, hh.1, hh.2.le⟩), ⟨_, _, rfl⟩, ?_⟩
    have h := E.curve_add_int 0 ⌊s⌋ i (Int.fract s)
    rw [Int.fract_add_floor] at h
    rw [h, torusProj_add_int]

variable {E} {a : ℤ} {rev : Bool} {L : Link (𝓡 3) Canon.SphereThree (numCycles E.next + 1)}

/-- A component other than the axis runs along a strand. -/
theorem apply_succ (hL : IsTwistedClosure E a rev L) (j : Fin (numCycles E.next)) (θ : ℝ) :
    L j.succ θ = torusProj a (closedLift E (cycleMin E.next j) θ) :=
  hL.strand j θ

/-- The components other than the axis make up the official closed braid of the strands. -/
theorem iUnion_range_succ (hL : IsTwistedClosure E a rev L) :
    ⋃ i ≠ 0, range (L i) = Published2.BraidAxis.twistedClosure a (strands E) := by
  ext x
  rw [mem_twistedClosure_strands_iff]
  simp only [mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨i, hi, θ, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact ⟨_, _, (apply_succ hL j θ).symm⟩
  · rintro ⟨i, s, rfl⟩
    obtain ⟨j, ⟨k, hk⟩, -⟩ := existsUnique_sameCycle_cycleMin E.next i
    have hm : (0 : ℝ) < Function.minimalPeriod E.next (cycleMin E.next j) :=
      Nat.cast_pos.2 (Function.minimalPeriod_pos_of_mem_periodicPts
        (E.next.injective.mem_periodicPts _))
    refine ⟨j.succ, Fin.succ_ne_zero j, (2 * π) / (Function.minimalPeriod E.next
      (cycleMin E.next j) : ℝ) * (s + k), ?_⟩
    rw [apply_succ hL, closedLift, show (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) /
      (2 * π) * ((2 * π) / (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) * (s + k)) =
        s + k by field_simp, E.curve_add_int, hk, torusProj_add_int]

/-- The first two coordinates of a point of the twisted tube. -/
theorem exists_polar_torusProj (a : ℤ) (p : ℂ × ℝ) : ∃ r > 0,
    (torusProj a p).1 0 = r * Real.cos (2 * π * p.2) ∧
      (torusProj a p).1 1 = r * Real.sin (2 * π * p.2) :=
  ⟨_, inv_pos.2 (SphereTube.rho_pos (angleCoords p)), rfl, rfl⟩

/-- The axis. -/
theorem offAxis_compl : offAxisᶜ = {x : Canon.SphereThree | x.1 0 = 0 ∧ x.1 1 = 0} := by
  ext x
  rw [offAxis, mem_compl_iff, mem_ofPred_eq, not_not, SphereTube.zCoord, Complex.ext_iff]
  rfl

/-- The heights of all strands increase exactly when those of the closed strands do. -/
theorem forall_strictMono_iff : (∀ i, StrictMono fun s => (E.curve 0 i s).2) ↔
    ∀ j, StrictMono fun θ => (closedLift E (cycleMin E.next j) θ).2 := by
  have hm : ∀ j, (0 : ℝ) < Function.minimalPeriod E.next (cycleMin E.next j) / (2 * π) :=
    fun j => div_pos (Nat.cast_pos.2 (Function.minimalPeriod_pos_of_mem_periodicPts
      (E.next.injective.mem_periodicPts _))) Real.two_pi_pos
  constructor
  · exact fun h j => (h _).comp (strictMono_mul_left_of_pos (hm j))
  · intro h i s t hst
    obtain ⟨j, ⟨k, hk⟩, -⟩ := existsUnique_sameCycle_cycleMin E.next i
    have key : ∀ s, (E.curve 0 i s).2 = (closedLift E (cycleMin E.next j)
        ((Function.minimalPeriod E.next (cycleMin E.next j) / (2 * π))⁻¹ * (s + k))).2 - k := by
      intro s
      rw [closedLift, mul_inv_cancel_left₀ (hm j).ne', E.curve_add_int, hk, add_sub_cancel_right]
    beta_reduce
    rw [key, key]
    exact sub_lt_sub_right (h j (mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 (hm j)))) _

/-- **The axis with twisted closed strands.**  A link that consists of the axis and of the closed
strands with `a` full twists is officially the axis with the closed braid of these strands exactly
when the strands form a braid, that is, when their heights increase. -/
theorem isAxisWithClosure_iff (hL : IsTwistedClosure E a rev L) :
    Published2.BraidAxis.IsAxisWithClosure a (strands E) L ↔
      ∀ i, StrictMono fun s => (E.curve 0 i s).2 := by
  rw [forall_strictMono_iff]
  constructor
  · rintro ⟨c, hc, -, hθ⟩ j
    have hc0 : c ≠ j.succ := by
      rintro rfl
      obtain ⟨t, ht⟩ : L 0 0 ∈ range (L j.succ) := by
        rw [hc, ← offAxis_compl, ← hL.range_axis]
        exact mem_range_self 0
      exact Fin.succ_ne_zero j (L.injective ht).1
    obtain ⟨θ, hθ, h⟩ := hθ j.succ hc0.symm
    refine strictMono_of_angle (contDiff_closedLift E _).continuous.snd hθ fun s => ?_
    obtain ⟨r, hr, h0, h1⟩ := h s
    obtain ⟨r', hr', h0', h1'⟩ := exists_polar_torusProj a (closedLift E (cycleMin E.next j) s)
    rw [apply_succ hL] at h0 h1
    obtain ⟨k, hk⟩ := exists_eq_add_of_polar hr hr' (h0.symm.trans h0') (h1.symm.trans h1')
    exact ⟨k, by rw [hk]; ring⟩
  · intro h
    refine ⟨0, hL.range_axis.trans offAxis_compl, iUnion_range_succ hL, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    refine ⟨_, (h j).const_mul Real.two_pi_pos, fun s => ?_⟩
    rw [apply_succ hL]
    exact exists_polar_torusProj a _

variable (E) in
/-- The twisted closure exists for both directions of the axis. -/
theorem exists_isTwistedClosure (a : ℤ) (rev : Bool) :
    ∃ L : Link (𝓡 3) Canon.SphereThree (numCycles E.next + 1), IsTwistedClosure E a rev L := by
  obtain ⟨ρ, -, hρ, τ, hτ⟩ := exists_isLiftedTube E
  obtain ⟨L, -, hL, -⟩ := exists_twistedTube hτ 1 1 one_pos zero_le_one
    (by rw [one_mul, Real.sqrt_one]; exact hρ.le) a rev
  exact ⟨L, hL⟩

/-- Two links with the same points have the same components in some order. -/
theorem exists_equiv_range_eq {m m' : ℕ} (K : Link (𝓡 3) Canon.SphereThree m)
    (L : Link (𝓡 3) Canon.SphereThree m') (h : K.carrier = L.carrier) :
    ∃ e : Fin m ≃ Fin m', ∀ i, range (K i) = range (L (e i)) := by
  obtain rfl := K.eq_of_carrier_eq L h
  obtain ⟨σ, hσ⟩ := Link.exists_perm_range_subset_of_carrier_eq L K h.symm
  refine ⟨σ, fun i => (hσ i).antisymm ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨j, s, hs⟩ := K.mem_carrier.1 (h ▸ Link.apply_mem_carrier L (σ i) t)
  obtain ⟨s', hs'⟩ := hσ j ⟨s, rfl⟩
  obtain rfl := σ.injective (L.injective (hs'.trans hs)).1
  exact ⟨s, hs⟩

/-- **The official links of a closed braid and its axis.**  Let the strands form a braid.  An
oriented link is officially the axis with the closed braid with `a` full twists exactly when, up to
the order and the parameters of its components, it is the link that the proofs make of the axis, in
one of its directions, and of the closed strands. -/
theorem isAxisWithClosure_iff_exists (hE : ∀ i, StrictMono fun s => (E.curve 0 i s).2) (a : ℤ)
    {m : ℕ} (K : Link (𝓡 3) Canon.SphereThree m) :
    Published2.BraidAxis.IsAxisWithClosure a (strands E) K ↔
      ∃ (rev : Bool) (L : Link (𝓡 3) Canon.SphereThree (numCycles E.next + 1)),
        IsTwistedClosure E a rev L ∧ ∃ e : Fin m ≃ Fin (numCycles E.next + 1),
          ∀ i, ∃ φ : ℝ ≃o ℝ, ∀ t, K i t = L (e i) (φ t) := by
  constructor
  · rintro ⟨c, hc, hu, hdir⟩
    choose L hL using exists_isTwistedClosure E a
    have hcar : K.carrier = (L false).carrier := by
      have key : ∀ {m : ℕ} (K : Link (𝓡 3) Canon.SphereThree m) (c : Fin m),
          K.carrier = range (K c) ∪ ⋃ i ≠ c, range (K i) := fun K c => by
        ext x
        simp only [Link.mem_carrier, mem_union, mem_iUnion, mem_range, exists_prop]
        constructor
        · rintro ⟨i, t, rfl⟩
          by_cases h : i = c
          · exact Or.inl ⟨t, by rw [h]⟩
          · exact Or.inr ⟨i, h, t, rfl⟩
        · rintro (⟨t, rfl⟩ | ⟨i, -, t, rfl⟩)
          exacts [⟨c, t, rfl⟩, ⟨i, t, rfl⟩]
      rw [key K c, key (L false) 0, hc, hu, iUnion_range_succ (hL false), (hL false).range_axis,
        offAxis_compl]
    obtain ⟨e, he⟩ := exists_equiv_range_eq K (L false) hcar
    have hφ := fun i => Circle.exists_orderIso_flip_of_range_eq (K.contMDiff i).continuous
      ((L false).contMDiff (e i)).continuous (K.periodic i) ((L false).periodic (e i))
      (fun s t h => (K.injective h).2) (fun s t h => ((L false).injective h).2) (he i)
    choose ε φ hφ1 hφ using hφ
    have hec : e c = 0 := by
      obtain ⟨t, ht⟩ : L false 0 0 ∈ range (L false (e c)) := by
        rw [← he, hc, ← offAxis_compl, ← (hL false).range_axis]
        exact mem_range_self 0
      exact ((L false).injective ht).1
    refine ⟨ε c, L (ε c), hL _, e, fun i => ⟨φ i, fun t => ?_⟩⟩
    by_cases hi : i = c
    · subst hi
      rw [hφ, hec]
      refine Subtype.ext ?_
      rw [(hL _).axis, (hL _).axis]
      rfl
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (show e i ≠ 0 from fun h => hi
        (e.injective (h.trans hec.symm)))
      have hε : ε i = false := by
        by_contra hne
        obtain ⟨θ, hθ, hpol⟩ := hdir i hi
        have hmono : StrictMono fun s => (closedLift E (cycleMin E.next j) (-φ i s)).2 := by
          refine strictMono_of_angle ((contDiff_closedLift E _).continuous.comp
            (φ i).continuous.neg).snd hθ fun s => ?_
          obtain ⟨r, hr, h0, h1⟩ := hpol s
          obtain ⟨r', hr', h0', h1'⟩ := exists_polar_torusProj a
            (closedLift E (cycleMin E.next j) (-φ i s))
          rw [hφ, Bool.eq_true_of_not_eq_false hne, Link.flip_true, ← hj,
            apply_succ (hL _)] at h0 h1
          obtain ⟨k, hk⟩ := exists_eq_add_of_polar hr hr' (h0.symm.trans h0') (h1.symm.trans h1')
          exact ⟨k, by rw [hk]; ring⟩
        exact (hmono one_pos).not_gt (forall_strictMono_iff.1 hE j
          (neg_lt_neg ((φ i).strictMono one_pos)))
      rw [hφ, hε, Link.flip_false, ← hj, apply_succ (hL _), apply_succ (hL _)]
  · rintro ⟨rev, L, hL, e, he⟩
    choose φ hφ using he
    have hr : ∀ i, range (K i) = range (L (e i)) := fun i => by
      rw [← (φ i).surjective.range_comp (L (e i))]
      exact congrArg range (funext (hφ i))
    refine ⟨e.symm 0, ?_, ?_, fun i hi => ?_⟩
    · rw [hr, e.apply_symm_apply, hL.range_axis, offAxis_compl]
    · rw [← iUnion_range_succ hL, ← e.surjective.iUnion_comp]
      exact iUnion_congr fun i => iUnion_congr_Prop (by rw [ne_eq, e.eq_symm_apply])
        fun _ => hr i
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (show e i ≠ 0 from fun h => hi
        (e.eq_symm_apply.2 h))
      refine ⟨_, ((forall_strictMono_iff.1 hE j).const_mul Real.two_pi_pos).comp (φ i).strictMono,
        fun s => ?_⟩
      rw [hφ, ← hj, apply_succ hL]
      exact exists_polar_torusProj a _

end Published2.Links.BraidAxis
