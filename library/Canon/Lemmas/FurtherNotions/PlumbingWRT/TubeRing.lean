/-
A ring around a solid torus of a tube of a link of space, and a strand inside the ring.
-/
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Ring
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Lemmas.Skein.Satellite.TubeChart
import Canon.Lemmas.Skein.ThreadOne
import Canon.Lemmas.Skein.TubeBand
import Canon.WRT.LinkTrace

/-!
# A ring around a strand in a tube

Around a solid torus of a tube of a link of space there is a ring: a flat annulus whose core is the
meridian of the torus.  Coloured by Chebyshev polynomials it multiplies the threading of the strips
of the tube by the factor of a ring around a strand, and its edges are not linked.

## Main definitions and results

* `FurtherNotions.PlumbingWRT.tubeRing`, `FurtherNotions.PlumbingWRT.tubeStrands`: the ring and the strips.
* `FurtherNotions.PlumbingWRT.thread_append_tubeRing`: the threading of the ring and the strips.
* `FurtherNotions.PlumbingWRT.gaussLinking_ring`: the framing of the ring is zero.
-/

open Set Function Polynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : Knot.Tube K) (j : Fin n)

/-- The ring around the `j`-th solid torus of a tube: a flat annulus in the disc over the parameter
`0`, with the unit circle as core. -/
def tubeRing (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  S j (0, ⟨-(Real.exp (q.2 / 2) * Real.sin (2 * Real.pi * q.1)),
    -(Real.exp (q.2 / 2) * Real.cos (2 * Real.pi * q.1))⟩)

/-- The strand inside the ring: a strip along the `j`-th solid torus of a tube. -/
def tubeStrand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  S j (2 * Real.pi * q.1, ⟨0, -Real.exp (-2 + q.2)⟩)

/-- The strips of a tube, the `j`-th one being the strand inside the ring. -/
def tubeStrands : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  update (fun i q => S i (2 * Real.pi * q.1, (q.2 : ℂ))) j (tubeStrand S j)

variable {S j}

/-- **The chart of a solid torus of a tube.** -/
theorem exists_chart (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3)) (j : Fin n) :
    ∃ T : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T ∧ Injective T ∧
        (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3) T ∧
        range T = range (S j) ∧ (∀ q, T (ringBand q) = tubeRing S j q) ∧
        ∀ q, T (strandBand q) = tubeStrand S j q := by
  obtain ⟨T, hT, hinj, hTo, hTS⟩ := Knot.Tube.exists_solidChart
    (S.sublink ⟨fun _ : Fin 1 => j, fun _ _ _ => Subsingleton.elim _ _⟩)
    (fun _ => hS j)
  have hTS' : ∀ θ u v : ℝ, T ((Circle.exp θ, u), v) = S j (θ, ⟨v, -u⟩) := hTS
  refine ⟨T, hT, hinj, hTo, ?_, fun q => ?_, fun q => ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨⟨z, u⟩, v⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨_, (hTS' θ u v).symm⟩
    · rintro ⟨⟨θ, w⟩, rfl⟩
      refine ⟨((Circle.exp θ, -w.im), w.re), ?_⟩
      rw [hTS', neg_neg]
  · rw [ringBand, verticalBand_apply, Torus.slopeParam, Lens.shell_exp, hTS', tubeRing]
    simp only [Int.cast_zero, mul_zero, zero_mul, Int.cast_one, mul_one, zero_add]
    rw [show 1 / 2 * q.2 = q.2 / 2 by ring]
  · rw [strandBand, verticalBand_apply, Torus.slopeParam, Lens.shell_exp, hTS', tubeStrand]
    simp

/-- The disc coordinate of a point of a circle of radius `r`. -/
theorem norm_discCircle {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(⟨-(r * Real.sin θ), -(r * Real.cos θ)⟩ : ℂ)‖ = r := by
  rw [Complex.norm_def, Complex.normSq_mk, show -(r * Real.sin θ) * -(r * Real.sin θ) +
    -(r * Real.cos θ) * -(r * Real.cos θ) = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring,
    Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hr]

/-- The strips of a tube, with the strand inside the ring, are disjoint embedded annuli. -/
theorem isBandFamily_tubeStrands
    (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3)) :
    IsBandFamily (𝓡 3) (tubeStrands S j) := by
  obtain ⟨T, hT, hinj, hTo, -, -, hs⟩ := exists_chart hS j
  refine (S.isBandFamily (ι := fun i => i) injective_id).update ?_ fun i hi s t s' t' _ _ h =>
    hi (S.injective h).1
  have h := (isBandFamily_ringBand_strandBand.comp_of_preserves hT hinj hTo).reindex
    (σ := fun _ : Fin 1 => 1) fun _ _ _ => Subsingleton.elim _ _
  exact (congrArg (IsBandFamily (𝓡 3)) (funext fun _ => funext hs)).mp h

/-- The ring around a solid torus of a tube is an embedded annulus. -/
theorem isBandFamily_tubeRing (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3)) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => tubeRing S j := by
  obtain ⟨T, hT, hinj, hTo, -, hr, -⟩ := exists_chart hS j
  have h := (isBandFamily_ringBand_strandBand.comp_of_preserves hT hinj hTo).reindex
    (σ := fun _ : Fin 1 => 0) fun _ _ _ => Subsingleton.elim _ _
  exact (congrArg (IsBandFamily (𝓡 3)) (funext fun _ => funext hr)).mp h

/-- The ring misses the strips of the tube. -/
theorem tubeStrands_ne_tubeRing {i : Fin n} {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    tubeStrands S j i (s, t) ≠ tubeRing S j (s', t') := fun h => by
  by_cases hi : i = j
  · subst hi
    rw [tubeStrands, update_self, tubeStrand, tubeRing] at h
    have h1 := congrArg norm (S.injective h).2.1
    rw [norm_discCircle (Real.exp_pos _).le, Complex.norm_def, Complex.normSq_mk, zero_mul,
      zero_add, Real.sqrt_mul_self_eq_abs, abs_neg, Real.abs_exp, Real.exp_eq_exp] at h1
    rw [abs_le] at ht ht'
    linarith [ht.2, ht'.1]
  · rw [tubeStrands, update_of_ne hi] at h
    exact hi (S.injective h).1

/-- The ring, read in a new parameter along its core, and the strips of the tube are disjoint
embedded annuli. -/
theorem isBandFamily_append_ring
    (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3)) {θ : ℝ → ℝ}
    (hθ : IsBandFamily (𝓡 3) fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2)) :
    IsBandFamily (𝓡 3) (Fin.append (tubeStrands S j)
      fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2)) := by
  refine (isBandFamily_tubeStrands hS).append hθ (Set.disjoint_left.2 ?_)
  rintro x ⟨i, s, t, ht, rfl⟩ ⟨_, s', t', ht', h⟩
  exact tubeStrands_ne_tubeRing ht ht' h.symm

/-- The core of the ring runs backwards along the meridian. -/
theorem tubeRing_zero (S : Knot.Tube K) (j : Fin n) (s : ℝ) :
    tubeRing S j (s, 0) = S.meridian j 0 (-(2 * Real.pi * s) - Real.pi / 2) := by
  refine congrArg (fun w => S j (0, w)) ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two, Real.sin_neg, Real.cos_neg, zero_div, Real.exp_zero, one_mul, one_mul]
  exact Complex.mk_eq_add_mul_I _ _

/-- The core of the ring is the meridian. -/
theorem carrier_meridian (S : Knot.Tube K) (j : Fin n) :
    (S.meridian j).carrier = range fun s => tubeRing S j (s, 0) := by
  have hpi := Real.two_pi_pos
  ext x
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨(-t - Real.pi / 2) / (2 * Real.pi), ?_⟩
    beta_reduce
    rw [tubeRing_zero, mul_div_cancel₀ _ hpi.ne', Subsingleton.elim i 0]
    congr 1
    ring
  · rintro ⟨s, rfl⟩
    exact ⟨0, _, (tubeRing_zero S j s).symm⟩

/-- The circle of radius `r` of the disc of a tube over the parameter `0`. -/
theorem contDiff_discCircle (S : Knot.Tube K) (j : Fin n) (r : ℝ) :
    ContDiff ℝ ∞ fun θ : ℝ => S j (0, ⟨-(r * Real.sin θ), -(r * Real.cos θ)⟩) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => ((0 : ℝ), (⟨-(r * Real.sin θ), -(r * Real.cos θ)⟩ : ℂ)) := by
    refine contDiff_const.prodMk ?_
    have e : (fun θ : ℝ => (⟨-(r * Real.sin θ), -(r * Real.cos θ)⟩ : ℂ)) =
        fun θ => ((-(r * Real.sin θ) : ℝ) : ℂ) + ((-(r * Real.cos θ) : ℝ) : ℂ) * Complex.I := by
      funext θ
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin).neg).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_cos).neg).mul
        contDiff_const)
  exact contMDiff_iff_contDiff.1 ((S.contMDiff_self j).comp h1.contMDiff)

/-- Two concentric circles in the disc of a tube are not linked. -/
theorem linkingIntegral_discCircle (S : Knot.Tube K) (j : Fin n) {r r' : ℝ} (hr : 0 < r)
    (h : r < r') :
    Knot.linkingIntegral (fun θ : ℝ => S j (0, ⟨-(r' * Real.sin θ), -(r' * Real.cos θ)⟩))
      (fun θ : ℝ => S j (0, ⟨-(r * Real.sin θ), -(r * Real.cos θ)⟩)) = 0 := by
  refine Knot.linkingIntegral_eq_zero_of_disc
    ((contDiff_discCircle S j r').of_le (by exact_mod_cast le_top))
    (fun θ => by simp only [Real.sin_add_two_pi, Real.cos_add_two_pi])
    ((contDiff_discCircle S j r).of_le (by exact_mod_cast le_top))
    (D := fun w => S j (0, (r : ℂ) * (-Complex.I * (starRingEnd ℂ) w))) ?_ (fun θ => ?_) ?_
  · refine ((S.contMDiff_self j).continuous.comp (continuous_const.prodMk ?_)).continuousOn
    exact continuous_const.mul (continuous_const.mul Complex.continuous_conj)
  · congr 2
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · rintro w hw ⟨θ, hθ⟩
    have h1 := congrArg norm (S.injective hθ).2.1
    have h2 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    rw [norm_discCircle (hr.trans h).le, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
    nlinarith

/-- The edges of the ring, read in any parameter along its core, are not linked. -/
theorem gaussLinking_ring (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3))
    {θ : ℝ → ℝ}
    (hθ : IsBandFamily (𝓡 3) fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2))
    (hsurj : ∀ u, ∃ s, ∃ k : ℤ, θ s = u + k) :
    GaussLinking.gaussLinking 1
        (edgeCurve (fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2)) 0 1)
        (edgeCurve (fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2)) 0 (-1)) = 0 := by
  have hr := isBandFamily_tubeRing (j := j) hS
  have hset : bandSet (fun (_ : Fin 1) (q : ℝ × ℝ) => tubeRing S j (θ q.1, q.2)) =
      bandSet fun _ : Fin 1 => tubeRing S j := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, θ s, t, ht, rfl⟩
    · rintro ⟨i, u, t, ht, rfl⟩
      obtain ⟨s, k, hs⟩ := hsurj u
      refine ⟨i, s, t, ht, ?_⟩
      show tubeRing S j (θ s, t) = _
      rw [hs]
      exact apply_add_int_of_periodic (hr.2.1 0) k _ t
  have h1 := hr.framingIntegral_eq_of_bandSet_eq hθ hset
  rw [framingIntegral, framingIntegral, Fin.sum_univ_one, Fin.sum_univ_one] at h1
  rw [h1]
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have h2 := GaussLinking.gaussLinking_comp_mul_left hpi (2 * Real.pi)
    (fun θ => Knot.coords3 (S j (0, ⟨-(Real.exp (1 / 2) * Real.sin θ),
      -(Real.exp (1 / 2) * Real.cos θ)⟩)))
    (fun θ => Knot.coords3 (S j (0, ⟨-(Real.exp (-1 / 2) * Real.sin θ),
      -(Real.exp (-1 / 2) * Real.cos θ)⟩)))
  rw [div_self hpi] at h2
  exact h2.trans (linkingIntegral_discCircle S j (Real.exp_pos _)
    (Real.exp_lt_exp.2 (by norm_num)))

/-- **The ring around a coloured strand.** -/
theorem thread_append_tubeRing (hS : S.PreservesOrientation (Manifold.Orientation.euclidean 3))
    {R : Type*} [CommRing R] (A : Rˣ) (c : Fin (n + 1) → ℕ) :
    threadFamily (Manifold.Orientation.euclidean 3) A (fun i => Chebyshev.S R (c i))
        (Fin.append (tubeStrands S j) fun _ : Fin 1 => tubeRing S j) =
      ringValue A (c j.castSucc) (c (Fin.last n)) •
        threadFamily (Manifold.Orientation.euclidean 3) A
          (fun i => Chebyshev.S R (c (Fin.castSucc i))) (tubeStrands S j) := by
  obtain ⟨T, hT, hinj, hTo, hrange, hr, hs⟩ := exists_chart hS j
  have hb : IsBandFamily (𝓡 3) (Fin.append (tubeStrands S j) fun _ : Fin 1 => tubeRing S j) :=
    isBandFamily_append_ring (θ := id) hS (isBandFamily_tubeRing hS)
  have hleft : ∀ i : Fin n, Fin.append (tubeStrands S j) (fun _ : Fin 1 => tubeRing S j)
      (Fin.castSucc i) = tubeStrands S j i := fun i => Fin.append_left _ _ i
  have hright : Fin.append (tubeStrands S j) (fun _ : Fin 1 => tubeRing S j) (Fin.last n) =
      tubeRing S j := Fin.append_right _ _ 0
  have h := thread_update_ringBand (Manifold.Orientation.euclidean 3) A hT hinj hTo hb
    (i₁ := Fin.last n) (i₂ := Fin.castSucc j) (Fin.castSucc_lt_last j).ne' (fun q => ?_)
    (fun q => ?_) (fun i hi hi' => ?_) (fun i => Chebyshev.S R (c i)) rfl
    (Chebyshev.S R (c (Fin.last n)))
  · rw [update_eq_self] at h
    rw [h, ringValue]
    congr 1
    rw [← threadFamily_comp_embedding _ A Fin.castSuccEmb _ fun i hi => ?_]
    · congr 1
      · funext i
        simp [(Fin.castSucc_lt_last i).ne]
      · funext i
        exact hleft i
    · induction i using Fin.lastCases with
      | last => rw [update_self]
      | cast i => exact absurd ⟨i, rfl⟩ hi
  · rw [hright, hr]
  · rw [hleft, hs, tubeStrands, update_self]
  · rw [hrange]
    induction i using Fin.lastCases with
    | last => exact absurd rfl hi
    | cast i =>
      have hij : i ≠ j := fun h => hi' (congrArg _ h)
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨t, w⟩, rfl⟩ ⟨⟨s, t'⟩, -, h⟩
      rw [hleft, tubeStrands, update_of_ne hij] at h
      exact hij (S.injective h).1

end FurtherNotions.PlumbingWRT
