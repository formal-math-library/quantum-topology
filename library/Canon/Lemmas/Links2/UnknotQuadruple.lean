/-
Two framings of the unknot on the torus of two angles.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Slope

/-!
# Two framings of the unknot

On the torus of two angles `x`, `y` the circles `y = 0` and `x = 0` are a diagram of the
three-sphere with an unknot whose meridian is `x = 0`. The framing `m` is the circle
`y = m x + π / 2`, and the circle `y = k x - π / 2` is another copy of the framing `k`. The two
framings are a triple of one two-handle with `y = 0` exactly if `k` is `m + 1` or `m - 1`.

## Main definitions

* `Published2.UnknotQuadruple.framing k`: the circle `y = k x - π / 2`.

## Main results

* `Published2.UnknotQuadruple.isTwoHandleTriple_framings`: the triple of two framings.
* `Published2.UnknotQuadruple.isTwoHandleTriple_meridian`: the triple of a framing and the meridian.
-/

open scoped Real ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FramedUnknot FloerAnalysis.TorusCircles

noncomputable section

namespace Published2.UnknotQuadruple

/-- The circle `y = k x - π / 2`. -/
def framing (k : ℤ) : Fin 1 → Circle → AngleTorus :=
  graphCurve fun u => Circle.exp (-(π / 2)) * u ^ k

/-- The height of the framing. -/
theorem height_exp (k : ℤ) (θ : ℝ) :
    Circle.exp (-(π / 2)) * Circle.exp θ ^ k = Circle.exp (-(π / 2) + k * θ) := by
  rw [exp_zpow, Circle.exp_add]

/-- The velocity of the framing. -/
theorem velocity_framing (k : ℤ) (i : Fin 1) (s : Circle) :
    velocity (framing k i) s = 1 + k * Complex.I := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective s
  have h : HasDerivAt (fun θ : ℝ => -(π / 2) + k * θ) k x := by
    simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).const_add (-(π / 2))
  exact (velocity_graphCurve (height_exp k) i h).trans (by simp)

/-- The points of the framing. -/
theorem mem_range_framing {k : ℤ} {q : AngleTorus} :
    q ∈ range (framing k 0) ↔ q.2 = Circle.exp (-(π / 2)) * q.1 ^ k :=
  mem_range_graphCurve

/-- The basepoint is off the framing. -/
theorem point_notMem_framing (k : ℤ) : point ∉ range (framing k 0) := by
  rw [mem_range_framing]
  intro h
  have h' : Circle.exp π = Circle.exp (-(π / 2) + k * π) := h.trans (height_exp k π)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h'
  have h1 : (3 - 2 * k : ℝ) = 4 * n := by
    have hpi := Real.pi_pos
    refine mul_left_cancel₀ hpi.ne' ?_
    linarith
  have h2 : (3 - 2 * k : ℤ) = 4 * n := by exact_mod_cast h1
  omega

/-- The framing as an attaching family. -/
theorem attaching_framing (k : ℤ) : IsAttachingFamily (framing k) point :=
  attaching (isSmoothEmbedding_graphCurve (height_exp k) (by fun_prop) 0)
    (fun _ hp _ hq => (isPreconnected_compl_graphCurve (by fun_prop) 0).subset_connectedComponentIn
      hq Subset.rfl hp) (point_notMem_framing k)

/-- The common point of the framing and the meridian. -/
theorem inter_framing_curveB (k : ℤ) :
    range (framing k 0) ∩ range (curveB 0) = {AngleTorus.mk 1 (Circle.exp (-(π / 2)))} := by
  ext q
  rw [mem_inter_iff, curveB, mem_range_longitudeCurve, mem_range_framing, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h2 (h1.trans (by rw [h2, one_zpow, mul_one]; rfl))
  · rintro rfl
    exact ⟨(by rw [one_zpow, mul_one] :
      Circle.exp (-(π / 2)) = Circle.exp (-(π / 2)) * (1 : Circle) ^ k), rfl⟩

/-- The two copies of the framings meet where a power of the first angle is a half turn. -/
theorem curveC_eq_framing_iff {m k : ℤ} {s t : Circle} :
    curveC m 0 s = framing k 0 t ↔ s = t ∧ s ^ (k - m) = Circle.exp π := by
  have h (u : Circle) : Circle.exp (π / 2) * u ^ m = Circle.exp (-(π / 2)) * u ^ k ↔
      u ^ (k - m) = Circle.exp π := by
    have hpi : Circle.exp π = Circle.exp (π / 2) * Circle.exp (π / 2) := by
      rw [← Circle.exp_add, add_halves]
    rw [Circle.exp_neg, eq_inv_mul_iff_mul_eq, zpow_sub, mul_inv_eq_iff_eq_mul, hpi, mul_assoc,
      eq_comm]
  constructor
  · intro e
    obtain rfl : s = t := congrArg Prod.fst e
    exact ⟨rfl, (h s).1 (congrArg Prod.snd e)⟩
  · rintro ⟨rfl, e⟩
    exact Prod.ext rfl ((h s).2 e)

/-- For neighbouring numbers the two framings meet once. -/
theorem setOf_curveC_eq_framing {m k : ℤ} (h : IsUnit (k - m)) :
    {p : Circle × Circle | curveC m 0 p.1 = framing k 0 p.2} = {(Circle.exp π, Circle.exp π)} := by
  have hinv : (Circle.exp π)⁻¹ = Circle.exp π := by
    rw [inv_eq_iff_mul_eq_one, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have key (u : Circle) : u ^ (k - m) = Circle.exp π ↔ u = Circle.exp π := by
    rcases Int.isUnit_iff.1 h with h | h
    · rw [h, zpow_one]
    · rw [h, zpow_neg_one, inv_eq_iff_eq_inv, hinv]
  ext p
  rw [mem_ofPred_eq, curveC_eq_framing_iff, key, mem_singleton_iff, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans h2.symm, h1⟩⟩

/-- The two framings cross once, with the sign given by their difference. -/
theorem algebraicIntersection_framings {m k : ℤ} (h : IsUnit (k - m)) :
    algebraicIntersection (curveC m 0) (framing k 0) = k - m := by
  rw [algebraicIntersection, setOf_curveC_eq_framing h, finsum_mem_singleton, crossingSign,
    velocity_curveC, velocity_framing]
  have him : ((starRingEnd ℂ) (1 + m * Complex.I) * (1 + k * Complex.I)).im = (k - m : ℤ) := by
    simp
    ring
  rw [him]
  rcases Int.isUnit_iff.1 h with h | h <;> simp [h]

/-- The framing crosses the meridian once, positively. -/
theorem algebraicIntersection_framing_curveB (k : ℤ) :
    algebraicIntersection (framing k 0) (curveB 0) = 1 := by
  have hset : {p : Circle × Circle | framing k 0 p.1 = curveB 0 p.2} =
      {((1 : Circle), Circle.exp (-(π / 2)))} := by
    ext p
    constructor
    · intro h
      have h1 : p.1 = (1 : Circle) := congrArg Prod.fst (show framing k 0 p.1 = curveB 0 p.2 from h)
      have h2 : Circle.exp (-(π / 2)) * p.1 ^ k = p.2 :=
        congrArg Prod.snd (show framing k 0 p.1 = curveB 0 p.2 from h)
      exact Prod.ext h1 (by rw [← h2, h1, one_zpow, mul_one])
    · rintro rfl
      exact Prod.ext rfl (by rw [one_zpow, mul_one] :
        Circle.exp (-(π / 2)) * (1 : Circle) ^ k = Circle.exp (-(π / 2)))
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, velocity_framing, curveB,
    velocity_longitudeCurve]
  simp

/-- No point lies on the meridian and on both framings. -/
theorem inter_curveB_framings (m k : ℤ) :
    range (curveB 0) ∩ range (curveC m 0) ∩ range (framing k 0) = ∅ := by
  rw [inter_curveB_curveC]
  refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
  obtain ⟨rfl, h⟩ := hq
  have h' : Circle.exp (π / 2) = Circle.exp (-(π / 2)) := (mem_range_framing.1 h).trans (by
    rw [show (AngleTorus.mk 1 (Circle.exp (π / 2))).1 = 1 from rfl, one_zpow, mul_one])
  refine exp_pi_ne_one ?_
  rw [← add_halves π, Circle.exp_add]
  nth_rw 1 [h']
  rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero]

/-- Three circles in general position on a surface of genus one are the triple of one two-handle
exactly if the second and the third one meet once. -/
theorem isTwoHandleTriple_iff_ncard {a b c : Fin 1 → Circle → AngleTorus} {z : AngleTorus}
    (h : IsPointedTriple a b c z) :
    IsTwoHandleTriple a b c z 1 ↔ (range (b 0) ∩ range (c 0)).ncard = 1 := by
  constructor
  · rintro ⟨-, σ, L, hL, -, h1, -⟩
    have := h1 0 (by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hL
      rw [hi, Finset.mem_singleton]
      exact Subsingleton.elim _ _)
    rwa [Subsingleton.elim (σ 0) 0] at this
  · exact fun h1 => ⟨h, 1, Finset.univ, rfl, fun i j hj => absurd (Subsingleton.elim _ _) hj,
      fun i _ => Subsingleton.elim 0 i ▸ h1, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- The circle `y = 0` and the framing cross transversally. -/
theorem isTransversePair_framing (k : ℤ) : IsTransversePair curveA (framing k) := by
  intro i j s t e
  have hk : k ≠ 0 := by
    rintro rfl
    have h : (1 : Circle) = Circle.exp (-(π / 2)) * t ^ (0 : ℤ) := congrArg Prod.snd e
    rw [zpow_zero, mul_one, Circle.exp_neg, eq_comm, inv_eq_one] at h
    exact exp_half_pi_ne_one h
  rw [crossingSign, curveA, velocity_meridianCurve, velocity_framing]
  rcases lt_or_gt_of_ne hk with h | h <;> simp [h]

/-- The circle `y = 0`, a framing and the meridian are in general position. -/
theorem isPointedTriple_meridian (k : ℤ) : IsPointedTriple curveA (framing k) curveB point := by
  obtain ⟨hS, ha, hb, -, hab, -, -, -⟩ := isPointedTriple 0
  refine ⟨hS, ha, attaching_framing k, hb, isTransversePair_framing k, hab, fun i j s t _ => ?_, ?_⟩
  · rw [crossingSign, curveB, velocity_longitudeCurve, velocity_framing]
    simp
  · simp only [circleSet_fin_one]
    rw [inter_assoc, inter_framing_curveB]
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, rfl⟩ := hq
    have h2 : Circle.exp (-(π / 2)) = 1 := mem_range_meridianCurve.1 h1
    rw [Circle.exp_neg, inv_eq_one] at h2
    exact exp_half_pi_ne_one h2

/-- The circle `y = 0`, a framing and the meridian are the triple of one two-handle. -/
theorem isTwoHandleTriple_meridian (k : ℤ) :
    IsTwoHandleTriple curveA (framing k) curveB point 1 := by
  rw [isTwoHandleTriple_iff_ncard (isPointedTriple_meridian k), inter_framing_curveB,
    ncard_singleton]

/-- The circle `y = 0` and two neighbouring framings are the triple of one two-handle. -/
theorem isTwoHandleTriple_framings {m k : ℤ} (h : IsUnit (k - m)) :
    IsTwoHandleTriple curveA (curveC m) (framing k) point 1 := by
  have hset : range (curveC m 0) ∩ range (framing k 0) = {curveC m 0 (Circle.exp π)} := by
    have hp (s t : Circle) :
        curveC m 0 s = framing k 0 t ↔ s = Circle.exp π ∧ t = Circle.exp π := by
      have := Set.ext_iff.1 (setOf_curveC_eq_framing h) (s, t)
      rwa [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq] at this
    ext q
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      rw [((hp s t).1 ht.symm).1]
      rfl
    · rintro rfl
      exact ⟨⟨_, rfl⟩, _, ((hp _ _).2 ⟨rfl, rfl⟩).symm⟩
  obtain ⟨hS, ha, -, hc, -, hac, -, -⟩ := isPointedTriple m
  refine (isTwoHandleTriple_iff_ncard ⟨hS, ha, hc, attaching_framing k, hac,
    isTransversePair_framing k, fun i j s t _ => ?_, ?_⟩).2 (by rw [hset, ncard_singleton])
  · rw [crossingSign, velocity_curveC, velocity_framing]
    have him : ((starRingEnd ℂ) (1 + m * Complex.I) * (1 + k * Complex.I)).im = (k - m : ℤ) := by
      simp
      ring
    rw [him]
    rcases Int.isUnit_iff.1 h with h | h <;> simp [h]
  · simp only [circleSet_fin_one]
    rw [inter_assoc, hset]
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, rfl⟩ := hq
    have h2 : Circle.exp (π / 2) * Circle.exp π ^ m = 1 := mem_range_meridianCurve.1 h1
    rw [framing_exp] at h2
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
    have h3 : (1 + 2 * m : ℝ) = 4 * n := by
      have hpi := Real.pi_pos
      refine mul_left_cancel₀ hpi.ne' ?_
      linarith
    have h4 : (1 + 2 * m : ℤ) = 4 * n := by exact_mod_cast h3
    omega

/-- If the circle `y = 0` and two framings are the triple of one two-handle then the framings are
neighbouring numbers. -/
theorem isUnit_sub_of_isTwoHandleTriple {m k : ℤ}
    (h : IsTwoHandleTriple curveA (curveC m) (framing k) point 1) : IsUnit (k - m) := by
  obtain ⟨q, hq⟩ := ncard_eq_one.1 ((isTwoHandleTriple_iff_ncard h.1).1 h)
  have hmem (s : Circle) (hs : s ^ (k - m) = Circle.exp π) : curveC m 0 s = q := by
    have : curveC m 0 s ∈ range (curveC m 0) ∩ range (framing k 0) :=
      ⟨⟨s, rfl⟩, s, (curveC_eq_framing_iff.2 ⟨rfl, hs⟩).symm⟩
    rwa [hq] at this
  obtain ⟨⟨s, hs⟩, t, ht⟩ : q ∈ range (curveC m 0) ∩ range (framing k 0) := hq ▸ rfl
  have hpow := (curveC_eq_framing_iff.1 (hs.trans ht.symm)).2
  have hm : k - m ≠ 0 := fun h0 => exp_pi_ne_one (by rw [← hpow, h0, zpow_zero])
  have h1 := hmem (s * Circle.exp (2 * π / (k - m : ℤ))) (by
    rw [mul_zpow, exp_zpow, mul_div_cancel₀ _ (by exact_mod_cast hm), Circle.exp_two_pi, mul_one,
      hpow])
  have h2 : Circle.exp (2 * π / (k - m : ℤ)) = 1 :=
    mul_eq_left.1 (congrArg Prod.fst (h1.trans hs.symm))
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
  have hpi := Real.pi_pos
  have hmr : ((k - m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hm
  have h3 : ((k - m : ℤ) : ℝ) * n = 1 := by
    field_simp at hn
    linarith
  exact IsUnit.of_mul_eq_one n (by exact_mod_cast h3)

end Published2.UnknotQuadruple

end
