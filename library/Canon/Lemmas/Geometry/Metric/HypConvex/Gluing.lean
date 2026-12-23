/-
Gluing two comparison triangles along a side.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Basic

/-!
# Gluing comparisons

Let `a, b, c` lie in a hyperbolically convex ball and let `b` lie between a point `z` and `c`.
If the distance from `z` is hyperbolically convex along the segment from `a` to `b`, then it is so
along the segment from `a` to `c`: some path from `z` through `[a, b]` is short enough.

## Main results

* `HypConvex.IsHypBall.below_glue`.
-/

open Real Set Metric Filter
open scoped Topology

namespace HypConvex

variable {X : Type*} [MetricSpace X] {x z a b c : X} {r : ℝ} {e g : ℝ → X}

/-- The hyperbolic law of cosines has a solution: the third side is within the triangle bounds. -/
theorem sq_le_of_triangle {u v l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 < l) (h₁ : v ≤ u + l)
    (h₂ : u ≤ v + l) (h₃ : l ≤ u + v) :
    ((cosh v - cosh u * cosh l) / sinh l) ^ 2 ≤ cosh u ^ 2 - 1 := by
  have hs : 0 < sinh l := sinh_pos_iff.2 hl
  rw [← sinh_sq, div_pow, div_le_iff₀ (by positivity), ← mul_pow]
  refine sq_le_sq' ?_ ?_
  · have : cosh (u - l) ≤ cosh v := cosh_le_cosh.2 <| by
      rw [abs_of_nonneg hv, abs_le]; constructor <;> linarith
    rw [cosh_sub] at this
    linarith
  · have : cosh v ≤ cosh (u + l) := cosh_le_cosh.2 <| by
      rw [abs_of_nonneg hv, abs_of_nonneg (by positivity)]; linarith
    rw [cosh_add] at this
    linarith

/-- `cosh` of a sum of distances is monotone in bounds on the two `cosh`. -/
theorem cosh_add_le {d₁ d₂ f K A B : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hf : cosh d₁ ≤ f)
    (hK : cosh d₂ ≤ K) (hA : f ^ 2 - 1 ≤ A) (hB : K ^ 2 - 1 ≤ B) :
    cosh (d₁ + d₂) ≤ f * K + √A * √B := by
  have e : ∀ {d f A : ℝ}, 0 ≤ d → cosh d ≤ f → f ^ 2 - 1 ≤ A → sinh d ≤ √A := fun {d f A} hd hf hA =>
    le_sqrt_of_sq_le <| by
      rw [sinh_sq]; linarith [pow_le_pow_left₀ (cosh_pos d).le hf 2]
  rw [cosh_add]
  exact add_le_add (mul_le_mul hf hK (cosh_pos _).le ((cosh_pos _).le.trans hf))
    (mul_le_mul (e h₁ hf hA) (e h₂ hK hB) (sinh_nonneg_iff.2 h₂) (sqrt_nonneg _))

/-- **Gluing.** If `b` is between `z` and `c` and the distance from `z` is hyperbolically convex
along `[a, b]`, it is so along `[a, c]`. -/
theorem IsHypBall.below_glue (hB : IsHypBall x r) (he : IsSegment e a b) (hg : IsSegment g a c)
    (hme : MapsTo e (Icc 0 1) (ball x r)) (hmg : MapsTo g (Icc 0 1) (ball x r))
    (hz : dist z c = dist z b + dist b c) (hze : Below z e (dist a b)) :
    Below z g (dist a c) := fun t ht => by
  rw [hg.zero, hg.one]
  set L := dist a c with hLdef
  rcases (dist_nonneg : 0 ≤ L).eq_or_lt with hL | hL
  · simp [hLdef, ← hL]
  have hsL : 0 < sinh L := sinh_pos_iff.2 hL
  set s := t * L with hs
  have hsL' : (1 - t) * L = L - s := by rw [hs]; ring
  rw [hsL']
  rcases eq_or_ne a b with hab | hab
  · subst hab
    have h1 : dist z (g t) ≤ dist z a + s := by
      refine (dist_triangle z a (g t)).trans_eq ?_
      rw [hg.dist_left ht]
    have h2 : cosh (dist z (g t)) ≤ cosh (dist z a + s) := cosh_le_cosh.2 <| by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg
        (mul_nonneg ht.1 hL.le))]
      exact h1
    refine (mul_le_mul_of_nonneg_right h2 hsL.le).trans_eq ?_
    rw [hz, ← hLdef, cosh_add, cosh_add, sinh_sub]
    ring
  set l := dist a b with hldef
  have hl : 0 < l := dist_pos.2 hab
  have hsl : 0 < sinh l := sinh_pos_iff.2 hl
  set α := cosh (dist z a) with hαdef
  set β := (cosh (dist z b) - α * cosh l) / sinh l with hβdef
  set pc := cosh L with hpc
  set qc := (pc * cosh l - cosh (dist b c)) / sinh l with hqc
  set rc := √(pc ^ 2 - qc ^ 2 - 1) with hrc
  have hβ : β ^ 2 ≤ α ^ 2 - 1 :=
    sq_le_of_triangle dist_nonneg dist_nonneg hl (dist_triangle z a b)
      (by rw [hldef, dist_comm a b]; exact dist_triangle z b a)
      (by rw [hldef, dist_comm z a]; exact dist_triangle a z b)
  have hrc2 : rc ^ 2 = pc ^ 2 - qc ^ 2 - 1 := by
    refine sq_sqrt ?_
    have := sq_le_of_triangle (u := L) (v := dist b c) dist_nonneg dist_nonneg hl
      (by rw [add_comm]; exact dist_triangle_left b c a)
      (by rw [add_comm]; exact dist_triangle a b c)
      (by exact dist_triangle_right a b c)
    rw [← neg_sq, ← neg_div, neg_sub] at this
    rw [hqc, hpc]
    linarith
  set lam := sinh (L - s) / sinh L with hlamdef
  set μ := sinh s / sinh L with hμdef
  have hs0 : 0 ≤ s := mul_nonneg ht.1 hL.le
  have hsle : s ≤ L := by rw [hs]; exact mul_le_of_le_one_left hL.le ht.2
  have hlam : 0 ≤ lam := div_nonneg (sinh_nonneg_iff.2 (sub_nonneg.2 hsle)) hsL.le
  have hμ : 0 ≤ μ := div_nonneg (sinh_nonneg_iff.2 hs0) hsL.le
  have hp : lam + μ * pc = cosh s := by
    rw [hlamdef, hμdef, hpc]; field_simp; rw [sinh_sub]; ring
  have hμL : μ ^ 2 * (pc ^ 2 - 1) = cosh s ^ 2 - 1 := by
    rw [hpc, ← sinh_sq, ← sinh_sq, hμdef, ← mul_pow, div_mul_cancel₀ _ hsL.ne']
  have ef : α * cosh l + β * sinh l = cosh (dist z b) := by
    rw [hβdef]; field_simp; ring
  have eK : pc * cosh l - qc * sinh l = cosh (dist b c) := by
    rw [hqc]; field_simp; ring
  suffices h : ∀ ε ∈ Ioc (0 : ℝ) 1, cosh (dist z (g t)) ≤ lam * α + μ *
      (cosh (dist z b) * cosh (dist b c) +
        √((α * sinh l + β * cosh l) ^ 2 + (α ^ 2 - β ^ 2 - 1 + ε)) *
          √((pc * sinh l - qc * cosh l) ^ 2 + rc ^ 2)) by
    have hlim : Tendsto (fun ε => lam * α + μ * (cosh (dist z b) * cosh (dist b c) +
        √((α * sinh l + β * cosh l) ^ 2 + (α ^ 2 - β ^ 2 - 1 + ε)) *
          √((pc * sinh l - qc * cosh l) ^ 2 + rc ^ 2))) (𝓝[>] (0 : ℝ))
        (𝓝 (lam * α + μ * cosh (dist z c))) := by
      refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
      have e1 : (α * sinh l + β * cosh l) ^ 2 + (α ^ 2 - β ^ 2 - 1 + 0) =
          sinh (dist z b) ^ 2 := by
        rw [sinh_sq, ← ef]; linear_combination (β ^ 2 - α ^ 2) * cosh_sq_sub_sinh_sq l
      have e2 : (pc * sinh l - qc * cosh l) ^ 2 + rc ^ 2 = sinh (dist b c) ^ 2 := by
        rw [sinh_sq, ← eK, hrc2]; linear_combination (qc ^ 2 - pc ^ 2) * cosh_sq_sub_sinh_sq l
      rw [e1, e2, sqrt_sq (sinh_nonneg_iff.2 dist_nonneg),
        sqrt_sq (sinh_nonneg_iff.2 dist_nonneg), hz, cosh_add]
    have := ge_of_tendsto hlim (eventually_of_mem (Ioc_mem_nhdsGT one_pos) h)
    calc cosh (dist z (g t)) * sinh L ≤ (lam * α + μ * cosh (dist z c)) * sinh L :=
          mul_le_mul_of_nonneg_right this hsL.le
      _ = _ := by rw [hlamdef, hμdef]; field_simp
  intro ε hε
  set R := √(α ^ 2 - β ^ 2 - 1 + ε) with hR
  have hRpos : 0 < R := sqrt_pos.2 (by linarith [hε.1])
  have hR2 : R ^ 2 = α ^ 2 - β ^ 2 - 1 + ε := sq_sqrt (by linarith [hε.1])
  obtain ⟨v, hv, hle⟩ := exists_broken_le (α := α) (β := β) (R := R) (l := l) (pc := pc)
    (qc := qc) (rc := rc) hRpos hl.le (cosh_pos _).le (by linarith [hε.2]) hlam hμ
    (sqrt_nonneg _) (eK ▸ (cosh_pos _).le)
  rw [ef, eK, hR2] at hle
  refine le_trans ?_ hle
  have hu : v / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hl.le, (div_le_one hl).2 hv.2⟩
  have hvl : v / l * l = v := div_mul_cancel₀ v hl.ne'
  have hvl' : (1 - v / l) * l = l - v := by rw [sub_mul, one_mul, hvl]
  have h1 : cosh (dist z (e (v / l))) ≤ α * cosh v + β * sinh v := by
    have := hze _ hu
    rw [he.zero, he.one, hvl, hvl'] at this
    refine le_of_mul_le_mul_right (this.trans_eq ?_) hsl
    rw [hβdef, sinh_sub]; field_simp; ring
  have hgb : cosh (dist (g t) b) ≤ lam * cosh l + μ * cosh (dist b c) := by
    have := hB.below hg hmg (he.one ▸ hme (right_mem_Icc.2 zero_le_one)) t ht
    rw [hg.zero, hg.one, ← hLdef, ← hs, hsL', dist_comm b a, ← hldef, dist_comm b] at this
    refine le_of_mul_le_mul_right (this.trans_eq ?_) hsL
    rw [hlamdef, hμdef]; field_simp
  have h2 : cosh (dist (e (v / l)) (g t)) ≤
      (lam + μ * pc) * cosh v - μ * qc * sinh v := by
    have := hB.below he hme (hmg ht) _ hu
    rw [he.zero, he.one, ← hldef, hvl, hvl', dist_comm (g t) a, hg.dist_left ht, ← hs, ← hp,
      dist_comm (g t) (e _)] at this
    refine le_of_mul_le_mul_right ((this.trans ?_)) hsl
    have h3 := mul_le_mul_of_nonneg_left hgb (sinh_nonneg_iff.2 hv.1)
    refine (add_le_add le_rfl h3).trans_eq ?_
    rw [← eK, sinh_sub]; ring
  calc cosh (dist z (g t)) ≤ cosh (dist z (e (v / l)) + dist (e (v / l)) (g t)) :=
        cosh_le_cosh.2 <| by
          rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
          exact dist_triangle _ _ _
    _ ≤ _ := cosh_add_le dist_nonneg dist_nonneg h1 h2 ?_ ?_
  · have : (α * cosh v + β * sinh v) ^ 2 =
        (α * sinh v + β * cosh v) ^ 2 + (α ^ 2 - β ^ 2) := by
      linear_combination (α ^ 2 - β ^ 2) * cosh_sq_sub_sinh_sq v
    linarith [hε.1]
  · refine le_of_eq ?_
    rw [mul_pow μ rc, hrc2]
    linear_combination (((lam + μ * pc) ^ 2 - (μ * qc) ^ 2)) * cosh_sq_sub_sinh_sq v -
      hμL + (lam + μ * pc + cosh s) * hp

end HypConvex
