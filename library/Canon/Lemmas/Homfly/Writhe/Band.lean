/-
Uniformly thin bands along families of closed curves.
-/
import Canon.Lemmas.Analysis.NormalBand
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Thin bands along families of closed curves

A family `F u j (t, a)` of strips, periodic in `t`, whose centre lines `a = 0` are disjoint
embedded curves and whose derivative across the centre line is nowhere tangent to it, is
injective for all small `|a|`, uniformly in the parameter `u ∈ [0, 1]`.

## Main results

* `Homfly.Writhe.exists_pos_forall_band_eq`: the uniform injectivity.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function
open scoped ContDiff

/-- A family of strips periodic in the first variable, with disjoint embedded centre lines and
derivative across them nowhere tangent to them, is jointly injective on thin strips, uniformly
in the parameter. -/
theorem exists_pos_forall_band_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (F : Fin n → ℝ × ℝ × ℝ → G) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hper : ∀ i u t a, F i (u, t + 1, a) = F i (u, t, a))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F i (u, s, 0) = F j (u, t, 0) →
      i = j ∧ ∃ k : ℤ, s - t = k)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, LinearIndependent ℝ
      ![deriv (fun t' => F i (u, t', 0)) t, deriv (fun a => F i (u, t, a)) 0]) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t a b, |a| ≤ ε → |b| ≤ ε →
      F i (u, s, a) = F j (u, t, b) → i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k := by
  -- the strips together with their parameter
  set Φ : Fin n → ℝ × ℝ × ℝ → ℝ × G := fun i x => (x.1, F i x) with hΦ
  set τ : ℤ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k x => (x.1, x.2.1 + k, x.2.2) with hτ
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1) with hK
  have hperk : ∀ i u t a (k : ℤ), F i (u, t + k, a) = F i (u, t, a) := fun i u t a k => by
    simpa using (show Periodic (fun t => F i (u, t, a)) 1 from fun t => hper i u t a).int_mul k t
  have hloc : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ InjOn (Φ i) U ∧ (u, t, (0 : ℝ)) ∈ U := by
    intro i u hu t
    have hs : HasStrictFDerivAt (Φ i)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (fderiv ℝ (F i) (u, t, 0))) (u, t, 0) :=
      hasStrictFDerivAt_fst.prodMk ((hF i).contDiffAt.hasStrictFDerivAt one_ne_zero)
    have hinj' : Injective ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (fderiv ℝ (F i) (u, t, 0))) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y, w⟩ hq
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        Prod.mk_eq_zero] at hq
      obtain ⟨rfl, hq⟩ := hq
      have hd := ((hF i).differentiable one_ne_zero (u, t, 0)).hasFDerivAt
      have e1 : HasDerivAt (fun t' : ℝ => ((u, t', 0) : ℝ × ℝ × ℝ)) (0, 1, 0) t :=
        (hasDerivAt_const t u).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
      have e2 : HasDerivAt (fun a : ℝ => ((u, t, a) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) u).prodMk
          ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))
      have h1 : deriv (fun t' => F i (u, t', 0)) t = fderiv ℝ (F i) (u, t, 0) (0, 1, 0) :=
        (hd.comp_hasDerivAt t e1).deriv
      have h2 : deriv (fun a => F i (u, t, a)) 0 = fderiv ℝ (F i) (u, t, 0) (0, 0, 1) :=
        (hd.comp_hasDerivAt 0 e2).deriv
      have h3 := LinearIndependent.pair_iff.1 (hind u hu i t) y w (by
        rw [h1, h2, ← map_smul, ← map_smul, ← map_add]
        simpa using hq)
      simp [h3.1, h3.2]
    obtain ⟨U, hU, hUi⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hs hinj'
    obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hUi.mono hVU, hV⟩
  obtain ⟨ε, hε, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift (Φ := Φ) (τ := τ)
    (fun i => continuous_fst.prodMk (hF i).continuous) (fun k => by fun_prop)
    (K := K) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (h := fun x => |x.2.2|)
    (by fun_prop) (by
      rintro i j ⟨u, s, a⟩ ⟨hu, -⟩ ⟨u', t, b⟩ - ha hb he
      obtain rfl : a = 0 := abs_nonpos_iff.1 ha
      obtain rfl : b = 0 := abs_nonpos_iff.1 hb
      simp only [hΦ, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨rfl, k, hk⟩ := hinj u hu i j s t he
      obtain ⟨U, hUo, hUi, hU⟩ := hloc i u hu s
      refine ⟨rfl, k, U, hUo, hUi, hU, ?_⟩
      have e : t + (k : ℝ) = s := by linarith
      simpa [hτ, e] using hU)
  refine ⟨min ε 1, lt_min hε one_pos, fun u hu i j s t a b ha hb he => ?_⟩
  have hfr : ∀ r : ℝ, Int.fract r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
  have e : ∀ k r c, F k (u, Int.fract r, c) = F k (u, r, c) := fun k r c => by
    rw [← hperk k u (Int.fract r) c ⌊r⌋, Int.fract_add_floor]
  have he' : Φ i (u, Int.fract s, a) = Φ j (u, Int.fract t, b) := by simp [hΦ, e, he]
  obtain ⟨rfl, k, U, -, hUi, h1, h2⟩ := hmain i j (u, Int.fract s, a)
    ⟨hu, hfr s, abs_le.1 (ha.trans (min_le_right _ _))⟩ (u, Int.fract t, b)
    ⟨hu, hfr t, abs_le.1 (hb.trans (min_le_right _ _))⟩ (ha.trans (min_le_left _ _))
    (hb.trans (min_le_left _ _)) he'
  have h3 : Φ i (u, Int.fract s, a) = Φ i (τ k (u, Int.fract t, b)) := by
    rw [he']
    simp [hΦ, hτ, hperk]
  have h4 := hUi h1 h2 h3
  simp only [hτ, Prod.mk.injEq, true_and] at h4
  refine ⟨rfl, h4.2, k + ⌊s⌋ - ⌊t⌋, ?_⟩
  push_cast
  have := Int.fract_add_floor s
  have := Int.fract_add_floor t
  linarith [h4.1]

end Homfly.Writhe
