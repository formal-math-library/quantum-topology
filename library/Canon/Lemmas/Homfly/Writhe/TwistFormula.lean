/-
Turning the field of framed closed curves changes the writhe by the number of turns.
-/
import Canon.Lemmas.Homfly.Writhe.Lift
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Analysis.GaussLinking.Similarity

/-!
# The writhe and turns of the field

The writhe is the sum of the self-linking of the curves with their pushes and of their mutual
linking. Turning the field of the curve `i` by an angle that advances by `k i` full turns over a
period adds `∑ i, k i` to it.

## Main results

* `Homfly.Writhe.IsFramed.eventually_bandLinking_eq`: the band linking from the curves themselves.
* `Homfly.Writhe.writhe_turn`: the effect of a turn.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter GaussLinking
open Knot (coords3 coords3_injective normalRot normalPart)
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {c v : Fin n → ℝ → R3}

open scoped Classical in
/-- For small amounts the band linking is the linking of each curve with its push plus that of
the curves with each other. -/
theorem IsFramed.eventually_bandLinking_eq (h : IsFramed c v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bandLinking c v ε = ∑ i, ∑ j,
      if i = j then gaussLinking 1 (sideCurve c v 0 i) (sideCurve c v ε i)
      else gaussLinking 1 (sideCurve c v 0 i) (sideCurve c v 0 j) := by
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_pos_sideCurve_eq
  have hjoint : ∀ (r : ℝ) i, ContDiff ℝ 2 fun p : ℝ × ℝ => sideCurve c v (r * p.1) i p.2 :=
    fun r i => coords3.contDiff.comp ((((h.contDiff i).of_le (by norm_cast)).comp contDiff_snd).add
      ((contDiff_const.mul contDiff_fst).smul
        (((h.contDiff_field i).of_le (by norm_cast)).comp contDiff_snd)))
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, |-ε * u| ≤ ε₀ ∧ |ε * u| ≤ ε₀ := fun u hu => by
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hε.1.le hu.1)]
    constructor <;> nlinarith [hu.1, hu.2, hε.1, hε.2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · subst hij
    have hconst : ContDiff ℝ 2 fun p : ℝ × ℝ => sideCurve c v ε i p.2 :=
      ((h.contDiff_sideCurve ε i).of_le (by norm_cast)).comp contDiff_snd
    have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
      (c₁ := fun u => sideCurve c v (-ε * u) i) (c₂ := fun _ => sideCurve c v ε i) (hjoint (-ε) i)
      hconst (fun u => h.periodic_sideCurve _ i) (fun u => h.periodic_sideCurve _ i)
      (u := 1) (u' := 0) (fun u hu s t e => by
        rw [uIcc_of_ge zero_le_one] at hu
        have := (hne _ _ (hb u hu).1 (by rw [abs_of_pos hε.1]; exact hε.2) i i s t e).2
        nlinarith [hu.1, hε.1])
    simpa using key
  · have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
      (c₁ := fun u => sideCurve c v (-ε * u) i) (c₂ := fun u => sideCurve c v (ε * u) j)
      (hjoint (-ε) i) (hjoint ε j) (fun u => h.periodic_sideCurve _ i)
      (fun u => h.periodic_sideCurve _ j)
      (u := 1) (u' := 0) (fun u hu s t e => by
        rw [uIcc_of_ge zero_le_one] at hu
        exact hij (hne _ _ (hb u hu).1 (hb u hu).2 i j s t e).1)
    simpa using key

/-- The quarter turn does not see a positive factor of the axis. -/
theorem normalQuarter_smul {T w : R3} {a : ℝ} (ha : 0 < a) :
    Knot.normalQuarter (a • T) w = Knot.normalQuarter T w := by
  have h : Knot.cross (a • T) w = a • Knot.cross T w := by
    ext i; fin_cases i <;> simp [Knot.cross] <;> ring
  rw [Knot.normalQuarter, Knot.normalQuarter, h, norm_smul, Real.norm_of_nonneg ha.le, smul_smul,
    mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

/-- The normal part does not see a nonzero factor of the axis. -/
theorem normalPart_smul {T w : R3} {a : ℝ} (ha : a ≠ 0) :
    normalPart (a • T) w = normalPart T w := by
  rw [normalPart, normalPart, inner_smul_right, inner_smul_right, real_inner_smul_left, smul_smul]
  congr 2
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have : inner ℝ T T ≠ 0 := inner_self_ne_zero.2 hT
    field_simp

/-- The field turned by the angles `A`. -/
def turn (c v : Fin n → ℝ → R3) (A : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : R3 :=
  normalRot (deriv (c i) t) (normalPart (deriv (c i) t) (v i t)) (A i t)

/-- A turned field is nowhere tangent. -/
theorem IsFramed.turn (h : IsFramed c v) {A : Fin n → ℝ → ℝ} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    {k : Fin n → ℤ} (hk : ∀ i t, A i (t + 1) = A i t + k i * (2 * Real.pi)) :
    IsFramed c (Writhe.turn c v A) := by
  refine ⟨h.contDiff, fun i => ?_, h.periodic, fun i t => ?_, h.inj, fun i t => ?_⟩
  · exact Knot.contDiff_normalRot ((h.contDiff i).deriv')
      (Knot.contDiff_normalPart ((h.contDiff i).deriv') (h.contDiff_field i) (h.deriv_ne i)) (hA i)
      (h.deriv_ne i)
  · simp only [Writhe.turn, h.periodic_field i t, h.periodic_deriv i t, hk,
      Knot.normalRot_add_int_mul]
  · refine (LinearIndependent.pair_iff' (h.deriv_ne i t)).2 fun a e => ?_
    exact Knot.normalRot_ne_smul (h.deriv_ne i t) (Knot.inner_normalPart (h.deriv_ne i t) _)
      (Knot.normalPart_ne_zero fun r e' =>
        (LinearIndependent.pair_iff' (h.deriv_ne i t)).1 (h.indep i t) r e'.symm) _ a e.symm

/-- The framed link of framed closed curves, with curves of period `2π`. -/
def IsFramed.framedLink (h : IsFramed c v) : Knot.FramedLink R3 n where
  toLink := h.link
  framing i s := v i (s / (2 * Real.pi))
  contDiff_framing' i := (h.contDiff_field i).comp (contDiff_id.div_const _)
  periodic_framing' i s := by
    simp only [add_div, div_self (show (2 * Real.pi) ≠ 0 by positivity)]
    exact h.periodic_field i _
  not_tangent' i s a e := by
    rw [h.deriv_link, smul_smul] at e
    exact (LinearIndependent.pair_iff' (h.deriv_ne i _)).1 (h.indep i _) _ e.symm

/-- The field turned evenly, in the parameter of the framed link. -/
theorem twist_pushoff (h : IsFramed c v) (k : Fin n → ℤ) (i : Fin n) (ε s : ℝ) :
    (h.framedLink.twist k).pushoff i ε s = c i (s / (2 * Real.pi)) +
      ε • Writhe.turn c v (fun i t => k i * (2 * Real.pi * t)) i (s / (2 * Real.pi)) := by
  have hπ : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  show c i (s / (2 * Real.pi)) + ε • normalRot (deriv (h.link i) s)
    (normalPart (deriv (h.link i) s) (v i (s / (2 * Real.pi)))) (k i * s) = _
  rw [h.deriv_link, normalPart_smul hπ.ne', Writhe.turn, normalRot, normalRot,
    normalQuarter_smul hπ]
  have e : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
  simp only [e]

/-- **Turning the field by `k i` full turns adds their sum to the writhe.** -/
theorem writhe_turn (h : IsFramed c v) {A : Fin n → ℝ → ℝ} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    {k : Fin n → ℤ} (hk : ∀ i t, A i (t + 1) = A i t + k i * (2 * Real.pi)) :
    writhe c (Writhe.turn c v A) = writhe c v + ∑ i, k i := by
  set L : (Fin n → ℤ) → Fin n → ℝ → ℝ := fun k i t => k i * (2 * Real.pi * t) with hL
  have hLc : ∀ k i, ContDiff ℝ ∞ (L k i) := fun k i =>
    contDiff_const.mul (contDiff_const.mul contDiff_id)
  have hLk : ∀ k i t, L k i (t + 1) = L k i t + k i * (2 * Real.pi) := fun k i t => by
    simp only [hL]; ring
  -- any such turn is deformed into the even one
  have e1 : writhe c (Writhe.turn c v A) = writhe c (Writhe.turn c v (L k)) := by
    have key := writhe_eq_of_family (C := fun _ => c)
      (V := fun u => Writhe.turn c v fun i t => (1 - u) * A i t + u * L k i t)
      (fun i => (h.contDiff i).comp contDiff_snd)
      (fun i => Knot.contDiff_normalRot ((h.contDiff i).deriv'.comp contDiff_snd)
        ((Knot.contDiff_normalPart ((h.contDiff i).deriv') (h.contDiff_field i)
          (h.deriv_ne i)).comp contDiff_snd)
        (((contDiff_const.sub contDiff_fst).mul ((hA i).comp contDiff_snd)).add
          (contDiff_fst.mul ((hLc k i).comp contDiff_snd))) fun p => h.deriv_ne i p.2)
      fun u _ => h.turn (k := k)
        (fun i => (contDiff_const.mul (hA i)).add (contDiff_const.mul (hLc k i)))
        fun i t => by rw [hk, hLk]; ring
    simpa using key
  -- no turn is deformed into the field
  have e2 : writhe c v = writhe c (Writhe.turn c v (L 0)) := by
    have e0 : ∀ i t, Writhe.turn c v (L 0) i t = normalPart (deriv (c i) t) (v i t) := fun i t => by
      simp [Writhe.turn, hL, Knot.normalRot_zero]
    refine writhe_eq_of_segment h (h.turn (hLc 0) (hLk 0)) fun s _ i t => ?_
    rw [e0, normalPart, show (1 - s) • v i t + s • (v i t -
        (inner ℝ (v i t) (deriv (c i) t) / inner ℝ (deriv (c i) t) (deriv (c i) t)) •
          deriv (c i) t) = v i t + (-(s * (inner ℝ (v i t) (deriv (c i) t) /
            inner ℝ (deriv (c i) t) (deriv (c i) t)))) • deriv (c i) t by module,
      LinearIndependent.pair_iff]
    intro a b hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (h.indep i t)
      (a + b * -(s * (inner ℝ (v i t) (deriv (c i) t) /
        inner ℝ (deriv (c i) t) (deriv (c i) t)))) b (by rw [← hab]; module)
    exact ⟨by simpa [hb] using ha, hb⟩
  rw [e1, e2]
  set w₁ := Writhe.turn c v (L k)
  set w₀ := Writhe.turn c v (L 0)
  have h₁ : IsFramed c w₁ := h.turn (hLc k) (hLk k)
  have h₀ : IsFramed c w₀ := h.turn (hLc 0) (hLk 0)
  obtain ⟨ε₀, hε₀, htw⟩ := h.framedLink.exists_pos_forall_linkingIntegral_pushoff_twist_sub k
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) ε₀ := Ioc_mem_nhdsGT hε₀
  obtain ⟨ε, hε, b₁, b₀, d₁, d₀⟩ := (hsmall.and (h₁.eventually_bandLinking.and
    (h₀.eventually_bandLinking.and (h₁.eventually_bandLinking_eq.and
      h₀.eventually_bandLinking_eq)))).exists
  have hscale : ∀ (k : Fin n → ℤ) i, Knot.linkingIntegral (h.framedLink.toFun i)
      ((h.framedLink.twist k).pushoff i ε) =
      gaussLinking 1 (sideCurve c (Writhe.turn c v (L k)) 0 i)
        (sideCurve c (Writhe.turn c v (L k)) ε i) := by
    intro k i
    rw [Knot.linkingIntegral, ← gaussLinking_comp_mul_left (show (2 * Real.pi)⁻¹ ≠ 0 by positivity) 1
      (sideCurve c (Writhe.turn c v (L k)) 0 i), one_div, inv_inv]
    congr 1
    · funext s
      rw [sideCurve, zero_smul, add_zero, show (2 * Real.pi)⁻¹ * s = s / (2 * Real.pi) by ring]
      rfl
    · funext s
      rw [sideCurve, show (2 * Real.pi)⁻¹ * s = s / (2 * Real.pi) by ring, twist_pushoff h k i ε s]
  classical
  have hs : ∀ i, gaussLinking 1 (sideCurve c w₁ 0 i) (sideCurve c w₁ ε i) =
      gaussLinking 1 (sideCurve c w₀ 0 i) (sideCurve c w₀ ε i) + 4 * Real.pi * k i := fun i => by
    have := htw ε hε.1 hε.2 i
    rw [hscale k i, hscale 0 i] at this
    linarith
  have hc : ∀ i, sideCurve c w₁ 0 i = sideCurve c w₀ 0 i := fun i => by
    funext t; simp [sideCurve]
  have hd : bandLinking c w₁ ε = bandLinking c w₀ ε + 4 * Real.pi * ∑ i, (k i : ℝ) := by
    rw [d₁, d₀, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj, hc]) (by simp), if_pos rfl,
      if_pos rfl, hs i]
    ring
  rw [b₁, b₀] at hd
  have hfin : (4 * Real.pi) * (writhe c w₁ : ℝ) =
      4 * Real.pi * ((writhe c w₀ + ∑ i, k i : ℤ) : ℝ) := by
    push_cast
    rw [hd]; ring
  exact_mod_cast mul_left_cancel₀ (by positivity) hfin

end Homfly.Writhe
