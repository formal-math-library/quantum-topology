/-
Discs of the quadric over a thin knot whose top is a chord from the axis to a narrow slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisChords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CovectorAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowTops

/-!
# Narrow slices bound nothing, from the axis

A disc of the quadric over a thin knot that joins a chord from a point of the axis to another one
leads from strand to strand near the same slice.  At a narrow slice the strands are nearer to the
axis than at the next ones, and each step between them is longer than the difference of their
distances from the axis.  So there is no step.

## Main result

* `KnotContact.Thin.IsTame.eventually_eq_mixed_top`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness (stripCylinder)

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε C : ℝ}

section

variable (h : IsTame m C ρ r z) (hε : 0 < ε) (i : Fin n)
include h hε

/-- The distance from the origin, up to smaller terms. -/
private theorem norm_point_mem (t : ℝ) :
    ‖point r z ε i t‖ ∈ Icc (1 + ε * r i t) (1 + ε * r i t + ε ^ 2 * C ^ 2) := by
  have h1 : 0 < ε * r i t := mul_pos hε (h.pos i t)
  have h2 : ‖point r z ε i t‖ ^ 2 = (1 + ε * r i t) ^ 2 + (ε * z i t) ^ 2 :=
    norm_cyl_sq (1 + ε * r i t, ε * z i t) t
  have h3 := sq_le_sq' (abs_le.1 (h.abs_le i t).2).1 (abs_le.1 (h.abs_le i t).2).2
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (ε * z i t)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ε), mul_nonneg h1.le
      (mul_nonneg (sq_nonneg ε) (sq_nonneg C)), sq_nonneg (ε ^ 2 * C ^ 2)]

/-- The distance from the origin is critical at slices only. -/
private theorem sin_eq_zero (hεC : ε * (2 * C ^ 3) < 1)
    (hi : ∀ θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) {t : ℝ}
    (ht : ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0) : Real.sin (2 * m * t) = 0 := by
  have hC : 0 < C := (abs_pos.2 (h.pos i 0).ne').trans_le (h.abs_le i 0).1
  rw [inner_point_deriv h.toIsConfLoop, mul_eq_zero, or_iff_right hε.ne', add_eq_zero_iff_eq_neg]
    at ht
  have h1 : |r i t * deriv (r i) t + z i t * deriv (z i) t| ≤
      2 * C ^ 2 * |Real.sin (2 * m * t)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul (h.abs_le i t).1 (h.abs_deriv_le i t).1 (abs_nonneg _) hC.le,
      mul_le_mul (h.abs_le i t).2 (h.abs_deriv_le i t).2 (abs_nonneg _) hC.le]
  have h2 := congrArg abs ht
  rw [abs_neg, abs_mul, abs_of_pos hε] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hε.le)
  have h4 := hi t
  rw [h2] at h4
  refine abs_nonpos_iff.1 (le_of_not_gt fun h5 => ?_)
  nlinarith [mul_lt_mul_of_pos_right hεC h5]

end

/-- **Detours from the axis at a narrow slice.**  Steps between the strands near the slice `L`, and
then a way from the axis to the last strand, are together longer than the way from the axis to the
first strand at this slice. -/
private theorem IsTame.eventually_eq_zero (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      ∀ L : ℝ, Real.sin (2 * m * L) = 0 → Real.cos (2 * m * L) < 0 →
      ∀ (l : ℕ) (P : Fin (l + 1) → ℝ) (k : Fin (l + 1) → Fin n), (∀ j, |P j| ≤ Real.pi / (2 * m)) →
      Real.sin (2 * m * (L + P (Fin.last l))) = 0 → (∀ i : Fin l, k i.castSucc ≠ k i.succ) →
      ∑ i : Fin l, dist (point r z ε (k i.succ) (L + P i.castSucc))
          (point r z ε (k i.castSucc) (L + P i.castSucc)) +
        ‖point r z ε (k (Fin.last l)) (L + P (Fin.last l))‖ ≤ ‖point r z ε (k 0) L‖ →
      l = 0 ∧ P (Fin.last l) = 0 := by
  obtain hC | hC := le_or_gt C 0
  · exact .of_forall fun ε ρ r z h _ _ L _ _ l P k => absurd
      ((abs_pos.2 (h.pos (k 0) 0).ne').trans_le (h.abs_le (k 0) 0).1) hC.not_gt
  obtain ⟨g, hg0, hg⟩ := exists_gap_le_sqrt hC
  filter_upwards [Ioo_mem_nhdsGT (show 0 < g / C ^ 2 by positivity),
    Ioo_mem_nhdsGT (show 0 < 1 / (C ^ 2 * (m * C)) by positivity)] with ε hε hε' ρ r z h hr hr' L h0
      h1 l P k hP hP' hk hsum
  have hεg : ε * C ^ 2 < g := (lt_div_iff₀ (by positivity)).1 hε.2
  have hεC : ε * C ^ 2 * (m * C) < 1 := by
    have := (lt_div_iff₀ (by positivity)).1 hε'.2
    linarith
  set y := P (Fin.last l)
  have h2 : r (k (Fin.last l)) L + (1 - Real.cos (2 * m * y)) / (2 * m * C) ≤
      r (k (Fin.last l)) (L + y) :=
    (hr _).add_le hm ((h.contDiff_r _).differentiable (by simp)) hC (hr' _) h0 h1 (hP _)
  have h3 (i : Fin l) : ε * g + ε * dist (r (k i.castSucc) L) (r (k i.succ) L) ≤
      dist (point r z ε (k i.succ) (L + P i.castSucc))
        (point r z ε (k i.castSucc) (L + P i.castSucc)) := by
    refine le_trans ?_ (dist_point_le_add h hε.1 (k i.succ) (k i.castSucc) hm h0 h1 (hP _))
    rw [dist_point hε.1, ← mul_add, Real.dist_eq, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left (hg _ _ ?_ (h.le_height _ _ _ (hk i).symm h0)) hε.1.le
    exact (abs_sub _ _).trans (by
      linarith [(h.abs_le (k i.succ) L).1, (h.abs_le (k i.castSucc) L).1])
  have h4 : r (k 0) L - r (k (Fin.last l)) L ≤
      ∑ i : Fin l, dist (r (k i.castSucc) L) (r (k i.succ) L) :=
    (le_abs_self _).trans (dist_le_sum fun j => r (k j) L)
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at h5
  have h6 := (norm_point_mem h hε.1 (k (Fin.last l)) (L + y)).1
  have h7 := (norm_point_mem h hε.1 (k 0) L).2
  have h8 : l * g + (1 - Real.cos (2 * m * y)) / (2 * m * C) ≤ ε * C ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hε.1
    linarith [mul_le_mul_of_nonneg_left h2 hε.1.le, mul_le_mul_of_nonneg_left h4 hε.1.le]
  have h9 : 0 ≤ (1 - Real.cos (2 * m * y)) / (2 * m * C) :=
    div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (by positivity)
  have h10 : l = 0 := by
    by_contra hl
    have h11 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
    nlinarith
  refine ⟨h10, by_contra fun hy => ?_⟩
  rw [mul_add, Real.sin_add, h0, zero_mul, zero_add, mul_eq_zero, or_iff_right h1.ne] at hP'
  have h11 := Real.sin_sq_add_cos_sq (2 * m * y)
  rw [hP', sq, zero_mul, zero_add, sq_eq_one_iff] at h11
  rw [h11.resolve_left (cos_lt_one hm (hP _) hy).ne, h10, Nat.cast_zero, zero_mul, zero_add,
    div_le_iff₀ (by positivity)] at h8
  linarith

/-- A chord from the point is determined by its end. -/
theorem eq_of_finish {K : SpaceKnot} {p : Space} {c d : LinkChord K p} (hc : c.IsToKnot)
    (hd : d.IsToKnot) (h : c.finish.1 = d.finish.1) : c = d := by
  have h1 : c.length • c.start.2 = d.length • d.start.2 := by
    change c.start.1 + _ = d.start.1 + _ at h
    rwa [hc.1.1, hd.1.1, add_right_inj] at h
  have h2 : c.length = d.length := by
    simpa [norm_smul, hc.1.2, hd.1.2, abs_of_pos c.length_pos, abs_of_pos d.length_pos]
      using congrArg norm h1
  rw [h2] at h1
  exact LinkChord.ext (Prod.ext (hc.1.1.trans hd.1.1.symm)
    (smul_right_injective Space d.length_pos.ne' h1)) h2

/-- **Narrow slices bound nothing, from the axis.**  A disc of the quadric whose top is a chord from
the axis to the knot at a narrow slice, and whose last end is such a chord, is the cylinder. -/
theorem IsTame.eventually_eq_mixed_top (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → ∀ (S : LinkCoordinates K 0) (l : ℕ) (x : Fin (l + 1) → ℝ)
        (u : ℂ → Phase) (c : LinkChord K 0) (e : Fin (l + 1) → LinkChord K 0),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder false) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure) → (e (Fin.last l)).IsToKnot →
      ∀ (f : S.FramedChord) (g : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (g i).IsOver ((e i).cylinder false)) →
      S.HasClasses u x g f A → Real.cos (2 * m * (n * f.left 0)) < 0 → l = 0 ∧ ∀ i, e i = c := by
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [self_mem_nhdsWithin, hB, IsSteep.eventually_ends (n := n) hm C one_pos,
    IsTame.eventually_eq_zero (n := n) hm C,
    nhdsWithin_le_nhds ((continuous_mul_const (2 * C ^ 3)).continuousAt.eventually_lt_const
      (show 0 * (2 * C ^ 3) < 1 by simp))]
    with ε (hε : 0 < ε) hturn hends hone hεC ρ r z h hr hr' K i₀ hK hnd S l x u c e hu hc hpure
      hlast f g A hf hg hA hcos
  obtain ⟨e', w, r', z', h2, hw⟩ := h.toIsConfLoop.exists_confHomotopic_readsOn (Equiv.refl (Fin n))
  obtain ⟨Θ, hΘ, hΘ', -⟩ := exists_covectorAngle h2 hw (IsKnot.sameCycle h.toIsConfLoop ⟨i₀, hK⟩) hε
    hK S.isSeifertNormal
  set s : Fin (l + 1) → Fin 3 → ℝ := Fin.cons f.left (fun i : Fin l => (g i.castSucc).right)
  set t : Fin (l + 1) → Fin 3 → ℝ := fun j => (g j).left + turns (A j.castSucc)
  obtain ⟨_, _, _, _, -, -, hst, -, -, hmix, -⟩ := hturn h.toIsSteep
    (fun i t => sin_eq_zero h hε i hεC (hr' i)) K i₀ hK S Θ hΘ hΘ' l x u c e (fun _ => false) hu hc
    (fun i => ⟨hpure i, rfl⟩) hlast f g A hf hg hA s t rfl rfl
  obtain ⟨hshort, -, hpart, -⟩ := hmix (.inl rfl)
  simp only [mul_sub] at hpart
  -- the ends of the chords
  have hpos {v : Fin 3 → ℝ} {q : Phase} (hv : torusPoint K S.normal (v 0) (v 1) = q) :
      point r z ε i₀ (n * v 0) = q.1 := (hK _).symm.trans (congrArg Prod.fst hv)
  have hne {q : Phase} (hq : q ∈ unitConormal K) : q.1 ≠ 0 := fun h0 => by
    obtain ⟨s, hs, -⟩ := hq
    exact S.ne s (hs.trans h0)
  have htop : point r z ε i₀ (n * s 0 0) = c.finish.1 := by
    have h3 := f.torusPoint_left (hf.curve_ends.1 ▸ hne hc.2) 0
    rw [turns_zero, add_zero, hf.curve_ends.1] at h3
    exact hpos h3
  have hleft (j) : point r z ε i₀ (n * t j 0) = (e j).finish.1 := by
    have h3 : (e j).finish ∈ unitConormal K := by
      induction j using Fin.lastCases with
      | last => exact hlast.2
      | cast i => exact (hpure i).2
    have h4 := (g j).torusPoint_left ((hg j).curve_ends.1 ▸ hne h3) (A j.castSucc)
    rw [(hg j).curve_ends.1] at h4
    exact hpos h4
  have hover (i : Fin l) : (g i.castSucc).IsOver (stripCylinder
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i)), false)) := hg i.castSucc
  have hright (i : Fin l) : point r z ε i₀ (n * s i.succ 0) = (e i.castSucc).start.1 :=
    hpos (torusPoint_ends (hover i)).1
  -- the strands at the ends
  obtain ⟨q, hq0, hq, hq'⟩ := exists_jumps Real.two_pi_pos.ne' (fun j => n * s j 0)
    (fun j => n * t j 0) rfl fun i => by
      obtain ⟨k, ⟨a, ha⟩, ⟨-, ⟨b, hb⟩, -⟩ | ⟨h3, -⟩⟩ :=
        hends h.toIsSteep K 0 i₀ hK S Θ hΘ' _ _ (hover i)
      · refine ⟨a - b - n * A i.castSucc.castSucc 0, ?_⟩
        simp only [s, t, Fin.cons_succ, Pi.add_apply, turns]
        push_cast
        linarith
      · exact absurd (hshort rfl i) (not_lt.2 (one_le_two.trans h3.1))
  set L : ℝ := n * s 0 0
  set P : Fin (l + 1) → ℝ := fun j => ∑ i ∈ Finset.Iic j, (n * t i 0 - n * s i 0)
  set k : Fin (l + 1) → Fin n := fun j => (ρ ^ q j) i₀
  have hfin (j) : point r z ε (k j) (L + P j) = (e j).finish.1 := by
    rw [← hleft, ← point_add h.toIsConfLoop]
    exact congrArg _ (hq j).symm
  have hsta (i : Fin l) : point r z ε (k i.succ) (L + P i.castSucc) = (e i.castSucc).start.1 := by
    rw [← hright, ← point_add h.toIsConfLoop]
    exact congrArg _ (hq' i).symm
  have hk0 : k 0 = i₀ := by simp [k, hq0]
  have hdist (d : LinkChord K 0) : dist d.start.1 d.finish.1 = d.length := by
    have h3 : ‖d.start.2‖ = 1 := (Compactness.Chord.ofLinkChord d).norm_start
    simp [LinkChord.finish, reebFlow, norm_smul, h3, abs_of_pos d.length_pos]
  have hnorm {d : LinkChord K 0} (hd : d.IsToKnot) : ‖d.finish.1‖ = d.length := by
    rw [← hdist, hd.1.1, dist_zero_left]
  have hsum := hu.sum_length_le_of_link hnd hk hk₀
  rw [Fin.sum_univ_castSucc] at hsum
  have hP0 : Real.sin (2 * m * (L + P (Fin.last l))) = 0 := by
    rw [← (slice_add _ (2 * q (Fin.last l))).1, ← (hst (Fin.last l)).2]
    refine congrArg (fun a => Real.sin (2 * m * a)) (.trans ?_ (hq _).symm)
    push_cast
    ring
  obtain ⟨rfl, hP⟩ := hone h hr hr' L (hst 0).1 hcos l P k hpart hP0
    (fun i h3 => (e i.castSucc).length_pos.ne' (by rw [← hdist, ← hsta, ← hfin, h3, dist_self])) (by
      rw [hfin, hnorm hlast, hk0, htop, hnorm hc]
      simpa only [hsta, hfin, hdist] using hsum)
  refine ⟨rfl, fun i => ?_⟩
  obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  refine eq_of_finish hlast hc ?_
  rw [← hfin, hP, add_zero, ← htop]
  exact congrArg (point r z ε · L) hk0

end KnotContact.Thin
