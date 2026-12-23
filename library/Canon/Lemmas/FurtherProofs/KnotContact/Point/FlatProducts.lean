/-
Discs over a thin knot with two positive chords and a long negative one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedArcs

/-!
# Flat products

A disc over a thin knot joins a chord from the centre to the knot and one from the knot back to the
centre, both positive, to a long chord of the knot and others.  Then it does not turn round the axis
by more than a slice, and if there are no other chords, its covector does not turn either.

## Main results

* `KnotContact.IsEdgedPath.abs_sum_Icc_le`: a disc with an edge on the fibre and without zeros
  nowhere turns by more than a slice.
* `KnotContact.IsEdgedPath.abs_re_sub_le_pi`: the covectors on the two arcs of such a disc turn
  alike.
* `KnotContact.Thin.IsSteep.eventually_flat_turns`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- Each value of a function on the half plane is one of the doubled function. -/
theorem exists_doubled_apply_eq (c : ℝ) {y : ℂ} (hy : y ∈ upperHalf) :
    ∃ z ∈ upperHalf, ∀ f, doubled c f z = f y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c - y : ℂ) two_pos
  have h1 : z.re * z.im ≤ 0 := by
    have h1 := congrArg Complex.im hz
    have h2 : 0 ≤ y.im := hy
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_im] at h1
    linarith
  have key {z : ℂ} (hz : z ^ 2 = c - y) (h : z.re ≤ 0) (f : ℂ → ℂ) : doubled c f z = f y := by
    rw [doubled, if_pos h, hz, sub_sub_cancel]
  rcases mul_nonpos_iff.1 h1 with h2 | h2
  · exact ⟨-z, by simpa [upperHalf] using h2.2, key (by rwa [neg_sq]) (by simpa using h2.1)⟩
  · exact ⟨z, h2.2, key hz h2.1⟩

/-- Two functions with the same sine change alike, or one as the supplement of the other. -/
private theorem re_sub_eq_or {S : Set ℝ} (hS : IsPreconnected S) {f g : ℝ → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ y ∈ S, Complex.sin (f y) = Complex.sin (g y)) (h1 : ∀ y ∈ S, Complex.sin (g y) ^ 2 ≠ 1)
    {F F' : Filter ℝ} [F.NeBot] [F'.NeBot] (hF : S ∈ F) (hF' : S ∈ F') {a a' b b' : ℂ}
    (ha : Tendsto f F (𝓝 a)) (ha' : Tendsto f F' (𝓝 a')) (hb : Tendsto g F (𝓝 b))
    (hb' : Tendsto g F' (𝓝 b')) :
    (a' - a).re = (b' - b).re ∧ Real.cos a.re = Real.cos b.re ∨
      (a' - a).re = -(b' - b).re ∧ Real.cos a.re = -Real.cos b.re := by
  have h2 (N : ℤ) : (2 * Real.pi * N : ℂ).re = N * (2 * Real.pi) := by
    norm_cast
    ring
  obtain ⟨N, h3 | h3⟩ := exists_eq_or_of_sin_eq hS hf hg h h1
  · have key {F : Filter ℝ} [F.NeBot] (hF : S ∈ F) {a b} (ha : Tendsto f F (𝓝 a))
        (hb : Tendsto g F (𝓝 b)) : a = b + 2 * Real.pi * N :=
      tendsto_nhds_unique ha ((hb.add_const _).congr'
        (mem_of_superset hF fun y hy => (h3 y hy).symm))
    refine .inl ⟨?_, ?_⟩
    · rw [key hF ha hb, key hF' ha' hb', add_sub_add_right_eq_sub]
    · rw [key hF ha hb, Complex.add_re, h2, Real.cos_add_int_mul_two_pi]
  · have key {F : Filter ℝ} [F.NeBot] (hF : S ∈ F) {a b} (ha : Tendsto f F (𝓝 a))
        (hb : Tendsto g F (𝓝 b)) : a = Real.pi - b + 2 * Real.pi * N :=
      tendsto_nhds_unique ha (((hb.const_sub _).add_const _).congr'
        (mem_of_superset hF fun y hy => (h3 y hy).symm))
    refine .inr ⟨?_, ?_⟩
    · rw [key hF ha hb, key hF' ha' hb', ← Complex.neg_re]
      ring_nf
    · rw [key hF ha hb, Complex.add_re, h2, Real.cos_add_int_mul_two_pi, Complex.sub_re,
        Complex.ofReal_re, Real.cos_pi_sub]

namespace IsEdgedPath

variable {w : ℂ → Fin 3 → ℂ} {Q : (Fin 3 → ℝ) → Fin 3 → ℂ} {lift : ℝ → Fin 3 → ℝ}
  {Λ : (Fin 3 → ℝ) → ℂ}

/-- A disc with an edge on the fibre and without zeros nowhere turns by more than a slice. -/
theorem abs_sum_Icc_le {l : ℕ} {x : Fin (l + 1) → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ}
    (h : IsEdgedPath w x Q lift s t) {m : ℕ} (hm : 0 < m) (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1)
    {Ψ θ : (Fin 3 → ℝ) → ℝ} (hA : HasAngles m Q Λ Ψ θ)
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0)
    (hne : ∀ y ∈ upperHalf, doubled (x (Fin.last l)) (fun z => w z 2) y ^ 2 ≠ 1)
    (i j : Fin (l + 1)) :
    |∑ k ∈ Finset.Icc i j, (θ (t k) - θ (s k))| ≤ Real.pi / (2 * m) := by
  have hL := h.isTurnLift hm hA.continuous.2 hA.ne_zero hA.eq_exp hA.abs_sub_le hA.norm_eq hst
  have h0 (y) (hy : y ∈ upperHalf) := (doubled_mul_doubled hw (x (Fin.last l)) y hy).trans_ne
    (sub_ne_zero.2 (hne y hy).symm)
  have h1 := hL.neg_le_sum_Icc hm (fun y hy => right_ne_zero_of_mul (h0 y hy))
    (Fin.castAdd (l + 1) i) (Fin.castAdd (l + 1) j)
  have h2 := hL.symm.neg_le_sum_Icc hm (fun y hy => left_ne_zero_of_mul (h0 y hy))
    (Fin.castAdd (l + 1) i) (Fin.castAdd (l + 1) j)
  rw [← Fin.map_castAddEmb_Icc, Finset.sum_map] at h1 h2
  simp only [Fin.castAddEmb_apply, doubledEnd_castAdd, ← neg_sub', Finset.sum_neg_distrib] at h1 h2
  exact abs_le.2 ⟨h1, neg_le_neg_iff.1 h2⟩

/-- On the two arcs of a disc with an edge on the fibre and without zeros the covectors turn alike,
if they do not have the same direction at both ends of the chord between the arcs. -/
theorem abs_re_sub_le_pi {x : Fin (1 + 1) → ℝ} {s t : Fin (1 + 1) → Fin 3 → ℝ}
    (h : IsEdgedPath w x Q lift s t) (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) (hΛ : Continuous Λ)
    (hQ : ∀ v, Q v 2 = Complex.sin (Λ v))
    (hne : ∀ y ∈ upperHalf, doubled (x (Fin.last 1)) (fun z => w z 2) y ^ 2 ≠ 1)
    (h0 : Real.cos (Λ (s 0)).re ≠ 0) (h1 : Real.cos (Λ (t 0)).re ≠ Real.cos (Λ (s 1)).re) :
    |(Λ (t 0) - Λ (s 0)).re - (Λ (t 1) - Λ (s 1)).re| ≤ Real.pi := by
  replace hne (y : ℂ) (hy : y ∈ upperHalf) : w y 2 ^ 2 ≠ 1 := by
    obtain ⟨z, hz, h2⟩ := exists_doubled_apply_eq (x (Fin.last 1)) hy
    rw [← h2 fun z => w z 2]
    exact hne z hz
  have hlim : Tendsto (fun z => w z 2) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Complex.sin (Λ (s 0)))) :=
    hQ (s 0) ▸ ((continuous_apply 2).tendsto _).comp h.tendsto
  obtain ⟨g, hg, -, hgl, hgs⟩ := exists_sin_eq
    ((continuous_apply 2).comp_continuousOn h.continuousOn)
    (differentiableOn_pi.1 h.differentiableOn 2) hlim hne fun h2 => h0 (by
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1
        (Complex.cos_eq_zero_iff_sin_eq.2 (sq_eq_one_iff.1 h2))
      refine Real.cos_eq_zero_iff.2 ⟨k, ?_⟩
      rw [hk]
      norm_cast)
  have hgc : Continuous fun y : ℝ => g y :=
    hg.comp_continuous Complex.continuous_ofReal ofReal_mem_upperHalf
  have hx : x 0 < x 1 := h.strictMono Fin.zero_lt_one
  -- the two arcs over the knot
  have key {S : Set ℝ} (hS : IsPreconnected S) (hS' : ∀ y ∈ S, y < x 1 ∧ y ≠ x 0)
      {F F' : Filter ℝ} [F.NeBot] [F'.NeBot] (hF : S ∈ F) (hF' : S ∈ F') {a a' : ℂ}
      {b b' : Fin 3 → ℝ} (ha : Tendsto (fun y : ℝ => g y) F (𝓝 a))
      (ha' : Tendsto (fun y : ℝ => g y) F' (𝓝 a')) (hb : Tendsto lift F (𝓝 b))
      (hb' : Tendsto lift F' (𝓝 b')) := by
    have h2 (y) (hy : y ∈ S) : ∀ i, y ≠ x i := Fin.forall_fin_two.2 ⟨(hS' y hy).2, (hS' y hy).1.ne⟩
    have h3 (y) (hy : y ∈ S) : w y 2 = Complex.sin (Λ (lift y)) := by
      rw [h.eq y (hS' y hy).1 (h2 y hy), hQ]
    exact re_sub_eq_or hS hgc.continuousOn (fun y hy => (hΛ.continuousAt.comp
      (h.continuousAt y (hS' y hy).1 (h2 y hy))).continuousWithinAt)
      (fun y hy => (hgs _ (ofReal_mem_upperHalf y)).trans (h3 y hy))
      (fun y hy => h3 y hy ▸ hne y (ofReal_mem_upperHalf y)) hF hF' ha ha' ((hΛ.tendsto b).comp hb)
      ((hΛ.tendsto b').comp hb')
  have h2 : (g (x 0)).re = (Λ (t 0)).re := by
    simpa using ((key (isPreconnected_Iio (a := x 0)) (fun y hy => ⟨hy.trans hx, ne_of_lt hy⟩)
      (Iio_mem_atBot _) self_mem_nhdsWithin
      (hgl.comp (tendsto_ofReal_cocompact tendsto_abs_atBot_atTop)) hgc.continuousWithinAt
      h.tendsto_atBot (h.tendsto_left 0)).resolve_right fun h2 => h0 (by linarith [h2.2])).1
  have h3 := (key (isPreconnected_Ioo (a := x 0) (b := x 1)) (fun y hy => ⟨hy.2, ne_of_gt hy.1⟩)
    (Ioo_mem_nhdsGT hx) (Ioo_mem_nhdsLT hx) hgc.continuousWithinAt hgc.continuousWithinAt
    (h.tendsto_right 0) (h.tendsto_left 1)).resolve_left fun h3 => h1 (h2 ▸ h3.2)
  -- the edge
  have hre (y : ℝ) (hy : x 1 ≤ y) : Complex.sin (Real.arcsin (w y 2).re : ℝ) = w y 2 := by
    have h4 (i) : w y i = (w y i).re := Complex.ext rfl (by simpa using h.im_eq_zero y hy i)
    have h5 := hw y (ofReal_mem_upperHalf y)
    rw [Fin.sum_univ_three, h4 0, h4 1, h4 2] at h5
    norm_cast at h5
    have h6 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
      nlinarith [sq_nonneg (w y 0).re, sq_nonneg (w y 1).re] : (w y 2).re * (w y 2).re ≤ 1))
    rw [← Complex.ofReal_sin, Real.sin_arcsin h6.1 h6.2, ← h4]
  have hA : Continuous fun a : ℂ => ((Real.arcsin a.re : ℝ) : ℂ) := by fun_prop
  have hwc : Continuous fun y : ℝ => w y 2 := ((continuous_apply 2).comp_continuousOn
    h.continuousOn).comp_continuous Complex.continuous_ofReal ofReal_mem_upperHalf
  have h4 := re_sub_eq_or (isPreconnected_Ici (a := x 1)) hgc.continuousOn
    (hA.comp hwc).continuousOn (fun y hy => (hgs _ (ofReal_mem_upperHalf y)).trans (hre y hy).symm)
    (fun y hy => (hre y hy).symm ▸ hne y (ofReal_mem_upperHalf y)) (F := 𝓝[≥] x 1) (F' := atTop)
    self_mem_nhdsWithin (Ici_mem_atTop _) hgc.continuousWithinAt
    (hgl.comp (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)) (hA.comp hwc).continuousWithinAt
    ((hA.tendsto _).comp (hlim.comp (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)))
  have h5 (a b : ℝ) : |Real.arcsin a - Real.arcsin b| ≤ Real.pi := abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin a, Real.arcsin_le_pi_div_two b],
      by linarith [Real.neg_pi_div_two_le_arcsin b, Real.arcsin_le_pi_div_two a]⟩
  have h6 : |(Λ (s 0) - g (x 1)).re| ≤ Real.pi :=
    h4.elim (fun h4 => (congrArg abs h4.1).trans_le (h5 _ _)) fun h4 =>
      ((congrArg abs h4.1).trans (abs_neg _)).trans_le (h5 _ _)
  rw [← abs_neg]
  convert h6 using 2
  have h7 : (g (x 1) - g (x 0)).re = -(Λ (t 1) - Λ (s 1)).re := h3.1
  simp only [Complex.sub_re] at h7 ⊢
  linarith

end IsEdgedPath

namespace Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ}

/-- **Discs over a thin knot with two positive chords and a long negative one.**  They join a chord
from the centre to the knot at infinity and one from the knot back to the centre at the last
puncture.  Such a disc nowhere turns round the axis by more than a slice, and with one negative
chord its covector hardly turns. -/
theorem IsSteep.eventually_flat_turns (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder (b i)) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false) →
      b (Fin.last l) = true → (e (Fin.last l)).IsFromKnot →
      ∀ (f : S.FramedChord) (g : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (g i).IsOver ((e i).cylinder (b i))) →
      S.HasClasses u x g f A → ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons f.left (fun i : Fin l => (g i.castSucc).right) →
      t = (fun j => (g j).left + turns (A j.castSucc)) →
      (∃ i : Fin l, 1 ≤ (e i.castSucc).length) →
      (∀ i j, |∑ l ∈ Finset.Icc i j, n * (t l 0 - s l 0)| ≤ Real.pi / (2 * m)) ∧
        (l = 1 → ∀ j, |Θ (t j) - Θ (s j)| < Real.pi / 2) := by
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [hB, IsSteep.eventually_ends (n := n) hm C (show (0 : ℝ) < 1 / 9 by norm_num),
    IsSteep.eventually_level (n := n) (m := m) C (show (0 : ℝ) < 1 / 9 by norm_num)]
    with ε hturn hends hlevel ρ r z h hcrit K i₀ hK S Θ hΘ hΘ' l x u c e b hu hc hpure hb hlast f g
      A hf hg hA s t hs ht hlong
  obtain ⟨w, lift, Λ, Ψ, hw, hang, hst, hw1, hΛ, hflat, -⟩ := hturn h hcrit K i₀ hK S Θ hΘ hΘ' l x
    u c e b hu hc hpure (by simpa [hb] using hlast) f g A hf hg hA s t hs ht
  obtain ⟨-, hsum, -, hne⟩ := hflat (.inr hlong)
  refine ⟨fun i j => ?_, fun hl => ?_⟩
  · simpa only [mul_sub] using hw.abs_sum_Icc_le hm hw1 hang hst hne i j
  subst hl
  obtain ⟨i, hi⟩ := hlong
  obtain rfl := Subsingleton.elim i 0
  -- the chord at infinity
  have htop : torusPoint K S.normal (f.left 0) (f.left 1) = c.finish := by
    have h2 := f.torusPoint_left (fun h2 => by
      rw [hf.curve_ends.1] at h2
      obtain ⟨a, ha, -⟩ := hc.2
      exact S.ne a (ha.trans h2)) 0
    rwa [turns_zero, add_zero, hf.curve_ends.1, cond_false] at h2
  obtain ⟨φ, hφ, k, hs0⟩ := (hlevel h i₀ (n * f.left 0) (Θ f.left) c.length c.finish.2
    (Chord.ofLinkChord c).norm_start (htop ▸ hΘ' f.left) (by
      rw [← hK]
      refine (congrArg Prod.fst htop).trans ?_
      show c.start.1 + c.length • c.start.2 = c.length • c.start.2
      rw [hc.1.1, zero_add])).1 c.length_pos
  -- the long chord
  have hover : (g 0).IsOver (stripCylinder
      (.ofReebChord ((e 0).toReebChord (hpure 0).1), false)) := by
    have h2 := hg 0
    rwa [show b 0 = false from (hpure 0).2] at h2
  obtain ⟨-, -, ⟨h2, -⟩ | ⟨-, -, ψ, hψ, ⟨q, hq⟩, q', hq'⟩⟩ := hends h K 0 i₀ hK S Θ hΘ' _ _ hover
  · exact absurd hi (not_le.2 h2)
  obtain ⟨P, hP, hP'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  obtain ⟨a, ha⟩ := hP' (A 0 0, A 0 1)
  replace hs0 : Θ (s 0) = φ + k * (2 * Real.pi) := by
    rw [hs, Fin.cons_zero, hs0]
    ring
  have hs1 : Θ (s 1) = Real.pi - ψ + q' * (2 * Real.pi) := by
    rw [hs]
    show Θ (g 0).right = _
    linarith
  have ht0 : Θ (t 0) = ψ + (q + a : ℤ) * (2 * Real.pi) := by
    rw [ht]
    show Θ ((g 0).left + turns (A 0)) = _
    rw [hP, ha]
    push_cast
    linarith
  -- the angles
  have hπ := Real.pi_gt_three
  have hcos {φ : ℝ} (h2 : |φ| ≤ 1 / 9) : 0 < Real.cos φ := by
    rw [abs_le] at h2
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hΛs (j) := ((hΛ (s j)).2 (hst j).1).1
  have hΛt (j) := ((hΛ (t j)).2 (hst j).2).1
  have key := hw.abs_re_sub_le_pi hw1 hang.continuous.1 hang.eq_sin hne
    (by
      rw [hΛs, hs0, Real.cos_add_int_mul_two_pi]
      exact (hcos hφ.le).ne')
    (by
      rw [hΛs, hΛt, hs1, ht0, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
        Real.cos_pi_sub]
      linarith [hcos hψ])
  simp only [Complex.sub_re, hΛs, hΛt] at key
  rw [Fin.sum_univ_two] at hsum
  rw [abs_le] at key hψ
  rw [abs_lt] at hsum hφ
  have h2 : Θ (t 0) - Θ (s 0) = ψ - φ + (q + a - k : ℤ) * (2 * Real.pi) := by
    rw [ht0, hs0]
    push_cast
    ring
  have h3 : q + a - k = 0 := by
    rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one, abs_lt]
    constructor <;> nlinarith
  rw [h3, Int.cast_zero, zero_mul, add_zero] at h2
  refine Fin.forall_fin_two.2 ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith

end Thin

end KnotContact
