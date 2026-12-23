/-
The kinks of a turned pair in general position are the first crossings seen from the wall.
-/
import Canon.Lemmas.Khovanov.Mutation.GeneralPosition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curls at the wall

In the general position of `Canon/Lemmas/Khovanov/Mutation/GeneralPosition.lean` a component
leaving the wall in either direction meets first the double point of a kink, at two parameters
between which it passes no crossing and does not return to the wall: the diagram has a curl next
to each of the four points on either side.

## Main results

* `Knot.IsCurledAtWall`: the condition on a plane diagram.
* `Knot.TurnedPair.exists_generic`: general position, with curls at the wall and so a crossing
  between any two meetings of a component with it.
-/

open scoped Manifold ContDiff Topology
open Diagram Knot.RegularProjection

noncomputable section

namespace Knot

variable {n n' : ℕ}

/-- From every meeting with the unit circle, in both directions, the diagram first meets a
crossing twice with no other crossing and no meeting with the circle before or between. -/
def IsCurledAtWall (D : PlaneDiagram n) : Prop :=
  ∀ i s, ‖D i s‖ = 1 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ a b, 0 < a ∧ a < b ∧
    D i (s + σ * a) = D i (s + σ * b) ∧ ¬ SameParam i i (s + σ * a) (s + σ * b) ∧
    (∀ θ ∈ Set.Ioo 0 b, θ ≠ a → D i (s + σ * θ) ∉ D.crossings) ∧
    ∀ θ ∈ Set.Ioc 0 b, ‖D i (s + σ * θ)‖ ≠ 1

/-- At the radii of a double point of a kink the bump is one half, on their common side. -/
theorem kinkBump_param_of_double {δ r r' : ℝ} (hδ : 0 < δ) (hne : r ≠ r')
    (hX : kinkRadX δ 1 r = kinkRadX δ 1 r') (hY : kinkRadY δ 1 r = kinkRadY δ 1 r') :
    ∃ ε, (ε = 1 ∨ ε = -1) ∧ kinkBump (kinkParam δ ε r) = 1 / 2 ∧
      kinkBump (kinkParam δ ε r') = 1 / 2 ∧
      |r - kinkRadius δ ε| < δ / 8 ∧ |r' - kinkRadius δ ε| < δ / 8 := by
  obtain ⟨ε, hε, h1, h2⟩ := exists_common_side hδ zero_le_one le_rfl hX
  rw [kinkRadX_eq hδ hε h1, kinkRadX_eq hδ hε h2] at hX
  rw [kinkRadY_eq hδ hε h1, kinkRadY_eq hδ hε h2] at hY
  have h8 : δ / 8 ≠ 0 := by positivity
  have hp : kinkParam δ ε r ≠ kinkParam δ ε r' := fun he => hne (by
    rw [← kinkRadius_add_mul_kinkParam hδ ε r, ← kinkRadius_add_mul_kinkParam hδ ε r', he])
  obtain ⟨he, hb, -⟩ := kink_double hp (mul_left_cancel₀ h8 (add_left_cancel hX))
    (mul_left_cancel₀ h8 hY)
  have hb' : kinkBump (kinkParam δ ε r') = 1 / 2 := by rw [he, kinkBump_neg, hb]
  have hwin : ∀ x, kinkBump (kinkParam δ ε x) = 1 / 2 → |x - kinkRadius δ ε| < δ / 8 :=
    fun x hx => lt_of_not_ge fun hle => by
      rw [kinkBump_eq_zero ((one_le_abs_kinkParam_iff hδ).2 hle)] at hx
      norm_num at hx
  exact ⟨ε, hε, hb, hb', hwin r hb, hwin r' hb'⟩

namespace TurnedPair

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (P : TurnedPair L L')
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {δ : ℝ}
  (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2)
  (hM : ∀ i t, M i t = radialKink δ 1 (L i t))
include P hδ hδw hδh hM

omit hδ hM in
/-- A connected piece of a component inside the band runs on one ray. -/
theorem wallPoint_eq_of_band (i : Fin n) {u v : ℝ}
    (hband : ∀ x ∈ Set.uIcc u v, |‖vertProj (L i x)‖ - 1| ≤ δ) {k m : ZMod 4}
    (hk : L i u = ‖vertProj (L i u)‖ • wallPoint k)
    (hm : L i v = ‖vertProj (L i v)‖ • wallPoint m) : k = m := by
  have hq : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hpos : ∀ x ∈ Set.uIcc u v, 0 < ‖vertProj (L i x)‖ := fun x hx => by
    linarith [(abs_le.1 (hband x hx)).1]
  have hk4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hsign : ∀ j : Fin 3, j ≠ 2 → 0 < L i u j * L i v j := by
    intro j hj
    have hne : ∀ x ∈ Set.uIcc u v, L i x j ≠ 0 := by
      intro x hx h0
      obtain ⟨l, hl⟩ := P.eq_smul_wallPoint (mem_carrier L i x) ((hband x hx).trans hδw.le)
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p j) hl
      simp only [h0, PiLp.smul_apply, smul_eq_mul] at h1
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact (hpos x hx).ne' h2
      · fin_cases j
        · revert h2
          obtain rfl | rfl | rfl | rfl := hk4 l <;> simp +decide [wallPoint]
        · revert h2
          obtain rfl | rfl | rfl | rfl := hk4 l <;> simp +decide [wallPoint]
        · exact hj rfl
    by_contra hcon
    have hu := hne u Set.left_mem_uIcc
    have hv := hne v Set.right_mem_uIcc
    have hc : ContinuousOn (fun x => L i x j) (Set.uIcc u v) :=
      ((PiLp.continuous_apply 2 _ j).comp (L.contDiff i).continuous).continuousOn
    have hmem : (0 : ℝ) ∈ Set.uIcc (L i u j) (L i v j) := by
      rw [Set.mem_uIcc]
      rcases hu.lt_or_gt with h1 | h1 <;> rcases hv.lt_or_gt with h2 | h2
      · exact absurd (mul_pos_of_neg_of_neg h1 h2) hcon
      · exact Or.inl ⟨h1.le, h2.le⟩
      · exact Or.inr ⟨h2.le, h1.le⟩
      · exact absurd (mul_pos h1 h2) hcon
    obtain ⟨x, hx, h0⟩ := intermediate_value_uIcc hc hmem
    exact hne x hx h0
  have h0 := hsign 0 (by decide)
  have h1 := hsign 1 (by decide)
  rw [hk, hm] at h0 h1
  have hu := hpos u Set.left_mem_uIcc
  have hv := hpos v Set.right_mem_uIcc
  have hp := mul_pos hu hv
  simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
  obtain rfl | rfl | rfl | rfl := hk4 k <;> obtain rfl | rfl | rfl | rfl := hk4 m <;>
    simp +decide [wallPoint] at h0 h1 ⊢ <;> nlinarith [mul_pos hp (mul_pos hq hq)]

/-- A component of the kinked link is curled at the wall. -/
theorem exists_kinked_curl {i : Fin n} {s : ℝ} (hs : ‖vertProj (M i s)‖ = 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ a b, 0 < a ∧ a < b ∧
      vertProj (M i (s + σ * a)) = vertProj (M i (s + σ * b)) ∧
      ¬ SameParam i i (s + σ * a) (s + σ * b) ∧
      (∀ θ ∈ Set.Ioo 0 b, θ ≠ a → ∀ j t, vertProj (M j t) = vertProj (M i (s + σ * θ)) →
        SameParam i j (s + σ * θ) t) ∧
      ∀ θ ∈ Set.Ioc 0 b, ‖vertProj (M i (s + σ * θ))‖ ≠ 1 := by
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hs' := P.norm_eq_one_of_kinked hδ hδw hδh hM hs
  set f : ℝ → ℝ := fun θ => ‖vertProj (L i (s + σ * θ))‖ with hf
  have hfc : Continuous f := ((vertProjL.continuous.comp (L.contDiff i).continuous).comp
    (continuous_const.add (continuous_const.mul continuous_id))).norm
  have hf0 : f 0 = 1 := by simp [hf, hs']
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hfd : ∀ θ, |f θ - 1| < P.width → ∃ g, g ≠ (0 : ℝ) ∧ HasDerivAt f g θ := by
    intro θ h
    obtain ⟨k, g, hg, hgd, -⟩ := P.exists_hasDerivAt_radius i h
    refine ⟨g * σ, mul_ne_zero hg hσ0, ?_⟩
    have h1 : HasDerivAt (fun x => s + σ * x) σ θ := by
      simpa using ((hasDerivAt_id θ).const_mul σ).const_add s
    exact hgd.comp θ h1
  have hrolle : ∀ x y, x < y → f x = f y → ∃ z ∈ Set.Ioo x y, δ ≤ |f z - 1| := by
    intro x y hxy he
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hxy hfc.continuousOn he
    obtain ⟨g, hg, hgd⟩ := hfd z ((hcon z hz).trans hδw)
    exact hg (hgd.deriv.symm.trans hd)
  have hper : f (2 * Real.pi) = 1 := by
    have h : L i (s + σ * (2 * Real.pi)) = L i s := by
      rcases hσ with rfl | rfl
      · rw [one_mul, L.periodic i s]
      · rw [neg_one_mul, ← sub_eq_add_neg, (L.periodic i).sub_eq s]
    simp [hf, h, hs']
  obtain ⟨z, hz, hzb⟩ := hrolle 0 (2 * Real.pi) Real.two_pi_pos (hf0.trans hper.symm)
  obtain ⟨T, ⟨hT, hTb⟩, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).inter_right
    (isClosed_le continuous_const (hfc.sub continuous_const).abs)).exists_isLeast
    ⟨z, Set.Ioo_subset_Icc_self hz, hzb⟩
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h0 => by
    have : δ ≤ |f T - 1| := hTb
    rw [← h0, hf0, sub_self, abs_zero] at this
    linarith
  have hsmall : ∀ x ∈ Set.Ico 0 T, |f x - 1| < δ := fun x hx => lt_of_not_ge fun h =>
    (hmin ⟨⟨hx.1, hx.2.le.trans hT.2⟩, h⟩).not_gt hx.2
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ δ ≤ ε * (f T - 1) := by
    rcases le_abs.1 (show δ ≤ |f T - 1| from hTb) with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  set g : ℝ → ℝ := fun x => ε * (f x - 1) with hg
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hgc : Continuous g := continuous_const.mul (hfc.sub continuous_const)
  have hginj : Set.InjOn g (Set.Icc 0 T) := by
    intro x hx y hy he
    by_contra hne
    have he' : f x = f y := sub_left_inj.1 (mul_left_cancel₀ hε0 he)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨w, hw, hwb⟩ := hrolle x y h he'
      exact absurd (hsmall w ⟨hx.1.trans hw.1.le, hw.2.trans_le hy.2⟩) (not_lt.2 hwb)
    · obtain ⟨w, hw, hwb⟩ := hrolle y x h he'.symm
      exact absurd (hsmall w ⟨hy.1.trans hw.1.le, hw.2.trans_le hx.2⟩) (not_lt.2 hwb)
  have hg0 : g 0 = 0 := by simp [hg, hf0]
  have hmono : StrictMonoOn g (Set.Icc 0 T) :=
    hgc.continuousOn.strictMonoOn_of_injOn_Icc hT0.le
      (hg0.le.trans (hδ.le.trans hεT)) hginj
  -- the two radii of the double point on this side
  obtain ⟨p, q, hp, hq, hpq, hX, hY⟩ : ∃ p q, |p - kinkRadius δ ε| < δ / 8 ∧
      |q - kinkRadius δ ε| < δ / 8 ∧ ε * (p - 1) < ε * (q - 1) ∧
      kinkRadX δ 1 p = kinkRadX δ 1 q ∧ kinkRadY δ 1 p = kinkRadY δ 1 q := by
    obtain ⟨p, q, hp, hq, hne, hX, hY⟩ := exists_kinkRad_double hδ hε
    rcases lt_trichotomy (ε * (p - 1)) (ε * (q - 1)) with h | h | h
    · exact ⟨p, q, hp, hq, h, hX, hY⟩
    · exact absurd (sub_left_inj.1 (mul_left_cancel₀ hε0 h)) hne
    · exact ⟨q, p, hq, hp, h, hX.symm, hY.symm⟩
  have hside : ∀ x, |x - kinkRadius δ ε| < δ / 8 → ε * (x - 1) ∈ Set.Ioo 0 δ := by
    intro x hx
    obtain ⟨x1, x2⟩ := abs_lt.1 hx
    rw [kinkRadius] at x1 x2
    rcases hε with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hpre : ∀ x, |x - kinkRadius δ ε| < δ / 8 → ∃ θ ∈ Set.Ioo 0 T, f θ = x := by
    intro x hx
    obtain ⟨θ, hθ, he⟩ := intermediate_value_Ioo hT0.le hgc.continuousOn
      (show ε * (x - 1) ∈ Set.Ioo (g 0) (g T) from
        ⟨hg0.symm ▸ (hside x hx).1, (hside x hx).2.trans_le hεT⟩)
    exact ⟨θ, hθ, sub_left_inj.1 (mul_left_cancel₀ hε0 he)⟩
  obtain ⟨a, ha, hfa⟩ := hpre p hp
  obtain ⟨b, hb, hfb⟩ := hpre q hq
  have hab : a < b := (hmono.lt_iff_lt (Set.Ioo_subset_Icc_self ha)
    (Set.Ioo_subset_Icc_self hb)).1 (by simp only [hg]; rw [hfa, hfb]; exact hpq)
  have hband : ∀ θ ∈ Set.Icc 0 b, |‖vertProj (L i (s + σ * θ))‖ - 1| ≤ δ := fun θ hθ =>
    (hsmall θ ⟨hθ.1, hθ.2.trans_lt hb.2⟩).le
  refine ⟨a, b, ha.1, hab, ?_, fun hsp => ?_, fun θ hθ hθa j t he => ?_, fun θ hθ h1 => ?_⟩
  · have hband' : ∀ x ∈ Set.uIcc (s + σ * a) (s + σ * b), |‖vertProj (L i x)‖ - 1| ≤ δ := by
      intro x hx
      obtain ⟨θ, hθ, rfl⟩ := intermediate_value_uIcc (a := a) (b := b)
        (f := fun θ => s + σ * θ) (Continuous.continuousOn (by fun_prop)) hx
      rw [Set.uIcc_of_le hab.le] at hθ
      exact hband θ ⟨ha.1.le.trans hθ.1, hθ.2⟩
    obtain ⟨k, hk, ek, -⟩ := P.exists_kinked_point hδ hδw hδh (mem_carrier L i (s + σ * a))
      (hband a ⟨ha.1.le, hab.le⟩) hone
    obtain ⟨m, hm, em, -⟩ := P.exists_kinked_point hδ hδw hδh (mem_carrier L i (s + σ * b))
      (hband b ⟨(ha.1.trans hab).le, le_rfl⟩) hone
    obtain rfl := P.wallPoint_eq_of_band hδw hδh i hband' hk hm
    rw [hM, hM, ek, em, show ‖vertProj (L i (s + σ * a))‖ = p from hfa,
      show ‖vertProj (L i (s + σ * b))‖ = q from hfb, hX, hY]
    ext l
    fin_cases l <;> simp [vertProj]
  · have hh := congrArg (fun x => ‖vertProj x‖) (PlaneDiagram.link_apply_eq_of_sameParam L hsp)
    exact hpq.ne (by rw [← hfa, ← hfb]; exact congrArg (fun r => ε * (r - 1)) hh)
  · by_contra hne
    rw [hM, hM] at he
    obtain ⟨-, hrr, hX', hY', -⟩ := P.kinked_double hδ hδw hδh he.symm hne
      (hband θ ⟨hθ.1.le, hθ.2.le⟩)
    obtain ⟨ε', hε', hbr, -, hr, -⟩ := kinkBump_param_of_double hδ hrr hX' hY'
    obtain ⟨ε'', hε'', hbp, hbq, hp', -⟩ :=
      kinkBump_param_of_double hδ (fun h => hpq.ne (by rw [h])) hX hY
    have hgpos : 0 < g θ := hg0 ▸ hmono (Set.left_mem_Icc.2 hT0.le)
      ⟨hθ.1.le, (hθ.2.trans hb.2).le⟩ hθ.1
    have hεeq : ε' = ε ∧ ε'' = ε := by
      simp only [hg, hf] at hgpos
      obtain ⟨r1, r2⟩ := abs_lt.1 hr
      obtain ⟨p1, p2⟩ := abs_lt.1 hp'
      have p0 := (hside p hp).1
      simp only [kinkRadius] at r1 r2 p1 p2
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> rcases hε'' with rfl | rfl <;>
        first
          | exact ⟨rfl, rfl⟩
          | (exfalso; linarith)
    obtain ⟨rfl, rfl⟩ := hεeq
    have hθI : θ ∈ Set.Icc 0 T := ⟨hθ.1.le, (hθ.2.trans hb.2).le⟩
    have hinj : ∀ c ∈ Set.Ioo 0 T, f θ = f c → θ = c := fun c hc h =>
      hginj hθI (Set.Ioo_subset_Icc_self hc) (by simp only [hg, h])
    have e := kinkRadius_add_mul_kinkParam hδ ε'' (f θ)
    have ep := kinkRadius_add_mul_kinkParam hδ ε'' p
    have eq' := kinkRadius_add_mul_kinkParam hδ ε'' q
    have hne0 : kinkBump (kinkParam δ ε'' (f θ)) ≠ 0 := by
      rw [show kinkBump (kinkParam δ ε'' (f θ)) = 1 / 2 from hbr]
      norm_num
    rcases eq_or_eq_neg_of_kinkBump_eq (hbr.trans hbp.symm) hne0 with h | h
    · exact hθa (hinj a ha (by rw [hfa, ← e, ← ep, h]))
    · rcases eq_or_eq_neg_of_kinkBump_eq (hbr.trans hbq.symm) hne0 with h' | h'
      · exact hθ.2.ne (hinj b hb (by rw [hfb, ← e, ← eq', h']))
      · exact hpq.ne (by rw [← ep, ← eq', show kinkParam δ ε'' p = kinkParam δ ε'' q by linarith])
  · have h2 : f θ = 1 := P.norm_eq_one_of_kinked hδ hδw hδh hM h1
    have h3 := hmono (Set.left_mem_Icc.2 hT0.le) ⟨hθ.1.le, hθ.2.trans hb.2.le⟩ hθ.1
    simp [hg, h2, hf0] at h3

omit hδ hδw hδh hM in
/-- **General position with curls.**  A turned pair is isotopic to a turned pair whose first link
has a regular projection that is curled at the wall. -/
theorem exists_generic :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (Q : TurnedPair M M') (D : PlaneDiagram n), Q.axis = P.axis ∧
        Q.insideReversed = P.insideReversed ∧ L.IsotopicB M ∧ L'.IsotopicB M' ∧
        D.IsProjectionOf M ∧ IsCurledAtWall D ∧
        ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Set.Ioo s t, D i u ∈ D.crossings := by
  obtain ⟨K, K', R, hRa, hRr, hLK, hLK', r1, r2, r3⟩ := P.exists_regular
  obtain ⟨δ, hδ, hδw, hδh⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R.width ∧ δ ≤ 1 / 2 :=
    ⟨min (R.width / 2) (1 / 2), lt_min (by linarith [R.width_pos]) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith [R.width_pos]), min_le_right _ _⟩
  obtain ⟨M, M', Q, hQa, hQr, hM, hKM, hKM'⟩ := R.exists_kinked hδ hδw hδh
  refine ⟨M, M', Q, PlaneDiagram.ofLink M (R.kinked_immersed hδ hδw hδh hM r1)
      (fun i j s t h => R.kinked_transversal hδ hδw hδh hM r2 h)
      (fun i j k s t u h h' => R.kinked_no_triple hδ hδw hδh hM r3 h h'),
    hQa.trans hRa, hQr.trans hRr, hLK.trans hKM, hLK'.trans hKM',
    PlaneDiagram.isProjectionOf_ofLink M _ _ _, ?_, fun i s t hst hs ht => ?_⟩
  · intro i s hs σ hσ
    obtain ⟨a, b, ha, hab, he, hne, hfree, hwall⟩ :=
      R.exists_kinked_curl hδ hδw hδh hM hs hσ
    refine ⟨a, b, ha, hab, he, hne, fun θ hθ hθa hmem => ?_, hwall⟩
    obtain ⟨j, k, u, v, h1, h2, hsp⟩ := hmem
    exact hsp ((hfree θ hθ hθa j u h1).symm.trans (hfree θ hθ hθa k v h2))
  · obtain ⟨u, hu, j, w, h, hne⟩ := R.exists_kinked_crossing hδ hδw hδh hM hst hs ht
    exact ⟨u, hu, i, j, u, w, rfl, h, hne⟩

end TurnedPair

end Knot
