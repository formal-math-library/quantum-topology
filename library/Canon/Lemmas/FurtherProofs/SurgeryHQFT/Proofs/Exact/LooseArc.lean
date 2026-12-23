/-
The arcs of a loose graph braid near their ends, and their twists.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BraidTurns
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.DrawnArc
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Twist
import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Loose arcs

The boxes of the arcs of a graph braid are apart, meet those of the coupons only at their ends,
and there agree with the drawn arcs.  So each arc of a loose graph braid has a twist.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_arc_eq_drawnArc`: the arcs near their ends.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_hasTwist`: the twist.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology InnerProductSpace

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

namespace Exact

/-- The box is compact. -/
theorem isCompact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- A space box has injective differentials on an open set about the box. -/
theorem exists_domain_spaceBox {e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : IsSpaceBox e) :
    ∃ U, IsOpen U ∧ box ⊆ U ∧ ContDiffOn ℝ ∞ e U ∧ InjOn e U ∧
      ∀ p ∈ U, Injective (fderiv ℝ e p) := by
  obtain ⟨U, hU, hbU, hs, hi, ho⟩ := he
  refine ⟨U, hU, hbU, hs, hi, fun p hp => ?_⟩
  have h := (ho p hp).bijective_mfderiv.1
  rwa [mfderiv_eq_fderiv] at h

/-- In a frame that is not parallel to the curve, a field not parallel to it has a coordinate
that is not zero. -/
theorem normalCoord_ne_zero {v F W : EuclideanSpace ℝ (Fin 3)} (hF : Knot.cross v F ≠ 0)
    (hW : ∀ c : ℝ, W ≠ c • v) : normalCoord v F W ≠ 0 := by
  intro h
  set N := Knot.cross v F with hN
  set M := Knot.cross N v with hM
  have h1 : ⟪W, M⟫_ℝ = 0 := congrArg Complex.re h
  have h2 : ⟪W, N⟫_ℝ = 0 := congrArg Complex.im h
  have hNv : ⟪N, v⟫_ℝ = 0 := Knot.inner_cross_left v F
  have hNpos : 0 < ⟪N, N⟫_ℝ := real_inner_self_pos.2 hF
  have hv : v ≠ 0 := fun h0 => hF (by rw [hN, h0]; ext i; fin_cases i <;> simp [Knot.cross])
  have hvpos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.2 hv
  -- `v`, `N`, `M` are orthogonal
  refine hW (⟪W, v⟫_ℝ / ⟪v, v⟫_ℝ) ?_
  set R := W - (⟪W, v⟫_ℝ / ⟪v, v⟫_ℝ) • v with hR
  have hR0 : ⟪R, v⟫_ℝ = 0 := by
    rw [hR, inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  have hRN : ⟪R, N⟫_ℝ = 0 := by
    rw [hR, inner_sub_left, real_inner_smul_left, h2, real_inner_comm N v, hNv]
    ring
  have hRM : ⟪R, Knot.cross N v⟫_ℝ = 0 := by
    rw [hR, inner_sub_left, real_inner_smul_left, ← hM, h1, real_inner_comm M v, hM,
      Knot.inner_cross_right]
    ring
  have key := Knot.inner_cross_sq N v R
  rw [hRM, hNv, real_inner_comm R v, hR0, hRN] at key
  have hz : ⟪R, R⟫_ℝ = 0 := by
    rcases eq_or_ne ⟪R, R⟫_ℝ 0 with h0 | h0
    · exact h0
    · have : 0 < ⟪R, R⟫_ℝ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm h0)
      exfalso
      nlinarith [mul_pos (mul_pos hNpos hvpos) this]
  exact sub_eq_zero.1 (hR ▸ inner_self_eq_zero.1 hz)

/-- The vertical is upright in its own frame. -/
theorem normalCoord_vertical (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    normalCoord v (EuclideanSpace.single 2 1) (c • EuclideanSpace.single 2 1) =
      ((c * (v 0 ^ 2 + v 1 ^ 2) : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
    simp [normalCoord, Knot.inner_eq_three, Knot.cross, pow_two]
    try ring_nf
    try simp
  · rw [Complex.ofReal_im]
    simp [normalCoord, Knot.inner_eq_three, Knot.cross]

end Exact

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

open Exact Braid Braid.ClosedBraid

variable (Q : GraphBraid P)

/-- Off the link the surgery map is one to one. -/
theorem eq_of_surgery_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i t, Q.link i t ≠ x)
    (hy : ∀ i t, Q.link i t ≠ y)
    (e : Q.surgery (Knot.stereoInv x) = Q.surgery (Knot.stereoInv y)) : x = y := by
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 3), (∀ i t, Q.link i t ≠ z) →
      Knot.stereoInv z ∈ Q.link.toSphere.complement := fun z hz => by
    rw [Knot.Link.mem_complement]
    exact fun i t e => hz i t (Knot.stereoInv_injective e)
  exact Knot.stereoInv_injective (Q.surgery_injOn (hmem x hx) (hmem y hy) e)

/-- The boxes of different arcs are apart. -/
theorem arc_eq_imp {a a' : P.graph.Arc} {q q' : ℝ × ℝ × ℝ} (hq : q ∈ box) (hq' : q' ∈ box)
    (e : Q.arc a q = Q.arc a' q') : a = a' := by
  by_contra h
  refine Set.disjoint_left.1 (P.graph.arc_disjoint a a' h) (mem_image_of_mem _ hq) ⟨q', hq', ?_⟩
  rw [((Q.arc_eq a).self_of_nhdsSet q hq).2, ((Q.arc_eq a').self_of_nhdsSet q' hq').2, e]

/-- An arc meets a coupon only at its ends. -/
theorem arc_ne_drawnCoupon {a : P.graph.Arc} {c : Fin P.graph.coupons} {q q' : ℝ × ℝ × ℝ}
    (hq : q ∈ box) (hq0 : 0 < q.2.1) (hq1 : q.2.1 < 1) (hq' : q' ∈ box) :
    Q.arc a q ≠ drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q' := fun e => by
  have h := ((Q.arc_eq a).self_of_nhdsSet q hq).2
  rw [e, ← ((Q.coupon_eq c).self_of_nhdsSet q' hq').2] at h
  rcases P.graph.arc_coupon a c q hq q' hq' h with ⟨h1, -⟩ | ⟨h0, -⟩ <;> linarith

/-- A port of a drawn coupon continues as the drawn arc from its slot. -/
theorem drawnCoupon_portPlace (c : Fin P.graph.coupons) (i : Fin (P.graph.size c)) (s z θ : ℝ) :
    drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c)
        (portPlace (P.graph.size c) i s, (1 - θ / (Real.pi / 4)) / 2, z) =
      spacePoint Q.slots (((Q.slot ⟨c, i⟩).val : ℂ) + (((s - 1 / 2) / 4 : ℝ) : ℂ) -
        (z / 8 : ℝ) * Complex.I) θ := by
  have h1 : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  have hne : 4 * (P.graph.size c : ℝ) - 1 ≠ 0 := by linarith
  have e : ((Q.first + P.portStart c : ℕ) : ℝ) - 3 / 8 +
      portPlace (P.graph.size c) i s * ((P.graph.size c : ℝ) - 1 / 4) =
      ((Q.slot ⟨c, i⟩).val : ℝ) + (s - 1 / 2) / 4 := by
    rw [Q.slot_eq, portPlace]
    push_cast
    field_simp
    ring
  have e' : Real.pi / 4 * (1 - 2 * ((1 - θ / (Real.pi / 4)) / 2)) = θ := by
    field_simp
    ring
  simp only [drawnCoupon, e, e', Complex.ofReal_add, Complex.ofReal_natCast]

/-- **The arcs near their ends.**  There the boxes of the arcs are those of the drawn arcs. -/
theorem exists_arc_eq_drawnArc : ∃ δ > 0, ∀ a, ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 →
    q.2.2 ∈ Icc (-1 : ℝ) 1 → (|q.2.1| < δ ∨ |q.2.1 - 1| < δ) →
      Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) q := by
  suffices key : ∀ a, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 →
      q.2.2 ∈ Icc (-1 : ℝ) 1 → (|q.2.1| < δ ∨ |q.2.1 - 1| < δ) →
        Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) q by
    obtain ⟨δ, h, hδ⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  intro a
  obtain ⟨δ₁, hδ₁, h1⟩ := P.graph.arc_start a
  obtain ⟨δ₀, hδ₀, h0⟩ := P.graph.arc_end a
  have hthick : ∀ {p : ℝ × ℝ × ℝ → Prop}, (∀ᶠ q in 𝓝ˢ box, p q) →
      ∃ ρ > 0, ∀ q, (∃ q' ∈ box, dist q q' < ρ) → p q := fun hp => by
    obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1 hp
    obtain ⟨ρ, hρ, hsub⟩ := isCompact_box.exists_thickening_subset_open hU hbU
    exact ⟨ρ, hρ, fun q hq => hUp (hsub (Metric.mem_thickening_iff.2 hq))⟩
  obtain ⟨ρa, hρa, ha⟩ := hthick (Q.arc_eq a)
  obtain ⟨ρs, hρs, hs⟩ := hthick (Q.coupon_eq a.1)
  obtain ⟨ρe, hρe, he⟩ := hthick (Q.coupon_eq (P.graph.perm a).1)
  set δ₂ := min (min δ₀ δ₁) (min (min ρa (1 / 12)) (min (ρs / 3) (ρe / 3))) with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ₂0] with δ hδ q hs1 hz1 ht
  obtain ⟨s, t, z⟩ := q
  simp only at hs1 hz1 ht ⊢
  have hport : ∀ c (i : Fin (P.graph.size c)),
      portPlace (P.graph.size c) i s ∈ Icc (0 : ℝ) 1 := fun c i => by
    have h' : ((i : ℕ) : ℝ) + 1 ≤ P.graph.size c := by exact_mod_cast i.isLt
    have h'' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith [hs1.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs1.2])⟩
  have hlt : ∀ {x : ℝ}, |x| < δ →
      |x| < δ₀ ∧ |x| < δ₁ ∧ |x| < ρa ∧ |x| < 1 / 12 ∧ 3 * |x| < ρs ∧ 3 * |x| < ρe := fun hx => by
    have h := hx.trans hδ.2
    simp only [hδ₂, lt_min_iff] at h
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := h
    exact ⟨a1, a2, a3, a4, by linarith, by linarith⟩
  have hdist : ∀ (u v z : ℝ) (x : ℝ), dist ((u, v + x, z) : ℝ × ℝ × ℝ) (u, v, z) = |x| :=
    fun u v z x => by simp [Prod.dist_eq]
  have hpi := Real.pi_pos
  rcases ht with ht | ht
  · -- the end
    obtain ⟨b0, -, ba, bt, -, be⟩ := hlt ht
    obtain ⟨c, i⟩ := P.graph.perm a
    have hp := hport (P.graph.perm a).1 (P.graph.perm a).2
    have hqa := ha (s, t, z) ⟨(s, 0, z), ⟨hs1, by norm_num, hz1⟩, by
      simpa using (hdist s 0 z t).trans_lt ba⟩
    have hqc := he _ ⟨(portPlace (P.graph.size (P.graph.perm a).1) (P.graph.perm a).2 s, 1, z),
      ⟨hp, by norm_num, hz1⟩,
      (hdist _ 1 z (3 * t)).trans_lt (by rwa [abs_mul, abs_of_pos three_pos])⟩
    refine (Q.eq_of_surgery_eq hqa.1 hqc.1 ?_).trans ?_
    · rw [← hqa.2, ← hqc.2]
      exact h0 s hs1 z hz1 t b0
    · obtain ⟨hl, hr⟩ := abs_lt.1 bt
      set θ := -(Real.pi / 4) - 3 * Real.pi / 2 * t with hθ
      have e := Q.drawnCoupon_portPlace (P.graph.perm a).1 (P.graph.perm a).2 s z θ
      rw [show (1 - θ / (Real.pi / 4)) / 2 = 1 + 3 * t by rw [hθ]; field_simp; ring] at e
      rw [e, drawnArc, (drawnAngle_near_ends _).2 _ (by linarith)]
      have eθ : 3 * Real.pi / 2 * (1 - t) - 7 * Real.pi / 4 + 2 * Real.pi * (Q.turns a : ℝ) =
          θ + ((Q.turns a : ℤ) : ℝ) * (2 * Real.pi) := by rw [hθ]; push_cast; ring
      rw [eθ, drawnPoint_add_int_mul, drawnPoint_of_abs_le _ _ (abs_le.2
        ⟨by rw [hθ]; nlinarith, by rw [hθ]; nlinarith⟩), zpow_natCast, Q.turns_end,
        Sigma.eta, spacePoint, spacePoint]
      exact (cyl_add_int_mul_two_pi _ θ _).symm
  · -- the start
    obtain ⟨t', rfl⟩ : ∃ t', t = 1 + t' := ⟨t - 1, by ring⟩
    rw [add_sub_cancel_left] at ht
    obtain ⟨-, b1, ba, bt, bs, -⟩ := hlt ht
    have hqa := ha (s, 1 + t', z) ⟨(s, 1, z), ⟨hs1, by norm_num, hz1⟩,
      (hdist s 1 z t').trans_lt ba⟩
    have hqc := hs ((portPlace (P.graph.size a.1) a.2 s, 3 * t', z) : ℝ × ℝ × ℝ)
      ⟨(portPlace (P.graph.size a.1) a.2 s, 0, z), ⟨hport _ _, by norm_num, hz1⟩,
      by
        simpa [abs_mul] using (hdist (portPlace (P.graph.size a.1) a.2 s) 0 z (3 * t')).trans_lt
          (show |3 * t'| < ρs by rwa [abs_mul, abs_of_pos three_pos])⟩
    refine (Q.eq_of_surgery_eq hqa.1 hqc.1 ?_).trans ?_
    · rw [← hqa.2, ← hqc.2]
      exact h1 s hs1 z hz1 t' b1
    · obtain ⟨hl, hr⟩ := abs_lt.1 bt
      set θ := Real.pi / 4 - 3 * Real.pi / 2 * t' with hθ
      have e := Q.drawnCoupon_portPlace a.1 a.2 s z θ
      rw [show (1 - θ / (Real.pi / 4)) / 2 = 3 * t' by rw [hθ]; field_simp; ring] at e
      rw [e, drawnArc, show 1 - (1 + t') = -t' by ring,
        (drawnAngle_near_ends _).1 (-t') (by linarith),
        show Real.pi / 4 + 3 * Real.pi / 2 * -t' = θ by rw [hθ]; ring,
        drawnPoint_of_abs_le _ _ (abs_le.2 ⟨by rw [hθ]; nlinarith, by rw [hθ]; nlinarith⟩),
        Sigma.eta]

/-- Along the middle line of a loose arc the velocity is that of the drawn arc up to a positive
factor, so it is not vertical. -/
theorem velocity_horizontal (hQ : Q.IsLoose) (a : P.graph.Arc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun s => Q.arc a (1 / 2, s, 0)) t 0 ^ 2 +
      deriv (fun s => Q.arc a (1 / 2, s, 0)) t 1 ^ 2 ≠ 0 := by
  obtain ⟨τ, hτ, hτd, -, -, hτe⟩ := hQ a
  obtain ⟨U, hU, hbU, hs, -⟩ := Q.isSpaceBox_arc a
  set γ := fun s => Q.arc a (1 / 2, s, 0)
  have hg : DifferentiableAt ℝ γ t :=
    ((hs.contDiffAt (hU.mem_nhds (hbU ⟨by norm_num, ht, by norm_num⟩))).differentiableAt
      (by simp)).comp t (by fun_prop)
  set r := fun s => (Q.slots : ℝ) -
    (drawnPoint Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - τ s))).re
  set θ := fun s => drawnAngle (Q.turns a) (1 - τ s)
  have hθ : HasDerivAt θ (deriv (drawnAngle (Q.turns a)) (1 - τ t) * -deriv τ t) t :=
    (((contDiff_drawnAngle _).differentiable (by simp)) _).hasDerivAt.comp t
      (((hτ.differentiable (by simp)) t).hasDerivAt.const_sub 1)
  have hr : HasDerivAt r (deriv r t) t := by
    refine DifferentiableAt.hasDerivAt ?_
    exact ((Complex.reCLM.differentiableAt.comp t
      ((((contDiff_drawnPoint _ _).differentiable (by simp)) _).comp t
        hθ.differentiableAt))).const_sub _
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, γ s 0 = r s * Real.cos (θ s) ∧ γ s 1 = r s * Real.sin (θ s) :=
    fun s hs' => by
      simp only [γ, hτe s hs', drawnArc_eq_cyl, cyl_apply_zero, cyl_apply_one, r, θ]
      constructor <;> ring
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have d0 : deriv γ t 0 = deriv r t * Real.cos (θ t) +
      r t * (-Real.sin (θ t) * (deriv (drawnAngle (Q.turns a)) (1 - τ t) * -deriv τ t)) :=
    hu.eq_deriv _ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
      hg.hasDerivAt.hasDerivWithinAt)
      ((hr.mul ((Real.hasDerivAt_cos _).comp t hθ)).hasDerivWithinAt.congr_of_mem
        (fun s hs' => (hz s hs').1) ht)
  have d1 : deriv γ t 1 = deriv r t * Real.sin (θ t) +
      r t * (Real.cos (θ t) * (deriv (drawnAngle (Q.turns a)) (1 - τ t) * -deriv τ t)) :=
    hu.eq_deriv _ ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
      hg.hasDerivAt.hasDerivWithinAt)
      ((hr.mul ((Real.hasDerivAt_sin _).comp t hθ)).hasDerivWithinAt.congr_of_mem
        (fun s hs' => (hz s hs').2) ht)
  have hne : r t * (deriv (drawnAngle (Q.turns a)) (1 - τ t) * -deriv τ t) ≠ 0 :=
    mul_ne_zero (by linarith [(drawnPoint_re_mem Q.word (Q.slot a) (θ t)).2] : 0 < r t).ne'
      (mul_ne_zero (deriv_drawnAngle_pos (Q.turns_pos a) _).ne' (neg_ne_zero.2 (hτd t).ne'))
  intro h
  rw [d0, d1] at h
  apply hne
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  nlinarith [hsc, sq_nonneg (deriv r t),
    sq_nonneg (r t * (deriv (drawnAngle (Q.turns a)) (1 - τ t) * -deriv τ t))]

/-- At the ends the framing direction of an arc is vertical. -/
theorem fderiv_arc_vertical_end {δ : ℝ} {a : P.graph.Arc}
    (hend : ∀ a, ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2.2 ∈ Icc (-1 : ℝ) 1 →
      (|q.2.1| < δ ∨ |q.2.1 - 1| < δ) → Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : |t| < δ ∨ |t - 1| < δ) :
    fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 0, 1) = (1 / 8 : ℝ) • EuclideanSpace.single 2 1 := by
  obtain ⟨U, hU, hbU, hs, -⟩ := Q.isSpaceBox_arc a
  have hmem : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ U := hbU ⟨by norm_num, ht, by norm_num⟩
  have hline : HasDerivAt (fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' 0))
  have h1 := ((hs.contDiffAt (hU.mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  set θ := drawnAngle (Q.turns a) (1 - t) with hθ
  set p := drawnPoint Q.word (Q.slot a) θ with hp
  have h2 : HasDerivAt (fun z : ℝ => drawnArc Q.word (Q.slot a) (Q.turns a) (1 / 2, t, z))
      ((1 / 8 : ℝ) • EuclideanSpace.single 2 1) 0 := by
    have e : (fun z : ℝ => drawnArc Q.word (Q.slot a) (Q.turns a) (1 / 2, t, z)) =
        fun z => (z / 8) • EuclideanSpace.single 2 1 +
          cyl ((Q.slots : ℝ) - p.re, -p.im) θ := funext fun z => by
      ext i
      fin_cases i <;>
        simp [drawnArc_eq_cyl, cyl_apply_zero, cyl_apply_one, cyl_apply_two, ← hθ, ← hp]
      ring
    rw [e]
    exact (((hasDerivAt_id' (0 : ℝ)).div_const 8).smul_const _).add_const _
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with z hz
  exact hend a (1 / 2, t, z) (by norm_num) hz he

/-- **The twist.**  Every arc of a loose graph braid has a twist. -/
theorem exists_hasTwist (hQ : Q.IsLoose) (a : P.graph.Arc) : ∃ m, Q.HasTwist a m := by
  obtain ⟨U, hU, hbU, hs, -, hd⟩ := exists_domain_spaceBox (Q.isSpaceBox_arc a)
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ U := fun t ht =>
    hbU ⟨by norm_num, ht, by norm_num⟩
  set γ := fun s => Q.arc a (1 / 2, s, 0)
  have hm : ContDiff ℝ ∞ fun s : ℝ => ((1 / 2, s, 0) : ℝ × ℝ × ℝ) := by fun_prop
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t = fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 1, 0) :=
    fun t ht => (((hs.contDiffAt (hU.mem_nhds (hmid t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))))).deriv
  have hcont : ∀ v : ℝ × ℝ × ℝ,
      ContinuousOn (fun t => fderiv ℝ (Q.arc a) (1 / 2, t, 0) v) (Icc 0 1) := fun v =>
    ((hs.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).comp
      hm.continuous.continuousOn hmid
  have hv : ContinuousOn (deriv γ) (Icc 0 1) := (hcont (0, 1, 0)).congr hγd
  have hvc : ∀ i : Fin 3, ContinuousOn (fun t => deriv γ t i) (Icc 0 1) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hv
  have hWc : ∀ i : Fin 3,
      ContinuousOn (fun t => fderiv ℝ (Q.arc a) (1 / 2, t, 0) (0, 0, 1) i) (Icc 0 1) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (hcont (0, 0, 1))
  refine exists_isTurnNumber ?_ (fun t ht => normalCoord_ne_zero ?_ fun c e => ?_) ?_ ?_
  · have e : ∀ v W : EuclideanSpace ℝ (Fin 3),
        normalCoord v (EuclideanSpace.single 2 1) W = Complex.equivRealProdCLM.symm
          (-(W 0 * (v 0 * v 2)) - W 1 * (v 1 * v 2) + W 2 * (v 0 * v 0 + v 1 * v 1),
            W 0 * v 1 - W 1 * v 0) := fun v W => by
      apply Complex.ext <;> simp [normalCoord, Knot.inner_eq_three, Knot.cross] <;> ring
    simp only [e]
    have := hvc 0; have := hvc 1; have := hvc 2; have := hWc 0; have := hWc 1; have := hWc 2
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (ContinuousOn.prodMk (by fun_prop) (by fun_prop))
  · intro h
    refine Q.velocity_horizontal hQ a ht ?_
    have h1 : Knot.cross (deriv γ t) (EuclideanSpace.single 2 1) 0 = 0 := by rw [h]; simp
    have h2 : Knot.cross (deriv γ t) (EuclideanSpace.single 2 1) 1 = 0 := by rw [h]; simp
    simp [Knot.cross] at h1 h2
    show deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 = 0
    simp [h1, h2]
  · rw [hγd t ht, ← map_smul] at e
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hd _ (hmid t ht) e)
  all_goals
    obtain ⟨δ, hδ, hend⟩ := Q.exists_arc_eq_drawnArc
    beta_reduce
    rw [Q.fderiv_arc_vertical_end hend (by norm_num) (by simp [hδ]), normalCoord_vertical]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
