/-
Smooth twists of the plane along a circle.
-/
import Canon.Lemmas.FloerLinks.Adapted.GluedChart
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimLift
import Canon.Lemmas.FloerLinks.Picture.Chart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twists along a circle

A small turn of the plane about a point by an angle that depends on the point is a smooth
homeomorphism with regular differential that keeps all circles about it.  Composites of such turns,
each still at the points already in place, take finitely many points of a circle to any points that
have the same cyclic order, and move nothing off an annulus about the circle.

## Main definitions

* `FloerLinks.Adapted.IsTwist`: these homeomorphisms, with their angle on the circle.

## Main results

* `FloerLinks.Adapted.exists_twist`: the points are put in place.
-/

open Set Filter Topology FoamCat
open Canon (circlePlanePoint)
open scoped ContDiff NNReal

noncomputable section

namespace FloerLinks.Adapted

/-- A smooth regular homeomorphism of the plane, isotopic to the identity, that keeps the circles
about `c`, fixes the points whose squared distance from it is outside `(a, b)` and turns the point
of angle `θ` of the circle of radius `r` to that of angle `τ θ`. -/
structure IsTwist (c : ℝ × ℝ) (r a b : ℝ) (T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (τ : ℝ → ℝ) : Prop where
  isotopy : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = T x
  contDiff : ContDiff ℝ ∞ T
  regular : ∀ z, Function.Injective (fderiv ℝ T z)
  sqDist_eq : ∀ z, ((T z).1 - c.1) ^ 2 + ((T z).2 - c.2) ^ 2 = (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2
  apply_of_notMem : ∀ z, (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ∉ Ioo a b → T z = z
  rim : ∀ θ, T (circlePlanePoint c r θ) = circlePlanePoint c r (τ θ)
  strictMono : StrictMono τ
  turn : ∀ θ, τ (θ + 2 * Real.pi) = τ θ + 2 * Real.pi

variable {c : ℝ × ℝ} {r a b : ℝ}

/-- The identity is a twist. -/
theorem isTwist_refl : IsTwist c r a b (Homeomorph.refl _) id where
  isotopy := ⟨PlaneIsotopy.refl, fun _ => rfl⟩
  contDiff := contDiff_id
  regular z := by
    rw [show ⇑(Homeomorph.refl (ℝ × ℝ)) = id from rfl, fderiv_id]
    exact Function.injective_id
  sqDist_eq _ := rfl
  apply_of_notMem _ _ := rfl
  rim _ := rfl
  strictMono := strictMono_id
  turn _ := rfl

/-- Twists compose. -/
theorem IsTwist.trans {T T' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {τ τ' : ℝ → ℝ} (h : IsTwist c r a b T τ)
    (h' : IsTwist c r a b T' τ') : IsTwist c r a b (T.trans T') (τ' ∘ τ) where
  isotopy := exists_planeIsotopy_trans h.isotopy h'.isotopy
  contDiff := h'.contDiff.comp h.contDiff
  regular z := by
    rw [show ⇑(T.trans T') = ⇑T' ∘ ⇑T from rfl,
      fderiv_comp z (h'.contDiff.differentiable (by simp) _)
        (h.contDiff.differentiable (by simp) _)]
    exact (h'.regular _).comp (h.regular z)
  sqDist_eq z := (h'.sqDist_eq _).trans (h.sqDist_eq z)
  apply_of_notMem z hz := by
    rw [Homeomorph.trans_apply, h.apply_of_notMem z hz, h'.apply_of_notMem z hz]
  rim θ := by rw [Homeomorph.trans_apply, h.rim, h'.rim]; rfl
  strictMono := h'.strictMono.comp h.strictMono
  turn θ := by simp [h.turn, h'.turn]

/-- The displacement of a turn by the angle `t * f z` at the point `z`. -/
def turnShift (c : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  ((Real.cos (p.1 * f p.2) - 1) * (p.2.1 - c.1) - Real.sin (p.1 * f p.2) * (p.2.2 - c.2),
    Real.sin (p.1 * f p.2) * (p.2.1 - c.1) + (Real.cos (p.1 * f p.2) - 1) * (p.2.2 - c.2))

/-- Small turns by a smooth angle of compact support are displacements with small constant. -/
theorem exists_forall_turnShift_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hfK : ∀ z, z ∉ K → f z = 0) :
    ∃ δ > 0, ∀ t, |t| ≤ δ → (ContDiff ℝ ∞ fun z => turnShift c f (t, z)) ∧
      (∀ z, ‖fderiv ℝ (fun z => turnShift c f (t, z)) z‖ ≤ 1 / 2) := by
  have hU : ContDiff ℝ ∞ (turnShift c f) := by
    unfold turnShift
    fun_prop
  set D : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun p =>
    (fderiv ℝ (turnShift c f) p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hDc : Continuous D := ((hU.continuous_fderiv (by simp)).clm_comp continuous_const)
  have hfd : ∀ t z, fderiv ℝ (fun z => turnShift c f (t, z)) z = D (t, z) := fun t z =>
    ((hU.differentiable (by simp) (t, z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right t z)).fderiv
  have h0 : ∀ z, D (0, z) = 0 := fun z => by
    rw [← hfd, show (fun z => turnShift c f (0, z)) = fun _ => (0 : ℝ × ℝ) from
      funext fun z => by simp [turnShift], fderiv_const_apply]
  have hout : ∀ t z, z ∉ K → D (t, z) = 0 := fun t z hz => by
    have he : (fun z => turnShift c f (t, z)) =ᶠ[𝓝 z] fun _ => (0 : ℝ × ℝ) :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) fun w hw => by
        simp [turnShift, hfK w hw]
    rw [← hfd, he.fderiv_eq, fderiv_const_apply]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, ‖D (t, z)‖ < 1 / 2 :=
    hK.eventually_forall_of_forall_eventually fun z _ =>
      hDc.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [h0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨δ, hδ, fun t ht => ⟨hU.comp (contDiff_const.prodMk contDiff_id), fun z => ?_⟩⟩
  rw [hfd]
  by_cases hz : z ∈ K
  · exact (hball (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht) z hz).le
  · simp [hout t z hz]

/-- **Small turns are twists.** -/
theorem exists_smallTwist (hr : 0 < r) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hfK : ∀ z, z ∉ K → f z = 0)
    (hfab : ∀ z, (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ∉ Ioo a b → f z = 0) :
    ∃ δ > 0, ∀ t, |t| ≤ δ → ∃ T, IsTwist c r a b T
      fun θ => θ + t * f (circlePlanePoint c r θ) := by
  obtain ⟨δ, hδ, hle⟩ := exists_forall_turnShift_le (c := c) hf hK hfK
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨hs, hd⟩ := hle t ht
  have hlip : LipschitzWith (1 / 2) fun z => turnShift c f (t, z) :=
    lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp)) fun z => by
      rw [← NNReal.coe_le_coe]
      simpa using hd z
  obtain ⟨ψ, hψ⟩ := Picture.exists_planeIsotopy_of_lipschitz hlip (by norm_num)
  have hT : ⇑(ψ.toFun 1) = fun z => z + turnShift c f (t, z) := funext hψ
  have hrim : ∀ θ, ψ.toFun 1 (circlePlanePoint c r θ) =
      circlePlanePoint c r (θ + t * f (circlePlanePoint c r θ)) := fun θ => by
    rw [hψ]
    generalize he : f (circlePlanePoint c r θ) = e
    simp only [turnShift, he]
    refine Prod.ext ?_ ?_ <;>
      simp only [circlePlanePoint, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add] <;> ring
  have hcont : Continuous fun θ => θ + t * f (circlePlanePoint c r θ) := by
    have := hf.continuous
    unfold circlePlanePoint
    fun_prop
  have hturn : ∀ θ : ℝ, (fun θ => θ + t * f (circlePlanePoint c r θ)) (θ + 2 * Real.pi) =
      (fun θ => θ + t * f (circlePlanePoint c r θ)) θ + 2 * Real.pi := fun θ => by
    simp only [circlePlanePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  refine ⟨ψ.toFun 1, ⟨ψ, fun _ => rfl⟩, hT ▸ contDiff_id.add hs, fun z => ?_, fun z => ?_,
    fun z hz => ?_, hrim, ?_, hturn⟩
  · rw [hT, fderiv_fun_add differentiableAt_fun_id (hs.differentiable (by simp) z), fderiv_fun_id]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := ((fderiv ℝ (fun z => turnShift c f (t, z)) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd z) (norm_nonneg v))
    simp only [add_apply, ContinuousLinearMap.id_apply] at hv
    rw [← neg_eq_of_add_eq_zero_right hv, norm_neg] at h1
    exact norm_eq_zero.1 (by linarith [norm_nonneg v])
  · rw [hψ]
    simp only [turnShift, Prod.fst_add, Prod.snd_add]
    linear_combination ((z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) *
      Real.cos_sq_add_sin_sq (t * f z)
  · rw [hψ]
    simp [turnShift, hfab z hz]
  · refine (hcont.strictMono_of_inj fun x y h => ?_).resolve_right fun hanti => ?_
    · obtain ⟨k, rfl⟩ := exists_turns hr.ne' ((ψ.toFun 1).injective
        ((hrim x).trans ((congrArg _ h).trans (hrim y).symm)))
      have hk : (fun θ : ℝ => circlePlanePoint c r θ) (y + k * (2 * Real.pi)) =
          circlePlanePoint c r y := by
        simp [circlePlanePoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      simp only at h hk
      rw [hk] at h
      linarith
    · have := hanti Real.two_pi_pos
      have h0 := hturn 0
      rw [zero_add] at h0
      simp only at this h0
      linarith [Real.two_pi_pos]

/-- **Points of a circle put in place.**  A twist takes finitely many points of a circle to those
that an increasing angle gives. -/
theorem exists_twist {ι : Type*} [Finite ι] (hr : 0 < r) (ha : a < r ^ 2) (hb : r ^ 2 < b)
    (θ : ι → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφt : ∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi) :
    ∃ T τ, IsTwist c r a b T τ ∧ ∀ l, τ (θ l) = φ (θ l) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ T τ, IsTwist c r a b T τ ∧ ∀ l ∈ s, τ (θ l) = φ (θ l) by
    obtain ⟨T, τ, hT, h⟩ := h Finset.univ
    exact ⟨T, τ, hT, fun l => h l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, isTwist_refl, fun l hl => absurd hl (by simp)⟩
  | insert x s hx ih =>
    obtain ⟨T, τ, hT, hs⟩ := ih
    by_cases hxs : τ (θ x) = φ (θ x)
    · exact ⟨T, τ, hT, fun l hl => (Finset.mem_insert.1 hl).elim (fun e => e ▸ hxs) (hs l)⟩
    -- an angle that vanishes exactly at the points in place
    let q : ℝ × ℝ → ℝ := fun z => (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2
    let f : ℝ × ℝ → ℝ := fun z => Real.smoothTransition ((q z - a) / (r ^ 2 - a)) *
      Real.smoothTransition ((b - q z) / (b - r ^ 2)) *
      ∏ l ∈ s, (1 - ((z.1 - c.1) * Real.cos (φ (θ l)) +
        (z.2 - c.2) * Real.sin (φ (θ l))) / r)
    have hf : ContDiff ℝ ∞ f := by
      refine ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop)
    have hfab : ∀ z, q z ∉ Ioo a b → f z = 0 := fun z hz => by
      rcases not_and_or.1 hz with h | h
      · simp [f, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) (sub_pos.2 ha).le)]
      · simp [f, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) (sub_pos.2 hb).le)]
    have hfK : ∀ z, z ∉ roundDisc c (√b) → f z = 0 := fun z hz => hfab z fun hmem => hz (by
      show q z ≤ √b ^ 2
      rw [Real.sq_sqrt ((sq_nonneg r).trans hb.le)]
      exact hmem.2.le)
    obtain ⟨δ, hδ, hstep⟩ := exists_smallTwist hr hf (isCompact_roundDisc c (√b)) hfK hfab
    set w : ℝ → ℝ := fun u => ∏ l ∈ s, (1 - Real.cos (u - φ (θ l)))
    have hfw : ∀ u, f (circlePlanePoint c r u) = w u := fun u => by
      have hq : q (circlePlanePoint c r u) = r ^ 2 := Canon.sqDist_circlePlanePoint c r u
      simp only [f, hq, div_self (sub_pos.2 ha).ne', div_self (sub_pos.2 hb).ne',
        Real.smoothTransition.one, one_mul, w]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp only [circlePlanePoint, add_sub_cancel_left, Real.cos_sub]
      field_simp
    -- two angles are joined when a twist that keeps the points in place takes one to the other
    let P : ℝ → ℝ → Prop := fun u v => ∃ T τ, IsTwist c r a b T τ ∧ τ u = v ∧
      ∀ l ∈ s, τ (φ (θ l)) = φ (θ l)
    have hnear : ∀ u ∈ uIcc (τ (θ x)) (φ (θ x)), ∀ᶠ v in 𝓝 u, P u v ∧ P v u := by
      intro u hu
      have hwpos : 0 < w u := Finset.prod_pos fun l hl => by
        refine (sub_nonneg.2 (Real.cos_le_one _)).lt_of_ne fun h0 => ?_
        obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (sub_eq_zero.1 h0.symm).symm
        have hper : ∀ {g : ℝ → ℝ}, (∀ y, g (y + 2 * Real.pi) = g y + 2 * Real.pi) →
            g (θ l + k * (2 * Real.pi)) = g (θ l) + k * (2 * Real.pi) := fun {g} hg => by
          have hp : Function.Periodic (fun y => g y - y) (2 * Real.pi) := fun y => by
            show g (y + 2 * Real.pi) - (y + 2 * Real.pi) = g y - y
            linarith [hg y]
          have := hp.int_mul k (θ l)
          linarith [show g (θ l + k * (2 * Real.pi)) - (θ l + k * (2 * Real.pi)) =
            g (θ l) - θ l from this]
        have e1 : u = φ (θ l + k * (2 * Real.pi)) := by rw [hper hφt]; linarith
        have e2 : u = τ (θ l + k * (2 * Real.pi)) := by rw [hper hT.turn, hs l hl]; linarith
        rcases lt_trichotomy (θ l + k * (2 * Real.pi)) (θ x) with hlt | he | hlt
        · exact (lt_min (e2 ▸ hT.strictMono hlt) (e1 ▸ hφ hlt)).not_ge hu.1
        · exact hxs (by rw [← he, ← e1, ← e2])
        · exact (max_lt (e2 ▸ hT.strictMono hlt) (e1 ▸ hφ hlt)).not_ge hu.2
      have hwc : Continuous w := by fun_prop
      filter_upwards [hwc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hwpos)),
        Metric.closedBall_mem_nhds u (by positivity : 0 < δ * (w u / 2))] with v hv hd
      rw [Metric.mem_closedBall, Real.dist_eq] at hd
      have hjoin : ∀ p p', w u / 2 ≤ w p → |p' - p| ≤ δ * (w u / 2) → P p p' :=
          fun p p' hp hpp => by
        have hwp : 0 < w p := (half_pos hwpos).trans_le hp
        obtain ⟨T, hT⟩ := hstep ((p' - p) / w p) (by
          rw [abs_div, abs_of_pos hwp, div_le_iff₀ hwp]
          exact hpp.trans (mul_le_mul_of_nonneg_left hp hδ.le))
        refine ⟨T, _, hT, ?_, fun l hl => ?_⟩
        · show p + (p' - p) / w p * f (circlePlanePoint c r p) = p'
          rw [hfw, div_mul_cancel₀ _ hwp.ne', add_sub_cancel]
        · show φ (θ l) + _ * f (circlePlanePoint c r (φ (θ l))) = φ (θ l)
          rw [hfw, show w (φ (θ l)) = 0 from Finset.prod_eq_zero hl (by simp), mul_zero, add_zero]
      exact ⟨hjoin u v (by linarith) hd, hjoin v u (le_of_lt hv) (by rwa [abs_sub_comm])⟩
    obtain ⟨T', τ', hT', hτ', hfix⟩ : P (τ (θ x)) (φ (θ x)) :=
      isPreconnected_uIcc.induction₂' P
        (fun u hu => eventually_nhdsWithin_of_eventually_nhds (hnear u hu))
        (fun u v z _ _ _ ⟨T₁, τ₁, h₁, e₁, k₁⟩ ⟨T₂, τ₂, h₂, e₂, k₂⟩ =>
          ⟨_, _, h₁.trans h₂, by simp [e₁, e₂], fun l hl => by simp [k₁ l hl, k₂ l hl]⟩)
        left_mem_uIcc right_mem_uIcc
    refine ⟨_, _, hT.trans hT', fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hτ'
    · simp [hs l hl, hfix l hl]

end FloerLinks.Adapted

end
