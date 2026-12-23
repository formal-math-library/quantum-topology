/-
The sides of a factor in a tunnel as the parameters of a member.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.SideLift
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.Jordan.Arc

/-!
# Sides in a tunnel

A triangle in a tunnel over less than a turn about the first top, whose right side meets the core
only at its ends, has its lower side in the tunnel and off the core past the first end, its middle
side off the core before the top, and the middle graph reaches the top with the sign with which
the lower side leaves the core.

## Main results

* `FloerTheory.NegativeDefinite.snd_eq_zero_of_band_mem_meridian`: the core of a tunnel.
* `FloerTheory.NegativeDefinite.tunnel_member_sides`: the sides.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

omit [RiemannSurface S] in
/-- In a tunnel the meridian system is the core. -/
theorem snd_eq_zero_of_band_mem_meridian {i : Fin t} {p : ℝ × ℝ} (hp : |p.2| < 1)
    (h : F.band i p ∈ circleSet F.meridianSystem) : p.2 = 0 := by
  rw [F.circleSet_meridianSystem] at h
  rcases h with h | ⟨v, hv⟩
  · obtain ⟨i', s, hs⟩ := mem_iUnion.1 h
    obtain rfl := F.band_disjoint i' i (s, 0) p (by simp) hp hs
    exact ((F.isBand i').injective (s, 0) p (by simp) hp hs).1.symm
  · exact absurd hv.symm (F.band_ne_torus i p hp _ (F.meridian_mem_cross v))

/-- **The sides of a triangle in a tunnel.**  The parameters `a`, `c`, `b` follow the lower, the
middle and the meridian side. -/
theorem tunnel_member_sides (hε3 : 3 * ε < 1) {z : S}
    (hT : IsPointedTriple F.lower F.meridianSystem (F.middleSystem hε hε') z) {i : Fin t}
    {k : Fin (t + 1)} {Ψ : ℂ → S} (hy : Ψ (-1) = F.band i (0, 0))
    (hbox : ∃ L R : ℝ, -π < L ∧ R < π ∧
      Ψ '' closedBall 0 1 ⊆ F.band i '' (Icc L R ×ˢ Icc (-(3 * ε)) (3 * ε)))
    (hside : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.re → Ψ w ∉ range (F.meridianSystem i.castSucc))
    {a b c : ℝ → ℝ} (hac : ContinuousOn a (Icc (-(π / 2)) (π / 2)))
    (ha : ∀ s ∈ Icc (-(π / 2)) (π / 2),
      F.lower k (Circle.exp (a s)) = Ψ (Complex.exp (s * Complex.I)))
    (hcc : ContinuousOn c (Icc (π / 2) π))
    (hc : ∀ s ∈ Icc (π / 2) π,
      F.middleSystem hε hε' i.castSucc (Circle.exp (c s)) = Ψ (Complex.exp (s * Complex.I)))
    (hb : ∀ s ∈ Icc π (3 * π / 2),
      F.meridianSystem i.castSucc (Circle.exp (b s)) = Ψ (Complex.exp (s * Complex.I))) :
    (∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)),
      F.lower k (Circle.exp r) ∈ F.band i '' {p | |p.2| < 1}) ∧
    (∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)), r ≠ a (-(π / 2)) →
      F.lower k (Circle.exp r) ∉ circleSet F.meridianSystem) ∧
    (∀ r ∈ uIcc (c (π / 2)) (c π), r ≠ c π →
      F.middleSystem hε hε' i.castSucc (Circle.exp r) ∉ circleSet F.meridianSystem) ∧
    (0 < (c (π / 2) - c π) *
        (conj (velocity (F.middleSystem hε hε' i.castSucc) (Circle.exp (c π))) *
          velocity (F.meridianSystem i.castSucc) (Circle.exp (b π))).im ↔
      0 < (a (π / 2) - a (-(π / 2))) *
        (conj (velocity (F.lower k) (Circle.exp (a (-(π / 2))))) *
          velocity (F.meridianSystem i.castSucc) (Circle.exp (b (3 * π / 2)))).im) := by
  obtain ⟨L, R, hL, hR, hbox⟩ := hbox
  have hπ := Real.pi_pos
  set K : Set (ℝ × ℝ) := Icc L R ×ˢ Icc (-(3 * ε)) (3 * ε) with hK
  have hK1 : ∀ p ∈ K, |p.2| < 1 := fun p hp =>
    abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hKinj : InjOn (F.band i) K := fun p hp p' hp' e =>
    (F.isBand i).eq_of_abs_lt (hK1 p hp) (hK1 p' hp') e
      (abs_lt.2 ⟨by linarith [hp.1.1, hp'.1.2], by linarith [hp.1.2, hp'.1.1]⟩)
  have hball : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hΨK : ∀ s : ℝ, Ψ (Complex.exp (s * Complex.I)) ∈ F.band i '' K := fun s =>
    hbox ⟨_, hball s, rfl⟩
  have hfac := fun (k' : Fin (t + 1)) (θ : Circle) (A : Fin (t + 1) → Circle → S) =>
    (mem_iUnion.2 ⟨k', mem_range_self θ⟩ : A k' θ ∈ circleSet A)
  have hthree : ∀ p, p ∈ circleSet F.lower → p ∈ circleSet F.meridianSystem →
      p ∉ circleSet (F.middleSystem hε hε') := fun p h₁ h₂ h₃ =>
    (eq_empty_iff_forall_notMem.1 hT.2.2.2.2.2.2.2) p ⟨⟨h₁, h₂⟩, h₃⟩
  -- the lower side
  have hsub : uIcc (a (-(π / 2))) (a (π / 2)) ⊆ a '' Icc (-(π / 2)) (π / 2) := by
    have := intermediate_value_uIcc (a := -(π / 2)) (b := π / 2) (f := a)
      (by rwa [uIcc_of_le (by linarith)])
    rwa [uIcc_of_le (a := -(π / 2)) (by linarith)] at this
  have hlowK : ∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)),
      F.lower k (Circle.exp r) ∈ F.band i '' K := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := hsub hr
    rw [ha s hs]
    exact hΨK s
  have hclean : ∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)), r ≠ a (-(π / 2)) →
      F.lower k (Circle.exp r) ∉ circleSet F.meridianSystem := by
    intro r hr hne hm
    obtain ⟨s, hs, rfl⟩ := hsub hr
    rcases hs.2.lt_or_eq with hlt | rfl
    · have hlt' : -(π / 2) < s := lt_of_le_of_ne hs.1 fun e => hne (by rw [e])
      rw [ha s hs] at hm
      obtain ⟨p, hp, e⟩ := hΨK s
      have h0 := snd_eq_zero_of_band_mem_meridian (hK1 p hp) (e ▸ hm)
      refine hside (Complex.exp (s * Complex.I)) (by simp [Complex.norm_exp_ofReal_mul_I]) ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨hlt', hlt⟩
      · rw [← e]
        exact ⟨Circle.exp p.1, (meridianSystem_castSucc_exp F i p.1).trans
          (congrArg _ (Prod.ext rfl h0.symm))⟩
    · refine hthree _ (hfac _ _ F.lower) hm ?_
      rw [ha _ hs, ← hc _ ⟨le_rfl, by linarith⟩]
      exact hfac _ _ _
  -- the phases of the middle side
  have hphase : ∀ s ∈ Icc (π / 2) π, ∀ m : ℤ, c s ≠ π + m * (2 * π) := by
    intro s hs m e
    obtain ⟨p, hp, hpe⟩ := hΨK s
    rw [← hc s hs, middleSystem_castSucc_exp] at hpe
    obtain ⟨-, l, hl⟩ := (F.isBand i).injective p _ (hK1 p hp) (by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one (c s)]) hpe
    simp only at hl
    have h1 : ((-1 : ℤ) : ℝ) < ((m + l : ℤ) : ℝ) := by
      push_cast
      nlinarith [hp.1.1]
    have h2 : ((m + l : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
      push_cast
      nlinarith [hp.1.2]
    have h1' := Int.cast_lt.1 h1
    have h2' := Int.cast_lt.1 h2
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℤ, c π = n * (2 * π) := by
    have e := hc π ⟨by linarith, le_rfl⟩
    rw [middleSystem_castSucc_exp, Complex.exp_pi_mul_I, hy] at e
    obtain ⟨-, n, hn⟩ := (F.isBand i).injective (c π, _) (0, 0) (by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one (c π)]) (by simp) e
    exact ⟨n, by simpa using hn⟩
  have hd : ∀ s ∈ Icc (π / 2) π, |c s - c π| < π := by
    intro s hs
    by_contra hge
    push Not at hge
    have hsub' : uIcc (c s) (c π) ⊆ c '' Icc (π / 2) π :=
      (intermediate_value_uIcc (hcc.mono (uIcc_subset_Icc hs ⟨by linarith, le_rfl⟩))).trans
        (image_mono (uIcc_subset_Icc hs ⟨by linarith, le_rfl⟩))
    rcases le_total (c π) (c s) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at hge
      obtain ⟨s', hs', e⟩ := hsub' (show c π + π ∈ uIcc (c s) (c π) by
        rw [uIcc_of_ge h]; constructor <;> linarith)
      exact hphase s' hs' n (by rw [e, hn]; ring)
    · rw [abs_of_nonpos (sub_nonpos.2 h)] at hge
      obtain ⟨s', hs', e⟩ := hsub' (show c π - π ∈ uIcc (c s) (c π) by
        rw [uIcc_of_le h]; constructor <;> linarith)
      exact hphase s' hs' (n - 1) (by rw [e, hn]; push_cast; ring)
  set d := c (π / 2) - c π with hd'
  have hdπ : |d| < π := hd _ ⟨le_rfl, by linarith⟩
  have hsin : ∀ r, Real.sin r = Real.sin (r - c π) := fun r => by
    rw [hn, Real.sin_sub_int_mul_two_pi]
  have hcb : ∀ r ∈ uIcc (c (π / 2)) (c π), r ≠ c π →
      F.middleSystem hε hε' i.castSucc (Circle.exp r) ∉ circleSet F.meridianSystem := by
    intro r hr hne hm
    rw [middleSystem_castSucc_exp] at hm
    have h0 := snd_eq_zero_of_band_mem_meridian (by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one r]) hm
    have hr' : |r - c π| < π := by
      refine lt_of_le_of_lt ?_ hdπ
      rw [abs_sub_comm r, abs_sub_comm (c (π / 2))]
      exact abs_sub_right_of_mem_uIcc hr
    obtain ⟨h1, h2⟩ := abs_lt.1 hr'
    refine sub_ne_zero.2 hne ((Real.sin_eq_zero_iff_of_lt_of_lt h1 h2).1 ?_)
    rw [← hsin]
    exact (mul_eq_zero.1 h0).resolve_left hε.ne'
  -- the corners
  set α := a (-(π / 2)) with hαdef
  set φ := b (3 * π / 2) with hφdef
  have hxb : F.lower k (Circle.exp α) = F.band i (φ, 0) := by
    rw [hαdef, hφdef, ha _ ⟨le_rfl, by linarith⟩, ← meridianSystem_castSucc_exp,
      hb _ ⟨by linarith, le_rfl⟩]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
    push_cast
    ring
  have hvb : F.lower k (Circle.exp (a (π / 2))) =
      F.band i (c (π / 2), ε * Real.sin (c (π / 2))) := by
    rw [ha _ ⟨by linarith, le_rfl⟩, ← middleSystem_castSucc_exp F hε hε',
      hc _ ⟨le_rfl, by linarith⟩]
  have hd0 : d ≠ 0 := fun e => by
    refine hthree _ (hfac k (Circle.exp (a (π / 2))) F.lower) ?_ ?_
    · rw [hvb, hsin, ← hd', e, Real.sin_zero, mul_zero, ← meridianSystem_castSucc_exp]
      exact hfac _ _ _
    · rw [hvb, ← middleSystem_castSucc_exp F hε hε']
      exact hfac _ _ _
  have hne : α ≠ a (π / 2) := fun e => hd0 (by
    have e' := hxb.symm.trans (e ▸ hvb)
    obtain ⟨h2, -⟩ := (F.isBand i).injective (φ, 0) _ (by simp) (by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one (c (π / 2))]) e'
    obtain ⟨h1, h1'⟩ := abs_lt.1 hdπ
    refine (Real.sin_eq_zero_iff_of_lt_of_lt h1 h1').1 ?_
    rw [← hsin]
    exact (mul_eq_zero.1 h2.symm).resolve_left hε.ne')
  -- the height on the lower side
  set h : ℝ → ℝ := fun r => (invFunOn (F.band i) K (F.lower k (Circle.exp r))).2 with hh
  have hinv : ∀ r ∈ uIcc α (a (π / 2)), invFunOn (F.band i) K (F.lower k (Circle.exp r)) ∈ K ∧
      F.band i (invFunOn (F.band i) K (F.lower k (Circle.exp r))) =
        F.lower k (Circle.exp r) := fun r hr =>
    ⟨invFunOn_mem (hlowK r hr), invFunOn_eq (hlowK r hr)⟩
  have hhc : ContinuousOn h (uIcc α (a (π / 2))) := continuous_snd.comp_continuousOn
    ((Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (F.isBand i).contMDiff.continuous.continuousOn hKinj).comp
      (((F.lower_isSmoothEmbedding k).isEmbedding.continuous.comp
        Circle.exp.continuous).continuousOn) hlowK)
  have hheight : ∀ r ∈ uIcc α (a (π / 2)), ∀ p : ℝ × ℝ, |p.2| < 1 →
      F.band i p = F.lower k (Circle.exp r) → h r = p.2 := fun r hr p hp e =>
    ((F.isBand i).injective _ p (hK1 _ (hinv r hr).1) hp ((hinv r hr).2.trans e.symm)).1
  have hloc := (F.isBand i).isLocalDiffeomorphAt (φ, 0) (by simp)
  set cl : ℝ → S := fun θ => F.lower k (Circle.exp θ) with hcl
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ cl :=
    (F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  set q : ℝ → ℝ × ℝ := fun θ => hloc.localInverse (cl θ) with hq
  have hαW : cl α ∈ hloc.localInverse.source := by
    rw [show cl α = F.band i (φ, 0) from hxb]
    exact hloc.localInverse_mem_source
  have hq0 : q α = (φ, 0) := by
    simp only [hq, hcl, hxb]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  set v := deriv q α
  have hqd : HasDerivAt q v α :=
    ((contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hαW)).comp α (hsm α))).differentiableAt
        (by simp)).hasDerivAt
  have hcq : cl =ᶠ[𝓝 α] F.band i ∘ q := by
    filter_upwards [(hloc.localInverse_open_source.preimage hsm.continuous).mem_nhds hαW]
      with θ hθ
    exact (hloc.localInverse_right_inv hθ).symm
  have hv2 : v.2 ≠ 0 := fun h0 => by
    refine F.lower_transverse_core k α i φ hxb ?_
    rw [Surgery.curveVelocity_comp (hq0 ▸ ((F.isBand i).contMDiff _).mdifferentiableAt (by simp))
      hqd hcq, hq0]
    refine (Isotopy.signedArea_map _ _ _).trans ?_
    simp [h0]
  have hq2 : HasDerivAt (fun θ => (q θ).2) v.2 α :=
    (hasFDerivAt_snd (p := q α)).comp_hasDerivAt α hqd
  have hsign := mul_pos_of_height hne hhc (fun r hr hr' h0 => hclean r hr hr' (by
      rw [← (hinv r hr).2, ← Prod.mk.eta (p := invFunOn (F.band i) K _),
        show (invFunOn (F.band i) K (F.lower k (Circle.exp r))).2 = 0 from h0,
        ← meridianSystem_castSucc_exp]
      exact hfac _ _ _)) hq2 (by rw [hq0]) (by
      have hlim : ∀ᶠ θ in 𝓝 α, |(q θ).2| < 1 :=
        hq2.continuousAt.abs.eventually (eventually_lt_nhds (by simp [hq0]))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcq.and hlim)]
        with θ hθ hθ'
      exact hheight θ hθ (q θ) hθ'.2 hθ'.1.symm) hv2
  rw [hheight _ right_mem_uIcc _ (by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one (c (π / 2))]) hvb.symm, hsin, ← hd'] at hsign
  have hdD : 0 < d * v.2 * (a (π / 2) - α) := by
    rw [mul_assoc]
    obtain ⟨h1, h2⟩ := abs_lt.1 hdπ
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · refine mul_pos_of_neg_of_neg hneg (neg_of_mul_pos_right (b := v.2 * (a (π / 2) - α)) hsign
        (mul_nonpos_of_nonneg_of_nonpos hε.le
          (Real.sin_neg_of_neg_of_neg_pi_lt hneg h1).le))
    · exact mul_pos hpos ((mul_pos_iff_of_pos_left (mul_pos hε
        (Real.sin_pos_of_pos_of_lt_pi hpos h2))).1 hsign)
  refine ⟨fun r hr => image_mono (fun p hp => hK1 p hp) (hlowK r hr), hclean, hcb, ?_⟩
  have hla := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hlb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hlc := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hsin0 : Real.sin (c π) = 0 := by rw [hsin, sub_self, Real.sin_zero]
  have hyb : F.band i (b π, 0) = F.band i (c π, 0) := by
    rw [← meridianSystem_castSucc_exp, hb _ ⟨le_rfl, by linarith⟩,
      ← hc π ⟨by linarith, le_rfl⟩, middleSystem_castSucc_exp, hsin0, mul_zero]
  obtain ⟨-, l, hl⟩ := (F.isBand i).injective (b π, 0) (c π, 0) (by simp) (by simp) hyb
  have hc' : HasDerivAt (fun r : ℝ => (r, ε * Real.sin r)) (1, ε * 1) (c π) := by
    refine (hasDerivAt_id _).prodMk ?_
    have := (Real.hasDerivAt_sin (c π)).const_mul ε
    rwa [hn, Real.cos_int_mul_two_pi, ← hn] at this
  obtain ⟨J, hJ, e₁⟩ := exists_im_velocity_mul_eq
    (((F.isBand i).contMDiff (c π, 0)).mdifferentiableAt (by simp))
    (F.band_pos i _ (by simp)) (hlc.contMDiff i.castSucc)
    (hlb.contMDiff i.castSucc) hc'
    (((hasDerivAt_id (b π)).sub_const ((l : ℝ) * (2 * π))).prodMk (hasDerivAt_const _ (0 : ℝ)))
    (by simp [hsin0])
    (Prod.ext (show b π - l * (2 * π) = c π by simp only at hl; linarith) rfl)
    (Eventually.of_forall fun θ => middleSystem_castSucc_exp F hε hε' i θ)
    (Eventually.of_forall fun θ => by
      have := (F.isBand i).periodic_int (-l) θ 0
      simpa [meridianSystem_castSucc_exp, sub_eq_add_neg] using this.symm)
  obtain ⟨J', hJ', e₂⟩ := exists_im_velocity_mul_eq
    (((F.isBand i).contMDiff (φ, 0)).mdifferentiableAt (by simp))
    (F.band_pos i _ (by simp)) (hla.contMDiff k) (hlb.contMDiff i.castSucc) hqd
    ((hasDerivAt_id φ).prodMk (hasDerivAt_const _ (0 : ℝ))) hq0 rfl hcq
    (Eventually.of_forall fun θ => meridianSystem_castSucc_exp F i θ)
  rw [e₁, e₂]
  simpa using sign_tunnel_iff (D := v.2) hε hJ hJ' (mul_self_pos.2 hd0) hdD

end FloerTheory.NegativeDefinite

end
