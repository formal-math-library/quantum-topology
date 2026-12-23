import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.SideLift
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralTwist

/-!
# Sides of a spiral

In the annulus about the meridian the lower side of a spiral factor runs along the strand from
the meridian to the height `θ`, and the middle side from there back to the meridian as the depth
goes from `θ` to zero.  Both meet the meridian only at their corners there, and the middle curve
reaches it with the sign with which the strand leaves it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.strand_member_sides`: the sides.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {B : ℝ × ℝ → S} {w L θ : ℝ} {T C : ℝ → ℝ} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- **The sides of a spiral.**  The parameters `a`, `c`, `b` follow the strand, the middle and
the meridian side of the cut triangle `Φ`. -/
theorem strand_member_sides (hB : IsBand B) (hw : 0 < w) (hw2 : w < 1 / 2) (hεr : ε ≤ F.radius)
    (htw : ∀ r v : ℝ, |r| < 1 → F.torus (-(w * r), v) = B (2 * π * (v + T (-(w * r))), r))
    (hband : ∀ i (p x : ℝ × ℝ), |p.2| < 1 → |x.1| < w → F.band i p ≠ F.torus x)
    (hinj : ∀ x y : ℝ × ℝ, |x.1| < w → |y.1| < w ∨ y ∈ cross F.radius → F.torus x = F.torus y →
      (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n)
    {z : S} (hT : IsPointedTriple F.lower F.meridianSystem (F.middleSystem hε hε') z)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {Φ : ℂ → ℝ × ℝ} (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hΦ : BijOn Φ (closedBall 0 1) (cutTriangle C L θ)) (hΦs : HasCutSides C L θ Φ)
    {k : Fin (t + 1)} {a b c : ℝ → ℝ} (hac : ContinuousOn a (Icc (-(π / 2)) (π / 2)))
    (ha : ∀ s ∈ Icc (-(π / 2)) (π / 2),
      F.lower k (Circle.exp (a s)) = B (Φ (Complex.exp (s * Complex.I))))
    (hcc : ContinuousOn c (Icc (π / 2) π))
    (hc : ∀ s ∈ Icc (π / 2) π, F.middleSystem hε hε' (Fin.last t) (Circle.exp (c s)) =
      B (Φ (Complex.exp (s * Complex.I))))
    (hb : ∀ s ∈ Icc π (3 * π / 2), F.meridianSystem (Fin.last t) (Circle.exp (b s)) =
      B (Φ (Complex.exp (s * Complex.I)))) :
    (∀ i, ∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)),
      F.lower k (Circle.exp r) ∉ F.band i '' {p | |p.2| < 1}) ∧
    (∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)), r ≠ a (-(π / 2)) →
      F.lower k (Circle.exp r) ∉ circleSet F.meridianSystem) ∧
    (∀ r ∈ uIcc (c (π / 2)) (c π), r ≠ c π →
      F.middleSystem hε hε' (Fin.last t) (Circle.exp r) ∉ circleSet F.meridianSystem) ∧
    (0 < (c (π / 2) - c π) *
        (conj (velocity (F.middleSystem hε hε' (Fin.last t)) (Circle.exp (c π))) *
          velocity (F.meridianSystem (Fin.last t)) (Circle.exp (b π))).im ↔
      0 < (a (π / 2) - a (-(π / 2))) *
        (conj (velocity (F.lower k) (Circle.exp (a (-(π / 2))))) *
          velocity (F.meridianSystem (Fin.last t)) (Circle.exp (b (3 * π / 2)))).im) := by
  have hπ := Real.pi_pos
  obtain ⟨hΦx, hΦy, hΦv, hΦA, -, hΦC⟩ := hΦs
  have hball : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hnorm : ∀ s : ℝ, ‖Complex.exp (s * Complex.I)‖ = 1 := fun s =>
    Complex.norm_exp_ofReal_mul_I s
  have hy : ∀ z ∈ closedBall (0 : ℂ) 1, (Φ z).2 ∈ Icc 0 θ := fun z hz =>
    uIcc_of_le hθ.1.le ▸ (hΦ.mapsTo hz).1
  have hy1 : ∀ z ∈ closedBall (0 : ℂ) 1, |(Φ z).2| < 1 := fun z hz =>
    abs_lt.2 ⟨by linarith [(hy z hz).1], by linarith [(hy z hz).2, hθ.2]⟩
  have hu : ∀ r : ℝ, |r| < 1 → |-(w * r)| < w := fun r hr => by
    rw [abs_neg, abs_mul, abs_of_pos hw]
    exact mul_lt_of_lt_one_right hw hr
  have hint : ∀ (x : ℝ) (m : ℤ), |x| < 1 → x = m → x = 0 := fun x m hx e => by
    rw [e] at hx ⊢
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hx : |m| < 1), Int.cast_zero]
  -- the meridian in the annulus
  have hzero : ∀ p : ℝ × ℝ, |p.2| < 1 → B p ∈ circleSet F.meridianSystem → p.2 = 0 := by
    intro p hp hm
    rw [band_eq_torus htw hp, F.circleSet_meridianSystem] at hm
    rcases hm with hm | ⟨v, hv⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
      exact absurd hs (hband i (s, 0) _ (by simp) (hu _ hp))
    · obtain ⟨⟨m, hm⟩, -⟩ := hinj _ (0, v) (hu _ hp) (Or.inl (by simpa using hw)) hv.symm
      simp only [sub_zero] at hm
      have h0 := neg_eq_zero.1 (hint _ m ((hu _ hp).trans (by linarith)) hm)
      exact (mul_eq_zero.1 h0).resolve_left hw.ne'
  have hE : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hE' : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [← hE]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    ring
  have hEI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  -- the lower side runs along the radius
  have hsub : uIcc (a (-(π / 2))) (a (π / 2)) ⊆ a '' Icc (-(π / 2)) (π / 2) := by
    have := intermediate_value_uIcc (a := -(π / 2)) (b := π / 2) (f := a)
      (by rwa [uIcc_of_le (by linarith)])
    rwa [uIcc_of_le (a := -(π / 2)) (by linarith)] at this
  have hrad : ∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)),
      F.lower k (Circle.exp r) ∈ (fun y => B (L, y)) '' Icc 0 θ := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := hsub hr
    refine ⟨(Φ (Complex.exp (s * Complex.I))).2, hy _ (hball s), ?_⟩
    show B (L, _) = _
    rw [ha s hs, show (L, (Φ (Complex.exp (s * Complex.I))).2) = Φ (Complex.exp (s * Complex.I))
      from Prod.ext (hΦA _ (hnorm s) (by
        rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc hs)).symm rfl]
  have hclean : ∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)), r ≠ a (-(π / 2)) →
      F.lower k (Circle.exp r) ∉ circleSet F.meridianSystem := by
    intro r hr hne hm
    obtain ⟨s, hs, rfl⟩ := hsub hr
    rw [ha s hs] at hm
    have h0 := hzero _ (hy1 _ (hball s)) hm
    have e : Φ (Complex.exp (s * Complex.I)) = Φ (-Complex.I) := by
      rw [hΦx]
      exact Prod.ext (hΦA _ (hnorm s) (by
        rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc hs)) h0
    have e' := congrArg Complex.im (hΦ.injOn (hball s) (by simp) e)
    rw [Complex.exp_ofReal_mul_I_im] at e'
    simp only [Complex.neg_im, Complex.I_im] at e'
    refine hne (congrArg a (Real.injOn_sin hs ⟨le_rfl, by linarith⟩ ?_))
    rw [e', Real.sin_neg, Real.sin_pi_div_two]
  have hoff : ∀ i, ∀ r ∈ uIcc (a (-(π / 2))) (a (π / 2)),
      F.lower k (Circle.exp r) ∉ F.band i '' {p | |p.2| < 1} := fun i r hr ⟨p, hp, e⟩ => by
    obtain ⟨y, hy', e'⟩ := hrad r hr
    have hy1' : |y| < 1 := abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2, hθ.2]⟩
    exact hband i p (-(w * y), L / (2 * π) - T (-(w * y))) hp (hu y hy1')
      (e.trans (e'.symm.trans (band_eq_torus htw (p := (L, y)) hy1')))
  -- the middle side
  have hdiag : ∀ u, (u, diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u) ∈
      cross F.radius := fun u =>
    diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hεr u
  have hmid : ∀ s ∈ Icc (π / 2) π, ∃ m : ℤ,
      -(w * (Φ (Complex.exp (s * Complex.I))).2) - c s / (2 * π) = m := fun s hs => by
    have e := hc s hs
    rw [middleSystem_last_exp, band_eq_torus htw (hy1 _ (hball s))] at e
    exact (hinj _ _ (hu _ (hy1 _ (hball s))) (Or.inr (hdiag _)) e.symm).1
  have hconst : ∀ s ∈ Icc (π / 2) π,
      -(w * (Φ (Complex.exp (s * Complex.I))).2) - c s / (2 * π) = -(c π / (2 * π)) := by
    intro s hs
    have hπI : π ∈ Icc (π / 2) π := ⟨by linarith, le_rfl⟩
    have h := eq_of_mapsTo_countable isPreconnected_Icc
      (f := fun s : ℝ => -(w * (Φ (Complex.exp (s * Complex.I))).2) - c s / (2 * π))
      (((continuous_snd.comp_continuousOn (hΦc.comp (by fun_prop) fun r _ => hball r)).const_smul w
        |>.neg).sub (hcc.div_const _)) (countable_range fun m : ℤ => (m : ℝ))
      (fun r hr => (hmid r hr).imp fun m hm => hm.symm) hs hπI
    rw [h, Complex.exp_pi_mul_I, hΦy]
    simp
  have hd : c (π / 2) - c π = -(2 * π * w * θ) := by
    have h := hconst _ ⟨le_rfl, by linarith⟩
    rw [hEI, hΦv] at h
    field_simp at h
    linarith
  have hcb : ∀ r ∈ uIcc (c (π / 2)) (c π), r ≠ c π →
      F.middleSystem hε hε' (Fin.last t) (Circle.exp r) ∉ circleSet F.meridianSystem := by
    intro r hr hne hm
    have hsub' := intermediate_value_uIcc (a := π / 2) (b := π) (f := c)
      (by rwa [uIcc_of_le (by linarith)])
    obtain ⟨s, hs, rfl⟩ := hsub' hr
    rw [uIcc_of_le (by linarith)] at hs
    rw [hc s hs] at hm
    have h0 := hzero _ (hy1 _ (hball s)) hm
    have hre : (Complex.exp (s * Complex.I)).re ≤ 0 := by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
    have him : 0 ≤ (Complex.exp (s * Complex.I)).im := by
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) hs.2
    have e : Φ (Complex.exp (s * Complex.I)) = Φ (-1) := by
      rw [hΦy]
      exact Prod.ext (by rw [hΦC _ (hnorm s) hre him, h0]) h0
    have e' := congrArg Complex.re (hΦ.injOn (hball s) (by simp) e)
    rw [Complex.exp_ofReal_mul_I_re] at e'
    refine hne (congrArg c (Real.injOn_cos ⟨by linarith [hs.1], hs.2⟩ ⟨hπ.le, le_rfl⟩ ?_))
    simpa [Real.cos_pi] using e'
  -- the corners
  set α := a (-(π / 2)) with hαdef
  set v₀ := b (3 * π / 2) / (2 * π) with hv₀
  have hxb : F.lower k (Circle.exp α) = F.torus (0, v₀) := by
    rw [hαdef, ha _ ⟨le_rfl, by linarith⟩, hE, hv₀, ← meridianSystem_last_exp,
      hb _ ⟨by linarith, le_rfl⟩, hE']
  have hxL : F.lower k (Circle.exp α) = B (L, 0) := by
    rw [hαdef, ha _ ⟨le_rfl, by linarith⟩, hE, hΦx]
  have hvL : F.lower k (Circle.exp (a (π / 2))) = B (L, θ) := by
    rw [ha _ ⟨by linarith, le_rfl⟩, hEI, hΦv]
  have hne : α ≠ a (π / 2) := fun e => hθ.1.ne' (((hB.injective (L, θ) (L, 0)
    (abs_lt.2 ⟨by linarith [hθ.1], hθ.2⟩) (by simp)
    (hvL.symm.trans (e ▸ hxL)))).1)
  -- the depth on the strand
  set Y : S → ℝ := invFunOn (fun y => B (L, y)) (Icc 0 θ)
  set h : ℝ → ℝ := fun r => -(w * Y (F.lower k (Circle.exp r))) with hh
  have hinv : ∀ r ∈ uIcc α (a (π / 2)), Y (F.lower k (Circle.exp r)) ∈ Icc 0 θ ∧
      B (L, Y (F.lower k (Circle.exp r))) = F.lower k (Circle.exp r) := fun r hr =>
    ⟨invFunOn_mem (hrad r hr), invFunOn_eq (f := fun y => B (L, y)) (hrad r hr)⟩
  have hθ' : ∀ y ∈ Icc (0 : ℝ) θ, |y| < 1 := fun y hy =>
    abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩
  have hhc : ContinuousOn h (uIcc α (a (π / 2))) := ((
    (Jordan.continuousOn_invFunOn (f := fun y => B (L, y)) isCompact_Icc
      (hB.contMDiff.continuous.comp (by fun_prop)).continuousOn
      (fun y hy y' hy' e => (hB.injective (L, y) (L, y') (hθ' y hy) (hθ' y' hy') e).1)).comp
      (((F.lower_isSmoothEmbedding k).isEmbedding.continuous.comp
        Circle.exp.continuous).continuousOn) hrad).const_smul w).neg
  have hdepth : ∀ r ∈ uIcc α (a (π / 2)), F.lower k (Circle.exp r) =
      F.torus (h r, L / (2 * π) - T (h r)) := fun r hr => by
    rw [← (hinv r hr).2]
    exact band_eq_torus htw (p := (L, Y (F.lower k (Circle.exp r)))) (hθ' _ (hinv r hr).1)
  have hloc := F.torus_isLocalDiffeomorphAt (0, v₀) (F.meridian_mem_cross v₀)
  set cl : ℝ → S := fun r => F.lower k (Circle.exp r) with hcl
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ cl :=
    (F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  set q : ℝ → ℝ × ℝ := fun r => hloc.localInverse (cl r) with hq
  have hαW : cl α ∈ hloc.localInverse.source := by
    rw [show cl α = F.torus (0, v₀) from hxb]
    exact hloc.localInverse_mem_source
  have hq0 : q α = (0, v₀) := by
    simp only [hq, hcl, hxb]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  set v := deriv q α
  have hqd : HasDerivAt q v α :=
    ((contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hαW)).comp α (hsm α))).differentiableAt
        (by simp)).hasDerivAt
  have hcq : cl =ᶠ[𝓝 α] F.torus ∘ q := by
    filter_upwards [(hloc.localInverse_open_source.preimage hsm.continuous).mem_nhds hαW]
      with r hr
    exact (hloc.localInverse_right_inv hr).symm
  have hmd : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (0, y) := fun y =>
    (F.torus_isLocalDiffeomorphAt _ (F.meridian_mem_cross y)).mdifferentiableAt (by simp)
  have hv1 : v.1 ≠ 0 := fun h0 => by
    refine F.lower_transverse_meridian k α v₀ hxb ?_
    rw [Surgery.curveVelocity_comp (hq0 ▸ hmd v₀) hqd hcq, hq0]
    refine (Isotopy.signedArea_map _ _ _).trans ?_
    simp [h0]
  have hq1 : HasDerivAt (fun r => (q r).1) v.1 α :=
    (hasFDerivAt_fst (p := q α)).comp_hasDerivAt α hqd
  have hh1 : ∀ r ∈ uIcc α (a (π / 2)), |h r| < w := fun r hr => hu _ (hθ' _ (hinv r hr).1)
  have hsign := mul_pos_of_height hne hhc (fun r hr hr' h0 => hclean r hr hr' (by
      rw [hdepth r hr, h0, F.circleSet_meridianSystem]
      exact Or.inr ⟨_, rfl⟩)) hq1 (by rw [hq0]) (by
      have hlim : ∀ᶠ r in 𝓝 α, |(q r).1| < w :=
        hq1.continuousAt.abs.eventually (eventually_lt_nhds (by simpa [hq0] using hw))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcq.and hlim)] with r hr hr'
      obtain ⟨⟨m, hm⟩, -⟩ := hinj _ (q r) (hh1 r hr) (Or.inl hr'.2)
        ((hdepth r hr).symm.trans hr'.1)
      simp only at hm
      refine sub_eq_zero.1 (hint _ m ?_ hm)
      linarith [abs_sub (h r) (q r).1, hh1 r hr, hr'.2]) hv1
  have hβ : h (a (π / 2)) = -(w * θ) := by
    simp only [hh]
    rw [show Y (F.lower k (Circle.exp (a (π / 2)))) = θ from
      (hB.injective (L, _) (L, θ) (hθ' _ (hinv _ right_mem_uIcc).1)
        (hθ' θ ⟨hθ.1.le, le_rfl⟩) ((hinv _ right_mem_uIcc).2.trans hvL)).1]
  rw [hβ] at hsign
  have hvneg : v.1 * (a (π / 2) - α) < 0 :=
    neg_of_mul_pos_right hsign (neg_nonpos.2 (mul_nonneg hw.le hθ.1.le))
  refine ⟨hoff, hclean, hcb, ?_⟩
  have hla := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hlb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hlc := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  set g := diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) with hgdef
  obtain ⟨m, hm⟩ := hmid π ⟨by linarith, le_rfl⟩
  rw [Complex.exp_pi_mul_I, hΦy, mul_zero, neg_zero, zero_sub] at hm
  have hyb : F.torus (0, b π / (2 * π)) = F.torus (0, g (c π / (2 * π))) := by
    rw [← meridianSystem_last_exp, hb _ ⟨le_rfl, by linarith⟩, ← hc π ⟨by linarith, le_rfl⟩,
      middleSystem_last_exp]
    exact F.torus_eq_of_sub ⟨-m, by push_cast; linarith⟩ ⟨0, by simp [hgdef]⟩
  obtain ⟨-, l, hl⟩ := F.torus_injective _ (F.meridian_mem_cross _) _ (F.meridian_mem_cross _) hyb
  simp only at hl
  have hc' : HasDerivAt (fun r : ℝ => ((r - c π) / (2 * π), g (r / (2 * π))))
      (1 / (2 * π), deriv g (c π / (2 * π)) * (1 / (2 * π))) (c π) :=
    (((hasDerivAt_id (c π)).sub_const _).div_const _).prodMk
      ((((contDiff_diagonalHeight _ _ hε hε' _).differentiable (by simp) _).hasDerivAt).comp
        (c π) ((hasDerivAt_id (c π)).div_const (2 * π)))
  have hb' : ∀ (e r : ℝ),
      HasDerivAt (fun r : ℝ => ((0 : ℝ), r / (2 * π) - e)) (0, 1 / (2 * π)) r := fun e r =>
    (hasDerivAt_const r (0 : ℝ)).prodMk (((hasDerivAt_id r).div_const _).sub_const e)
  obtain ⟨J, hJ, e₁⟩ := exists_im_velocity_mul_eq (hmd (g (c π / (2 * π))))
    (F.torus_pos _ (F.meridian_mem_cross _))
    (hlc.contMDiff (Fin.last t)) (hlb.contMDiff (Fin.last t)) hc'
    (hb' (l : ℝ) (b π)) (by simp) (Prod.ext rfl (show b π / (2 * π) - l = _ by linarith))
    (Eventually.of_forall fun r => (middleSystem_last_exp F hε hε' r).trans
      (F.torus_eq_of_sub ⟨-m, by push_cast; rw [sub_div]; linarith⟩ ⟨0, by simp [hgdef]⟩))
    (Eventually.of_forall fun r => (meridianSystem_last_exp F r).trans
      (F.torus_eq_of_sub ⟨0, by simp⟩ ⟨l, by simp⟩))
  obtain ⟨J', hJ', e₂⟩ := exists_im_velocity_mul_eq (hmd v₀)
    (F.torus_pos _ (F.meridian_mem_cross _)) (hla.contMDiff k)
    (hlb.contMDiff (Fin.last t)) hqd (hb' 0 (b (3 * π / 2))) hq0 (by simp [hv₀]) hcq
    (Eventually.of_forall fun r => (meridianSystem_last_exp F r).trans (by simp))
  rw [e₁, e₂, hd]
  refine iff_of_false (not_lt.2 ?_) (not_lt.2 ?_)
  · refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by have := hθ.1; positivity)) ?_
    simp only [mul_zero, sub_zero]
    positivity
  · simp only [mul_zero, sub_zero]
    rw [show (a (π / 2) - α) * (v.1 * (1 / (2 * π)) * J') =
      v.1 * (a (π / 2) - α) * (1 / (2 * π) * J') by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hvneg.le (by positivity)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
