/-
Lemmas only: surfaces of twisted closures grow by at most `n - 1` for each step of the class.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Strands
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthBack
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthDisc
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthSum

/-!
# Growth along the twists

The surface of a twisted closure is carried to the exterior of the untwisted closure with its axis,
where it is a linear sheet.  The class changes by a step when the disc across the strands, or the
disc turned back, is added, and the Euler bound then grows by at most `n - 1`; the sum is carried
back to the exterior of the other twisted closure.

## Main results

* `FloerLinks.GrigsbyNi.IsLinearSheet.conj`
* `FloerLinks.GrigsbyNi.isRisingFamily_strandFamily`
* `FloerLinks.GrigsbyNi.exists_surface_growth`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- **A sheet turned back.** The conjugate map has the negated powers and the same sheet. -/
theorem IsLinearSheet.conj {m : ℕ} {L : Link (𝓡 3) SphereThree m} {T : Tube L}
    {φ : SphereThree → ℂ} {c e : Fin m → ℤ} {a : ℕ} (h : IsLinearSheet T φ c e a) :
    IsLinearSheet T (fun x => (starRingEnd ℂ) (φ x)) (-c) (-e) a := by
  have h1 : ∀ z : ℂ, (starRingEnd ℂ) z = 1 ↔ z = 1 := fun z => by
    simp [Complex.ext_iff]
  refine ⟨fun x hx => ?_, fun x hx => (Complex.norm_conj _).trans (h.norm_eq_one x hx),
    fun i θ w hw hw2 => ?_, fun x hx hx1 => ?_, ?_⟩
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.contMDiffAt.comp_contMDiffWithinAt x
      (h.contMDiffOn x hx)
  · show (starRingEnd ℂ) (φ _) = _
    obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = w / (‖w‖ : ℂ) :=
      ⟨⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hw])⟩, rfl⟩
    rw [h.linear i θ w hw hw2, ← hu, ← Circle.coe_zpow, ← Circle.coe_mul,
      ← Circle.coe_inv_eq_conj, mul_inv, ← Circle.exp_neg, ← zpow_neg]
    simp
  · have hd := (h.contMDiffOn.contMDiffAt
      (L.complement.isOpen.mem_nhds (exterior_subset_complement T hx)))
    have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
      ((Complex.imCLM.contMDiff.contMDiffAt).comp x hd).mdifferentiableAt (by simp)
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((starRingEnd ℂ) (φ y)).im) x ≠ 0
    simp only [Complex.conj_im]
    intro h0
    refine h.regular x hx ((h1 _).1 hx1) ?_
    have he := ((hm.hasMFDerivAt.neg).mfderiv).symm.trans h0
    exact neg_eq_zero.1 he
  · simpa only [h1] using h.eulerBound

/-- **The strands of closing data rise through the slice of height zero once.** -/
theorem isRisingFamily_strandFamily {n : ℕ} (D : ClosingData n) :
    IsRisingFamily D.strandFamily where
  height_pos i s hs := by
    rw [curve_zero_eq_arc D i (Ioo_subset_Icc_self hs)]
    exact (D.family.isArcMotion.mem_openCylinder 0 i s hs).2.1
  deriv_pos i := by
    have hz := D.linear.zone_pos
    set h := fun s => (D.strandFamily.curve 0 i s).2
    have hd : DifferentiableAt ℝ h 0 :=
      ((D.strandFamily.contDiff_curve 0 i).snd.differentiable (by simp)) 0
    have hlin : HasDerivWithinAt h D.slope (Icc 0 D.zone) 0 := by
      refine HasDerivWithinAt.congr_of_mem (f := fun s => D.slope * s) ?_ (fun s hs => ?_)
        (left_mem_Icc.2 hz.le)
      · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul D.slope).hasDerivWithinAt
      · simp only [h, curve_zero_eq_arc D i ⟨hs.1, by linarith [hs.2, D.linear.zone_le]⟩]
        exact D.linear.bottom i s hs
    rw [(uniqueDiffOn_Icc hz 0 (left_mem_Icc.2 hz.le)).eq_deriv _
      hd.hasDerivAt.hasDerivWithinAt hlin]
    exact D.linear.slope_pos

variable {n : ℕ} {E : StrandFamily n}

/-- **Growth along the twists.** A surface of one twisted closure gives one of another, worse by at
most `n - 1` for each step of the class. -/
theorem exists_surface_growth (hE : IsRisingFamily E) (hn : 0 < n) (a a' : ℤ) (rev rev' : Bool)
    (L L' : Link (𝓡 3) SphereThree (numCycles E.next + 1)) (hL : IsTwistedClosure E a rev L)
    (hL' : IsTwistedClosure E a' rev' L') (m : ℕ)
    (hsurf : ∃ (T : Tube L) (P : Piece SphereThree) (φ : SphereThree → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        Detection.IsLinkExterior L T.circleTube P φ ∧ EulerBound (sheet P.height φ) m) :
    ∃ (T : Tube L') (P : Piece SphereThree) (φ : SphereThree → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        Detection.IsLinkExterior L' T.circleTube P φ ∧ EulerBound (sheet P.height φ)
          (m + ((n : ℤ) * a' + (bif rev' then -1 else 1) -
            ((n : ℤ) * a + (bif rev then -1 else 1))).natAbs * (n - 1)) := by
  obtain ⟨ρ, η, τ, tube, -, hρ0, hτ, htube, hthin⟩ := exists_isThinTube hE
  have hρ : (1 : ℝ) * ρ ≤ √(ρ ^ 2) := by rw [one_mul, Real.sqrt_sq hρ0.le]
  obtain ⟨L₀, T₀, hL₀, -, hT₀, hT₀s⟩ :=
    exists_twistedTube hτ 1 (ρ ^ 2) one_pos (sq_nonneg ρ) hρ 0 false
  simp only [cond_false] at hT₀
  obtain ⟨φ, c, hφs, hφn, hφj, hφ0, hφr, hφm⟩ := exists_coverSheet hτ one_pos (sq_nonneg ρ) hρ
    hL₀ T₀ hT₀ hT₀s a rev (m := m) fun K hK => by
      obtain rfl := hL.eq hK
      exact hsurf
  set ε : ℤ := bif rev then -1 else 1
  set ε' : ℤ := bif rev' then -1 else 1
  have hφ : IsLinearSheet T₀ φ (Fin.cons (ε * n) c)
      (Fin.cons (ε * a * n + 1) fun _ => ε) m := by
    refine ⟨hφs, hφn, fun i => ?_, hφr, hφm⟩
    induction i using Fin.cases with
    | zero =>
      intro θ w hw hw2
      set t := Complex.arg w / (2 * π)
      have htw : (Circle.exp (2 * π * t) : ℂ) = w / (‖w‖ : ℂ) := by
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp,
          eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), mul_comm]
        exact Complex.norm_mul_exp_arg_mul_I w
      set q := (1 * ‖radialShrink (ρ ^ 2) w‖)⁻¹
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hq : q = √(1 + ρ ^ 2 * ‖w‖ ^ 2) / ‖w‖ := by
        simp only [q, one_mul, norm_radialShrink_eq (sq_nonneg ρ), inv_div]
      have hq0 : 0 < q := by rw [hq]; positivity
      have hqn : ‖((q : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = q := by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hq0.le]
      rw [hT₀, axisTube_eq_torusProj 1 (ρ ^ 2) one_pos (sq_nonneg ρ) θ hw htw, hφ0 _ _ (by
        rw [hqn, mul_one, hq, mul_div_assoc', lt_div_iff₀ hw0]
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith), hqn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hq0.ne'), ← htw,
        ← Circle.coe_exp, ← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.exp_intCast_mul,
        ← Circle.exp_intCast_mul, Fin.cons_zero, Fin.cons_zero, mul_comm]
      ring_nf
    | succ j =>
      intro θ w hw hw2
      rw [hT₀s, hφj j θ w hw hw2, Fin.cons_succ, Fin.cons_succ]
  -- the direction of the axis is turned forwards
  obtain ⟨φ₁, c₁, hφ₁⟩ : ∃ φ₁ c₁,
      IsLinearSheet T₀ φ₁ (Fin.cons (n : ℤ) c₁) (Fin.cons (a * n + ε) fun _ => 1) m := by
    cases rev
    · exact ⟨φ, c, by simpa [ε] using hφ⟩
    · refine ⟨fun x => (starRingEnd ℂ) (φ x), -c, ?_⟩
      convert hφ.conj using 1 <;> funext i <;> induction i using Fin.cases <;> simp [ε]
      ring
  -- the disc in the direction of the change
  obtain ⟨ψ, hψ⟩ := exists_discSheet hn hτ htube hthin one_pos (sq_nonneg ρ) hρ hL₀ T₀ hT₀ hT₀s
  set d := (n : ℤ) * a' + ε' - ((n : ℤ) * a + ε)
  obtain ⟨δ, hδ0, hδ, ψ₁, hψ₁⟩ : ∃ δ : ℤ, δ ≠ 0 ∧ (d.natAbs : ℤ) * δ = d ∧ ∃ ψ₁,
      IsLinearSheet T₀ ψ₁
        (Fin.cons 0 fun j => δ * (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ))
        (Fin.cons δ 0) (n - 1) := by
    rcases le_or_gt 0 d with hd | hd
    · exact ⟨1, one_ne_zero, by rw [mul_one, Int.natAbs_of_nonneg hd], ψ, by simpa using hψ⟩
    · refine ⟨-1, by norm_num, by omega, fun x => (starRingEnd ℂ) (ψ x), ?_⟩
      convert hψ.conj using 1 <;> funext i <;> induction i using Fin.cases <;> simp
  have hdet : ∀ i, (Fin.cons (n : ℤ) c₁ : Fin (numCycles E.next + 1) → ℤ) i *
        (Fin.cons δ 0 : Fin (numCycles E.next + 1) → ℤ) i ≠
      (Fin.cons 0 fun j => δ * (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ) :
          Fin (numCycles E.next + 1) → ℤ) i *
        (Fin.cons (a * n + ε) fun _ => 1 : Fin (numCycles E.next + 1) → ℤ) i := fun i => by
    induction i using Fin.cases with
    | zero => simp [hδ0, hn.ne']
    | succ j => simp [hδ0, (minimalPeriod_pos E.next (cycleMin E.next j)).ne']
  obtain ⟨r, hr, -, φ₂, hsum⟩ := hφ₁.exists_add_nsmul hψ₁ hdet d.natAbs
  refine exists_surface_of_coverMap hτ one_pos (sq_nonneg ρ) hρ hL₀ T₀ hT₀ hT₀s hr
    hsum.contMDiffOn hsum.norm_eq_one a' rev' (c := fun j => c₁ j +
      d.natAbs * (δ * (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ)))
    (fun j θ w hw hw2 => ?_) (fun θ w hw hw2 => ?_) hsum.regular hsum.eulerBound hL'
  · rw [hsum.linear j.succ θ w hw hw2]
    simp
  · rw [hsum.linear 0 θ w hw hw2]
    have he : a * n + ε + |d| * δ = a' * n + ε' := by
      rw [← Int.natCast_natAbs, hδ]
      ring
    simp [he, ε']

end FloerLinks.GrigsbyNi

end
