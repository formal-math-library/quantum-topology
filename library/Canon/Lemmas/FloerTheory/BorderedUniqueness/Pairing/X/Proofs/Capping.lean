/-
The data of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Data
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CurveSets
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.TurnedMirror

/-!
# The capped diagram

What is used of the capped diagram: the piece of the represented manifold pushed off the boundary,
the curves, the seam between the picture and the punctured surface, and the chart of the puncture
on the seam as a reflection of the chart of the code there.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsCapping`: these data.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isCapping`: they exist.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M}

/-- The pushed piece, the curves and the seam of the capped diagram, `c₀` being the chart of the
code at the puncture. -/
structure IsCapping (φ : ℝ × ℝ → M) (o : Manifold.Orientation (𝓡∂ 3) M) (e : H.Surface → M)
    (Hα Hβ : Set M) (turn : ℝ → ℝ) (Κ : torusCircle.Surface × ℝ → M) (push : M → M)
    (a : Fin (H.alphaCount + 1) → Circle → M) (b : Fin (H.alphaCount + 1 + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (c₀ : OpenPartialHomeomorph (univ : Set H.Surface) ℂ)
    (cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ)
    (cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (N : Circle × ℝ → M) : Prop where
  /-- The boundary is parametrised. -/
  bordered : IsBorderedStructure ((𝓡∂ 3).boundary M) φ
  /-- The piece. -/
  piece : IsPiece H o (torusParametrisation φ) e Hα Hβ turn
  /-- The push. -/
  isPush : IsPush (torusParametrisation φ) Κ push
  /-- The curves. -/
  curves : HasCappedCurves φ e push a b l
  /-- The seam. -/
  seam : IsSeam ((𝓡∂ 3).boundary M) cT univ cH (fun y => push (boundaryMap φ pushOut y))
    (push ∘ e) N
  /-- The chart of the picture at the crossing of the axes. -/
  chart_left : ∀ z ∈ ball (0 : ℂ) 1,
    ((cT.symm z : (𝓡∂ 3).boundary M) : M) = φ (chartMap (Sum.inr 1) z)
  /-- Its centre. -/
  centre_left : centre cT = φ 0
  /-- The centre of the other side is the puncture. -/
  centre_right : centre cH = H.puncture
  /-- The middle of the seam runs on the marked square. -/
  middle : ∀ u, N (u, 0) = push (φ (rimPoint u))
  /-- The sewn surface is that of the capped diagram. -/
  sewn_eq : sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N =
    push '' (e '' {H.puncture}ᶜ ∪
      torusParametrisation φ '' Surface.markedComplement torusCircle)
  /-- The chart on the seam is the chart of the code reflected. -/
  mirror_right : IsMirrorChart cH c₀ 1
  /-- The chart of the code is the chart on the seam reflected. -/
  mirror_code : ∃ ε, IsMirrorChart c₀ cH ε
  /-- The round reflection of the chart of the code is deformed into the chart on the seam. -/
  joined : ∃ f : ℝ → ℂ → H.Surface,
    ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) (ball 0 1)) ∧
    ∀ z ∈ ball (0 : ℂ) 1, f 0 z = ((c₀.symm (mirror z) : (univ : Set H.Surface)) : H.Surface) ∧
      f 1 z = ((cH.symm z : (univ : Set H.Surface)) : H.Surface)

/-- **The seam of a represented diagram is a capping.** -/
theorem exists_isCapping (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hP : IsPiece H o (torusParametrisation φ) e Hα Hβ turn)
    (hp : IsPush (torusParametrisation φ) Κ push) (hC : HasCappedCurves φ e push a b l)
    (hang : H.angle = AnalyticDiagramTest.directions)
    {c₀ : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} (hc₀ : c₀.target = ball 0 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hend : ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm z =
      ((c₀.symm ((ρ : ℂ) * AnalyticDiagramTest.rotation.symm z) : (univ : Set H.Surface)) :
        H.Surface)) :
    ∃ cT cH N, IsCapping φ o e Hα Hβ turn Κ push a b l c₀ cT cH N := by
  classical
  obtain ⟨cT, cH, N, hT, hH, h0T, h0H, hN, hS, hsewn⟩ := exists_seam hφ hP hp
  have hturn : AnalyticBorderedDiagram.IsTurn AnalyticDiagramTest.directions turn :=
    hang ▸ hP.isTurn
  obtain ⟨A, hAc, hAi, hA1, hA0, hAs, hAr⟩ := exists_turnedMirror hturn
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hρA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s * (1 - ρ) : ℝ) : ℂ) * A t z ∈ ball (0 : ℂ) 1 ∧
        ((1 - s * (1 - ρ) : ℝ) : ℂ) * A t z ∈ c₀.target := fun t ht z hz s hs => by
    have h : ((1 - s * (1 - ρ) : ℝ) : ℂ) * A t z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, (hAi t ht).2 z (hb (mem_ball_zero_iff.2 hz)),
        Real.norm_of_nonneg (by nlinarith [hs.1, hs.2, hρ.1, hρ.2])]
      exact (mul_le_of_le_one_left (norm_nonneg z) (by nlinarith [hs.1, hρ.2])).trans_lt hz
    exact ⟨h, hc₀ ▸ h⟩
  -- the chart on the seam
  have hrot : ∀ z : ℂ, AnalyticDiagramTest.rotation.symm z =
      Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) * z := fun z => by
    show (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * z = _
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  have hkey : ∀ z ∈ ball (0 : ℂ) 1, ((cH.symm z : (univ : Set H.Surface)) : H.Surface) =
      ((c₀.symm ((ρ : ℂ) * A 0 z) : (univ : Set H.Surface)) : H.Surface) := fun z hz => by
    obtain ⟨τ, hτ, u, hu, rfl⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, ∃ r ∈ Ico (0 : ℝ) 1,
        z = (r : ℂ) * timeDir τ := by
      rcases eq_or_ne z 0 with rfl | h
      · exact ⟨0, h01, 0, ⟨le_rfl, one_pos⟩, by simp⟩
      obtain ⟨τ, hτ, he⟩ :=
        exists_timeDir ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩
      refine ⟨τ, hτ, ‖z‖, ⟨norm_nonneg _, mem_ball_zero_iff.1 hz⟩, ?_⟩
      rw [he]
      exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))).symm
    rw [hH u hu τ hτ, Gluing.chartPolar,
      hend _ (by rw [mem_ball_zero_iff, norm_polar hu.1]; exact hu.2),
      hA0 u (Ico_subset_Icc_self hu) τ hτ, hrot, mul_left_comm _ (u : ℂ), ← Complex.exp_add]
    congr 6
    push_cast
    ring
  refine ⟨cT, cH, N, hφ, hP, hp, hC, hS, hT, h0T, h0H, hN, hsewn, ?_, ?_, ?_⟩
  · refine ⟨one_pos, ?_, fun j z hz _ => ?_, fun k r hr => ⟨ρ * r, ⟨mul_pos hρ.1 hr.1, ?_⟩, ?_⟩⟩
    · rw [centre, centre, hkey 0 (mem_ball_self one_pos)]
      have : A 0 0 = 0 := norm_eq_zero.1 (by
        rw [(hAi 0 h01).2 0 (mem_closedBall_self zero_le_one), norm_zero])
      rw [this, mul_zero]
    · refine ⟨(ρ : ℂ) * A 0 z, ?_, (hkey z (Manifold3.sector_subset_ball j hz)).symm⟩
      have h := Manifold3.smul_mem_sector (hAs j z hz) hρ.1 hρ.2.le
      simpa [Complex.real_smul] using h
    · exact (mul_le_of_le_one_left hr.1.le hρ.2.le).trans_lt hr.2
    · rw [hkey _ (by simpa [abs_of_pos hr.1] using hr.2), hAr k r hr, ← mul_assoc,
        Complex.ofReal_mul]
  · -- every small point comes from the other side
    have hsurj : ∀ w ∈ ball (0 : ℂ) 1, ∃ z ∈ ball (0 : ℂ) 1, A 0 z = w := fun w hw => by
      obtain ⟨τ, hτ, hτw⟩ : ∃ τ ∈ Icc (0 : ℝ) 1,
          w = (‖w‖ : ℂ) * Complex.exp (((turn τ + π / 4 : ℝ) : ℂ) * Complex.I) := by
        obtain ⟨htc, -, ht0, ht1, -⟩ := hturn
        set θ := Complex.arg w - π / 4
        obtain ⟨n, hn⟩ : ∃ n : ℤ, θ + n * (2 * π) ∈ Icc (-(2 * π)) 0 := by
          refine ⟨-⌊θ / (2 * π)⌋ - 1, ?_⟩
          have h1 := Int.floor_le (θ / (2 * π))
          have h2 := Int.lt_floor_add_one (θ / (2 * π))
          rw [le_div_iff₀ (by positivity)] at h1
          rw [div_lt_iff₀ (by positivity)] at h2
          push_cast
          constructor <;> nlinarith
        obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc' zero_le_one htc (ht0.symm ▸ ht1.symm ▸ hn)
        refine ⟨τ, hτ, (Complex.norm_mul_exp_arg_mul_I w).symm.trans ?_⟩
        congr 1
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
        rw [he]
        simp only [θ]
        push_cast
        ring
      refine ⟨(‖w‖ : ℂ) * timeDir τ, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg w)]
        exact mem_ball_zero_iff.1 hw
      · rw [hA0 _ ⟨norm_nonneg _, (mem_ball_zero_iff.1 hw).le⟩ τ hτ, ← hτw]
    refine ⟨ρ, hρ.1, ?_, fun j w hw hwρ => ?_, fun k r hr => ⟨r / ρ, ?_, ?_⟩⟩
    · rw [centre, centre, hkey 0 (mem_ball_self one_pos)]
      have : A 0 0 = 0 := norm_eq_zero.1 (by
        rw [(hAi 0 h01).2 0 (mem_closedBall_self zero_le_one), norm_zero])
      rw [this, mul_zero]
    · have hv : w / ρ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
          div_lt_one hρ.1]
        exact hwρ
      obtain ⟨z, hz, hze⟩ := hsurj _ hv
      have hwe : (ρ : ℂ) * A 0 z = w := by
        rw [hze, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.1.ne')]
      have hne : z.re ≠ 0 ∧ z.im ≠ 0 := by
        have hax : ∀ i : ZMod 4, ∀ r ∈ Ioo (0 : ℝ) 1, z ≠ (r : ℂ) * Complex.I ^ i.val :=
            fun i r hr e' => by
          subst e'
          rw [hAr i r hr] at hwe
          rcases Manifold3.quarter_cases (1 - i) with h | h | h | h <;> rw [h] at hwe
          · exact Manifold3.im_ne_zero_of_mem_sector hw (by simp [← hwe])
          · exact Manifold3.re_ne_zero_of_mem_sector hw (by
              simp [← hwe, show (1 : ZMod 4).val = 1 from rfl])
          · exact Manifold3.im_ne_zero_of_mem_sector hw (by
              simp [← hwe, show (2 : ZMod 4).val = 2 from rfl])
          · exact Manifold3.re_ne_zero_of_mem_sector hw (by
              simp [← hwe, show (3 : ZMod 4).val = 3 from rfl, pow_succ])
        have h0 : z ≠ 0 := fun e' => by
          subst e'
          have : A 0 (0 : ℂ) = 0 := norm_eq_zero.1 (by
            rw [(hAi 0 h01).2 0 (mem_closedBall_self zero_le_one), norm_zero])
          rw [this, mul_zero] at hwe
          exact Manifold3.re_ne_zero_of_mem_sector hw (by simp [← hwe])
        have hz1 := mem_ball_zero_iff.1 hz
        constructor <;> intro hzero
        · have him : z.im ≠ 0 := fun h => h0 (Complex.ext hzero h)
          have hlt : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hz1
          rcases him.lt_or_gt with h | h
          · exact hax 3 (-z.im) ⟨by linarith, by rw [abs_of_neg h] at hlt; exact hlt⟩
              (Complex.ext (by simp [hzero, show (3 : ZMod 4).val = 3 from rfl, pow_succ])
                (by simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ]))
          · exact hax 1 z.im ⟨h, by rw [abs_of_pos h] at hlt; exact hlt⟩
              (Complex.ext (by simp [hzero, show (1 : ZMod 4).val = 1 from rfl])
                (by simp [show (1 : ZMod 4).val = 1 from rfl]))
        · have hre : z.re ≠ 0 := fun h => h0 (Complex.ext h hzero)
          have hlt : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hz1
          rcases hre.lt_or_gt with h | h
          · exact hax 2 (-z.re) ⟨by linarith, by rw [abs_of_neg h] at hlt; exact hlt⟩
              (Complex.ext (by simp [show (2 : ZMod 4).val = 2 from rfl])
                (by simp [hzero, show (2 : ZMod 4).val = 2 from rfl]))
          · exact hax 0 z.re ⟨h, by rw [abs_of_pos h] at hlt; exact hlt⟩
              (Complex.ext (by simp) (by simp [hzero]))
      obtain ⟨i, hi⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz) hne.1 hne.2
      have hwi : (ρ : ℂ) * A 0 z ∈ sector (-i) := by
        simpa [Complex.real_smul] using
          Manifold3.smul_mem_sector (hAs i z hi) hρ.1 hρ.2.le
      rw [hwe] at hwi
      obtain rfl : j = -i := Manifold3.sector_eq_of_mem hw hwi
      exact ⟨z, by rwa [neg_neg], (hkey z hz).trans (by rw [hwe])⟩
    · exact ⟨div_pos hr.1 hρ.1, (div_lt_one hρ.1).2 hr.2⟩
    · have hr' : r / ρ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr.1 hρ.1, (div_lt_one hρ.1).2 hr.2⟩
      rw [hkey _ (by simpa [abs_of_pos hr.1, abs_of_pos hρ.1] using hr'.2), hAr _ _ hr',
        show (1 : ZMod 4) - (1 - k) = k by ring, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hρ.1.ne']
  · refine ⟨fun t z => ((c₀.symm (((1 - t * (1 - ρ) : ℝ) : ℂ) * A (1 - t) z) :
        (univ : Set H.Surface)) : H.Surface), ?_, fun t ht z hz w hw he => ?_, fun z hz => ?_⟩
    · refine continuous_subtype_val.comp_continuousOn (c₀.continuousOn_symm.comp
        ((Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).mul
          (hAc.comp (f := fun p : ℝ × ℂ => (1 - p.1, p.2)) (by fun_prop) fun p hp => ?_))
        fun p hp => (hρA (1 - p.1) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ p.2 hp.2
          p.1 hp.1).2)
      exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hb hp.2⟩
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := c₀.symm.injOn (hρA _ ht' z hz t ht).2 (hρA _ ht' w hw t ht).2 (Subtype.ext he)
      refine (hAi _ ht').1 (hb hz) (hb hw) (mul_left_cancel₀ ?_ h1)
      rw [Complex.ofReal_ne_zero]
      nlinarith [ht.1, ht.2, hρ.1, hρ.2]
    · simp [hA1 z (hb hz), hkey z hz]

end FloerTheory.BorderedUniqueness
