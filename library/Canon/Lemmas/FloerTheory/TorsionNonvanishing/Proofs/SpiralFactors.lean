/-
The factors of the small triangle from a crossing of the winding of `A` to that of `A - j`.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CrossedFactor
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CrossingTendsto
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralFrame
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaTriple
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies

/-!
# The factors of the small triangles of taking one index out

At crossings of a winding of `A`, one of which is on the rising piece of the index `j`, the
circles of `A - j` near by cross the same lower circles.  For all small shifts the regions of the
small waves and the spiral at `j` are factors with disjoint images, from the crossings to those
of `A - j` through the distinguished point, and they avoid given points off the winding and off
the heights of the spiral.

## Main results

* `FloerTheory.TorsionNonvanishing.eventually_forall_notMem_strip`: thin strips about a core avoid a
  point off it.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.eventually_exists_spiralFactors`: the
  factors.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv)

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
private theorem isBand_shear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}

omit [RiemannSurface X] in
/-- **Thin strips about a core avoid a point off it.** -/
theorem eventually_forall_notMem_strip {G : ℝ × ℝ → X} (hG : IsBand G) {p : X}
    (hp : ∀ s, G (s, 0) ≠ p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), p ∉ G '' {q | |q.2| ≤ η ∧ |q.2| < 1} := by
  by_cases he : ∃ r : ℝ × ℝ, |r.2| < 1 ∧ G r = p
  · obtain ⟨r, hr, rfl⟩ := he
    have h0 : r.2 ≠ 0 := fun h => hp r.1 (by rw [← h])
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 h0)] with η hη
    rintro ⟨q, ⟨hq, hq1⟩, e⟩
    rw [(hG.injective q r hq1 hr e).1] at hq
    linarith [hη.2]
  · exact Eventually.of_forall fun η ⟨q, hq, e⟩ => he ⟨q, hq.2, e⟩

namespace WindFrame

variable {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

omit [RiemannSurface X] in
/-- Off the index the crossings of `A` are crossings of `A - j`. -/
theorem mem_crossings_erase {j : Fin k} {q a : Fin d} (hq : q ≠ F.idx j) {c : Crossing k}
    (hc : c ∈ F.crossings A n q a) : c ∈ F.crossings (A.erase j) n q a := by
  rcases c with s | ⟨i, P, x, l⟩
  · refine ⟨hc.1, ?_⟩
    have hs := hc.2
    unfold straightLevel at hs ⊢
    by_cases hr : q ∈ range F.idx
    · obtain ⟨i, rfl⟩ := hr
      have hij : i ≠ j := fun e => hq (e ▸ rfl)
      simpa [F.idx.injective.extend_apply, Finset.mem_erase, hij] using hs
    · rwa [extend_apply' _ _ _ hr] at hs ⊢
  · obtain ⟨hi, rfl, hrest⟩ := hc
    exact ⟨Finset.mem_erase.2 ⟨fun e => hq (e ▸ rfl), hi⟩, rfl, hrest⟩

namespace IsSmallTranslate

/-- **The factors.** -/
theorem eventually_exists_spiralFactors (hh : F.IsSmallTranslate n h) {j : Fin k} (hj : j ∈ A)
    {ψ : ℝ} (hψ : ∀ q, ∀ m : ℤ,
      F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower)
    (c : F.GeneratorIndex A n) {x : ℝ} {l : ℤ}
    (hc : c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l)
    (hmono : ∀ u ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x l),
      deriv (F.windAngle n h j) u < 0)
    {Z : Set X} (hZ : Z.Finite) (hZA : Disjoint Z (circleSet (F.family A n h)))
    (hZj : Disjoint Z (F.dual j '' {p | p.2 ∈ uIcc (-3 / 4)
      (F.crossingHeight n h j Piece.rise x l)})) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), F.IsThetaShift A j n h η ψ → ∃ Ψ : Fin d → ℂ → X,
      (∀ q, IsTriangleFactor (circleSet F.lower) (circleSet (F.family A n h))
        (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ))) (Ψ q)) ∧
      (∀ q, HasFactorTurns (F.lower (c.1.1 q)) (F.family A n h q)
        (F.family (A.erase j) n (F.shiftHeights j h η ψ) q) (Ψ q)) ∧
      Pairwise (onFun Disjoint fun q => Ψ q '' closedBall 0 1) ∧
      (∀ q, Disjoint (Ψ q '' closedBall 0 1) Z) ∧
      (∀ q, Ψ q (-Complex.I) = F.crossingPoint A n h q (c.1.2 q)) ∧
      (∀ q, Ψ q (-1) = if q = F.idx j then F.dual j (F.windAngle n h j (-3 / 4), -3 / 4)
        else F.windBand A n q (F.thetaAngle A n ψ q, h q (F.thetaAngle A n ψ q))) ∧
      ∀ q, Ψ q Complex.I = F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
        (if q = F.idx j then Crossing.straight x else c.1.2 q) := by
  classical
  have := F.isOfType.compactSpace
  have := F.isOfType.connectedSpace
  obtain ⟨-, -, hxI, hxP, hl⟩ := hc ▸ c.2 (F.idx j)
  obtain ⟨htP, htw⟩ := hh.crossingHeight_spec hxI hxP hl
  set t := F.crossingHeight n h j Piece.rise x l with ht
  -- the bands about the circles
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ q s, |h q s| + ρ ≤ 1 := by
    have hq : ∀ q, ∃ ρ : ℝ, 0 < ρ ∧ ∀ s, |h q s| + ρ ≤ 1 := fun q => by
      obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 Real.two_pi_pos.le)
        ((hh.contDiff q).continuous.abs.continuousOn)
      refine ⟨1 - |h q s₀|, by linarith [hh.abs_lt q s₀], fun s => ?_⟩
      obtain ⟨r, hr, e⟩ := (hh.periodic q).exists_mem_Ico₀ Real.two_pi_pos s
      have hle : |h q r| ≤ |h q s₀| := isMaxOn_iff.1 hs₀ r (Ico_subset_Icc_self hr)
      rw [← e] at hle
      linarith
    choose ρ hρ hρ' using hq
    obtain ⟨ρ₀, hρ₀, hle⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ q, ρ₀ ≤ ρ q := by
      rcases isEmpty_or_nonempty (Fin d) with he | he
      · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
      · obtain ⟨q₀, hq₀⟩ := Finite.exists_min ρ
        exact ⟨ρ q₀, hρ q₀, hq₀⟩
    exact ⟨ρ₀, hρ₀, fun q s => by linarith [hρ' q s, hle q]⟩
  set G : Fin d → ℝ × ℝ → X := fun q p => F.windBand A n q (p.1, h q p.1 + ρ * p.2) with hG
  have hGb : ∀ q, IsBand (G q) := fun q =>
    isBand_shear (F.isBand_windBand A n q) (hh.contDiff q) (hh.periodic q) hρ (hρ1 q)
  have hGlt : ∀ q (p : ℝ × ℝ), |p.2| < 1 → |h q p.1 + ρ * p.2| < 1 := fun q p hp => by
    have := abs_add_le (h q p.1) (ρ * p.2)
    rw [abs_mul, abs_of_pos hρ] at this
    nlinarith [hρ1 q p.1]
  have hG0 : ∀ q s, G q (s, 0) = F.windBand A n q (s, h q s) := fun q s => by simp [G]
  have hpos : ∀ q, IsPositiveAt (G q) 0 ↔ IsPositiveAt (F.windBand A n q) 0 := fun q => by
    have hA : HasFDerivAt (fun p : ℝ × ℝ => (p.1, h q p.1 + ρ * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv (h q) 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
      hasFDerivAt_fst.prodMk (((((hh.contDiff q).differentiable (by simp)) 0).hasDerivAt
        |>.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1) (0, 0) hasFDerivAt_fst).add
          (hasFDerivAt_snd.const_mul ρ))
    exact (F.isBand_windBand A n q).isPositiveAt_comp hA.differentiableAt
      (by simpa using hh.abs_lt q 0) (by rw [hA.fderiv]; simp [hρ])
  obtain ⟨U, hU, hwave⟩ := exists_waveFactors hGb
    (fun q q' p p' hp hp' e => F.windBand_disjoint A n (hGlt q p hp) (hGlt q' p' hp') e)
    F.isCurveFamily_lower (hh.isCurveFamily A) (hh.crosses_lower_family A)
    (fun q s => by rw [F.family_exp A n (hh.periodic q), hG0]) (ψ := ψ) (fun q s hs => by
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
      rw [hG0, show s = ψ + m * π by linarith]
      exact hψ q m)
  have hscale : Tendsto (fun η => η / ρ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const ρ).tendsto' 0 0 (zero_div ρ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun η hη => div_pos hη hρ⟩
  -- the crossings of the shifted circles are near by
  have hmem : ∀ q, F.crossingPoint A n h q (c.1.2 q) ∈
      range (F.lower (c.1.1 q)) ∩ range (F.family A n h q) := fun q =>
    inter_comm _ _ ▸ (hh.bijOn_crossingPoint A q (c.1.1 q)).mapsTo (c.2 q)
  have hnear : ∀ q, ∀ᶠ η in 𝓝[>] (0 : ℝ), q ≠ F.idx j →
      F.IsThetaShift A j n h η ψ →
      F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q (c.1.2 q) ∈
        U (F.crossingPoint A n h q (c.1.2 q)) := fun q => by
    by_cases hq : q = F.idx j
    · exact Eventually.of_forall fun η h => absurd hq h
    set L := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {η | F.IsSmallTranslate n (F.shiftHeights j h η ψ)}
    have hg : ∀ᶠ η in L, F.IsSmallTranslate n (F.shiftHeights j h η ψ) :=
      (eventually_principal.2 fun η hη => hη).filter_mono inf_le_right
    have hlim : ∀ s, Tendsto (fun p : ℝ × ℝ => F.shiftHeights j h p.1 ψ q p.2) (L ×ˢ 𝓝 s)
        (𝓝 (h q s)) := fun s => by
      simp only [F.shiftHeights_of_ne hq]
      have hcont : Continuous fun p : ℝ × ℝ => h q p.2 + p.1 * Real.sin (p.2 - ψ) :=
        ((hh.contDiff q).continuous.comp continuous_snd).add (by fun_prop)
      refine (hcont.tendsto' (0, s) (h q s) (by simp)).mono_left ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mono_left _ (inf_le_left.trans nhdsWithin_le_nhds)
    have := (hh.tendsto_crossingPoint hg (A' := A.erase j) hlim (F.windBand_erase A n hq)
      (c.2 q)).eventually (hU _ ⟨mem_iUnion.2 ⟨_, (hmem q).1⟩, mem_iUnion.2 ⟨_, (hmem q).2⟩⟩)
    exact (eventually_inf_principal.1 this).mono fun η hη _ hs => hη hs.small_shift
  have hZG : ∀ q, ∀ p ∈ Z, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      p ∉ G q '' {r | |r.2| ≤ η / ρ ∧ |r.2| < 1} := fun q p hp =>
    hscale.eventually (eventually_forall_notMem_strip (hGb q) fun s e => disjoint_left.1 hZA hp
      (mem_iUnion.2 ⟨q, Circle.exp s, by rw [F.family_exp A n (hh.periodic q), ← hG0, e]⟩))
  filter_upwards [hscale.eventually hwave, eventually_all.2 hnear,
    eventually_all.2 fun q => (hZ.eventually_all).2 (hZG q)]
    with η hwave hnear hZG hs
  set A' := A.erase j
  set h' := F.shiftHeights j h η ψ with hh'
  set cw : Fin d → Circle → X := fun q =>
    graphCircle (G q) fun s => η / ρ * Real.sin (s - ψ) with hcw
  have hcw' : ∀ q s, cw q (Circle.exp s) = G q (s, η / ρ * Real.sin (s - ψ)) := fun q =>
    Manifold.circleDescent_exp ((hGb q).periodic_graph
      fun s => by simp only [add_sub_right_comm, Real.sin_add_two_pi])
  have hceq : ∀ q, q ≠ F.idx j → cw q = F.family A' n h' q := fun q hq => funext fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hcw', hs.erase_exp hq]
    simp only [G]
    congr 3
    field_simp
  -- the two kinds of factors
  obtain ⟨Ψj, hFj, hTj, himgj, hxj, hyj, hvj⟩ := F.exists_spiralTriangle hh hs.small_shift.contDiff
    hs.small_shift.periodic hs.small_shift.abs_lt hj (Finset.notMem_erase j A)
    (fun s => by rw [F.shiftHeights_idx]; rfl) (a := c.1.1 (F.idx j))
    (L := x + l * (2 * π)) (t := t) (by
      have := (F.add_mem_pieceLevel_iff Piece.rise j (c.1.1 (F.idx j)) x l).2 hxP
      simpa [pieceLevel] using this) htP htw hmono
  have hw : ∀ q, q ≠ F.idx j → ∃ Ψ : ℂ → X,
      IsTriangleFactor (circleSet F.lower) (circleSet (F.family A n h))
        (circleSet (F.family A' n h')) Ψ ∧
      HasFactorTurns (F.lower (c.1.1 q)) (F.family A n h q) (F.family A' n h' q) Ψ ∧
      Ψ '' closedBall 0 1 ⊆ G q '' {r | |r.2| ≤ η / ρ ∧ |r.2| < 1} ∧
      Ψ (-Complex.I) = F.crossingPoint A n h q (c.1.2 q) ∧
      Ψ Complex.I = F.crossingPoint A' n h' q (c.1.2 q) ∧
      Ψ (-1) = HS.orientedBand (G q) (ψ, 0) := fun q hq => by
    obtain ⟨Ψ, h1, h2, h3⟩ := hwave cw hcw' q (c.1.1 q) (circleSet (F.family A' n h')) (by
        rintro y ⟨hy, r, hr, e⟩
        obtain ⟨m, u, hu⟩ := mem_iUnion.1 hy
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rcases eq_or_ne m (F.idx j) with rfl | hm
        · rw [hs.erase_idx_exp, ← e] at hu
          exact absurd (F.eq_idx_of_windBand_eq_dual (q := (s, -3 / 4)) (hGlt q r hr.2)
            (by norm_num) hu.symm) hq
        · have hlt := hs.small_shift.abs_lt m s
          rw [F.shiftHeights_of_ne hm] at hlt
          rw [hs.erase_exp hm, ← e] at hu
          obtain rfl := F.windBand_disjoint A n (p := (s, _)) hlt (hGlt q r hr.2) hu
          exact ⟨Circle.exp s, by rw [hceq m hm, hs.erase_exp hm, hu, e]⟩)
      _ (hmem q) _ (hnear q hq hs) (by
        rw [hceq q hq]
        exact inter_comm _ _ ▸ (hs.small_shift.bijOn_crossingPoint A' q (c.1.1 q)).mapsTo
          (mem_crossings_erase hq (c.2 q)))
    exact ⟨Ψ, h1, hceq q hq ▸ h2, h3⟩
  choose Ψw hFw hTw himgw hxw hvw hyw using hw
  set Ψ : Fin d → ℂ → X := fun q => if hq : q = F.idx j then Ψj else Ψw q hq with hΨ
  have hidx : Ψ (F.idx j) = Ψj := dif_pos rfl
  have hne : ∀ q (hq : q ≠ F.idx j), Ψ q = Ψw q hq := fun q hq => dif_neg hq
  refine ⟨Ψ, fun q => ?_, fun q => ?_, fun q q' hqq => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_⟩
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    exacts [hidx ▸ hFj, hne q hq ▸ hFw q hq]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    exacts [hidx ▸ hTj, hne q hq ▸ hTw q hq]
  · have hcross : ∀ q (hq : q ≠ F.idx j),
        Disjoint (Ψj '' closedBall 0 1) (Ψw q hq '' closedBall 0 1) := fun q hq => by
      refine (disjoint_left.2 ?_).mono himgj (himgw q hq)
      rintro y ⟨p, hp, rfl⟩ ⟨r, hr, e⟩
      have ht1 : |t| < 1 := (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self htP)).trans (by norm_num)
      have hp1 : |p.2| < 1 := by
        obtain ⟨h₁, h₂⟩ := _root_.abs_lt.1 ht1
        rcases mem_uIcc.1 hp with ⟨a, b⟩ | ⟨a, b⟩ <;> exact _root_.abs_lt.2
            ⟨by linarith, by linarith⟩
      exact hq (F.eq_idx_of_windBand_eq_dual (hGlt q r hr.2) hp1 e)
    rcases eq_or_ne q (F.idx j) with rfl | hq
    · simp only [onFun, hidx, hne q' hqq.symm]
      exact hcross q' hqq.symm
    rcases eq_or_ne q' (F.idx j) with rfl | hq'
    · simp only [onFun, hidx, hne q hq]
      exact (hcross q hq).symm
    simp only [onFun, hne q hq, hne q' hq']
    refine (disjoint_left.2 ?_).mono (himgw q hq) (himgw q' hq')
    rintro y ⟨r, hr, rfl⟩ ⟨r', hr', e⟩
    exact hqq.symm (F.windBand_disjoint A n (hGlt q' r' hr'.2) (hGlt q r hr.2) e)
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · exact hidx ▸ (hZj.symm.mono_left himgj)
    · rw [hne q hq]
      exact disjoint_left.2 fun y hy hyZ => hZG q y hyZ (himgw q hq hy)
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [hidx, hxj, hc, crossingPoint, (F.isBand_dual j).periodic_int]
    · rw [hne q hq, hxw q hq]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [hidx, hyj, if_pos rfl]
    · rw [hne q hq, hyw q hq, if_neg hq, ← hG0]
      obtain ⟨α, e, hcase, hval⟩ := HS.exists_orientedBand_eq (G q)
      rw [hval, mul_zero, thetaAngle]
      rcases hcase with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩
      · rw [if_pos ((hpos q).1 hp), add_zero]
      · rw [if_neg (mt (hpos q).2 hp)]
  · rcases eq_or_ne q (F.idx j) with rfl | hq
    · rw [hidx, hvj, if_pos rfl, crossingPoint, F.windBand_of_notMem n (Finset.notMem_erase j A),
        hh',
        F.shiftHeights_idx, (F.isBand_dual j).periodic_int]
      simp [nearBand, subBand]
    · rw [hne q hq, hvw q hq, if_neg hq]

end IsSmallTranslate

end WindFrame

end FloerTheory.TorsionNonvanishing

end
