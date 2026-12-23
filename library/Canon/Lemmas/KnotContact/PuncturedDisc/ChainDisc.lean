/-
Discs over a chord that is made up of shorter ones.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.KnotContact.StripShift

/-!
# Discs over a chain of chords

Let the chords `d i` follow each other along the chord `c`.  Then for every choice of punctures
`x i` there is a disc with the positive chord `c` and the negative chords `d i`: the point and the
covector move along `c` as the imaginary part and the exponential of the real part of the sum of the
logarithms `log (z - x i)`, each multiplied by the length of `d i`.

## Main definitions

* `KnotContact.RigidDiscs.IsChain c d`: the chords `d i` make up `c`.
* `KnotContact.RigidDiscs.chainDisc`: the disc.
-/

noncomputable section

namespace KnotContact.RigidDiscs

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter Metric

/-! ### Decay of functions of the exponential -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function of `exp (-w)` that is smooth near the origin and vanishes there decays at the right
end. -/
theorem isExpDecaying_one_of_eventually {g G : ℂ → F} (hG0 : G 0 = 0)
    (hG : ∀ᶠ η in 𝓝 0, ContDiffAt ℝ ∞ G η)
    (e : ∀ᶠ η in 𝓝 0, ∀ w ∈ endStrip, Complex.exp (-w) = η → g w = G η) : IsExpDecaying 1 g := by
  obtain ⟨r, hr, hB⟩ := eventually_nhds_iff_ball.1 (hG.and e)
  intro n
  obtain ⟨C, hC⟩ := exists_bound_comp_exp_neg uniqueDiffOn_endStrip isOpen_ball (half_pos hr)
    (closedBall_subset_ball (half_lt_self hr)) (fun η hη => (hB η hη).1.contDiffWithinAt) hG0 n
  have hU : IsOpen {w : ℂ | max 0 (-Real.log (r / 2)) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hm : ∀ w : ℂ, max 0 (-Real.log (r / 2)) < w.re → Complex.exp (-w) ∈ ball (0 : ℂ) r :=
    fun w hw => by
      have h1 : -w.re < Real.log (r / 2) := by linarith [le_max_right (0 : ℝ) (-Real.log (r / 2))]
      rw [mem_ball_zero_iff, Complex.norm_exp, Complex.neg_re]
      exact (Real.exp_lt_exp.2 h1).trans (by rw [Real.exp_log (half_pos hr)]; linarith)
  refine ⟨1, one_pos, C, max 0 (-Real.log (r / 2)) + 1, fun w hw hR => ?_⟩
  have h1 : max 0 (-Real.log (r / 2)) < w.re := by linarith
  refine le_of_eq_of_le ?_ ((hC w hw h1).trans_eq (by simp))
  congr 1
  refine Filter.EventuallyEq.iteratedFDerivWithin_eq ?_ ((hB _ (hm w h1)).2 w hw rfl) n
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h1), self_mem_nhdsWithin] with v hv hvs
  exact (hB _ (hm v hv)).2 v hvs rfl

/-- A function of `exp w` that is smooth near the origin and vanishes there decays at the left
end. -/
theorem isExpDecaying_neg_one_of_eventually {g G : ℂ → F} (hG0 : G 0 = 0)
    (hG : ∀ᶠ η in 𝓝 0, ContDiffAt ℝ ∞ G η)
    (e : ∀ᶠ η in 𝓝 0, ∀ w ∈ endStrip, Complex.exp w = η → g w = G η) : IsExpDecaying (-1) g := by
  have hn : Tendsto (fun η : ℂ => -η) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℂ)).tendsto 0
  have h := isExpDecaying_one_of_eventually (g := fun w => g (endFlip w)) (G := fun η => G (-η))
    (by simpa using hG0) ((hn.eventually hG).mono fun η h => h.comp η contDiffAt_id.neg)
    ((hn.eventually e).mono fun η h w hw he =>
      h _ (endFlip_mem hw) (by rw [exp_endFlip, ← Complex.exp_neg, he]))
  intro n
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  have hre : (endFlip w).re = -1 * w.re := by simp [endFlip]
  have h1 := hC (endFlip w) (endFlip_mem hw) (by rwa [one_mul, hre])
  rw [one_mul, hre] at h1
  refine le_of_eq_of_le ?_ h1
  rw [← norm_iteratedFDerivWithin_endFlip (fun u => g (endFlip u)) n hw]
  simp [endFlip_endFlip]

/-- Both cases in one: decay at the end `σ` of a function of `exp (-σ w)`. -/
theorem isExpDecaying_of_eventually {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {g G : ℂ → F} (hG0 : G 0 = 0)
    (hG : ∀ᶠ η in 𝓝 0, ContDiffAt ℝ ∞ G η)
    (e : ∀ᶠ η in 𝓝 0, ∀ w ∈ endStrip, Complex.exp (-(σ * w)) = η → g w = G η) :
    IsExpDecaying σ g := by
  rcases hσ with rfl | rfl
  · exact isExpDecaying_one_of_eventually hG0 hG (by simpa using e)
  · exact isExpDecaying_neg_one_of_eventually hG0 hG (by simpa using e)

/-! ### The plane of a chord -/

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The point moved along the covector by `im S / π`, and the covector multiplied by
`exp (re S / π)`. -/
def chordPlane (x : Phase) (S : ℂ) : Phase :=
  (x.1 + (S.im / Real.pi) • x.2, Real.exp (S.re / Real.pi) • x.2)

theorem contDiff_chordPlane (x : Phase) : ContDiff ℝ ∞ (chordPlane x) :=
  (contDiff_const.add ((Complex.imCLM.contDiff.div_const _).smul contDiff_const)).prodMk
    ((Real.contDiff_exp.comp (Complex.reCLM.contDiff.div_const _)).smul contDiff_const)

theorem hasFDerivAt_chordPlane (x : Phase) (S : ℂ) : HasFDerivAt (chordPlane x)
    (((Real.pi⁻¹ • Complex.imCLM).smulRight x.2).prod
      ((Real.exp (S.re / Real.pi) • Real.pi⁻¹ • Complex.reCLM).smulRight x.2)) S := by
  have h (L : ℂ →L[ℝ] ℝ) : HasFDerivAt (fun v => L v / Real.pi) (Real.pi⁻¹ • L) S := by
    simpa [div_eq_inv_mul] using (L.hasFDerivAt (x := S)).const_mul Real.pi⁻¹
  exact (((h Complex.imCLM).smul_const x.2).const_add x.1).prodMk
    ((h Complex.reCLM).exp.smul_const x.2)

/-- A holomorphic function gives a solution of the equation of every cylindrical structure. -/
theorem fderivWithin_chordPlane_comp (hJ : IsCylindrical J) (c : ReebChord K) {f : ℂ → ℂ} {a z : ℂ}
    (hz : z ∈ upperHalf) (hf : HasDerivAt f a z) :
    fderivWithin ℝ (fun v => chordPlane c.start (f v)) upperHalf z 1 +
      J (chordPlane c.start (f z))
        (fderivWithin ℝ (fun v => chordPlane c.start (f v)) upperHalf z I) = 0 := by
  have hd := (hasFDerivAt_chordPlane c.start (f z)).comp z (hf.hasFDerivAt.restrictScalars ℝ)
  have he : fderivWithin ℝ (fun v => chordPlane c.start (f v)) upperHalf z = _ :=
    hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalf z hz)
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, one_mul,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, zero_sub, zero_add]
  rw [chordPlane, apply_line hJ c _ (Real.exp_pos _)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_zero]
    match_scalars
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.snd_zero]
    match_scalars
    ring

/-- Where the map of the plane of `c` converges to the cylinder over a chord along `c`, with the
difference of the logarithms a smooth function that vanishes at the end. -/
theorem isAsymptoticTo_chordPlane {c c' : ReebChord K} {f r : ℂ → ℂ} {A : ℂ} {x σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hA : c'.start = reebFlow (A.im / Real.pi) c.start) (hr0 : r 0 = 0)
    (hr : ∀ᶠ η in 𝓝 0, ContDiffAt ℝ ∞ r η)
    (e : ∀ᶠ η in 𝓝 0, ∀ w ∈ endStrip, Complex.exp (-(σ * w)) = η →
      f (x + Complex.exp w) = c'.length * w + A + r η) :
    IsAsymptoticTo (fun z => chordPlane c.start (f z)) x σ c' := by
  refine ⟨Real.exp (A.re / Real.pi), Real.exp_pos _, isExpDecaying_of_eventually hσ
    (G := fun η => (((r η).im / Real.pi) • c.start.2,
      (Real.exp (A.re / Real.pi) * (Real.exp ((r η).re / Real.pi) - 1)) • c.start.2))
    (by simp [hr0]) (hr.mono fun η h => ?_) (e.mono fun η h w hw he => ?_)⟩
  · have him : ContDiffAt ℝ ∞ (fun η => (r η).im / Real.pi) η :=
      (Complex.imCLM.contDiff.contDiffAt.comp η h).div_const _
    have hre : ContDiffAt ℝ ∞ (fun η => (r η).re / Real.pi) η :=
      (Complex.reCLM.contDiff.contDiffAt.comp η h).div_const _
    exact (him.smul contDiffAt_const).prodMk
      ((contDiffAt_const.mul (hre.exp.sub contDiffAt_const)).smul contDiffAt_const)
  · beta_reduce
    rw [h w hw he]
    refine Prod.ext ?_ ?_
    · simp only [chordPlane, chordCylinder, hA, reebFlow, Complex.add_im, Complex.im_ofReal_mul]
      match_scalars <;> ring
    · simp only [chordPlane, hA, reebFlow, Complex.add_re, Complex.re_ofReal_mul, smul_smul,
        ← sub_smul, ← Real.exp_neg, ← Real.exp_add, mul_sub, mul_one]
      ring_nf

/-! ### The disc -/

theorem contDiffAt_halfLog {z : ℂ} (h : -I * z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ halfLog z :=
  (((analyticAt_clog h).contDiffAt.comp z (contDiffAt_const.mul contDiffAt_id)).add
    contDiffAt_const).restrict_scalars ℝ

/-- The imaginary part of the logarithm is zero or `π` on the boundary. -/
theorem halfLog_ofReal_im {s : ℝ} (hs : s ≠ 0) :
    (halfLog s).im = if s < 0 then Real.pi else 0 := by
  split_ifs with h
  · have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
      simp
    rw [e, halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]
    simp
  · have e : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (lt_of_le_of_ne (not_lt.1 h) hs.symm)]
    rw [e, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
    simp

variable {k : ℕ}

/-- The chords `d i` make up the chord `c`: each of them starts where the next one ends, and the
last one where `c` does. -/
def IsChain (c : ReebChord K) (d : Fin k → ReebChord K) : Prop :=
  (∀ i, (d i).start = reebFlow (∑ j ∈ Finset.Ioi i, (d j).length) c.start) ∧
    ∑ i, (d i).length = c.length

/-- A chord is made up of itself. -/
theorem isChain_self (c : ReebChord K) : IsChain c fun _ : Fin 1 => c :=
  ⟨fun i => by simp [reebFlow, Subsingleton.elim i 0], by simp⟩

/-- The sum of the logarithms at the points `x i`, multiplied by the lengths of the chords, and of a
translation `T` in the symplectisation. -/
def chainLog (d : Fin k → ReebChord K) (x : Fin k → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ i, (d i).length * halfLog (z - x i) + T

variable {c : ReebChord K} {d : Fin k → ReebChord K} {x : Fin k → ℝ} {T : ℝ}

/-- On the boundary its imaginary part counts the chords at the punctures further on. -/
theorem chainLog_im {s : ℝ} (hs : ∀ i, s ≠ x i) :
    (chainLog d x T s).im / Real.pi = ∑ i with s < x i, (d i).length := by
  rw [chainLog, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_sum, Finset.sum_div,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_ofReal_mul, ← Complex.ofReal_sub, halfLog_ofReal_im (sub_ne_zero.2 (hs i))]
  simp only [sub_neg]
  split_ifs <;> simp [Real.pi_ne_zero]

theorem chordPlane_snd_ne_zero (c : ReebChord K) (S : ℂ) : (chordPlane c.start S).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)

/-- On the boundary the map is on the cone over the lift. -/
theorem chordPlane_mem_cone (h : IsChain c d) {s : ℝ} (hx : StrictMono x) (hs : ∀ i, s ≠ x i) :
    chordPlane c.start (chainLog d x T s) ∈ conormalCone K := by
  have key : ∀ y ∈ unitConormal K, y = reebFlow (∑ i with s < x i, (d i).length) c.start →
      chordPlane c.start (chainLog d x T s) ∈ conormalCone K := by
    rintro y ⟨t, ht, -, ho⟩ rfl
    refine ⟨chordPlane_snd_ne_zero c _, t, by rw [ht, chordPlane, chainLog_im hs]; rfl, ?_⟩
    rw [chordPlane, real_inner_smul_left]
    exact mul_eq_zero_of_right _ ho
  by_cases hi : ∃ i, s < x i
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_minimal (s := Finset.univ.filter fun i => s < x i)
      (by simpa [Finset.filter_nonempty_iff] using hi)
    have e : Finset.univ.filter (fun i => s < x i) = Finset.Ici i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici] at hi ⊢
      refine ⟨fun hj => ?_, fun hj => hi.trans_le (hx.monotone hj)⟩
      rcases le_total i j with h | h
      · exact h
      · exact hmin (by simpa using hj) h
    refine key _ (d i).finish_mem ?_
    rw [h.1 i, e, ← Finset.Ioi_insert, Finset.sum_insert (by simp)]
    refine Prod.ext ?_ rfl
    simp only [reebFlow]
    module
  · refine key _ c.start_mem ?_
    rw [Finset.filter_false_of_mem fun i _ => not_exists.1 hi i]
    simp [reebFlow]

/-- At infinity the map converges to the cylinder over the whole chord. -/
theorem isAsymptoticTo_chain_top (h : IsChain c d) (x : Fin k → ℝ) (T : ℝ) :
    IsAsymptoticTo (fun z => chordPlane c.start (chainLog d x T z)) 0 1 c := by
  have hre : ∀ᶠ η : ℂ in 𝓝 0, ∀ i, 0 < (1 - (x i : ℂ) * η).re :=
    eventually_all.2 fun i => (Complex.continuous_re.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt.eventually
        (lt_mem_nhds (by simp))
  refine isAsymptoticTo_chordPlane (A := T)
    (r := fun η => ∑ i, ((d i).length : ℂ) * Complex.log (1 - x i * η)) (Or.inl rfl)
    (by simp [reebFlow]) (by simp) (hre.mono fun η hη => ?_) (hre.mono fun η hη w hw he => ?_)
  · exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
      (((analyticAt_clog (Or.inl (hη i))).contDiffAt.restrict_scalars ℝ).comp η
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))
  · rw [Complex.ofReal_one, one_mul] at he
    subst he
    rw [chainLog, ← h.2, Complex.ofReal_sum, Finset.sum_mul, add_right_comm,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_zero, zero_add, halfLog_exp_sub hw (hη i), mul_add]

/-- At a removed point it converges to the cylinder over the chord there. -/
theorem isAsymptoticTo_chain (h : IsChain c d) (hx : StrictMono x) (T : ℝ) (i : Fin k) :
    IsAsymptoticTo (fun z => chordPlane c.start (chainLog d x T z)) (x i) (-1) (d i) := by
  have hne : ∀ j ∈ Finset.univ.erase i, x i - x j ≠ 0 := fun j hj =>
    sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hj) (hx.injective e).symm
  let b (j : Fin k) : ℂ := (x i - x j : ℝ)
  have hsl : ∀ᶠ η : ℂ in 𝓝 0, ∀ j ∈ Finset.univ.erase i, -I * (b j + η) ∈ Complex.slitPlane :=
    (Finset.eventually_all _).2 fun j hj => by
      have hc : Continuous fun η : ℂ => -I * (b j + η) := by fun_prop
      exact hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by
        simpa only [add_zero] using
          mem_slitPlane (z := b j) (by simp [b]) (Complex.ofReal_ne_zero.2 (hne j hj))))
  refine isAsymptoticTo_chordPlane
    (A := ∑ j ∈ Finset.univ.erase i, (d j).length * halfLog (b j) + T)
    (r := fun η => ∑ j ∈ Finset.univ.erase i,
      ((d j).length : ℂ) * (halfLog (b j + η) - halfLog (b j))) (Or.inr rfl) ?_ (by simp)
    (hsl.mono fun η hη => ?_) (Eventually.of_forall fun η w hw he => ?_)
  · rw [h.1 i, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_sum, Finset.sum_div]
    congr 1
    have e : Finset.Ioi i = (Finset.univ.erase i).filter fun j => x i < x j := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        hx.lt_iff_lt]
      exact ⟨fun h => ⟨h.ne', h⟩, fun h => h.2⟩
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Complex.im_ofReal_mul, halfLog_ofReal_im (hne j hj)]
    simp only [sub_neg]
    split_ifs <;> simp [Real.pi_ne_zero]
  · exact ContDiffAt.sum fun j hj => contDiffAt_const.mul
      (((contDiffAt_halfLog (hη j hj)).comp η (contDiffAt_const.add contDiffAt_id)).sub
        contDiffAt_const)
  · have he' : Complex.exp w = η := by simpa using he
    have e : ∑ j ∈ Finset.univ.erase i, ((d j).length : ℂ) * halfLog (x i + η - x j) =
        ∑ j ∈ Finset.univ.erase i, (d j).length * halfLog (b j) + ∑ j ∈ Finset.univ.erase i,
          (d j).length * (halfLog (b j + η) - halfLog (b j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add, add_sub_cancel, show b j = x i - x j from Complex.ofReal_sub _ _,
        sub_add_eq_add_sub]
    rw [chainLog, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), he', e, ← he',
      add_sub_cancel_left, halfLog_exp hw.1 hw.2]
    ring

theorem hasDerivAt_chainLog {z : ℂ} (hz : z ∈ puncturedHalf x) :
    HasDerivAt (chainLog d x T) (∑ i, (d i).length * (z - x i)⁻¹) z :=
  (HasDerivAt.fun_sum fun i _ => ((hasDerivAt_halfLog (by simpa using hz.1)
    (sub_ne_zero.2 (hz.2 i))).comp_sub_const z (x i : ℂ)).const_mul
      ((d i).length : ℂ)).add_const _

theorem contDiffAt_chainLog {z : ℂ} (hz : z ∈ puncturedHalf x) :
    ContDiffAt ℝ ∞ (chainLog d x T) z := by
  have h (i : Fin k) : ContDiffAt ℝ ∞ (fun z : ℂ => halfLog (z - x i)) z :=
    (contDiffAt_halfLog (mem_slitPlane (by simpa using hz.1) (sub_ne_zero.2 (hz.2 i)))).comp z
      (contDiffAt_id.sub contDiffAt_const)
  exact (ContDiffAt.sum fun i _ => contDiffAt_const.mul (h i)).add contDiffAt_const

/-- The disc with the positive chord `c` and with the chords `d i` at the punctures `x i`. -/
def chainDisc (hJ : IsCylindrical J) (h : IsChain c d) (hx : StrictMono x) (T : ℝ) :
    ConeDisc K J where
  arity := k
  puncture := x
  puncture_strictMono := hx
  toFun z := chordPlane c.start (chainLog d x T z)
  positive := c
  negative := d
  contDiffOn z hz :=
    ((contDiff_chordPlane c.start).contDiffAt.comp z (contDiffAt_chainLog hz)).contDiffWithinAt
  fibre_ne_zero _ _ := chordPlane_snd_ne_zero c _
  holomorphic _ hz := fderivWithin_chordPlane_comp hJ c hz.1 (hasDerivAt_chainLog hz)
  boundary _ hs := chordPlane_mem_cone h hx hs
  asymptotic_positive := isAsymptoticTo_chain_top h x T
  asymptotic_negative := isAsymptoticTo_chain h hx T
  cylindrical := hJ

/-- A positive factor adds its logarithm. -/
theorem halfLog_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) :
    halfLog (a * z) = halfLog z + Real.log a := by
  rw [halfLog, halfLog, mul_left_comm, Complex.log_ofReal_mul ha
    (Complex.slitPlane_ne_zero (mem_slitPlane hz h0))]
  ring

end KnotContact.RigidDiscs

end
