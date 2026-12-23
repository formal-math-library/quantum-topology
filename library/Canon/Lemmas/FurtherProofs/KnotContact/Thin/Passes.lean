/-
Passes of a curve below a point, and functions that are the sine of a function.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Barrier
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Passes below a point

The boundary of a holomorphic half plane goes around a point in the positive sense.  If it is cut
into pieces each of which crosses the vertical line through the point only below it, or only above
it, then the pieces below go at least as often to the right as back.  A function on the half plane
that does not take the values `1` and `-1` is the sine of a function.

## Main results

* `KnotContact.sum_passes_below_nonneg`
* `KnotContact.exists_log_tendsto`: logarithms with a limit at infinity.
* `KnotContact.exists_sin_eq`
-/

open Set Filter Topology Real

noncomputable section

namespace KnotContact

/-- Logarithms of `x - p` on the plane without the vertical ray below `p` and above `p`. -/
theorem exists_logs_of_ray (p : ℂ) : ∃ L : Bool → ℂ → ℂ,
    (∀ (s : Bool) (x : ℂ), (x.re = p.re → if s then x.im < p.im else p.im < x.im) →
      ContinuousAt (L s) x ∧ Complex.exp (L s x) = x - p) ∧
    ∀ x : ℂ, x.re ≠ p.re → L true x = L false x - if x.re < p.re then 2 * π * Complex.I else 0 := by
  have hexp : Complex.exp (π / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  refine ⟨fun s x => if s then Complex.log (Complex.I * (x - p)) - π / 2 * Complex.I else
    Complex.log (-(Complex.I * (x - p))) + π / 2 * Complex.I, fun s x hx => ?_, fun x hx => ?_⟩
  · have hc : ContinuousAt (fun x => Complex.I * (x - p)) x := by fun_prop
    cases s
    · have h1 : -(Complex.I * (x - p)) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases h : x.re = p.re
        · exact Or.inl (by simpa using hx h)
        · exact Or.inr (by simpa [neg_eq_zero, sub_eq_zero, eq_comm] using h)
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨(hc.neg.clog h1).add continuousAt_const, ?_⟩
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero h1), hexp]
      linear_combination (p - x) * Complex.I_sq
    · have h1 : Complex.I * (x - p) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases h : x.re = p.re
        · exact Or.inl (by simpa using hx h)
        · exact Or.inr (by simpa [sub_eq_zero] using h)
      simp only [↓reduceIte]
      refine ⟨(hc.clog h1).sub continuousAt_const, ?_⟩
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero h1), hexp,
        mul_div_cancel_left₀ _ Complex.I_ne_zero]
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.log, norm_neg]
    have h1 : (Complex.I * (x - p)).im = x.re - p.re := by simp
    split_ifs with h
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [h1]; linarith)]
      push_cast
      ring
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by
        rw [h1]; linarith [lt_of_le_of_ne (not_lt.1 h) hx.symm])]
      push_cast
      ring

/-- **Passes below a point.** The boundary of the half plane is cut at the points `t i`; on each
piece the curve `f` crosses the vertical line through `p` either always below or always above `p`.
Then the pieces below `p` go at least as often from the left to the right as back. -/
theorem sum_passes_below_nonneg {f : ℂ → ℂ} {l p : ℂ} {k : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (hf : ContinuousOn f upperHalf) (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l)) (below : Fin (k + 1) → Bool)
    (h : ∀ (i : Fin (k + 1)) (s : ℝ), (∀ j : Fin k, if j.castSucc < i then t j < s else s < t j) →
      (f s).re = p.re → if below i then (f s).im < p.im else p.im < (f s).im)
    (ht0 : ∀ i, (f (t i)).re ≠ p.re) (hl0 : l.re ≠ p.re) :
    0 ≤ ∑ i : Fin (k + 1), if below i then
      ((if (Fin.cons (α := fun _ => ℂ) l (fun j => f (t j)) i).re < p.re then 1 else 0) -
        if (Fin.snoc (α := fun _ => ℂ) (fun j => f (t j)) l i).re < p.re then 1 else 0 : ℤ)
      else 0 := by
  obtain ⟨L, hL, hL'⟩ := exists_logs_of_ray p
  have hc : Continuous fun s : ℝ => f s :=
    hf.comp_continuous Complex.continuous_ofReal fun s => by simp [upperHalf]
  -- the pieces
  set P : Fin (k + 1) → Set ℝ := fun i =>
    {s | ∀ j : Fin k, if j.castSucc < i then t j < s else s < t j}
  have hP (i : Fin (k + 1)) : IsPreconnected (P i) :=
    OrdConnected.isPreconnected ⟨fun x hx y hy z hz j => by
      have h1 := hx j
      have h2 := hy j
      split_ifs at h1 h2 ⊢
      exacts [h1.trans_le hz.1, hz.2.trans_lt h2]⟩
  have hstart (j : Fin k) : P j.succ ∈ 𝓝[>] t j := by
    refine eventually_all.2 fun j' => ?_
    split_ifs with h1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ht.monotone (Fin.castSucc_lt_succ_iff.1 h1)).trans_lt hs
    · exact nhdsWithin_le_nhds (Iio_mem_nhds (ht (not_le.1 fun h2 => h1
        (Fin.castSucc_lt_succ_iff.2 h2))))
  have hend (j : Fin k) : P j.castSucc ∈ 𝓝[<] t j := by
    refine eventually_all.2 fun j' => ?_
    split_ifs with h1
    · exact nhdsWithin_le_nhds (Ioi_mem_nhds (ht (Fin.castSucc_lt_castSucc_iff.1 h1)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs.trans_le (ht.monotone (not_lt.1 fun h2 => h1 (Fin.castSucc_lt_castSucc_iff.2 h2)))
  have hbot : P 0 ∈ (atBot : Filter ℝ) := eventually_all.2 fun j => by
    simpa using eventually_lt_atBot (t j)
  have htop : P (Fin.last k) ∈ (atTop : Filter ℝ) := eventually_all.2 fun j => by
    simpa [Fin.castSucc_lt_last] using eventually_gt_atTop (t j)
  -- the curve does not meet the point
  have h0 (s : ℝ) : f s - p ≠ 0 := by
    intro h1
    rw [sub_eq_zero] at h1
    have h2 (j : Fin k) : t j ≠ s := fun h2 => ht0 j (by rw [h2, h1])
    obtain ⟨i, hi⟩ : ∃ i, s ∈ P i := by
      by_cases h3 : ∃ j, s < t j
      · obtain ⟨j, hj, hmin⟩ := WellFounded.has_min wellFounded_lt {j | s < t j} h3
        refine ⟨j.castSucc, fun j' => ?_⟩
        split_ifs with h4
        · exact lt_of_le_of_ne (not_lt.1 fun h5 => hmin j' h5 h4) (h2 j')
        · exact lt_of_lt_of_le hj (ht.monotone (not_lt.1 h4))
      · refine ⟨Fin.last k, fun j => ?_⟩
        rw [if_pos (Fin.castSucc_lt_last j)]
        exact lt_of_le_of_ne (not_lt.1 fun h4 => h3 ⟨j, h4⟩) (h2 j)
    have h4 := h i s hi (by rw [h1])
    rw [h1] at h4
    split_ifs at h4 <;> exact lt_irrefl _ h4
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuousOn_log_of_starConvex (starConvex_univ (0 : ℝ))
    (mem_univ _) (hc.sub continuous_const).continuousOn fun s _ => h0 s
  -- the logarithm on a piece
  have hδ (i : Fin (k + 1)) : ∃ δ : ℂ, ∀ s ∈ P i, ℓ s = L (below i) (f s) + δ := by
    rcases (P i).eq_empty_or_nonempty with h1 | ⟨s₀, hs₀⟩
    · exact ⟨0, fun s hs => absurd hs (h1 ▸ notMem_empty s)⟩
    refine ⟨ℓ s₀ - L (below i) (f s₀), fun s hs => ?_⟩
    have h1 := Complex.log_sub_log_eq_of_isPreconnected (hP i) (hℓ.mono (subset_univ _))
      (ℓ₂ := fun s => L (below i) (f s)) (fun s hs => ((hL _ _ (h i s hs)).1.comp
        (f := fun s : ℝ => f s) hc.continuousAt).continuousWithinAt) (fun s hs =>
          (hexp s (mem_univ s)).trans (hL _ _ (h i s hs)).2.symm) hs₀ hs
    linear_combination h1
  choose δ hδ using hδ
  -- the values at the ends of the pieces
  have hlim {F : Filter ℝ} (hF : F ≤ cocompact ℝ) (i : Fin (k + 1)) (hi : P i ∈ F) :
      Tendsto ℓ F (𝓝 (L (below i) l + δ i)) := by
    have h1 : Tendsto (fun s : ℝ => f s) F (𝓝 l) := hl.comp (tendsto_inf.2
      ⟨Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left hF,
        tendsto_principal.2 (.of_forall fun s => by simp [upperHalf])⟩)
    refine (((hL (below i) l fun h => absurd h hl0).1.tendsto.comp h1).add_const (δ i)).congr' ?_
    filter_upwards [hi] with s hs
    exact (hδ i s hs).symm
  have hcut {F : Filter ℝ} [F.NeBot] {j : Fin k} (hF : F ≤ 𝓝 (t j)) (i : Fin (k + 1))
      (hi : P i ∈ F) : ℓ (t j) = L (below i) (f (t j)) + δ i := by
    refine tendsto_nhds_unique (((continuousOn_univ.1 hℓ).tendsto (t j)).mono_left hF)
      ((((hL (below i) (f (t j)) fun h => absurd h (ht0 j)).1.tendsto.comp
        ((hc.tendsto (t j)).mono_left hF)).add_const (δ i)).congr' ?_)
    filter_upwards [hi] with s hs
    exact (hδ i s hs).symm
  set a := L (below 0) l + δ 0
  set b := L (below (Fin.last k)) l + δ (Fin.last k)
  have ha (i : Fin (k + 1)) : Fin.cons (α := fun _ => ℂ) a (fun j => ℓ (t j)) i =
      L (below i) (Fin.cons (α := fun _ => ℂ) l (fun j => f (t j)) i) + δ i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact hcut nhdsWithin_le_nhds _ (hstart j)
  have hb (i : Fin (k + 1)) : Fin.snoc (α := fun _ => ℂ) (fun j => ℓ (t j)) b i =
      L (below i) (Fin.snoc (α := fun _ => ℂ) (fun j => f (t j)) l i) + δ i := by
    cases i using Fin.lastCases with
    | last => simp [b]
    | cast j => simpa using hcut nhdsWithin_le_nhds _ (hend j)
  have hψ (s : ℝ) : f s - p = ‖f s - p‖ * Complex.exp ((ℓ s).im * Complex.I) := by
    have h1 : Complex.exp (ℓ s) = f s - p := hexp s (mem_univ s)
    rw [← h1, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  obtain ⟨N, hN, -⟩ := exists_nat_argument_change (f := fun z => f z - p) (ψ := fun s => (ℓ s).im)
    (hf.sub continuousOn_const) (hd.sub_const p) (hl.sub_const p)
    (fun h => hl0 (by rw [sub_eq_zero.1 h])) h0
    (Complex.continuous_im.comp (continuousOn_univ.1 hℓ)) hψ
    ((Complex.continuous_im.tendsto a).comp (hlim atBot_le_cocompact 0 hbot))
    ((Complex.continuous_im.tendsto b).comp (hlim atTop_le_cocompact _ htop))
  -- the sum over the pieces
  have hsum (x x' : ℂ) (y : Fin k → ℂ) : ∑ i, (Fin.snoc (α := fun _ => ℂ) y x i -
      Fin.cons (α := fun _ => ℂ) x' y i) = x - x' := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp
    ring
  have h1 (s : Bool) (x : ℂ) (hx : x.re ≠ p.re) : L s x = L false x -
      2 * π * Complex.I * if s then (if x.re < p.re then 1 else 0) else 0 := by
    cases s
    · simp
    · simpa using hL' x hx
  have h2 (i : Fin (k + 1)) : L (below i) (Fin.cons (α := fun _ => ℂ) l (fun j => f (t j)) i) =
      Fin.cons (α := fun _ => ℂ) (L false l) (fun j => L false (f (t j))) i - 2 * π * Complex.I *
        if below i then (if (Fin.cons (α := fun _ => ℂ) l (fun j => f (t j)) i).re < p.re
          then 1 else 0) else 0 := by
    cases i using Fin.cases with
    | zero => exact h1 _ _ hl0
    | succ j => exact h1 _ _ (ht0 j)
  have h3 (i : Fin (k + 1)) : L (below i) (Fin.snoc (α := fun _ => ℂ) (fun j => f (t j)) l i) =
      Fin.snoc (α := fun _ => ℂ) (fun j => L false (f (t j))) (L false l) i - 2 * π * Complex.I *
        if below i then (if (Fin.snoc (α := fun _ => ℂ) (fun j => f (t j)) l i).re < p.re
          then 1 else 0) else 0 := by
    cases i using Fin.lastCases with
    | last => simpa using h1 _ _ hl0
    | cast j => simpa using h1 _ _ (ht0 j)
  set S := ∑ i : Fin (k + 1), if below i then
      ((if (Fin.cons (α := fun _ => ℂ) l (fun j => f (t j)) i).re < p.re then 1 else 0) -
        if (Fin.snoc (α := fun _ => ℂ) (fun j => f (t j)) l i).re < p.re then 1 else 0 : ℤ)
      else 0 with hS
  have h4 : b - a = 2 * π * Complex.I * S := by
    rw [← hsum b a fun j => ℓ (t j), ← sub_eq_zero]
    have h5 := hsum (L false l) (L false l) fun j => L false (f (t j))
    rw [sub_self] at h5
    rw [← h5, hS, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, hb, h2, h3]
    split_ifs <;> push_cast <;> ring
  have h5 : S = N := by
    have h6 := congrArg Complex.im h4
    rw [Complex.sub_im, hN, show (2 * π * Complex.I * S : ℂ).im = 2 * π * S by simp] at h6
    exact_mod_cast (mul_left_cancel₀ two_pi_pos.ne' h6).symm
  rw [h5]
  exact Int.natCast_nonneg N

/-- A function without zeros on the closed half plane has a logarithm with a limit at infinity. -/
theorem exists_log_tendsto {F : ℂ → ℂ} {b : ℂ} (hF : ContinuousOn F upperHalf)
    (h0 : ∀ z ∈ upperHalf, F z ≠ 0)
    (hl : Tendsto F (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Complex.exp b))) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ upperHalf ∧ (∀ z ∈ upperHalf, Complex.exp (ℓ z) = F z) ∧
      Tendsto ℓ (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 b) := by
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuousOn_log_of_starConvex
    (((convex_Ici (0 : ℝ)).linear_preimage Complex.imLm).starConvex (x := 0) (by simp))
    (by simp) hF h0
  -- far out the function is near its limit
  have h1 : Tendsto (fun z => F z * Complex.exp (-b)) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 1) := by
    simpa [← Complex.exp_add] using hl.mul_const (Complex.exp (-b))
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact (mem_inf_principal.1
    (h1 (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))) 0
  set r := max R 0
  set S : Set ℂ := {z | 0 ≤ z.im ∧ r < ‖z‖}
  have hS : S ∈ cocompact ℂ ⊓ 𝓟 upperHalf := by
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left ((tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop r)] with z h2 h3
    exact ⟨h2, h3⟩
  have hSF (z : ℂ) (hz : z ∈ S) : F z * Complex.exp (-b) ∈ Complex.slitPlane :=
    hR (by simpa using (le_max_left R 0).trans_lt hz.2) hz.1
  have hSc : IsPreconnected S := by
    have h2 : S = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
        (Ioi r ×ˢ Icc 0 π) := by
      ext z
      constructor
      · exact fun h => ⟨(‖z‖, z.arg), ⟨h.2, Complex.arg_nonneg_iff.2 h.1, Complex.arg_le_pi z⟩,
          Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨⟨ρ, φ⟩, ⟨h3, h4⟩, rfl⟩
        have h5 : 0 < ρ := (le_max_right R 0).trans_lt h3
        refine ⟨?_, ?_⟩
        · simpa [Complex.exp_ofReal_mul_I_im] using mul_nonneg h5.le (sin_nonneg_of_mem_Icc h4)
        · simpa [abs_of_pos h5] using h3
    rw [h2]
    exact (isPreconnected_Ioi.prod isPreconnected_Icc).image _ (by fun_prop)
  have hz₀ : ((r + 1 : ℝ) : ℂ) ∈ S := by
    refine ⟨(Complex.ofReal_im _).ge, ?_⟩
    rw [Complex.norm_real, norm_of_nonneg (by positivity)]
    exact lt_add_one r
  have hexp' (z : ℂ) (hz : z ∈ S) :
      Complex.exp (ℓ z) = Complex.exp (b + Complex.log (F z * Complex.exp (-b))) := by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hSF z hz)), hexp z hz.1,
      mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  set d := ℓ (r + 1 : ℝ) - (b + Complex.log (F (r + 1 : ℝ) * Complex.exp (-b))) with hd
  have hℓd (z : ℂ) (hz : z ∈ S) : ℓ z - d = b + Complex.log (F z * Complex.exp (-b)) := by
    have h2 := Complex.log_sub_log_eq_of_isPreconnected hSc (hℓ.mono fun z hz => hz.1)
      (ℓ₂ := fun z => b + Complex.log (F z * Complex.exp (-b)))
      (continuousOn_const.add (((hF.mono fun z hz => hz.1).mul continuousOn_const).clog hSF))
      hexp' hz₀ hz
    linear_combination h2
  refine ⟨fun z => ℓ z - d, hℓ.sub continuousOn_const, fun z hz => ?_, ?_⟩
  · rw [Complex.exp_sub, hd, Complex.exp_sub, hexp' _ hz₀, div_self (Complex.exp_ne_zero _),
      div_one, hexp z hz]
  · have h2 := ((h1.clog Complex.one_mem_slitPlane).const_add b)
    rw [Complex.log_one, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hS] with z hz
    exact (hℓd z hz).symm

/-- A function that does not take the values `1` and `-1` is the sine of a function, with any
admissible value at infinity. -/
theorem exists_sin_eq {Z : ℂ → ℂ} {a : ℂ} (hZ : ContinuousOn Z upperHalf)
    (hd : DifferentiableOn ℂ Z {z | 0 < z.im})
    (hl : Tendsto Z (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Complex.sin a)))
    (h : ∀ z ∈ upperHalf, Z z ^ 2 ≠ 1) (ha : Complex.sin a ^ 2 ≠ 1) :
    ∃ θ : ℂ → ℂ, ContinuousOn θ upperHalf ∧ DifferentiableOn ℂ θ {z | 0 < z.im} ∧
      Tendsto θ (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 a) ∧ ∀ z ∈ upperHalf, Complex.sin (θ z) = Z z := by
  have hcos : Complex.cos a ≠ 0 := fun h1 => ha (by
    linear_combination Complex.sin_sq_add_cos_sq a - Complex.cos a * h1)
  -- the cosine
  obtain ⟨ℓ, hℓ, hexp, hlim⟩ := exists_log_tendsto (F := fun z => 1 - Z z ^ 2)
    (b := 2 * Complex.log (Complex.cos a)) (continuousOn_const.sub (hZ.pow 2))
    (fun z hz h1 => h z hz (sub_eq_zero.1 h1).symm) (by
      have h1 := (hl.pow 2).const_sub 1
      rwa [two_mul, Complex.exp_add, Complex.exp_log hcos, ← pow_two,
        ← sub_eq_iff_eq_add'.2 (Complex.sin_sq_add_cos_sq a).symm])
  set C : ℂ → ℂ := fun z => Complex.exp (ℓ z / 2)
  have hC : ContinuousOn C upperHalf := (hℓ.div_const 2).cexp
  have hCZ (z : ℂ) (hz : z ∈ upperHalf) : C z ^ 2 + Z z ^ 2 = 1 := by
    have h1 : C z ^ 2 = Complex.exp (ℓ z) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1, hexp z hz, sub_add_cancel]
  have hClim : Tendsto C (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Complex.cos a)) := by
    have h1 := (hlim.div_const 2).cexp
    rwa [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log hcos] at h1
  have hw (z : ℂ) (hz : z ∈ upperHalf) : (C z + Complex.I * Z z) * (C z - Complex.I * Z z) = 1 := by
    linear_combination hCZ z hz - Z z ^ 2 * Complex.I_sq
  obtain ⟨φ, hφ, hexp', hlim'⟩ := exists_log_tendsto (F := fun z => C z + Complex.I * Z z)
    (b := a * Complex.I) (hC.add (continuousOn_const.mul hZ))
    (fun z hz h1 => one_ne_zero (α := ℂ) (by rw [← hw z hz, h1, zero_mul])) (by
      rw [Complex.exp_mul_I, mul_comm (Complex.sin a)]
      exact hClim.add (hl.const_mul _))
  have hsin (z : ℂ) (hz : z ∈ upperHalf) : Complex.sin (-Complex.I * φ z) = Z z := by
    have h1 : Complex.exp (-φ z) = C z - Complex.I * Z z := by
      rw [Complex.exp_neg, hexp' z hz, inv_eq_of_mul_eq_one_right (hw z hz)]
    have h2 : -Complex.I * φ z * Complex.I = φ z := by linear_combination -φ z * Complex.I_sq
    rw [Complex.sin, neg_mul, h2, h1, hexp' z hz]
    linear_combination -Z z * Complex.I_sq
  have hθ : ContinuousOn (fun z => -Complex.I * φ z) upperHalf := continuousOn_const.mul hφ
  refine ⟨fun z => -Complex.I * φ z, hθ, fun z (hz : 0 < z.im) => ?_, ?_, hsin⟩
  · have hU := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    have hz' : upperHalf ∈ 𝓝 z := mem_of_superset hU fun w (hw : 0 < w.im) => hw.le
    have h0 : Complex.cos (-Complex.I * φ z) ≠ 0 := fun h0 => h z hz.le (by
      rw [← hsin z hz.le, Complex.sin_sq, h0, zero_pow two_ne_zero, sub_zero])
    obtain ⟨G, hG, hG'⟩ : ∃ G : ℂ → ℂ, DifferentiableAt ℂ G (Complex.sin (-Complex.I * φ z)) ∧
        ∀ᶠ x in 𝓝 (-Complex.I * φ z), G (Complex.sin x) = x :=
      have h1 := Complex.hasStrictDerivAt_sin (-Complex.I * φ z)
      ⟨_, (h1.to_localInverse h0).hasDerivAt.differentiableAt, h1.eventually_left_inverse h0⟩
    rw [hsin z hz.le] at hG
    refine ((hG.comp z (hd.differentiableAt hU)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hθ.continuousAt hz').eventually hG', hz'] with w hw hw'
    exact hw.symm.trans (congrArg G (hsin w hw'))
  · have h1 := hlim'.const_mul (-Complex.I)
    rwa [show -Complex.I * (a * Complex.I) = a by linear_combination -a * Complex.I_sq] at h1

end KnotContact
