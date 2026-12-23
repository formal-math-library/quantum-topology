/-
The sign of planted problems does not depend on places and scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Filled
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus

/-!
# Paths of planted problems

When the places, the scales and the cut-off radii of the pieces of a planted problem move smoothly,
the sign does not change, if all these problems are framed.

## Main results

* `KnotContact.DiscProblem.IsPlanting.segment`: between two plantings there are plantings.
* `KnotContact.DiscProblem.HasSign.of_planted_path`: the sign is constant.

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator} {n : ℕ}
  {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem}

/-- **Segments** of plantings. -/
theorem IsPlanting.segment {y y' lam lam' ρ ρ' κ κ' : Fin P.arity → ℝ} {r r' L c a : ℝ}
    (h : P.IsPlanting C Z y lam ρ κ r L c) (h' : P.IsPlanting C Z y' lam' ρ' κ' r' L c)
    (ha : a ∈ Icc (0 : ℝ) 1) : P.IsPlanting C Z (fun i => (1 - a) * y i + a * y' i)
      (fun i => (1 - a) * lam i + a * lam' i) (fun i => (1 - a) * ρ i + a * ρ' i)
      (fun i => (1 - a) * κ i + a * κ' i) ((1 - a) * r + a * r') L c := by
  have h0 := ha.1
  have h1 := sub_nonneg.2 ha.2
  have hpos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < (1 - a) * u + a * v := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hu.le) (mul_pos h0 hv)
  refine ⟨fun i => hpos (h.pos i) (h'.pos i), fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    hpos h.end_pos h'.end_pos, ?_, fun i => ?_⟩
  · nlinarith [h.le i, h'.le i]
  · have h2 := _root_.abs_le.1 (h.abs_le i)
    have h3 := _root_.abs_le.1 (h'.abs_le i)
    exact _root_.abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · nlinarith [h.le_cutOff i, h'.le_cutOff i]
  · nlinarith [h.cutOff_le i, h'.cutOff_le i]
  · nlinarith [h.end_le, h'.end_le]
  · refine ((h.isClose i).union (h'.isClose i)).mono (fun z hz => ?_) le_rfl
    by_contra hz'
    rw [mem_union, not_or] at hz'
    have h2 : 2 * lam i * ‖z‖ < Real.exp (-L) * ρ i := lt_of_not_ge hz'.1
    have h3 : 2 * lam' i * ‖z‖ < Real.exp (-L) * ρ' i := lt_of_not_ge hz'.2
    have h4 : Real.exp (-L) * ((1 - a) * ρ i + a * ρ' i) ≤
      2 * ((1 - a) * lam i + a * lam' i) * ‖z‖ := hz
    have h5 := hpos (sub_pos.2 h2) (sub_pos.2 h3)
    linarith

section Family

variable {y lam κ : ℝ → Fin P.arity → ℝ} {r : ℝ → ℝ}

/-- The coordinate of a piece. -/
private theorem contDiff_coord {y lam : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ t, 0 < lam t) : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.2 - y x.1) / (lam x.1 : ℂ) := by
  have h (x : ℝ × ℂ) : (x.2 - y x.1) / (lam x.1 : ℂ) = (lam x.1)⁻¹ • (x.2 - y x.1) := by
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul]
  simp only [h]
  exact ((hlam.comp contDiff_fst).inv fun x => (hpos x.1).ne').smul
    (contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp (hy.comp contDiff_fst)))

private theorem coord_mem {z : ℂ} (hz : z ∈ upperHalf) (y : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (z - y) / lam ∈ upperHalf := by
  rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact div_nonneg hz hlam.le

/-- The boundary conditions of planted problems are smooth in the time. -/
private theorem contDiff_frame (hy : ∀ i, ContDiff ℝ ∞ fun t => y t i)
    (hlam : ∀ i, ContDiff ℝ ∞ fun t => lam t i) (hκ : ∀ i, ContDiff ℝ ∞ fun t => κ t i)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ t i, 0 < lam t i) (hap : ∀ t, IsApart P.puncture (κ t) (r t))
    (hP : ContDiffOn ℝ ∞ P.frame {s | ∀ i, s ≠ P.puncture i}) (htop : ContDiff ℝ ∞ top.frame)
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i).frame) : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (P.planted top Q Z (y x.1) (lam x.1) (κ x.1) (r x.1)).frame x.2 := by
  have h := contDiffOn_patched (S := univ) (x := P.puncture) (f := P.frame) (g := top.frame)
    (F := fun i t s => (Z i).frame ((s - y t i) / lam t i)) (κ := fun i t => κ t i)
    (hP.mono fun s hs i h => hs.2 ⟨i, h.symm⟩) htop.contDiffOn (fun i => ?_) hκ hr hap
  · rw [univ_prod_univ, contDiffOn_univ] at h
    exact h
  · exact ((hZ i).comp ((contDiff_snd.sub ((hy i).comp contDiff_fst)).div
      ((hlam i).comp contDiff_fst) fun x => (hpos x.1 i).ne')).contDiffOn

/-- The terms of order zero of planted problems are smooth in the time. -/
private theorem contDiffOn_potential (hy : ∀ i, ContDiff ℝ ∞ fun t => y t i)
    (hlam : ∀ i, ContDiff ℝ ∞ fun t => lam t i) (hκ : ∀ i, ContDiff ℝ ∞ fun t => κ t i)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ t i, 0 < lam t i) (hap : ∀ t, IsApart P.puncture (κ t) (r t))
    (hP : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture))
    (htop : ContDiffOn ℝ ∞ top.potential upperHalf)
    (hZ : ∀ i, ContDiffOn ℝ ∞ (Z i).potential upperHalf) : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ =>
      (P.planted top Q Z (y x.1) (lam x.1) (κ x.1) (r x.1)).potential x.2) (univ ×ˢ upperHalf) := by
  refine contDiffOn_patched (S := upperHalf) (x := fun i => (P.puncture i : ℂ)) (f := P.potential)
    (g := top.potential) (F := fun i t z => (lam t i)⁻¹ • (Z i).potential ((z - y t i) / lam t i))
    (κ := fun i t => κ t i) (hP.mono fun z hz => ⟨hz.1, fun i h => hz.2 ⟨i, h.symm⟩⟩) htop
    (fun i => ?_) hκ hr fun t => (hap t).ofReal
  exact (((hlam i).comp contDiff_fst).inv fun x => (hpos x.1 i).ne').contDiffOn.smul
    ((hZ i).comp (contDiff_coord (hy i) (hlam i) fun t => hpos t i).contDiffOn
      fun x hx => coord_mem hx.2 _ (hpos x.1 i))

/-- The images of the added unknowns of planted problems are continuous in the time. -/
private theorem continuousOn_image (hy : ∀ i, ContDiff ℝ ∞ fun t => y t i)
    (hlam : ∀ i, ContDiff ℝ ∞ fun t => lam t i) (hpos : ∀ t i, 0 < lam t i)
    (hP : ∀ j, ContinuousOn (P.image j) upperHalf)
    (hZ : ∀ i j, ContinuousOn ((Z i).image j) upperHalf)
    (j : Fin (P.unknowns + ∑ i, (Z i).unknowns)) : ContinuousOn (fun x : ℝ × ℂ =>
      (P.planted top Q Z (y x.1) (lam x.1) (κ x.1) (r x.1)).image j x.2) (univ ×ˢ upperHalf) := by
  dsimp only [planted]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]
    exact (hP j).comp continuousOn_snd fun _ h => h.2
  · simp only [Fin.append_right]
    exact (((hlam _).continuous.comp continuous_fst).inv₀
      fun x => (hpos x.1 _).ne').continuousOn.smul ((hZ _ _).comp
        (contDiff_coord (hy _) (hlam _) fun t => hpos t _).continuous.continuousOn
          fun x hx => coord_mem hx.2 _ (hpos x.1 _))

/-- The equations of planted problems are continuous in the time. -/
private theorem isContinuousForm (hy : ∀ i, ContDiff ℝ ∞ fun t => y t i)
    (hlam : ∀ i, ContDiff ℝ ∞ fun t => lam t i) (hpos : ∀ t i, 0 < lam t i)
    (hQ : ∀ i, Q i ∈ discForms P.puncture)
    (hZ : ∀ i k, (Z i).form k ∈ discForms (Fin.elim0 : Fin 0 → ℝ))
    (j : Fin (n + ∑ i, (Z i).equations)) :
    IsContinuousForm fun t => (P.planted top Q Z (y t) (lam t) (κ t) (r t)).form j := by
  dsimp only [planted]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]
    refine isContinuousForm_const (Submodule.span_mono ?_ (hQ j))
    rintro q ⟨z, hz, ℓ, rfl⟩
    exact ⟨z, ⟨hz.1, fun i => i.elim0⟩, ℓ, rfl⟩
  · simp only [Fin.append_right]
    generalize finSigmaFinEquiv.symm j = x
    obtain ⟨N, z, l, hz, hq⟩ := mem_discForms_iff.1 (hZ x.1 x.2)
    refine ⟨N, fun k t => y t x.1 + lam t x.1 * z k, fun k _ => l k, fun k =>
      ⟨(Complex.continuous_ofReal.comp (hy _).continuous).add
        ((Complex.continuous_ofReal.comp (hlam _).continuous).mul continuous_const),
        continuous_const, fun t => ?_⟩, fun t ξ => hq _⟩
    simpa [upperHalf] using mul_nonneg (hpos t x.1).le (hz k)

/-- The images of the added unknowns vanish far out, for all plantings with given bounds. -/
private theorem exists_image_far (hends : P.HasEnds top C) {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (hZ : ∀ i, ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → (Z i).image j z = 0) :
    ∃ R : ℝ, ∀ {y lam ρ κ : Fin P.arity → ℝ} {r : ℝ}, P.IsPlanting C Z y lam ρ κ r L c →
      ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → (P.planted top Q Z y lam κ r).image j z = 0 := by
  obtain ⟨η, hη, h0⟩ := hends.image_eq_zero
  choose R hR using hZ
  have hsum (i) : c ^ 2 * |R i| + (|P.puncture i| + c ^ 2) ≤
      ∑ i, (c ^ 2 * |R i| + (|P.puncture i| + c ^ 2)) :=
    Finset.single_le_sum (f := fun i => c ^ 2 * |R i| + (|P.puncture i| + c ^ 2))
      (fun i _ => by positivity) (Finset.mem_univ i)
  refine ⟨max η⁻¹ (∑ i, (c ^ 2 * |R i| + (|P.puncture i| + c ^ 2))),
    fun {y lam ρ κ r} hpl j z hz hzR => ?_⟩
  dsimp only [planted] at j ⊢
  revert j
  refine Fin.addCases (fun j => ?_) fun j => ?_
  · rw [Fin.append_left]
    exact h0 j z (.inl ((inv_le_iff_one_le_mul₀' hη).1 ((le_max_left _ _).trans hzR)))
  · rw [Fin.append_right]
    generalize finSigmaFinEquiv.symm j = x
    obtain ⟨i, k⟩ := x
    have h1 := hpl.pos i
    have h2 : 0 < ρ i := pos_of_mul_pos_right (h1.trans_le (hpl.le i)) hc.le
    have h3 : c * ρ i ≤ c ^ 2 := by
      have : ρ i ≤ Real.exp L * ρ i := le_mul_of_one_le_left h2.le (Real.one_le_exp hL)
      nlinarith [hpl.le_cutOff i, hpl.cutOff_le i]
    dsimp only
    rw [hR i k _ (coord_mem hz _ h1) ?_, smul_zero]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le, le_div_iff₀ h1]
    have h4 := norm_sub_norm_le z (y i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 : |y i| ≤ |P.puncture i| + c ^ 2 := by
      have := abs_sub_abs_le_abs_sub (y i) (P.puncture i)
      linarith [hpl.abs_le i]
    have h6 : R i * lam i ≤ c ^ 2 * |R i| := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) h1.le).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hpl.le i).trans h3) (abs_nonneg _)
    linarith [hsum i, (le_max_right _ _).trans hzR]

end Family

/-- **Moving pieces** do not change the sign. -/
theorem HasSign.of_planted_path {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : Fin P.arity → Vec} {σ : ℤˣ} {X : Finset ℂ} {A η L c b : ℝ} (hP : P.HasIndex k)
    (𝓡 : EndRealisation top P.radial W E) (htop : top.IsFramed P.radial)
    (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q) (hX : P.IsMarkedBy X)
    (hA : IsTameFrame X A P.frame) (hη : 4 * A * η < 1) (hL : 0 ≤ L)
    (hZ : ∀ i, (Z i).IsComparable (C i) (v i)) (hc : IsApart P.puncture (fun _ => c) c)
    (hstar : ∀ {y lam ρ κ : Fin P.arity → ℝ} {r : ℝ}, P.IsPlanting C Z y lam ρ κ r L c →
      P.IsStar X Q Z y lam ρ L η (P.planted top Q Z y lam κ r) (blockOrder _ _) (blockOrder _ _))
    (hframed : ∀ (y lam ρ : Fin P.arity → ℝ) (R : EndProblem) (eU) (eQ), R.IsOver top →
      (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        P.IsStar X Q Z y lam ρ L η R eU eQ → R.IsFramed P.radial)
    {y lam ρ κ : ℝ → Fin P.arity → ℝ} {r : ℝ → ℝ} (hy : ∀ i, ContDiff ℝ ∞ fun t => y t i)
    (hlam : ∀ i, ContDiff ℝ ∞ fun t => lam t i) (hκ : ∀ i, ContDiff ℝ ∞ fun t => κ t i)
    (hr : ContDiff ℝ ∞ r) (hb : 0 < b) (hbr : ∀ t, b ≤ r t)
    (hpl : ∀ t, P.IsPlanting C Z (y t) (lam t) (ρ t) (κ t) (r t) L c)
    (h : (P.planted top Q Z (y 0) (lam 0) (κ 0) (r 0)).HasSign top P.radial σ) :
    (P.planted top Q Z (y 1) (lam 1) (κ 1) (r 1)).HasSign top P.radial σ := by
  obtain ⟨-, hPi, Φ, T, m, hΦ, -, -⟩ := id hP
  have hap (t) := (hpl t).isApart hc
  have hreal (t) := (hstar (hpl t)).totallyReal hX hA hη hL fun i => (hZ i).isOver.totallyReal
  have hpos (t) := (hpl t).pos
  have hc0 : 0 < c := (hpl 0).end_pos.trans_le (hpl 0).end_le
  obtain ⟨R, hR⟩ := exists_image_far (Q := Q) (top := top) hends hL hc0 fun i => (hZ i).image_far
  have hbt {t u : ℝ} (hu : max b⁻¹ R ≤ u) : 1 ≤ u * r t := by
    have h1 : b⁻¹ ≤ u := (le_max_left _ _).trans hu
    calc 1 = b⁻¹ * b := (inv_mul_cancel₀ hb.ne').symm
      _ ≤ u * r t := mul_le_mul h1 (hbr t) hb.le ((inv_pos.2 hb).le.trans h1)
  have hframe (t s : ℝ) (hs : 1 ≤ |s| * r t) :
      (P.planted top Q Z (y t) (lam t) (κ t) (r t)).frame s = top.frame s :=
    (hap t).patched_eq_top (f := P.frame) (g := top.frame)
      (F := fun i s => (Z i).frame ((s - y t i) / lam t i)) hs
  have hpot (t : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖ * r t) :
      (P.planted top Q Z (y t) (lam t) (κ t) (r t)).potential z = top.potential z :=
    (hap t).ofReal.patched_eq_top (f := P.potential) (g := top.potential)
      (F := fun i z => (lam t i)⁻¹ • (Z i).potential ((z - y t i) / lam t i)) hz
  refine EndProblem.HasSign.of_family 𝓡 htop (σ := σ)
    (F := fun t => (P.planted top Q Z (y t) (lam t) (κ t) (r t)).frame)
    (B := fun t => (P.planted top Q Z (y t) (lam t) (κ t) (r t)).potential)
    (ψ := fun t => (P.planted top Q Z (y t) (lam t) (κ t) (r t)).image)
    (q := fun t => (P.planted top Q Z (y t) (lam t) (κ t) (r t)).form) (ρ := max b⁻¹ R)
    (contDiff_frame hy hlam hκ hr hpos hap hends.contDiffOn_frame htop.1
      fun i => (hZ i).isOver.contDiff_frame)
    (contDiffOn_potential hy hlam hκ hr hpos hap hΦ.contDiffOn_potential htop.2.2.1
      fun i => (hZ i).isOver.contDiffOn_potential)
    (continuousOn_image hy hlam hpos (fun j => ?_) fun i j => ?_)
    (fun t j z hz hzR => hR (hpl t) j z hz ((le_max_right _ _).trans hzR))
    (isContinuousForm hy hlam hpos hQ.2.1 fun i => (hZ i).isFramed.2.1)
    (fun t => ⟨fun s hs => hframe t s (hbt hs), fun z _ hs => hpot t z (hbt hs)⟩) hreal
    (fun t _ => ?_) h
  · exact (puncturedHalf_elim0 ▸ (hends.image_mem (hPi j)).2.1).continuousOn
  · exact (puncturedHalf_elim0 ▸ ((hZ i).isFramed.1 j).2.1).continuousOn
  · refine hframed (y t) (lam t) (ρ t) _ _ _ (hends.isOver_planted hΦ.contDiffOn_potential ?_
      (fun i => (hZ i).isOver) (hpos t) (hap t) (hpl t).end_pos (hreal t))
      (hends.image_planted_mem hPi (hpos t) fun i => (hZ i).isFramed.1) (hstar (hpl t))
    exact ⟨htop.1, htop.2.1, htop.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩

end KnotContact.DiscProblem

end
