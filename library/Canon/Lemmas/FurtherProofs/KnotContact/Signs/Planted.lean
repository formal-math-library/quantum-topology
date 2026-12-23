/-
Problems with one end put in at any places and scales near the punctures of a problem.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BlockOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PatchedBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlantedPiece
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus

/-!
# Planted problems

Problems with one end are put in near the punctures of a problem, at any places, scales and cut-off
radii.  The problem that is filled at the scale `ε` is of this kind.  When the radii are small and
the pieces are much smaller, the result is a star.

## Main definitions

* `KnotContact.DiscProblem.planted P top Q Z y lam κ r`

## Main results

* `KnotContact.DiscProblem.HasEnds.exists_isStar_planted`: planted problems are stars.

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale scale_le)

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
  {Z : Fin P.arity → EndProblem} {y lam κ ρ : Fin P.arity → ℝ} {r : ℝ}

variable (P top Q Z y lam κ r) in
/-- The problem `P` with the problems `Z i`, in the coordinates `(z - y i) / lam i`, in its place up
to the distance `κ i` from its punctures, and with `top` in its place beyond the distance `r⁻¹` from
zero. -/
def planted : EndProblem where
  frame := patched P.frame P.puncture (fun i s => (Z i).frame ((s - y i) / lam i)) top.frame κ r
  potential := patched P.potential (fun i => (P.puncture i : ℂ))
    (fun i z => (lam i)⁻¹ • (Z i).potential ((z - y i) / lam i)) top.potential κ r
  unknowns := P.unknowns + ∑ i, (Z i).unknowns
  image := Fin.append P.image fun j z => let x := finSigmaFinEquiv.symm j
    (lam x.1)⁻¹ • (Z x.1).image x.2 ((z - y x.1) / lam x.1)
  equations := n + ∑ i, (Z i).equations
  form := Fin.append Q fun j ξ => let x := finSigmaFinEquiv.symm j
    (Z x.1).form x.2 fun ζ => ξ (y x.1 + lam x.1 * ζ)

theorem filled_eq_planted (ε : ℝ) : P.filled top Q Z ε =
    P.planted top Q Z P.puncture (fun _ => ε ^ 2) (fun _ => ε) ε := by
  have h (i) (z : ℂ) : insertedCoord (P.puncture i) ε z = (z - P.puncture i) / (ε ^ 2 : ℝ) := by
    rw [insertedCoord, div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul]
  have h' (i) (z : ℂ) : insertedPoint (P.puncture i) ε z = P.puncture i + (ε ^ 2 : ℝ) * z := by
    rw [insertedPoint, Complex.real_smul]
  have h'' (i) (s : ℝ) : (insertedCoord (P.puncture i) ε s).re = (s - P.puncture i) / ε ^ 2 := by
    rw [insertedCoord_ofReal_re, inv_mul_eq_div]
  simp only [filled, planted, h, h']
  congr 1
  · exact congrArg (fun F => patched P.frame P.puncture F top.frame (fun _ => ε) ε)
      (funext₂ fun i s => congrArg (Z i).frame (h'' i s))
  · exact congrArg (fun F => patched P.potential (fun i => (P.puncture i : ℂ)) F top.potential
      (fun _ => ε) ε) (funext₂ fun i z => congrArg (fun w => (ε ^ 2)⁻¹ • (Z i).potential w) (h i z))

variable (P) in
/-- The pieces are much smaller than the radii `ρ i`, which are at most the cut-off radii,
everything is small, and from the radii `ρ i` on the pieces are near their ends. -/
structure IsPlanting (C : Fin P.arity → EndOperator) (Z : Fin P.arity → EndProblem)
    (y lam ρ κ : Fin P.arity → ℝ) (r L c : ℝ) : Prop where
  pos : ∀ i, 0 < lam i
  le : ∀ i, lam i ≤ c * ρ i
  abs_le : ∀ i, |y i - P.puncture i| ≤ c * ρ i
  le_cutOff : ∀ i, Real.exp L * ρ i ≤ κ i
  cutOff_le : ∀ i, κ i ≤ c
  end_pos : 0 < r
  end_le : r ≤ c
  isClose : ∀ i, IsClose {-Complex.I} {z | Real.exp (-L) * ρ i ≤ 2 * lam i * ‖z‖} c
    (C i).frame (Z i).frame (C i).potential (Z i).potential

variable {C : Fin P.arity → EndOperator} {L η : ℝ} {X : Finset ℂ}

theorem _root_.KnotContact.IsApart.mono {ι X : Type*} [NormedAddCommGroup X] {x : ι → X}
    {κ κ' : ι → ℝ} {r r' : ℝ} (h : IsApart x κ r) (hκ' : ∀ i, 0 < κ' i) (hκ : ∀ i, κ' i ≤ κ i)
    (hr' : 0 ≤ r') (hr : r' ≤ r) : IsApart x κ' r' where
  pos := hκ'
  nonneg := hr'
  add_le i j hij := by linarith [h.add_le i j hij, hκ i, hκ j]
  outer i := le_trans (mul_le_mul (by linarith [hκ i]) hr hr'
    (by linarith [norm_nonneg (x i), h.pos i])) (h.outer i)

/-- **Planted problems** are near the problem, off the necks. -/
theorem HasEnds.exists_isClose_planted (h : P.HasEnds top C) (hX : P.IsMarkedBy X)
    (htop : ContDiff ℝ ∞ top.frame) (hC : ∀ i, ContinuousOn (C i).potential upperHalf) (L : ℝ)
    (hη : 0 < η) : ∃ c₀ > 0, ∀ c ∈ Ioo 0 c₀, ∀ {Z : Fin P.arity → EndProblem}
      {y lam ρ κ : Fin P.arity → ℝ} {r : ℝ}, (∀ i, (Z i).IsOver (C i)) →
        P.IsPlanting C Z y lam ρ κ r L c →
          let R := P.planted top Q Z y lam κ r
          IsClose X {z | ∀ i, Real.exp (-L) * ρ i < ‖z - P.puncture i‖} η P.frame R.frame
            P.potential R.potential := by
  obtain ⟨S, hS0, hS⟩ := exists_deriv_patched_sub_le (Fin P.arity) ((Fin 3 → ℝ) →L[ℝ] Vec)
  obtain ⟨η', hη', hη₁, hη₂⟩ : ∃ η' > 0, 2 * (P.arity + 1) * η' ≤ η ∧ S * η' ≤ η := by
    refine ⟨η / (2 * (P.arity + 1) + S), by positivity, ?_, ?_⟩ <;>
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] <;> nlinarith
  choose c hc hpiece using fun i => (h.hasEnd i).exists_near_piece (hC i) hη'
  obtain ⟨R, hR, hRs, hRz⟩ := h.top.exists_near_top hη'
  obtain ⟨a, ha⟩ := hX.1.1
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, 2 * t < c i ∧ t < c i * Real.exp (-L)) ∧
      2 * t * (R + ‖a‖) < 1 := by
    refine nhdsWithin_le_nhds ((eventually_all.2 fun i => ?_).and ?_)
    · exact ((by fun_prop : Continuous fun t : ℝ => 2 * t).continuousAt.eventually_lt_const
        (by simpa using hc i)).and (eventually_lt_nhds (mul_pos (hc i) (Real.exp_pos _)))
    · exact (by fun_prop : Continuous fun t : ℝ =>
        2 * t * (R + ‖a‖)).continuousAt.eventually_lt_const (by simp)
  obtain ⟨c₀, hc₀, hsmall⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hsmall
  refine ⟨c₀, hc₀, fun t ht Z y lam ρ κ r hZ hpl => ?_⟩
  obtain ⟨h1, h2⟩ := hsmall ht
  have ht0 : 0 < t := ht.1
  have hκ (i) : 0 < κ i := by
    have h3 : 0 < ρ i := pos_of_mul_pos_right ((hpl.pos i).trans_le (hpl.le i)) ht0.le
    exact (mul_pos (Real.exp_pos _) h3).trans_le (hpl.le_cutOff i)
  have hle (i) : t * ρ i ≤ c i * (Real.exp (-L) * ρ i) := by
    have h3 : 0 < ρ i := pos_of_mul_pos_right ((hpl.pos i).trans_le (hpl.le i)) ht0.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1 i).2.le h3.le
  have hp (i) := hpiece i (Z i) (y i) (lam i) (Real.exp (-L) * ρ i) (hpl.pos i)
    ((hpl.le i).trans (hle i)) ((hpl.abs_le i).trans (hle i))
    ((hpl.isClose i).mono subset_rfl (by linarith [(h1 i).1]))
  have hfar {u : ℝ} (hu0 : 0 ≤ u) (hu : 1 < 2 * u * r) : R + ‖a‖ < u := by
    have h3 : 2 * u * r ≤ 2 * u * t := mul_le_mul_of_nonneg_left hpl.end_le (by positivity)
    nlinarith
  have hscale {z : ℂ} (hz : z ∉ X) (i) : scale X z ≤ ‖z - P.puncture i‖ := by
    have h3 : (P.puncture i : ℂ) ∈ X := (hX.2 _).2 ⟨i, rfl⟩
    exact scale_le h3 fun h => hz (h ▸ h3)
  have hscale' {z : ℂ} (hz : z ∉ X) (hz' : R + ‖a‖ < ‖z‖) : scale X z ≤ 2 * ‖z‖ := by
    refine (scale_le (z := z) ha fun h => hz (h ▸ ha)).trans ((norm_sub_le _ _).trans ?_)
    linarith [hR.1]
  have hnorm (s x : ℝ) : ‖(s : ℂ) - x‖ = |s - x| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hpt {s : ℝ} (hs : (s : ℂ) ∉ X) (i) : s ≠ P.puncture i := fun hi => hs ((hX.2 s).2 ⟨i, hi⟩)
  have hin {s : ℝ} (hs : ∀ i, Real.exp (-L) * ρ i < ‖(s : ℂ) - P.puncture i‖) {i}
      (hi : |s - P.puncture i| < 2 * κ i) := (hp i).1 s (by simpa only [hnorm] using hs i)
        (by linarith [(h1 i).1, hpl.cutOff_le i])
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · have h3 := norm_patched_sub_le (f := P.frame) (g := top.frame) (x := P.puncture)
      (F := fun i s => (Z i).frame ((s - y i) / lam i)) (κ := κ) (r := r) (s := s) (d := 1) hκ
      hη'.le zero_le_one (fun i hi => ?_) fun hs' => ?_
    · rw [one_mul, Fintype.card_fin] at h3
      exact h3.trans (by nlinarith [hη'])
    · rw [one_mul]
      exact (hin hs.1 hi).1
    · have h4 := hfar (abs_nonneg s) hs'
      rw [one_mul, norm_sub_rev]
      exact (hRs s (by linarith [norm_nonneg a])).2
  · have ho : IsOpen {s : ℝ | ∀ i, s ≠ P.puncture i} := by
      convert isOpen_iInter_of_finite fun i => isOpen_ne (x := P.puncture i) using 1
      ext
      simp
    refine (hS (f := P.frame) (g := top.frame) (x := P.puncture)
      (F := fun i s => (Z i).frame ((s - y i) / lam i)) (κ := κ) (r := r) (s := s) (d := scale X s)
      (η := η') (fun i => ⟨hκ i, hpt hs.2 i, by simpa only [hnorm] using hscale hs.2 i⟩) hη'.le
      (ScaledHalfPlane.scale_pos hX.1.1 hs.2).le hpl.end_pos.le
      ((h.contDiffOn_frame.contDiffAt (ho.mem_nhds (hpt hs.2))).differentiableAt (by simp))
      (htop.differentiable (by simp)).differentiableAt (fun i => ?_) (fun i hi => hin hs.1 hi)
      fun hs' => ?_).trans hη₂
    · exact (((hZ i).contDiff_frame.comp ((contDiff_id.sub
        contDiff_const).div_const _)).differentiable (by simp)).differentiableAt
    · have h4 := hfar (abs_nonneg s) hs'
      have h5 := hRs s (by linarith [norm_nonneg a])
      rw [norm_sub_rev, hR.deriv_frame (by linarith [norm_nonneg a]), zero_sub, norm_neg]
      exact ⟨h5.2, h5.1, by simpa using hscale' hs.2 (by simpa using h4)⟩
  · have h3 := norm_patched_sub_le (f := P.potential) (g := top.potential)
      (x := fun i => (P.puncture i : ℂ))
      (F := fun i z => (lam i)⁻¹ • (Z i).potential ((z - y i) / lam i)) (κ := κ) (r := r) (s := z)
      (d := scale X z) (η := 2 * η') hκ (by positivity)
      (ScaledHalfPlane.scale_pos hX.1.1 hz.2).le (fun i hi => ?_) fun hs' => ?_
    · rw [Fintype.card_fin] at h3
      exact h3.trans (by linarith)
    · have h4 := (hp i).2 z hz.1.2 (hz.1.1 i) (by linarith [(h1 i).1, hpl.cutOff_le i])
      have h5 := mul_le_mul_of_nonneg_right (hscale hz.2 i)
        (norm_nonneg ((lam i)⁻¹ • (Z i).potential ((z - y i) / lam i) - P.potential z))
      linarith
    · have h4 := hfar (norm_nonneg z) hs'
      have h5 := hRz z hz.1.2 (by linarith [norm_nonneg a])
      have h6 := mul_le_mul_of_nonneg_right (hscale' hz.2 h4)
        (norm_nonneg (P.potential z - top.potential z))
      rw [norm_sub_rev]
      linarith

/-- The parts of a planted problem are apart. -/
theorem IsPlanting.isApart {c : ℝ} (h : P.IsPlanting C Z y lam ρ κ r L c)
    (hc : IsApart P.puncture (fun _ => c) c) : IsApart P.puncture κ r :=
  hc.mono (fun i => (mul_pos (Real.exp_pos _) (pos_of_mul_pos_right ((h.pos i).trans_le (h.le i))
    hc.nonneg)).trans_le (h.le_cutOff i)) h.cutOff_le h.end_pos.le h.end_le

/-- **Planted problems** are stars. -/
theorem HasEnds.exists_isStar_planted (h : P.HasEnds top C) (hinj : Function.Injective P.puncture)
    (hX : P.IsMarkedBy X) (htop : ContDiff ℝ ∞ top.frame)
    (hC : ∀ i, ContinuousOn (C i).potential upperHalf) (L : ℝ) (hη : 0 < η) :
    ∃ c₀ > 0, ∀ c ∈ Ioo 0 c₀, IsApart P.puncture (fun _ => c) c ∧
      ∀ {Z : Fin P.arity → EndProblem} {y lam ρ κ : Fin P.arity → ℝ} {r : ℝ},
        (∀ i, (Z i).IsOver (C i)) → P.IsPlanting C Z y lam ρ κ r L c →
          P.IsStar X Q Z y lam ρ L η (P.planted top Q Z y lam κ r) (blockOrder _ _)
            (blockOrder _ _) := by
  obtain ⟨c₁, hc₁, h1⟩ := h.exists_isClose_planted (Q := Q) hX htop hC L hη
  obtain ⟨c₂, hc₂, h2⟩ := exists_isApart (P := P) hinj
  refine ⟨min (min c₁ c₂) (min 1 (Real.exp (-L) / 2)), by positivity, fun c hc => ?_⟩
  have hc' := hc.2
  simp only [lt_min_iff] at hc'
  obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := hc'
  have hap := h2 c ⟨hc.1, hc2⟩
  refine ⟨hap, fun {Z y lam ρ κ r} hZ hpl => ?_⟩
  have hap' := hpl.isApart hap
  have hρ (i) : 0 < ρ i := pos_of_mul_pos_right ((hpl.pos i).trans_le (hpl.le i)) hc.1.le
  let u (i) (k : Fin (Z i).unknowns) (z : ℂ) := (lam i)⁻¹ • (Z i).image k ((z - y i) / lam i)
  let q (i) (k : Fin (Z i).equations) (ξ : ℂ → Vec) := (Z i).form k fun ζ => ξ (y i + lam i * ζ)
  have hu := append_blockOrder_inl _ _ P.image u
  have hq := append_blockOrder_inl _ _ Q q
  refine ⟨hpl.pos, fun i => ?_, fun i => ((hpl.le_cutOff i).trans (hpl.cutOff_le i)).trans hc3.le,
    h1 c ⟨hc.1, hc1⟩ hZ hpl, fun i s hs => ?_, fun i z hz hzs => ?_, fun j z => ?_,
    fun j z hz => ?_, fun i k z => ?_, fun i ξ => ?_, fun i k ξ => ?_⟩
  · have h3 : Real.exp L * (lam i + |y i - P.puncture i|) ≤ Real.exp L * (2 * (c * ρ i)) := by
      gcongr
      linarith [hpl.le i, hpl.abs_le i]
    have h4 : Real.exp L * (2 * c) ≤ 1 := by
      calc _ ≤ Real.exp L * (2 * (Real.exp (-L) / 2)) := by gcongr
        _ = 1 := by
          rw [mul_div_cancel₀ _ two_ne_zero, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [hρ i]
  · exact hap'.patched_eq_piece (f := P.frame) (g := top.frame)
      (F := fun i s => (Z i).frame ((s - y i) / lam i)) (hs.trans (hpl.le_cutOff i))
  · exact hap'.ofReal.patched_eq_piece (f := P.potential) (g := top.potential)
      (F := fun i z => (lam i)⁻¹ • (Z i).potential ((z - y i) / lam i))
      (hzs.trans (hpl.le_cutOff i))
  · exact (congrArg norm (sub_eq_zero.2 (congrFun (hu j) z))).trans_le (norm_zero.trans_le hη.le)
  · exact (congrFun (hu j) z).trans hz.self_of_nhds
  · exact congrFun (append_blockOrder_inr _ _ P.image u i k) z
  · exact congrFun (hq i) ξ
  · exact congrFun (append_blockOrder_inr _ _ Q q i k) ξ

end DiscProblem

end KnotContact

end
