import Canon.Lemmas.Links2.PuncturedPlane.Free
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures

/-!
# The lassos round the first points of the axis

The proofs take for a generator of the fundamental group of the plane without `0, …, n - 1` the loop
that goes up on the right of a puncture and comes down on its left.  The official generator is the
meridian of the puncture: it goes to the puncture below the axis, once counterclockwise round a
circle, and back.

## Main results

* `Published2.Links.PuncturedPlane.map_lasso`: the two generators are the same.
-/

noncomputable section

open Canon.AxisPunctures Complex Metric Set
open Path.Homotopic.Quotient (mk)

namespace Published2.Links.PuncturedPlane

variable {n : ℕ}

/-- A loop is a lasso if it goes along an arc below the axis to a circuit and comes back along the
arc, and the circuit runs below the axis to the gap on the right of the puncture, above the axis to
the gap on its left, and below the axis to its start. -/
theorem fromPath_eq_lasso {k : Fin n} {e : complement n} (a : Path (base n) e) (κ : Path e e)
    {s t : unitInterval} (hst : s ≤ t) (hs : κ s = gap n (k + 1)) (ht : κ t = gap n k)
    (ha : ∀ u, (a u).1.im ≤ 0) (h₁ : ∀ u ≤ s, (κ u).1.im ≤ 0)
    (h₂ : ∀ u, s ≤ u → u ≤ t → 0 ≤ (κ u).1.im) (h₃ : ∀ u, t ≤ u → (κ u).1.im ≤ 0) :
    FundamentalGroup.fromPath (mk ((a.trans κ).trans a.symm)) = lasso n k := by
  let κ₁ : Path e (gap n (k + 1)) := (κ.subpath 0 s).cast κ.source.symm hs.symm
  let κ₂ : Path (gap n (k + 1)) (gap n k) := (κ.subpath s t).cast hs.symm ht.symm
  let κ₃ : Path (gap n k) e := (κ.subpath t 1).cast ht.symm κ.target.symm
  have hsub : ∀ (P : complement n → Prop) {s t : unitInterval}, s ≤ t →
      (∀ u, s ≤ u → u ≤ t → P (κ u)) → ∀ u, P (κ.subpath s t u) := fun P s t hst hP u => by
    obtain ⟨v, hv, hv'⟩ := κ.range_subpath_of_le s t hst ▸ mem_range_self u
    exact hv' ▸ hP v hv.1 hv.2
  have hlow : ∀ z : complement n, z.1.im ≤ 0 → z ∈ slit n (-1) := fun z hz =>
    mem_slit_of_im (by norm_num) (by linarith)
  have hκ : mk κ = ((mk κ₁).trans (mk κ₂)).trans (mk κ₃) := by
    have h := (Path.Homotopic.hcomp ⟨.subpathTransSubpath κ 0 s t⟩
      (Path.Homotopic.refl (κ.subpath t 1))).trans ⟨.subpathTransSubpath κ 0 t 1⟩
    rw [Path.subpath_zero_one] at h
    exact (Path.Homotopic.Quotient.eq.2 (h.pathCast κ.source.symm κ.target.symm)).symm
  have hr : mk (a.trans κ₁) = below n (k + 1) := by
    refine mk_eq_below (a.trans κ₁) fun u => hlow _ ?_
    rw [Path.trans_apply]
    split_ifs
    · exact ha _
    · exact hsub (·.1.im ≤ 0) s.2.1 (fun u _ h => h₁ u h) _
  have hl : mk (a.trans κ₃.symm) = below n k := by
    refine mk_eq_below (a.trans κ₃.symm) fun u => hlow _ ?_
    rw [Path.trans_apply]
    split_ifs
    · exact ha _
    · exact hsub (·.1.im ≤ 0) t.2.2 (fun u h _ => h₃ u h) _
  have hab : mk κ₂ = above n (k + 1) k :=
    mk_eq_above κ₂ fun u => mem_slit_of_im one_ne_zero <| by
      rw [one_mul]
      exact hsub (0 ≤ ·.1.im) hst h₂ u
  rw [lasso, span, ← hr, ← hl, ← hab, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, hκ, Path.Homotopic.Quotient.trans_assoc]

/-- The punctures `0, …, n - 1` on the axis. -/
def punctures (n : ℕ) : Set ℂ := range fun k : Fin n => ((k : ℕ) : ℂ)

/-- The punctures lie on the axis. -/
theorem im_of_mem_punctures : ∀ v ∈ punctures n, v.im = 0 := by simp [punctures]

/-- The plane of the proofs is the plane without these punctures. -/
def complHomeomorph (n : ℕ) : complement n ≃ₜ ↥(punctures n)ᶜ :=
  Homeomorph.setCongr (by ext; simp [complement, punctures, eq_comm])

/-- The two planes have the same points. -/
@[simp] theorem coe_complHomeomorph (z : complement n) : (complHomeomorph n z : ℂ) = z := rfl

/-- The base point of the proofs lies below the axis. -/
theorem im_base (n : ℕ) : (complHomeomorph n (base n) : ℂ).im < 0 := by simp [base]

/-- **The two generators are the same**: for every puncture `k` and every radius `ρ` that the
official generator can take, the lasso round `k` is the official standard generator. -/
theorem map_lasso (k : Fin n) {ρ : ℝ} (hρ : 0 < ρ)
    (h : closedBall ((k : ℕ) : ℂ) ρ ∩ punctures n = {((k : ℕ) : ℂ)}) :
    FundamentalGroup.map (complHomeomorph n : C(complement n, ↥(punctures n)ᶜ)) (base n)
        (lasso n k) =
      PuncturedPlane.standardGenerator im_of_mem_punctures (im_base n) hρ h := by
  let f : C(complement n, ↥(punctures n)ᶜ) := complHomeomorph n
  let e : complement n := ⟨k - 2⁻¹ * I, mem_complement_of_im_ne_zero (by simp)⟩
  have him : ∀ t : unitInterval,
      (AffineMap.lineMap (-I) ((k : ℕ) - 2⁻¹ * I) (t : ℝ) : ℂ).im < 0 := fun t =>
    (convex_halfSpace_im_lt 0).lineMap_mem (by simp) (by simp) t.2
  let a : Path (base n) e :=
    { toFun := fun t => ⟨_, mem_complement_of_im_ne_zero (him t).ne⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [base])
      target' := Subtype.ext (by simp [e]) }
  have h' : closedBall ((k : ℕ) : ℂ) (dist (f e : ℂ) (k : ℕ)) ∩ punctures n = {((k : ℕ) : ℂ)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_closedBall_self dist_nonneg, k, rfl⟩)
    rintro _ ⟨hj, j, rfl⟩
    have hd : dist (f e : ℂ) (k : ℕ) = 2⁻¹ := by simp [f, e]
    rw [mem_closedBall, dist_eq, hd] at hj
    have hj' := abs_le.1 ((abs_re_le_norm _).trans hj)
    rw [sub_re, natCast_re, natCast_re] at hj'
    have h1 : ((j : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
    have h2 : ((k : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
    norm_cast at h1 h2
    exact congrArg _ (by omega)
  obtain ⟨κ, hκ, hm⟩ : ∃ κ : Path (f e) (f e),
      (∀ t, (κ t : ℂ) = (k : ℕ) + exp (2 * Real.pi * t * I) * (f e - (k : ℕ))) ∧
        PuncturedPlane.meridian (a.map f.continuous) h' =
          ((a.map f.continuous).trans κ).trans (a.map f.continuous).symm := ⟨_, fun _ => rfl, rfl⟩
  let κ' : Path e e := κ.map (complHomeomorph n).symm.continuous
  have hκ' : ∀ t, (κ' t : ℂ) = ⟨(k : ℕ) + Real.sin (2 * Real.pi * t) / 2,
      -Real.cos (2 * Real.pi * t) / 2⟩ := fun t => by
    have h1 : (2 * Real.pi * t * I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; rfl
    have h2 : (f e : ℂ) - (k : ℕ) = ((-2⁻¹ : ℝ) : ℂ) * I := by simp [f, e]
    refine (hκ t).trans ?_
    rw [h1, h2]
    apply Complex.ext <;> simp [-ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] <;> ring
  refine Eq.trans ?_ (PuncturedPlane.mk_meridian_eq_standardGenerator (V := punctures n)
    (finite_range _) im_of_mem_punctures (im_base n) hρ h (a.map f.continuous) h' him)
  rw [hm, ← fromPath_eq_lasso a κ'
    (s := ⟨1 / 4, by norm_num, by norm_num⟩) (t := ⟨3 / 4, by norm_num, by norm_num⟩)]
  · refine congrArg (fun p => FundamentalGroup.fromPath (mk p))
      (?_ : ((a.trans κ').trans a.symm).map f.continuous = _)
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    rfl
  · exact Subtype.mk_le_mk.2 (by norm_num)
  · refine Subtype.ext ((hκ' _).trans (Complex.ext ?_ ?_))
    · rw [gap_re, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      push_cast
      ring
    · rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      simp [gap]
  · refine Subtype.ext ((hκ' _).trans (Complex.ext ?_ ?_))
    · rw [gap_re, show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
      ring
    · rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two]
      simp [gap]
  · exact fun u => (him u).le
  · intro u hu
    have hu' : (u : ℝ) ≤ 1 / 4 := hu
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2 * Real.pi * u)
      (by nlinarith [Real.pi_pos, u.2.1]) (by nlinarith [Real.pi_pos])
    rw [hκ']
    linarith
  · intro u hu hu'
    have h1 : 1 / 4 ≤ (u : ℝ) := hu
    have h2 : (u : ℝ) ≤ 3 / 4 := hu'
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * Real.pi * u)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [hκ']
    linarith
  · intro u hu
    have hu' : 3 / 4 ≤ (u : ℝ) := hu
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2 * Real.pi * u - 2 * Real.pi)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, u.2.2])
    rw [Real.cos_sub_two_pi] at this
    rw [hκ']
    linarith

end Published2.Links.PuncturedPlane
