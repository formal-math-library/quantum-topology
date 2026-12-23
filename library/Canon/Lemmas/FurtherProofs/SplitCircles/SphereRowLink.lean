/-
The link of small circles in a row beside the Hopf link of two great circles.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.SphereRowDiscs
import Canon.Lemmas.FurtherProofs.SplitCircles.SphereRowSmooth

/-!
# A Hopf link with small circles in a row

A great circle and small circles in a row are a link of the 3-sphere, and the other great circle is
a meridian of it.  The two functions for the row describe this link with its arc.

## Main definitions and results

* `FurtherProofs.SplitCircles.rowLink`: the first great circle and the circles in the row.
* `FurtherProofs.SplitCircles.rowMeridianDisk`: the disk of the second great circle.
* `FurtherProofs.SplitCircles.isHopfMap_rowMap`: the functions describe the link with its arc.
-/

open scoped Manifold ContDiff ComplexOrder
open Set Metric Lasagna.SphereSquare SingularInstanton FarTopology.Excision
open FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.SplitCircles

/-- A great circle and the boundaries of the discs in the row. -/
def rowLink (n : ℕ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) where
  isManifold := Knot.unknot.toSphere.isManifold
  toFun i t := rowDisc n i (Complex.exp (t * Complex.I))
  contMDiff' i := (contMDiff_rowDisc i).comp Knot.Tube.contDiff_cexp_mul_I.contMDiff
  periodic' i t := congrArg (rowDisc n i) (by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_mul_I_periodic t)
  mfderiv_ne_zero' i t := Knot.Link.mfderiv_comp_curve_ne_zero
    ((contMDiff_rowDisc i).mdifferentiableAt (by simp)) (Knot.Tube.hasDerivAt_cexp_mul_I t)
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) (injective_mfderiv_rowDisc i _)
  injective' i i' s t e := by
    have h (t : ℝ) : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
    obtain rfl : i = i' := by_contra fun h1 =>
      disjoint_left.1 (disjoint_rowDisc h1) ⟨_, h s, rfl⟩ ⟨_, h t, e.symm⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext (injOn_rowDisc i (h s) (h t) e))
    exact ⟨rfl, k, by linarith⟩

variable {n : ℕ}

/-- The first circle is the unknot. -/
theorem rowLink_zero : rowLink n 0 = Knot.unknot.toSphere 0 := funext fun t => by
  refine congrArg Knot.stereoInv ?_
  rw [diskPlane_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The other circles in the coordinates. -/
theorem rowLink_succ (j : Fin n) (t : ℝ) :
    rowLink n j.succ t = spherePoint (0, rowPlace j (Complex.exp (t * Complex.I))) := rfl

/-- The first coordinate is not real and positive on the discs in the row. -/
theorem not_nonneg_fst_spherePoint (j : Fin n) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ¬0 ≤ (complexCoords (spherePoint (0, rowPlace j w))).1 := by
  intro h
  obtain ⟨c, hc, h1⟩ := complexCoords_spherePoint (0, rowPlace j w)
  have h0 := rowGap_pos (n := n)
  have h2 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h3 : ((j : ℝ) + 1) ≤ n := by exact_mod_cast j.2
  have h4 := mul_rowGap (n := n)
  have h5 : (rowPlace j w).1 = ((j : ℝ) + 1) * (2 * rowGap n) + rowGap n / 2 * w.re := by
    simp [rowPlace]
  have h6 : 0 < (rowPlace j w).1 := by rw [h5]; nlinarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)]
  have h7 : (rowPlace j w).1 < 2 * Real.pi := by
    rw [h5, ← h4]
    push_cast
    nlinarith
  rw [h1, Complex.nonneg_iff, Circle.coe_exp, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
  have h8 : Real.sin (rowPlace j w).1 = 0 := (mul_eq_zero.1 h.2.symm).resolve_left hc.ne'
  rcases Real.sin_eq_zero_iff_cos_eq.1 h8 with h9 | h9
  · exact h6.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h7).1 h9)
  · exact absurd h.1 (by rw [h9]; linarith)

/-- The disk of the second great circle meets the link in its centre only. -/
theorem eq_zero_of_greatDiskMap_eq_rowLink {w : ℂ} (hw : ‖w‖ ≤ 1) {i : Fin (n + 1)} {s : ℝ}
    (h : greatDiskMap w = rowLink n i s) : w = 0 := by
  revert h
  refine Fin.cases (fun h => ?_) (fun j h => ?_) i
  · exact eq_zero_of_greatDiskMap_eq hw (h.trans (congrFun rowLink_zero s))
  · refine absurd ?_ (not_nonneg_fst_spherePoint j (Complex.norm_exp_ofReal_mul_I s).le)
    rw [← rowLink_succ, ← h, complexCoords_eq_mk, coe_greatDiskMap, Complex.nonneg_iff]
    have h1 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    exact ⟨div_nonneg (by linarith) (by positivity), rfl⟩

/-- The direction of the arc between the great circles. -/
def rowNormal (n : ℕ) : TangentSpace (𝓡 3) (rowLink n 0 0) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 3) greatDiskMap 0 (1 : ℂ)

/-- **The disk of the second great circle** as a meridian disk of the first. -/
def rowMeridianDisk (n : ℕ) : MeridianDisk (rowLink n) 0 0 (rowNormal n) where
  toFun := greatDiskMap
  contMDiff' := contMDiff_greatDiskMap
  mfderiv_injective' w _ := mfderiv_greatDiskMap_injective w
  injOn' := greatDiskMap_injective.injOn
  apply_zero' := greatDisk.apply_zero.trans (congrFun rowLink_zero 0).symm
  eq_zero_of_apply_eq' _ hw _ _ h := eq_zero_of_greatDiskMap_eq_rowLink hw h
  mfderiv_ne' w h := greatDisk.mfderiv_ne w (by
    rw [← rowLink_zero (n := n)]
    exact h)
  mfderiv_one' := rfl

/-- The points of the circles about the centres. -/
theorem exists_rowPlace_eq {x : ℝ × ℝ} {c : ℝ} (hc : c ∈ rowCentres n)
    (hx : (x.1 - c) ^ 2 + x.2 ^ 2 = (rowGap n / 2) ^ 2) : ∃ (j : Fin n) (t : ℝ) (l : ℤ),
      x = rowPlace j (Complex.exp (t * Complex.I)) + (l * (2 * Real.pi), 0) := by
  obtain ⟨m, hm, rfl⟩ := hc
  have h0 := half_pos (rowGap_pos (n := n))
  set r := rowGap n / 2 with hr
  let w : ℂ := ⟨(x.1 - m * (2 * rowGap n)) / r, x.2 / r⟩
  have hw : ‖w‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    field_simp
    linarith
  have hw1 : Complex.exp (Complex.arg w * Complex.I) = w := by
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw, Complex.ofReal_one, one_mul] at h1
  have h1 : 0 < m % (n + 1 : ℕ) := (Int.emod_pos_of_not_dvd hm).resolve_left (by positivity)
  have h2 : m % (n + 1 : ℕ) < (n + 1 : ℕ) := Int.emod_lt_of_pos m (by positivity)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.le_sub_one_of_lt h1)
  have h3 := Int.mul_ediv_add_emod m (n + 1 : ℕ)
  refine ⟨⟨j, by omega⟩, Complex.arg w, m / (n + 1 : ℕ), ?_⟩
  have h4 : (m : ℝ) = (n + 1 : ℕ) * (m / (n + 1 : ℕ) : ℤ) + (j + 1 : ℕ) := by
    exact_mod_cast (show m = (n + 1 : ℕ) * (m / (n + 1 : ℕ)) + (j + 1 : ℕ) by omega)
  have h5 := mul_rowGap (n := n)
  rw [hw1, rowPlace, ← hr]
  refine Prod.ext ?_ ?_
  · show x.1 = (j + 1 : ℕ) * (2 * rowGap n) + r * ((x.1 - m * (2 * rowGap n)) / r) + _ * _
    rw [mul_div_cancel₀ _ h0.ne', ← h5, h4]
    ring
  · show x.2 = r * (x.2 / r) + 0
    rw [mul_div_cancel₀ _ h0.ne', add_zero]

variable {g : ℝ × ℝ → ℝ}

/-- The zeros of the first function off the great circles. -/
theorem rowMap_spherePoint_fst_eq_zero_iff
    (hg : IsRowBump (rowCentres n) (rowGap n / 2) (rowGap n) g) (p : ℝ × ℝ × ℝ) :
    (rowMap g (spherePoint p)).1 = 0 ↔ ∃ j : Fin n, spherePoint p ∈ range (rowLink n j.succ) := by
  have h0 (p : ℝ × ℝ × ℝ) : (rowMap g (spherePoint p)).1 = 0 ↔
      Complex.exp (p.1 * Complex.I) = g p.2 := by
    rw [rowMap_spherePoint_fst hg.add, mul_eq_zero, or_iff_right, sub_eq_zero]
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (complexCoords_spherePoint_snd_ne_zero p))
  constructor
  · intro h
    have h1 := (h0 p).1 h
    have h2 : g p.2 = 1 := by
      have h3 := congrArg norm h1
      rwa [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hg.nonneg _),
        eq_comm] at h3
    obtain ⟨c, hc, h3⟩ := (hg.eq_one_iff _).1 h2
    obtain ⟨j, t, l, h4⟩ := exists_rowPlace_eq hc h3
    rw [h2, Complex.ofReal_one] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨j, t, (rowLink_succ j t).trans (spherePoint_eq_iff.2 ⟨k, l, ?_⟩)⟩
    refine Prod.ext ?_ h4
    have h5 := congrArg Complex.im hk
    simpa using h5
  · rintro ⟨j, t, h⟩
    have h1 : g (rowPlace j (Complex.exp (t * Complex.I))) = 1 := by
      refine (hg.eq_one_iff _).2 ⟨_, ⟨(j + 1 : ℕ), fun h => ?_, rfl⟩, ?_⟩
      · exact (Nat.le_of_dvd j.val.succ_pos (Int.natCast_dvd_natCast.1 h)).not_gt (by omega)
      · rw [rowPlace, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Int.cast_natCast,
          add_sub_cancel_left, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    rw [← h, rowLink_succ, h0, h1]
    simp

/-- The points of the link with the second great circle. -/
theorem mem_carrier_arcLink_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (rowMeridianDisk n).arcLink.link.carrier ↔
      ((complexCoords x).2 = 0 ∨ (complexCoords x).1 = 0) ∨
        ∃ j : Fin n, x ∈ range (rowLink n j.succ) := by
  have h {m : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {i : Fin m}
      {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) :
      x ∈ D.arcLink.link.carrier ↔ (∃ i, x ∈ range (K i)) ∨ x ∈ range (D.circle 0) := by
    rw [Knot.Link.carrier, mem_iUnion, Fin.exists_fin_succ', D.arcLink_link_last]
    simp only [D.arcLink_link_castSucc]
  have h1 : x ∈ greatDisk.arcLink.link.carrier ↔ _ := mem_greatDisk_link_iff x
  rw [← h1, h, h, Fin.exists_fin_succ, rowLink_zero, Fin.exists_fin_one, or_right_comm]
  rfl

/-- **The functions describe the link with its arc.** -/
theorem isHopfMap_rowMap (hg : IsRowBump (rowCentres n) (rowGap n / 2) (rowGap n) g) :
    (rowMeridianDisk n).arcLink.toTwistedLink.IsHopfMap (rowMap g) where
  contMDiff := contMDiff_rowMap hg rowGap_pos fun c => le_abs_of_mem_rowCentres
  ne_zero := fun (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) h => by
    have h1 : (complexCoords x).1 = 0 := congrArg Prod.snd h
    rw [rowMap_of_mem_hopfPart hg rowGap_pos (fun c => le_abs_of_mem_rowCentres)
      (mem_hopfPart_of_eq_zero (Or.inl h1))] at h
    exact ne_zero_of_mem_unit_sphere x (complexCoords.map_eq_zero_iff.1 (Prod.swap_injective h))
  mem_link_iff := fun (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => by
    refine (mem_carrier_arcLink_iff x).trans ?_
    by_cases h : (complexCoords x).2 = 0 ∨ (complexCoords x).1 = 0
    · refine iff_of_true (Or.inl h) (h.imp (fun h => ?_) id)
      simp [rowMap, h]
    · obtain ⟨h1, h2⟩ := not_or.1 h
      obtain ⟨p, rfl⟩ := exists_spherePoint_eq h2 h1
      rw [or_iff_right h, ← rowMap_spherePoint_fst_eq_zero_iff hg]
      exact (or_iff_left h2).symm
  mem_curve_iff x := (mem_greatDisk_curve_iff x).trans
    (rowMap_nonneg_iff hg rowGap_pos fun c => le_abs_of_mem_rowCentres).symm
  surjective_fst x := surjective_rowMap_fst hg rowGap_pos fun c => le_abs_of_mem_rowCentres
  surjective_snd x := surjective_rowMap_snd
  surjective_im x h _ := surjective_rowMap_im hg rowGap_pos (fun c => le_abs_of_mem_rowCentres)
    ((mem_greatDisk_curve_iff x).1 h).1 ((mem_greatDisk_curve_iff x).1 h).2

end FurtherProofs.SplitCircles
