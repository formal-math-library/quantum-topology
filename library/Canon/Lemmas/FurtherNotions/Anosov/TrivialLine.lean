/-
A Borel–Anosov representation of a closed surface group that is not positive.
-/
import Canon.Lemmas.FurtherTheory.HitchinComponent
import Canon.Lemmas.FurtherTheory.HitchinProperties
import Canon.Lemmas.FockGoncharov.SingularValueDiagonal
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveRep
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.RankTwo
import Canon.Lemmas.FurtherNotions.Anosov.BorelAnosov
import Canon.Lemmas.QuantumRep.HexagonSurfaceGroup

/-!
# A Fuchsian representation with a trivial line

A Fuchsian representation of a closed surface group in `SL(2, ℝ)`, with a trivial line added, is a
representation in `PGL(3, ℝ)` with gaps between the singular values.  It is not positive when the
trace of some matrix of the Fuchsian representation is negative.

## Main definitions and results

* `FurtherNotions.Anosov.addTrivialLine`
* `FurtherNotions.Anosov.isBorelAnosov_addTrivialLine`
* `FurtherNotions.Anosov.exists_isBorelAnosov_not_isHitchinRep`
-/

open Matrix FockGoncharov GarsideBaxter.Anosov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherNotions.Anosov

/-- The matrix `M` with a trivial line between its two coordinates. -/
def addLine : Matrix (Fin 2) (Fin 2) ℝ →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun M := !![M 0 0, 0, M 0 1; 0, 1, 0; M 1 0, 0, M 1 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' M N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_succ]

variable {Γ : Type*} [Group Γ]

/-- The sum of a representation in `SL(2, ℝ)` and a trivial line, in `PGL(3, ℝ)`. -/
def addTrivialLine (r : Γ →* SL(2, ℝ)) : Γ →* RealPGL 3 :=
  (QuotientGroup.mk' _).comp ((Units.map addLine).comp (SpecialLinearGroup.toGL.comp r))

theorem star_addLine (M : Matrix (Fin 2) (Fin 2) ℝ) : addLine (star M) = star (addLine M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [addLine, star_apply]

open scoped Matrix.Norms.L2Operator in
/-- Orthogonal matrices do not change the singular values. -/
theorem singularValue_mul_mul_star {m : ℕ} [NeZero m] (U V : unitary (Matrix (Fin m) (Fin m) ℝ))
    (D : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    singularValue (U.val * D * star V.val) k = singularValue D k := by
  have key : ∀ (U V : unitary (Matrix (Fin m) (Fin m) ℝ)) (D : Matrix (Fin m) (Fin m) ℝ),
      singularValue (U.val * D * V.val) k ≤ singularValue D k := fun U V D => by
    have h1 := singularValue_mul_le (U.val * D) (Unitary.toUnits V) k
    have h2 := singularValue_mul_le' D U.val k
    rw [Unitary.val_toUnits_apply, CStarRing.norm_of_mem_unitary V.2, mul_one] at h1
    rw [CStarRing.norm_of_mem_unitary U.2, one_mul] at h2
    exact h1.trans h2
  refine le_antisymm (key U (star V) D) ?_
  have h := key (star U) V (U.val * D * star V.val)
  rwa [Unitary.coe_star, mul_assoc, mul_assoc, mul_assoc, Unitary.coe_star_mul_self, mul_one,
    ← mul_assoc, Unitary.coe_star_mul_self, one_mul] at h

/-- **The singular values with a trivial line added.** -/
theorem singularValue_addLine (A : GL (Fin 2) ℝ) (hA : A.val.det = 1) :
    0 < singularValue A.val 0 ∧ singularValue A.val 1 = (singularValue A.val 0)⁻¹ ∧
      singularValue (addLine A.val) 0 = singularValue A.val 0 ∧
      singularValue (addLine A.val) 1 = 1 ∧
      singularValue (addLine A.val) 2 = (singularValue A.val 0)⁻¹ := by
  have h0 := singularValue_pos A (k := 0) (by omega)
  have h1 := singularValue_pos A (k := 1) (by omega)
  have hle : singularValue A.val 1 ≤ singularValue A.val 0 :=
    (toEuclideanLin A.val).singularValues_antitone zero_le_one
  obtain ⟨U, V, h⟩ := exists_svd A
  have habs : ∀ W : unitary (Matrix (Fin 2) (Fin 2) ℝ), |W.val.det| = 1 := fun W => by
    have h2 := (Unitary.mem_iff.1 (det_of_mem_unitary W.2)).1
    rw [star_trivial] at h2
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 (by rw [sq_abs, sq, h2, one_pow])
  have hdet : singularValue A.val 0 * singularValue A.val 1 = 1 := by
    have h2 := congrArg (|Matrix.det ·|) h
    simp only [det_mul, abs_mul, ← Unitary.coe_star, habs, hA, det_diagonal, Fin.prod_univ_two,
      one_mul, mul_one, abs_one] at h2
    exact (h2.trans (congrArg₂ _ (abs_of_pos h0) (abs_of_pos h1))).symm
  have ht : singularValue A.val 1 = (singularValue A.val 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hone : 1 ≤ singularValue A.val 0 := by
    by_contra hlt
    have := mul_lt_one_of_nonneg_of_lt_one_left h0.le (not_le.1 hlt) (hle.trans (not_le.1 hlt).le)
    exact this.ne hdet
  let d : Fin 3 → ℝ := ![singularValue A.val 0, 1, (singularValue A.val 0)⁻¹]
  have hd : Antitone fun i => |d ((Equiv.refl _) i)| := Fin.antitone_iff_succ_le.2 fun i => by
    fin_cases i
    · simpa [d, abs_of_pos h0] using hone
    · simpa [d, abs_of_pos h0] using inv_le_one_of_one_le₀ hone
  have hadd : ∀ W : unitary (Matrix (Fin 2) (Fin 2) ℝ),
      addLine W.val ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ) := fun W => by
    rw [Unitary.mem_iff, ← star_addLine, ← map_mul, ← map_mul, Unitary.coe_star_mul_self,
      Unitary.mul_star_self_of_mem W.2, map_one]
    exact ⟨rfl, rfl⟩
  have hB : addLine A.val = addLine U.val * diagonal d * star (addLine V.val) := by
    conv_lhs => rw [h]
    rw [map_mul, map_mul, star_addLine]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [addLine, d, ht]
  have hs : ∀ i : Fin 3, singularValue (addLine A.val) i = |d i| := fun i => by
    rw [hB]
    exact (singularValue_mul_mul_star ⟨_, hadd U⟩ ⟨_, hadd V⟩ (diagonal d) i).trans
      (singularValues_toEuclideanLin_diagonal d (Equiv.refl _) hd i)
  refine ⟨h0, ht, (hs 0).trans ?_, (hs 1).trans ?_, (hs 2).trans ?_⟩
  · simp [d, abs_of_pos h0]
  · simp [d]
  · simp [d, abs_of_pos h0]

/-- **A Fuchsian representation with a trivial line is Borel–Anosov.** -/
theorem isBorelAnosov_addTrivialLine {r : Γ →* SL(2, ℝ)} {S : Set Γ}
    (h : IsBorelAnosov S (pslToPGL.comp ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp r))) :
    IsBorelAnosov S (addTrivialLine r) := by
  obtain ⟨hS, hgen, c, C, hc, hC, h⟩ := h
  refine ⟨hS, hgen, c / 2, C / 2, half_pos hc, div_nonneg hC zero_le_two, fun γ A hA i hi => ?_⟩
  have h1 := h γ (SpecialLinearGroup.toGL (r γ)) rfl 0 (by omega)
  obtain ⟨h0, h2, h3, h4, h5⟩ := singularValue_addLine (SpecialLinearGroup.toGL (r γ)) (r γ).2
  let B : GL (Fin 3) ℝ := Units.map addLine (SpecialLinearGroup.toGL (r γ))
  have hB : Real.log (singularValue B.val i / singularValue B.val (i + 1)) ≤
      Real.log (singularValue A.val i / singularValue A.val (i + 1)) := by
    have hr := ratio_le_of_mk_eq (A := A) (B := B) hA (p := i) (by omega)
    have hpos := div_pos (singularValue_pos B (k := i) (by omega)) (singularValue_pos B hi)
    refine Real.log_le_log hpos ?_
    rw [← inv_div, ← inv_div (singularValue A.val (i + 1))]
    exact inv_anti₀ (div_pos (singularValue_pos A hi) (singularValue_pos A (by omega))) hr
  refine le_trans ?_ hB
  have hB' : B.val = addLine (SpecialLinearGroup.toGL (r γ)).val := rfl
  rw [h2, div_inv_eq_mul, Real.log_mul h0.ne' h0.ne'] at h1
  rw [hB']
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [h3, h4, div_one]
    linarith
  · rw [h4, h5, one_div, inv_inv]
    linarith

/-- A lift to `SL(2, ℝ)` of a representation of a surface group can be changed by signs. -/
theorem exists_neg_lift {g : ℕ} (r : Surface.surfaceGroup g →* SL(2, ℝ)) :
    ∃ r' : Surface.surfaceGroup g →* SL(2, ℝ), (QuotientGroup.mk' (Subgroup.center _)).comp r' =
      (QuotientGroup.mk' (Subgroup.center _)).comp r ∧
        ∀ i, r' (Surface.surfaceGroup.genA i) = -r (Surface.surfaceGroup.genA i) := by
  refine ⟨Surface.surfaceGroup.ofHandles (fun i => -r (Surface.surfaceGroup.genA i))
    (fun i => r (Surface.surfaceGroup.genB i)) ?_, Surface.surfaceGroup.hom_ext (fun i => ?_)
      fun i => ?_, fun i => ?_⟩
  · have h := congrArg r (Surface.surfaceGroup.prod_handles (g := g))
    rw [map_list_prod, List.map_ofFn, map_one] at h
    simpa [Function.comp_def, inv_neg] using h
  · rw [MonoidHom.comp_apply, Surface.surfaceGroup.ofHandles_genA, ← neg_one_mul, map_mul]
    exact (congrArg (· * _) mk_neg_one).trans (one_mul _)
  · rw [MonoidHom.comp_apply, Surface.surfaceGroup.ofHandles_genB]
    rfl
  · rw [Surface.surfaceGroup.ofHandles_genA]

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {x₀ : S}

/-- The matrices of a positive representation have, up to a factor, positive eigenvalues. -/
theorem exists_trace_eq_of_isPositiveRep (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) {m : ℕ}
    {ρ : FundamentalGroup S x₀ →* RealPGL m} (hρ : IsPositiveRep ρ₀ ρ)
    {γ : FundamentalGroup S x₀} (hγ : γ ≠ 1) {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = ρ γ) :
    ∃ (s : ℝ) (d : Fin m → ℝ), (∀ i, 0 < d i) ∧ StrictAnti d ∧ A.val.trace = s * ∑ i, d i ∧
      A.val.det = s ^ m * ∏ i, d i := by
  obtain ⟨G, D, d, hd, hanti, hD, h⟩ :=
    FurtherTheory.exists_diagonal_of_isPositiveRep_of_surface hS hg h₀ hρ hγ
  obtain ⟨s, -, hs⟩ := exists_smul_eq_of_mk_eq (hA.trans h)
  refine ⟨s, d, hd, hanti, ?_, ?_⟩
  · rw [hs, trace_smul, Units.val_mul, Units.val_mul, trace_mul_cycle, Units.inv_mul, one_mul, hD,
      trace_diagonal, smul_eq_mul]
  · rw [hs, det_smul, Fintype.card_fin, Units.val_mul, Units.val_mul, det_mul_comm,
      ← mul_assoc, Units.inv_mul, one_mul, hD, det_diagonal]

/-- **A closed surface group has a Borel–Anosov representation that is not a Hitchin
representation**, in `PGL(3, ℝ)`: a Fuchsian one with a trivial line. -/
theorem exists_isBorelAnosov_not_isHitchinRep (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {gens : Set (FundamentalGroup S x₀)} (hf : gens.Finite) (hgens : Subgroup.closure gens = ⊤) :
    ∃ r : FundamentalGroup S x₀ →* SL(2, ℝ),
      IsDiscreteFaithful ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp r) ∧
        IsBorelAnosov gens (addTrivialLine r) ∧ ¬ IsHitchinRep (addTrivialLine r) := by
  obtain ⟨r₀, hr₀⟩ := QuantumRep.SUn.Hexagon.exists_isDiscreteFaithful_mk_comp hg
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  obtain ⟨r₁, hr₁, hneg⟩ := exists_neg_lift r₀
  let a : Surface.surfaceGroup g := Surface.surfaceGroup.genA ⟨0, by omega⟩
  have ha : e.symm a ≠ 1 := fun h => by
    have h1 := congrArg (Surface.surfaceGroup.ofHandles (g := g) (fun _ => (-1 : ℤˣ)) (fun _ => 1)
      (by simp)) ((map_eq_one_iff _ e.symm.injective).1 h)
    rw [Surface.surfaceGroup.ofHandles_genA, map_one] at h1
    exact absurd h1 (by decide)
  -- the trace of one of the two lifts is less than `-2` at the first generator
  have hlt : ∀ r : Surface.surfaceGroup g →* SL(2, ℝ),
      (QuotientGroup.mk' (Subgroup.center _)).comp r =
        (QuotientGroup.mk' (Subgroup.center _)).comp r₀ → 4 < (r a).1.trace ^ 2 := fun r hr => by
    have h₀ := isDiscreteFaithful_comp_mulEquiv (hr ▸ hr₀) e
    obtain ⟨s, d, hd, hanti, htr, hdet⟩ := exists_trace_eq_of_isPositiveRep hS hg h₀
      (isPositiveRep_self _) ha (A := SpecialLinearGroup.toGL (r a)) (by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, e.apply_symm_apply]
        rfl)
    have h1 : (r a).1.trace = s * (d 0 + d 1) := by simpa [Fin.sum_univ_two] using htr
    have h2 : 1 = s ^ 2 * (d 0 * d 1) := by simpa [Fin.prod_univ_two] using hdet
    have hs : s ≠ 0 := fun hs => by simp [hs] at h2
    have h3 : 0 < s ^ 2 * (d 0 - d 1) ^ 2 :=
      mul_pos (by positivity) (pow_pos (sub_pos.2 (hanti zero_lt_one)) 2)
    rw [h1]
    linear_combination h3 + 4 * h2
  obtain ⟨r, hr, hra⟩ : ∃ r : Surface.surfaceGroup g →* SL(2, ℝ),
      (QuotientGroup.mk' (Subgroup.center _)).comp r =
        (QuotientGroup.mk' (Subgroup.center _)).comp r₀ ∧ (r a).1.trace < -2 := by
    have h0 := hlt r₀ rfl
    rcases lt_or_ge (r₀ a).1.trace 0 with h1 | h1
    · exact ⟨r₀, rfl, by nlinarith⟩
    · refine ⟨r₁, hr₁, ?_⟩
      rw [hneg, SpecialLinearGroup.coe_neg, trace_neg]
      nlinarith
  have h₀ := isDiscreteFaithful_comp_mulEquiv (hr ▸ hr₀) e
  refine ⟨r.comp e.toMonoidHom, h₀, isBorelAnosov_addTrivialLine ?_, fun hH => ?_⟩
  · have := FurtherTheory.isMulTorsionFree_of_surface hS hg x₀
    obtain ⟨K, hK, hcov⟩ := GarsideBaxter.Fuchsian.exists_isCompact_cover_of_surface hS
      (one_le_two.trans hg) x₀ _ h₀.1 h₀.2
    exact isBorelAnosov_of_isPositiveRep h₀ hK (fun M => by
      obtain ⟨γ, N, c, hc, hN, rfl⟩ := hcov M
      exact ⟨γ, N, hN, by rwa [inv_mul_cancel_left]⟩) hf hgens (isPositiveRep_self _)
  · have hpos := ((FurtherTheory.hitchinComponent_eq_connectedComponent hS hg (m := 3) (by omega)
      h₀).2 _).1 hH
    obtain ⟨s, d, hd, -, htr, hdet⟩ := exists_trace_eq_of_isPositiveRep hS hg h₀ hpos ha
      (A := Units.map addLine (SpecialLinearGroup.toGL (r a))) (by
        simp only [addTrivialLine, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_coe, e.apply_symm_apply]
        rfl)
    have h1 : 1 + (r a).1.trace = s * ∑ i, d i := by
      rw [← htr]
      simp [addLine, trace_fin_two, trace_fin_three]
      ring
    have h2 : 1 = s ^ 3 * ∏ i, d i := by
      have h3 := (r a).2
      rw [det_fin_two] at h3
      rw [← hdet]
      simpa [addLine, det_fin_three] using h3.symm
    have hs : 0 < s := by
      by_contra hs
      have h3 := mul_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (n := 3) (by decide) (not_lt.1 hs))
        (Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => (hd i).le)
      linarith
    have h3 := mul_nonneg hs.le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hd i).le)
    linarith

end FurtherNotions.Anosov
