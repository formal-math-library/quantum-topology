/-
The vertical columns over the standard feet, turned about their axes.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.FrontIsotopy
import Canon.Lemmas.FurtherNotions.KirbySteps.Turn
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Transport

/-!
# Columns turned about their axes

Space is cut into the columns `k ≤ x < k + 1`, for integers `k`.  The standard feet lie round the
axes of the columns.  All columns are turned about their axes by the same angle, the even ones to
the left and the odd ones to the right.  As the two feet of a standard handle are mirror images of
each other, this induces a diffeomorphism of the front boundary after the handles are attached.

## Main definitions

* `FurtherNotions.RelativeHandlebody.turnColumns θ`: the columns turned by the angle `θ`.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.isEmbedding_of_turned`: a diffeomorphism of a region that
  turns the two feet of every handle in the same way induces a map of the front boundary.
* `FurtherNotions.RelativeHandlebody.isEmbedding_turnColumns`: this holds for the turned columns when
  all handles are standard.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isotopicB_turnColumns`: then the columns may be
  turned by an isotopy of the framed link.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Diffeomorphisms that turn the feet -/

/-- A diffeomorphism of a region that turns the two feet of every handle in the same way induces a
map of the front boundary. -/
theorem Region.isEmbedding_of_turned {R : Region} {g g' : Space → Space} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (hl : LeftInverse g' g) (hr : RightInverse g' g)
    (hc : ∀ p, g p ∈ R.carrier ↔ p ∈ R.carrier)
    (hF : ∀ φ ∈ R.feet, ∃ ρ : Space ≃ₗᵢ[ℝ] Space, ∀ b, ∀ v ∈ closedBall (0 : Space) 2,
      g (φ b v) = φ b (ρ v)) : R.IsEmbedding R g where
  contDiff := hg
  injective_fderiv p _ := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have e : (fderiv ℝ g' (g p)).comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ Space := by
      rw [← fderiv_comp p (hg'.differentiable hn _) (hg.differentiable hn p), hl.comp_eq_id,
        fderiv_id]
    exact LeftInverse.injective (g := fderiv ℝ g' (g p)) fun v => DFunLike.congr_fun e v
  mem_outside p hp := by
    refine ⟨(hc p).2 hp.1, fun h => hp.2 ?_⟩
    simp only [mem_iUnion] at h ⊢
    obtain ⟨φ, hφ, b, v, hv, e⟩ := h
    obtain ⟨ρ, hρ⟩ := hF φ hφ
    have hv' : ρ.symm v ∈ closedBall (0 : Space) (1 / 2) := by simpa using hv
    refine ⟨φ, hφ, b, ρ.symm v, hv', hl.injective ?_⟩
    rw [hρ b _ (closedBall_subset_closedBall (by norm_num) hv'), ρ.apply_symm_apply, e]
  rel_iff p _ q _ := by
    constructor
    · rintro (e | ⟨φ, hφ, b, v, hv, e, e'⟩)
      · exact Or.inl (hl.injective e)
      · obtain ⟨ρ, hρ⟩ := hF φ hφ
        have hs : ρ.symm v ∈ shell := by simpa [shell] using hv
        refine Or.inr ⟨φ, hφ, b, ρ.symm v, hs, hl.injective ?_, hl.injective ?_⟩
        · rw [hρ b _ (mem_closedBall_of_mem_shell hs), ρ.apply_symm_apply, e]
        · rw [hρ _ _ (mem_closedBall_of_mem_shell (invert_mem_shell hs)), ← Region.invert_map,
            ρ.apply_symm_apply, e']
    · rintro (rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨ρ, hρ⟩ := hF φ hφ
        refine Or.inr ⟨φ, hφ, b, ρ v, by simpa [shell] using hv,
          hρ b v (mem_closedBall_of_mem_shell hv), ?_⟩
        rw [hρ _ _ (mem_closedBall_of_mem_shell (invert_mem_shell hv)), Region.invert_map]
  exists_eq_of_rel p _ q hq _ := by
    refine ⟨g' q, ⟨(hc _).1 (by rw [hr]; exact hq.1), fun h => hq.2 ?_⟩, hr q⟩
    simp only [mem_iUnion] at h ⊢
    obtain ⟨φ, hφ, b, v, hv, e⟩ := h
    obtain ⟨ρ, hρ⟩ := hF φ hφ
    refine ⟨φ, hφ, b, ρ v, by simpa using hv, ?_⟩
    rw [← hρ b v (closedBall_subset_closedBall (by norm_num) hv), e, hr]

/-! ### One column -/

/-- A smooth function that is `1` for `x ≤ 9 / 64` and `0` for `49 / 256 ≤ x`. -/
def columnCut (x : ℝ) : ℝ :=
  Real.smoothTransition ((49 - 256 * x) / 13)

/-- Near the axis of a column the cut-off function is one. -/
theorem columnCut_of_le {x : ℝ} (h : x ≤ 9 / 64) : columnCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Away from the axis of a column the cut-off function is zero. -/
theorem columnCut_of_ge {x : ℝ} (h : 49 / 256 ≤ x) : columnCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The column `k` is turned about its axis: by the angle `θ` near the axis if `k` is even, by `-θ`
if `k` is odd. -/
def turnColumn (k : ℤ) (θ : ℝ) (p : Space) : Space :=
  spin (k + 1 / 2) ((-1) ^ k * θ * columnCut (axisDist (k + 1 / 2) p)) p

variable {k : ℤ} {θ θ' : ℝ} {p : Space}

/-- A point far from the axis of the column is not moved. -/
theorem turnColumn_of_ge (h : 49 / 256 ≤ axisDist (k + 1 / 2) p) : turnColumn k θ p = p := by
  rw [turnColumn, columnCut_of_ge h, mul_zero, spin_zero]

/-- A point whose first coordinate is at least `7 / 16` away from that of the axis is not moved. -/
theorem turnColumn_of_le_abs (h : 7 / 16 ≤ |p 0 - (k + 1 / 2)|) : turnColumn k θ p = p := by
  refine turnColumn_of_ge ?_
  rw [axisDist, ← sq_abs]
  nlinarith [sq_nonneg (p 1)]

/-- Two turns of a column are one turn by the sum of the angles. -/
theorem turnColumn_turnColumn : turnColumn k θ (turnColumn k θ' p) = turnColumn k (θ' + θ) p := by
  simp only [turnColumn, axisDist_spin, spin_spin]
  congr 1
  ring

/-- The turn of a column is smooth in the angle and the point. -/
theorem contDiff_turnColumn (k : ℤ) : ContDiff ℝ ∞ fun q : ℝ × Space => turnColumn k q.1 q.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun q : ℝ × Space =>
      (-1) ^ k * q.1 * columnCut (axisDist (k + 1 / 2) q.2) :=
    (contDiff_const.mul contDiff_fst).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul
        ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2)))).div_const _))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add (((h 0).sub contDiff_const).mul hθ.cos)).sub ((h 1).mul hθ.sin)
  · exact (((h 0).sub contDiff_const).mul hθ.sin).add ((h 1).mul hθ.cos)
  · exact h 2

/-! ### All columns -/

/-- A number is at most `1 / 2` away from the middle of its unit interval. -/
theorem abs_sub_floor_le (x : ℝ) : |x - (⌊x⌋ + 1 / 2)| ≤ 1 / 2 :=
  abs_le.2 ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

/-- All columns are turned about their axes. -/
def turnColumns (θ : ℝ) (p : Space) : Space :=
  turnColumn ⌊p 0⌋ θ p

/-- On the column `k` and a little beyond it, the turn of all columns is that of this column. -/
theorem turnColumns_eq (h : |p 0 - (k + 1 / 2)| < 9 / 16) :
    turnColumns θ p = turnColumn k θ p := by
  obtain hk | hk := eq_or_ne ⌊p 0⌋ k
  · rw [turnColumns, hk]
  have h1 : (1 : ℝ) ≤ |(⌊p 0⌋ : ℝ) - k| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
  have h2 := abs_sub_floor_le (p 0)
  have h3 : |(⌊p 0⌋ : ℝ) - k| ≤ |p 0 - (k + 1 / 2)| + |p 0 - (⌊p 0⌋ + 1 / 2)| := by
    refine le_trans (le_of_eq ?_) (abs_sub _ _)
    congr 1
    ring
  rw [turnColumns, turnColumn_of_le_abs (by linarith), turnColumn_of_le_abs (by linarith)]

/-- The turn of all columns is smooth in the angle and the point. -/
theorem contDiff_turnColumns : ContDiff ℝ ∞ fun q : ℝ × Space => turnColumns q.1 q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  refine (contDiff_turnColumn ⌊q.2 0⌋).contDiffAt.congr_of_eventuallyEq ?_
  have hc : Continuous fun z : ℝ × Space => |z.2 0 - (⌊q.2 0⌋ + 1 / 2)| := by fun_prop
  refine (hc.continuousAt.eventually_lt continuousAt_const ?_).mono fun z hz => turnColumns_eq hz
  exact (abs_sub_floor_le _).trans_lt (by norm_num)

/-- Two turns of all columns are one turn by the sum of the angles. -/
theorem turnColumns_turnColumns : turnColumns θ (turnColumns θ' p) = turnColumns (θ' + θ) p := by
  have h : |turnColumns θ' p 0 - (⌊p 0⌋ + 1 / 2)| < 9 / 16 := by
    rw [turnColumns]
    obtain h | h := le_or_gt (49 / 256) (axisDist (⌊p 0⌋ + 1 / 2) p)
    · rw [turnColumn_of_ge h]
      linarith [abs_sub_floor_le (p 0)]
    · refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      rw [← axisDist_spin, axisDist] at h
      exact ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt h).trans (by norm_num)
  rw [turnColumns_eq h, turnColumns, turnColumn_turnColumn, turnColumns]

/-- The turn by the angle zero moves nothing. -/
theorem turnColumns_zero (p : Space) : turnColumns 0 p = p := by
  rw [turnColumns, turnColumn, mul_zero, zero_mul, spin_zero]

/-- The turn of the columns keeps the heights. -/
theorem turnColumns_apply_two (θ : ℝ) (p : Space) : turnColumns θ p 2 = p 2 :=
  rfl

/-- Near its axis a column is turned as a rigid body. -/
theorem turnColumns_of_le {k : ℤ} (h : axisDist (k + 1 / 2) p ≤ 9 / 64) :
    turnColumns θ p = spin (k + 1 / 2) ((-1) ^ k * θ) p := by
  rw [turnColumns_eq (k := k), turnColumn, columnCut_of_le h, mul_one]
  refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
  rw [axisDist] at h
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans h).trans_lt (by norm_num)

/-! ### The feet -/

/-- The rotation by the angle `θ` about the vertical axis through the origin. -/
def axialRotation (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := spin 0 θ
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp <;> ring
      norm_map' := fun v => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Real.norm_eq_abs, sq_abs, spin_apply_zero, spin_apply_one, spin_apply_two]
        linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ } rfl

/-- The rotation about the vertical axis through the origin is the spin about this axis. -/
theorem axialRotation_apply (θ : ℝ) (v : Space) : axialRotation θ v = spin 0 θ v :=
  rfl

/-- The feet of the standard handles are turned as rigid bodies, both in the same way. -/
theorem turnColumns_standardFoot (θ : ℝ) (i : ℕ) (z : ℝ) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) :
    turnColumns θ (standardFoot i z b v) = standardFoot i z b (axialRotation θ v) := by
  have h0 := sq_le_sq.2 ((abs_apply_le hv 0).trans (le_abs_self 2))
  have h1 := sq_le_sq.2 ((abs_apply_le hv 1).trans (le_abs_self 2))
  have hb : axisDist ((2 * i + b.toNat : ℤ) + 1 / 2) (standardFoot i z b v) =
      (v 0 ^ 2 + v 1 ^ 2) / 64 := by
    cases b <;> simp [axisDist, standardFoot] <;> ring
  rw [turnColumns_of_le (k := 2 * i + b.toNat) (by rw [hb]; linarith), axialRotation_apply]
  have he : (-1 : ℝ) ^ (2 * i : ℤ) = 1 := (even_two_mul _).neg_one_zpow
  have ho : (-1 : ℝ) ^ (2 * i + 1 : ℤ) = -1 := (even_two_mul _).add_one.neg_one_zpow
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot, he, ho] <;> ring

/-- When all handles are standard, the turned columns induce a map of the front boundary. -/
theorem isEmbedding_turnColumns {s t : ℕ} (V : OneHandlebody s t)
    (hV : ∀ φ ∈ V.region.feet, ∃ i z, φ = standardFoot i z) (θ : ℝ) :
    V.region.IsEmbedding V.region (turnColumns θ) := by
  have hc : ∀ θ, ContDiff ℝ ∞ (turnColumns θ) := fun θ => by
    have h := contDiff_turnColumns.comp (contDiff_prodMk_right (F := Space) θ)
    exact h
  refine Region.isEmbedding_of_turned (hc θ) (hc (-θ)) (fun p => ?_) (fun p => ?_)
    (fun p => ?_) fun φ hφ => ?_
  · rw [turnColumns_turnColumns, add_neg_cancel, turnColumns_zero]
  · rw [turnColumns_turnColumns, neg_add_cancel, turnColumns_zero]
  · rw [V.mem_region_carrier, V.mem_region_carrier, turnColumns_apply_two]
  · obtain ⟨i, z, rfl⟩ := hV φ hφ
    exact ⟨axialRotation θ, fun b v hv => turnColumns_standardFoot θ i z b hv⟩

/-- When all handles are standard, the columns may be turned by an isotopy of the framed link. -/
theorem Handlebody.exists_isotopicB_turnColumns {s t : ℕ} (W : Handlebody s t)
    (hW : ∀ φ ∈ W.region.feet, ∃ i z, φ = standardFoot i z) (θ : ℝ) :
    ∃ L, W.link.IsotopicB L ∧ (W.withLink L).trace = turnColumns θ '' W.trace := by
  have hE := isEmbedding_turnColumns W.toOneHandlebody hW
  have hG : ContDiff ℝ ∞ fun q : ℝ × Space => turnColumns (q.1 * θ) q.2 := by
    have h := contDiff_turnColumns.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd :
      ContDiff ℝ ∞ fun q : ℝ × Space => (q.1 * θ, q.2))
    exact h
  have hB := Region.IsEmbedding.bandIsotopic_mapLink hG (fun u => hE (u * θ)) W.link
  have h0 : (hE (0 * θ)).mapLink W.link = W.link := by
    refine FramedLink.ext (Region.trace_injective _ ?_)
    rw [Region.IsEmbedding.trace_mapLink, zero_mul, funext turnColumns_zero, image_id']
  rw [h0] at hB
  refine ⟨_, hB.isotopic, ((hE _).trace_mapLink _).trans ?_⟩
  rw [one_mul]
  rfl

end FurtherNotions.RelativeHandlebody

end
