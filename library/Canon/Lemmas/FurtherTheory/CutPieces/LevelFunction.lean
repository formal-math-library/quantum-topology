/-
A function with the boundary circles of disjoint bands as a regular level.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Canon.Lemmas.Topology.CylinderPlane

/-!
# A level function for disjoint bands

## Main results

* `FurtherTheory.CutPieces.exists_levelFunction`: a smooth function which is positive exactly in
  the bands `|t| < 1` of disjoint annuli and has their boundary circles as a regular level.
-/

open Set Function Topology Homeomorph
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CutPieces

open Surface.FiniteOrderSimple

/-- The height of the band on an annulus: positive for `|t| < 1`, minus one for `2 ≤ t ^ 2`. -/
def bandHeight (t : ℝ) : ℝ :=
  saturation (1 - t ^ 2)

/-- The height of the band is smooth. -/
theorem contDiff_bandHeight : ContDiff ℝ ∞ bandHeight :=
  contDiff_saturation.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Off the band the height is minus one. -/
theorem bandHeight_of_two_le {t : ℝ} (h : 2 ≤ t ^ 2) : bandHeight t = -1 :=
  saturation_of_le_neg_one (by linarith)

/-- The height is at most zero exactly off the open band. -/
theorem bandHeight_nonpos_iff {t : ℝ} : bandHeight t ≤ 0 ↔ t ∉ Ioo (-1 : ℝ) 1 := by
  have h : t ∈ Ioo (-1 : ℝ) 1 ↔ 0 < 1 - t ^ 2 := by
    rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, sub_pos]
  rw [h]
  refine ⟨fun h0 h1 => not_lt.2 h0 (saturation_pos h1), fun h1 => ?_⟩
  rcases (not_lt.1 h1).eq_or_lt with h2 | h2
  · rw [bandHeight, h2, saturation_of_sq_le (by norm_num)]
  · exact (saturation_neg h2).le

/-- The height is zero exactly on the boundary circles. -/
theorem bandHeight_eq_zero_iff {t : ℝ} : bandHeight t = 0 ↔ t ^ 2 = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy (1 - t ^ 2) 0 with h' | h' | h'
    · exact absurd h (saturation_neg h').ne
    · linarith
    · exact absurd h (saturation_pos h').ne'
  · intro h
    rw [bandHeight, h, sub_self, saturation_of_sq_le (by norm_num)]

/-- On the boundary circles the derivative of the height is not zero. -/
theorem deriv_bandHeight_ne_zero {t : ℝ} (h : t ^ 2 = 1) : deriv bandHeight t ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_sub 1
  have h2 : HasDerivAt saturation 1 (1 - t ^ 2) := by
    rw [h, sub_self]
    exact hasDerivAt_saturation_zero
  have h3 : HasDerivAt bandHeight (1 * -(2 * t)) t := h2.comp t h1
  rw [h3.deriv]
  intro h4
  have h5 : t = 0 := by linarith
  rw [h5] at h
  norm_num at h

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- One band in an annulus which is smooth for `|t| ≤ 2`: the height, one more than on the annulus
and zero elsewhere, is smooth. -/
theorem contMDiff_extend_bandHeight {b : Circle × ℝ → X} (hb : IsOpenEmbedding b)
    (hloc : ∀ w : ℂ, w ≠ 0 → |Real.log ‖w‖| ≤ 2 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => b (toCylinder w)) w) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (extend b (fun p => bandHeight p.2 + 1) 0) := by
  intro x
  by_cases hx : x ∈ b '' (univ ×ˢ Icc (-2 : ℝ) 2)
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    have hw : toPlane p ≠ 0 := toPlane_ne_zero p
    have h := hloc (toPlane p) hw (by rw [norm_toPlane, Real.log_exp]; exact abs_le.2 hp)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        (extend b (fun p => bandHeight p.2 + 1) 0 ∘ fun w => b (toCylinder w)) (toPlane p) := by
      have h2 : (extend b (fun p => bandHeight p.2 + 1) 0 ∘ fun w => b (toCylinder w)) =
          fun w => bandHeight (Real.log ‖w‖) + 1 :=
        funext fun w => hb.injective.extend_apply _ _ _
      rw [h2, contMDiffAt_iff_contDiffAt]
      exact (contDiff_bandHeight.contDiffAt.comp _
        ((contDiffAt_norm ℝ hw).log (norm_ne_zero_iff.2 hw))).add contDiffAt_const
    have h3 := h.contMDiffAt_comp_iff.1 h1
    rwa [show b (toCylinder (toPlane p)) = b p by rw [toCylinder_toPlane]] at h3
  · have hc : IsClosed (b '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
      ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    by_cases hyr : ∃ p, b p = y
    · obtain ⟨p, rfl⟩ := hyr
      rw [hb.injective.extend_apply, bandHeight_of_two_le, neg_add_cancel]
      by_contra! h
      exact hy ⟨p, ⟨mem_univ _, by constructor <;> nlinarith⟩, rfl⟩
    · exact extend_apply' _ _ _ hyr

/-- **A level function for disjoint bands.**  For disjoint annuli in a surface, smooth for
`|t| ≤ 2`, some smooth function is positive exactly in the open bands `|t| < 1` and has their
boundary circles as a regular level. -/
theorem exists_levelFunction {ι : Type*} [Finite ι] {b : ι → Circle × ℝ → X}
    (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hloc : ∀ i, ∀ w : ℂ, w ≠ 0 → |Real.log ‖w‖| ≤ 2 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => b i (toCylinder w)) w) :
    ∃ f : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, f x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      {x | f x ≤ 0} = (⋃ i, b i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧
      {x | f x = 0} = ⋃ i, b i '' {p | p.2 ^ 2 = 1} := by
  classical
  have := Fintype.ofFinite ι
  let f : X → ℝ := fun x => ∑ i, extend (b i) (fun p => bandHeight p.2 + 1) 0 x - 1
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    (contMDiff_finsetSum fun i _ => contMDiff_extend_bandHeight (hb i) (hloc i)).sub
      contMDiff_const
  have hfb : ∀ i p, f (b i p) = bandHeight p.2 := fun i p => by
    have h : ∀ j, j ≠ i → extend (b j) (fun p => bandHeight p.2 + 1) 0 (b i p) = 0 := fun j hj =>
      extend_apply' _ _ _ fun ⟨q, hq⟩ => disjoint_left.1 (hd hj) ⟨q, hq⟩ ⟨p, rfl⟩
    simp only [f]
    rw [Finset.sum_eq_single i (fun j _ hj => h j hj) (by simp), (hb i).injective.extend_apply]
    ring
  have hfo : ∀ x, (∀ i, x ∉ range (b i)) → f x = -1 := fun x hx => by
    have h : ∀ i, extend (b i) (fun p => bandHeight p.2 + 1) 0 x = 0 := fun i =>
      extend_apply' _ _ _ (hx i)
    simp [f, h]
  refine ⟨f, hf, fun x hx hdf => ?_, ?_, ?_⟩
  · obtain ⟨i, p, rfl⟩ : ∃ i p, b i p = x := by
      by_contra! h
      exact absurd ((hfo x fun i ⟨p, hp⟩ => h i p hp).symm.trans hx) (by norm_num)
    rw [hfb, bandHeight_eq_zero_iff] at hx
    have hw : toPlane p ≠ 0 := toPlane_ne_zero p
    have habs : |p.2| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hφ := hloc i (toPlane p) hw (by rw [norm_toPlane, Real.log_exp]; exact habs)
    -- differentiate along the vertical line of the annulus
    have hray : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => toPlane (p.1, t)) p.2 := by
      rw [mdifferentiableAt_iff_differentiableAt]
      change DifferentiableAt ℝ (fun t : ℝ => (Real.exp t : ℂ) * (p.1 : ℂ)) p.2
      exact ((Real.hasDerivAt_exp _).ofReal_comp.mul_const _).differentiableAt
    have hv : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => b i (p.1, t)) p.2 := by
      have h1 := (hφ.mdifferentiableAt (by simp)).comp p.2 hray
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [comp_apply, toCylinder_toPlane]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ fun t : ℝ => b i (p.1, t)) p.2 = 0 := by
      rw [mfderiv_comp p.2 (hf.mdifferentiableAt (by simp)) hv, hdf]
      rfl
    rw [show (f ∘ fun t : ℝ => b i (p.1, t)) = bandHeight from funext fun t => hfb i (p.1, t),
      mfderiv_eq_fderiv] at h1
    exact deriv_bandHeight_ne_zero hx (by rw [← fderiv_apply_one_eq_deriv, h1]; rfl)
  · ext x
    by_cases h : ∃ i p, b i p = x
    · obtain ⟨i, p, rfl⟩ := h
      rw [mem_ofPred_eq, hfb, bandHeight_nonpos_iff, mem_compl_iff, not_iff_not, mem_iUnion]
      refine ⟨fun h => ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩, ?_⟩
      rintro ⟨j, q, ⟨-, hq⟩, hqp⟩
      obtain rfl : j = i := by
        by_contra hj
        exact disjoint_left.1 (hd hj) ⟨q, hqp⟩ ⟨p, rfl⟩
      exact (hb j).injective hqp ▸ hq
    · push Not at h
      refine iff_of_true ?_ ?_
      · rw [mem_ofPred_eq, hfo x fun i ⟨p, hp⟩ => h i p hp]
        norm_num
      · rw [mem_compl_iff, mem_iUnion]
        rintro ⟨i, p, -, hp⟩
        exact h i p hp
  · ext x
    by_cases h : ∃ i p, b i p = x
    · obtain ⟨i, p, rfl⟩ := h
      rw [mem_ofPred_eq, hfb, bandHeight_eq_zero_iff, mem_iUnion]
      refine ⟨fun h => ⟨i, p, h, rfl⟩, ?_⟩
      rintro ⟨j, q, hq, hqp⟩
      obtain rfl : j = i := by
        by_contra hj
        exact disjoint_left.1 (hd hj) ⟨q, hqp⟩ ⟨p, rfl⟩
      exact (hb j).injective hqp ▸ hq
    · push Not at h
      refine iff_of_false ?_ ?_
      · rw [mem_ofPred_eq, hfo x fun i ⟨p, hp⟩ => h i p hp]
        norm_num
      · rw [mem_iUnion]
        rintro ⟨i, p, -, hp⟩
        exact h i p hp

end FurtherTheory.CutPieces

end
