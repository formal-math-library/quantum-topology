/-
Sets of infinite volume that are disjoint from their translates by the stabiliser of the region
above a congruence family of hemispheres.
-/
import Canon.Lemmas.Hyperbolic.CongruenceSpheres
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# The orbit space of hyperbolic 3-space by the stabiliser of the congruence region

The stabiliser of the region above the congruence family of hemispheres has infinite index in the
congruence group of level `5`: the powers of a parabolic element with fixed point `0` lie in
different cosets.  So the orbit space of hyperbolic 3-space by the stabiliser has infinite volume,
while that of the region has finite volume.

## Main results

* `Hyperbolic.CongruenceSpheres.exists_volume_eq_top`: a measurable set of infinite volume that is
  disjoint from its translates by the stabiliser.
* `Hyperbolic.CongruenceSpheres.exists_fundamentalSet`: a measurable part of the region of finite
  volume that is disjoint from its translates and meets every orbit in the region.
-/

open Matrix Complex Set MeasureTheory
open scoped ComplexConjugate Pointwise Topology

noncomputable section

namespace Hyperbolic.CongruenceSpheres

open UpperHalfSpace

/-- The parabolic matrix with first column `(1, 5 n)` and second column `(0, 1)`. -/
def lower (n : ℤ) : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1, 0; 5 * (n : GaussianInt), 1], by simp [Matrix.det_fin_two]⟩

/-- The parabolic matrices multiply as their entries add. -/
theorem lower_mul (m n : ℤ) : lower m * lower n = lower (m + n) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change (!![(1 : GaussianInt), 0; 5 * (m : GaussianInt), 1] *
    !![(1 : GaussianInt), 0; 5 * (n : GaussianInt), 1]) i j =
    !![(1 : GaussianInt), 0; 5 * ((m + n : ℤ) : GaussianInt), 1] i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The parabolic matrices are congruent to the identity modulo `5`. -/
theorem lower_mem (n : ℤ) : lower n ∈ kernelFive := by
  refine MonoidHom.mem_ker.2 (Subtype.ext (Matrix.ext fun i j => ?_))
  change reduce (!![(1 : GaussianInt), 0; 5 * (n : GaussianInt), 1] i j) = _
  have h5 : reduce 5 = 0 := by rw [reduce_apply]; decide
  fin_cases i <;> fin_cases j <;> simp [h5]

/-- The parabolic isometry with fixed point `0`. -/
def shear (n : ℤ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  (moebius.comp Picard.toSL) (lower n)

/-- The parabolic isometries compose as their entries add. -/
theorem shear_mul (m n : ℤ) : shear m * shear n = shear (m + n) := by
  rw [shear, shear, ← map_mul, lower_mul, shear]

/-- The parabolic isometries lie in the congruence group. -/
theorem shear_mem (n : ℤ) : shear n ∈ levelFive := ⟨_, lower_mem n, rfl⟩

/-- Only the identity among the parabolic isometries maps the region to itself: the others move the
point above `0` at height `1` below the unit hemisphere. -/
theorem eq_zero_of_shear_mem {n : ℤ} (h : shear n ∈ stabilizer) : n = 0 := by
  have h1 : shear n basePoint ∈ domain :=
    h.2 ▸ mem_image_of_mem _ (mem_domain_of_one_le_t basePoint_t.ge)
  have hx : ((1, 0, -1) : ℤ × GaussianInt × ℤ) ∈ family := by
    refine ⟨by simp, by simp, by simp, by simp, by simp⟩
  have h2 := h1 _ hx
  rw [shear, MonoidHom.comp_apply, moebius_apply, form_smul, ← mul_div_assoc,
    le_div_iff₀ (denom_pos _ _), zero_mul] at h2
  have h3 : form (act (lower n) (1, 0, -1)) basePoint = -(25 * (n : ℝ) ^ 2) := by
    have e00 : lower n 0 0 = 1 := rfl
    have e01 : lower n 0 1 = 0 := rfl
    have e10 : lower n 1 0 = 5 * (n : GaussianInt) := rfl
    have e11 : lower n 1 1 = 1 := rfl
    simp [form, act, e00, e01, e10, e11, basePoint_z, basePoint_t, Zsqrtd.norm_def]
    ring
  rw [h3] at h2
  have h4 : (n : ℝ) ^ 2 ≤ 0 := by
    push_cast at h2
    linarith
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))

/-- The parabolic isometry with entry `0` is the identity. -/
theorem shear_zero : shear 0 = 1 := by
  have h := shear_mul 0 0
  rw [add_zero] at h
  exact mul_eq_left.1 h

/-- Each point has a neighbourhood that is disjoint from its translates by the congruence group. -/
theorem exists_nhds_disjoint (p : UpperHalfSpace) : ∃ U ∈ 𝓝 p, ∀ g ∈ levelFive,
    (g '' U ∩ U).Nonempty → g = 1 := by
  let S : CompleteStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) :=
    ⟨Picard.isomGamma, Picard.eq_one_of_mem_isomGamma_of_fixed,
      Picard.finite_closedBall_inter, Homeomorph.refl _⟩
  obtain ⟨U, hU, h⟩ := S.proj_isQuotientCoveringMap.disjoint p
  exact ⟨U, hU, fun g hg hne =>
    congrArg Subtype.val (h (⟨g, levelFive_le_isomGamma hg⟩ : S.Γ) hne)⟩

/-- The congruence group is countable. -/
theorem countable_levelFive : Countable levelFive := by
  have := countable_gaussianInt
  have : Countable (SpecialLinearGroup (Fin 2) GaussianInt) :=
    Subtype.val_injective.countable (β := Fin 2 → Fin 2 → GaussianInt)
  refine Function.Surjective.countable (f := fun γ : kernelFive =>
    (⟨(moebius.comp Picard.toSL) γ, γ, γ.2, rfl⟩ : levelFive)) ?_
  rintro ⟨_, γ, hγ, rfl⟩
  exact ⟨⟨γ, hγ⟩, rfl⟩

/-- **The orbit space of hyperbolic 3-space by the stabiliser has infinite volume**: some measurable
set of infinite volume is disjoint from its translates. -/
theorem exists_volume_eq_top : ∃ B : Set UpperHalfSpace, MeasurableSet B ∧
    (∀ g ∈ stabilizer, g ≠ 1 → Disjoint (g '' B) B) ∧ volume B = ⊤ := by
  have := countable_levelFive
  have : ContinuousConstSMul levelFive UpperHalfSpace := ⟨fun g => g.1.continuous⟩
  obtain ⟨F, hFm, hF⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := levelFive) (E := UpperHalfSpace) fun p => by
      obtain ⟨U, hU, h⟩ := exists_nhds_disjoint p
      exact ⟨U, hU, fun g hg => Subtype.ext (h g g.2 hg)⟩
  have hdisj : ∀ g ∈ levelFive, (g '' F ∩ F).Nonempty → g = 1 := by
    rintro g hg ⟨_, ⟨p, hp, rfl⟩, hgp⟩
    exact congrArg Subtype.val ((hF p).unique (y₁ := ⟨g, hg⟩) (y₂ := 1) hgp (by rwa [one_smul]))
  have himage : ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, MeasurableSet (g '' F) := fun g =>
    g.toHomeomorph.measurableEmbedding.measurableSet_image.2 hFm
  have hpos : volume F ≠ 0 := fun h0 => by
    have h1 : (univ : Set UpperHalfSpace) ⊆ ⋃ g : levelFive, g.1 '' F := fun p _ => by
      obtain ⟨g, hg, -⟩ := hF p
      exact mem_iUnion.2 ⟨g⁻¹, _, hg, g.1.symm_apply_apply p⟩
    have h2 : volume domain = 0 := measure_mono_null (fun p _ => h1 (mem_univ p))
      (measure_iUnion_null fun g => by rw [volume_image_isometryEquiv, h0])
    exact absurd (volume_domain.symm.trans h2) ENNReal.top_ne_zero
  have hpair : ∀ {m n : ℤ} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}, g ∈ levelFive →
      (g '' (shear m '' F) ∩ shear n '' F).Nonempty → g = shear (n - m) := by
    rintro m n g hg ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, h⟩
    have h1 : shear (-n) * (g * shear m) = 1 :=
      hdisj _ (mul_mem (shear_mem _) (mul_mem hg (shear_mem m))) ⟨q, ⟨p, hp, by
        rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← h, ← IsometryEquiv.mul_apply,
          shear_mul, neg_add_cancel, shear_zero]
        rfl⟩, hq⟩
    calc g = shear n * (shear (-n) * (g * shear m)) * shear (-m) := by
          rw [← mul_assoc, shear_mul, add_neg_cancel, shear_zero, one_mul, mul_assoc, shear_mul,
            add_neg_cancel, shear_zero, mul_one]
      _ = shear (n - m) := by rw [h1, mul_one, shear_mul, sub_eq_add_neg]
  refine ⟨⋃ n : ℤ, shear n '' F, .iUnion fun n => himage _, fun g hg hne => ?_, ?_⟩
  · rw [image_iUnion, disjoint_iUnion_left]
    refine fun m => disjoint_iUnion_right.2 fun n => ?_
    by_contra h
    have h1 := hpair hg.1 (not_disjoint_iff_nonempty_inter.1 h)
    rw [h1] at hg
    rw [h1, eq_zero_of_shear_mem hg] at hne
    exact hne shear_zero
  · rw [measure_iUnion (fun m n hmn => ?_) fun n => himage _]
    · simp only [volume_image_isometryEquiv]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
    · by_contra h
      have h1 := hpair (g := 1) (one_mem _) (m := m) (n := n) (by
        rw [show ((1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) : UpperHalfSpace → UpperHalfSpace) = id
          from rfl, image_id]
        exact not_disjoint_iff_nonempty_inter.1 h)
      exact hmn (sub_eq_zero.1 (eq_zero_of_shear_mem (h1 ▸ one_mem _))).symm

/-- **A fundamental set of finite volume**: a measurable part of the region that is disjoint from
its translates by the stabiliser and meets every orbit in the region. -/
theorem exists_fundamentalSet : ∃ F ⊆ domain, MeasurableSet F ∧
    (∀ g ∈ stabilizer, g ≠ 1 → Disjoint (g '' F) F) ∧ (∀ p ∈ domain, ∃ g ∈ stabilizer, g p ∈ F) ∧
      volume F < ⊤ := by
  have : ContinuousConstSMul stabilizer UpperHalfSpace := ⟨fun g => g.1.continuous⟩
  obtain ⟨E, hEm, hE⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem
    (G := stabilizer) (E := UpperHalfSpace) fun p => by
      obtain ⟨U, hU, h⟩ := exists_nhds_disjoint p
      exact ⟨U, hU, fun g hg => Subtype.ext (h g g.2.1 hg)⟩
  obtain ⟨V, hV, hle⟩ := exists_volume_bound
  have hm : MeasurableSet (E ∩ domain) := hEm.inter isClosed_domain.measurableSet
  have hd : ∀ g ∈ stabilizer, g ≠ 1 → Disjoint (g '' (E ∩ domain)) (E ∩ domain) := by
    refine fun g hg hne => disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hgp
    exact hne (congrArg Subtype.val
      ((hE p).unique (y₁ := ⟨g, hg⟩) (y₂ := 1) hgp.1 (by rw [one_smul]; exact hp.1)))
  refine ⟨E ∩ domain, inter_subset_right, hm, hd, fun p hp => ?_,
    (hle _ hm inter_subset_right hd).trans_lt hV⟩
  obtain ⟨g, hg, -⟩ := hE p
  exact ⟨g, g.2, hg, g.2.2 ▸ mem_image_of_mem g.1 hp⟩

end Hyperbolic.CongruenceSpheres
