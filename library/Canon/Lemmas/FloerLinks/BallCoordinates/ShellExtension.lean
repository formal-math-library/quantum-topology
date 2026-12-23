/-
Coordinates of a shell extended beyond both its spheres.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.Manifold.SphereCone

/-!
# Coordinates of a shell

A map smooth on the closed shell `1/2 ≤ ‖x‖ ≤ 1` of `ℝ⁴` extends smoothly off the origin.  So
product coordinates `S³ × [0, 1] → ℝ⁴` extend to a diffeomorphism of open sets around the shell,
and so have a smooth inverse in the space.

## Main definitions and results

* `FloerLinks.Ball.roundShell`: the closed shell between the radii one half and one.

* `FloerLinks.Ball.exists_contDiffOn_eqOn_shell`: the extension.
* `FloerLinks.Ball.exists_shell_partialHomeomorph`: the diffeomorphism.
-/

open Set Function Metric Module Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed shell between the radii one half and one. -/
def roundShell : Set E₄ :=
  {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- A map smooth on the shell that vanishes near its inner sphere extends to the space. -/
theorem exists_contDiff_eqOn_shell_of_eq_zero {f : E₄ → E₄} (hf : ContDiffOn ℝ ∞ f roundShell) {c : ℝ}
    (hc : 1 / 4 < c) (h0 : ∀ x ∈ roundShell, ‖x‖ ^ 2 < c → f x = 0) :
    ∃ g : E₄ → E₄, ContDiff ℝ ∞ g ∧ EqOn g f roundShell := by
  classical
  set h : E₄ → E₄ := fun x => if 1 / 2 ≤ ‖x‖ then f x else 0 with hh
  have hs : ContDiffOn ℝ ∞ h (closedBall 0 1) := fun x hx => by
    by_cases hxc : ‖x‖ ^ 2 < c
    · have he : ∀ y ∈ closedBall (0 : E₄) 1, ‖y‖ ^ 2 < c → h y = 0 := fun y hy hyc => by
        simp only [hh]
        split_ifs with h'
        · exact h0 y ⟨h', mem_closedBall_zero_iff.1 hy⟩ hyc
        · rfl
      refine (contDiffWithinAt_const (c := (0 : E₄))).congr_of_eventuallyEq ?_ (he x hx hxc)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hxc)] with y hy hyc
      exact he y hy hyc
    · have hx2 : 1 / 2 < ‖x‖ := by nlinarith [norm_nonneg x, not_lt.1 hxc]
      refine ((hf x ⟨hx2.le, mem_closedBall_zero_iff.1 hx⟩).mono_of_mem_nhdsWithin ?_
        ).congr_of_eventuallyEq ?_ (if_pos hx2.le)
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hx2)] with y hy hy2
        exact ⟨le_of_lt hy2, mem_closedBall_zero_iff.1 hy⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hx2)] with y hy2
        exact if_pos (le_of_lt hy2)
  obtain ⟨g, hg, hgh⟩ := LinkedBall.exists_contDiff_eqOn_closedBall hs
  exact ⟨g, hg, fun x hx => (hgh (mem_closedBall_zero_iff.2 hx.2)).trans (if_pos hx.1)⟩

/-- The inversion that exchanges the spheres of radii one half and one. -/
theorem shellInversion_mem {x : E₄} (hx : x ∈ roundShell) :
    (2 * ‖x‖ ^ 2)⁻¹ • x ∈ roundShell ∧
      (2 * ‖(2 * ‖x‖ ^ 2)⁻¹ • x‖ ^ 2)⁻¹ • (2 * ‖x‖ ^ 2)⁻¹ • x = x := by
  have hn : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
  have he : ‖(2 * ‖x‖ ^ 2)⁻¹ • x‖ = (2 * ‖x‖)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [he, one_div]
    exact inv_anti₀ (by positivity) (by linarith [hx.2])
  · rw [he]
    exact inv_le_one_of_one_le₀ (by linarith [hx.1])
  · rw [he, smul_smul]
    convert one_smul ℝ x using 2
    field_simp

/-- **Extension from the shell.**  A map smooth on the closed shell extends smoothly off the
origin. -/
theorem exists_contDiffOn_eqOn_shell {f : E₄ → E₄} (hf : ContDiffOn ℝ ∞ f roundShell) :
    ∃ g : E₄ → E₄, ContDiffOn ℝ ∞ g {0}ᶜ ∧ EqOn g f roundShell := by
  set χ : E₄ → ℝ := fun x => Real.smoothTransition (10 * ‖x‖ ^ 2 - 4)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  set J : E₄ → E₄ := fun x => (2 * ‖x‖ ^ 2)⁻¹ • x
  have hJ : ∀ x : E₄, x ≠ 0 → ContDiffAt ℝ ∞ J x := fun x hx =>
    ((contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)).inv (by simpa using hx)).smul contDiffAt_id
  have hne : ∀ x ∈ roundShell, x ≠ 0 := fun x hx h => by
    have := hx.1
    rw [h, norm_zero] at this
    norm_num at this
  obtain ⟨g₁, hg₁, h₁⟩ := exists_contDiff_eqOn_shell_of_eq_zero
    (f := fun x => χ x • f x) (hχ.contDiffOn.smul hf) (c := 2 / 5) (by norm_num) fun x _ hx => by
      have : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      show χ x • f x = 0
      rw [this, zero_smul]
  obtain ⟨g₂, hg₂, h₂⟩ := exists_contDiff_eqOn_shell_of_eq_zero
    (f := fun x => (1 - χ (J x)) • f (J x))
    ((contDiff_const.sub hχ).comp_contDiffOn (fun x hx => (hJ x (hne x hx)).contDiffWithinAt)
      |>.smul (hf.comp (fun x hx => (hJ x (hne x hx)).contDiffWithinAt)
        fun x hx => (shellInversion_mem hx).1))
    (c := 1 / 2) (by norm_num) fun x hx hx2 => by
      have hn : 0 < ‖x‖ := norm_pos_iff.2 (hne x hx)
      have : χ (J x) = 1 := Real.smoothTransition.one_of_one_le (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
        rw [le_sub_iff_add_le, ← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀
          (by positivity)]
        nlinarith)
      show (1 - χ (J x)) • f (J x) = 0
      rw [this, sub_self, zero_smul]
  refine ⟨fun x => g₁ x + g₂ (J x), fun x hx => (hg₁.contDiffAt.add
    (hg₂.contDiffAt.comp x (hJ x hx))).contDiffWithinAt, fun x hx => ?_⟩
  obtain ⟨hJA, hJJ⟩ := shellInversion_mem hx
  show g₁ x + g₂ (J x) = f x
  rw [h₁ hx, h₂ hJA]
  show χ x • f x + (1 - χ (J (J x))) • f (J (J x)) = f x
  rw [show J (J x) = x from hJJ]
  module

/-- **Coordinates of a shell in the space.**  Product coordinates of a shell extend to a
diffeomorphism of open sets around the round shell. -/
theorem exists_shell_partialHomeomorph {E : sphere (0 : E₄) 1 × ℝ → E₄}
    (hE : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ E (univ ×ˢ Icc 0 1))
    (hinj : InjOn E (univ ×ˢ Icc 0 1))
    (hd : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (sphere (0 : E₄) 1 × ℝ)),
      Surjective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) E (univ ×ˢ Icc 0 1) q)) :
    ∃ K : OpenPartialHomeomorph E₄ E₄, roundShell ⊆ K.source ∧ (0 : E₄) ∉ K.source ∧
      ContDiffOn ℝ ∞ K K.source ∧ ContDiffOn ℝ ∞ K.symm K.target ∧
      (∀ x ∈ K.source, Bijective (fderiv ℝ K x)) ∧
      ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (sphere (0 : E₄) 1 × ℝ)),
        K ((1 / 2 + 1 / 2 * q.2) • (q.1 : E₄)) = E q := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : sphere (0 : E₄) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set f : E₄ → E₄ := fun x => E (SphereCone.radial v x, 2 * ‖x‖ - 1) with hfdef
  have hmem : ∀ x ∈ roundShell, x ≠ 0 ∧ ((SphereCone.radial v x, 2 * ‖x‖ - 1) : _ × ℝ) ∈
      (univ ×ˢ Icc 0 1 : Set (sphere (0 : E₄) 1 × ℝ)) := fun x hx =>
    ⟨fun h => by have := hx.1; rw [h, norm_zero] at this; norm_num at this,
      mem_univ _, by linarith [hx.1], by linarith [hx.2]⟩
  have hf : ContDiffOn ℝ ∞ f roundShell := contMDiffOn_iff_contDiffOn.1 (hE.comp
    (((SphereCone.contMDiffOn_radial v).mono fun x hx => (hmem x hx).1).prodMk
      (contMDiffOn_iff_contDiffOn.2 fun x hx => ((contDiffAt_const.mul
        (contDiffAt_norm ℝ (hmem x hx).1)).sub contDiffAt_const).contDiffWithinAt))
    fun x hx => (hmem x hx).2)
  obtain ⟨g, hg, hgf⟩ := exists_contDiffOn_eqOn_shell hf
  set D : Set (sphere (0 : E₄) 1 × ℝ) := univ ×ˢ Icc 0 1
  let pol : sphere (0 : E₄) 1 × ℝ → E₄ := fun q => (1 / 2 + 1 / 2 * q.2) • (q.1 : E₄)
  have hpol : ∀ q ∈ D, pol q ∈ roundShell ∧ g (pol q) = E q := by
    rintro ⟨p, t⟩ ⟨-, ht⟩
    have hr : 0 < 1 / 2 + 1 / 2 * t := by linarith [ht.1]
    have hn : ‖pol (p, t)‖ = 1 / 2 + 1 / 2 * t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
    have hA : pol (p, t) ∈ roundShell := ⟨by rw [hn]; linarith [ht.1], by rw [hn]; linarith [ht.2]⟩
    refine ⟨hA, (hgf hA).trans (congrArg E (Prod.ext (SphereCone.radial_smul v hr p) ?_))⟩
    show 2 * ‖pol (p, t)‖ - 1 = t
    rw [hn]
    ring
  have hback : ∀ x ∈ roundShell, pol (SphereCone.radial v x, 2 * ‖x‖ - 1) = x := fun x hx => by
    show (1 / 2 + 1 / 2 * (2 * ‖x‖ - 1)) • (SphereCone.radial v x : E₄) = x
    rw [show 1 / 2 + 1 / 2 * (2 * ‖x‖ - 1) = ‖x‖ by ring]
    exact SphereCone.norm_smul_radial v (hmem x hx).1
  have hbij : ∀ x ∈ roundShell, Bijective (fderiv ℝ g x) := fun x hx => by
    set q : sphere (0 : E₄) 1 × ℝ := (SphereCone.radial v x, 2 * ‖x‖ - 1)
    have hq : q ∈ D := (hmem x hx).2
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q :=
      (uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueMDiffOn) q hq
    have hs : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ pol :=
      (contMDiff_const.add (contMDiff_const.mul contMDiff_snd)).smul
        (contMDiff_coe_sphere.comp contMDiff_fst)
    have hqx : pol q = x := hback x hx
    have h := mfderiv_comp_mfderivWithin (I' := 𝓡 4) (I'' := 𝓡 4) (g := g) q
      (((hg.contDiffAt (isOpen_compl_singleton.mem_nhds
        (show pol q ≠ 0 from hqx ▸ (hmem x hx).1))).differentiableAt (by simp)).mdifferentiableAt)
      ((hs q).mdifferentiableAt (by simp)).mdifferentiableWithinAt hu
    have he : EqOn (g ∘ pol) E D := fun z hz => (hpol z hz).2
    rw [mfderivWithin_congr he (he hq), mfderiv_eq_fderiv] at h
    have hsurj : Surjective (fderiv ℝ g x) := fun w => by
      obtain ⟨u, hu'⟩ := hd q hq w
      refine ⟨mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) pol D q u, ?_⟩
      rw [← hqx]
      exact (DFunLike.congr_fun h u).symm.trans hu'
    exact ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℝ g x).toLinearMap)).2 hsurj, hsurj⟩
  have hA : IsCompact roundShell := by
    refine (isCompact_closedBall (0 : E₄) 1).of_isClosed_subset ?_ fun x hx =>
      mem_closedBall_zero_iff.2 hx.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨K, hK, hKW, hKg, hKs, hKs', hKd⟩ := LinkedBall.exists_openPartialHomeomorph_of_compact
    hA isOpen_compl_singleton (fun x hx => (hmem x hx).1) hg
    (fun x hx y hy h => by
      rw [hgf hx, hgf hy] at h
      rw [← hback x hx, ← hback y hy, hinj (hmem x hx).2 (hmem y hy).2 h]) hbij
  exact ⟨K, hK, fun h => hKW h rfl, hKs, hKs', fun x hx => hKg ▸ hKd x hx,
    fun q hq => hKg ▸ (hpol q hq).2⟩

end FloerLinks.Ball

end
