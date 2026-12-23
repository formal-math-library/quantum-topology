/-
The frame of the cone over a knot and a point extends to a smooth frame field off the zero section.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields

/-!
# Extension of the frame of the cone over a link

The frame of the cone over a knot and a point is given in terms of a parameter of the knot.  It is
the restriction of a smooth field of linear maps off the zero section that is invariant under the
scaling of covectors.

## Main results

* `KnotContact.exists_linkFrame_extension`
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- The cross product is smooth. -/
theorem contDiff_cross : ContDiff ℝ ∞ fun q : Space × Space => cross q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  have h (i j : Fin 3) : ContDiff ℝ ∞ fun q : Space × Space => q.1 i * q.2 j - q.1 j * q.2 i := by
    fun_prop
  fin_cases i
  exacts [h 1 2, h 2 0, h 0 1]

theorem cross_smul_right (c : ℝ) (v w : Space) : cross v (c • w) = c • cross v w := by
  ext i
  fin_cases i <;> simp [cross, cross_apply]

/-- **The frame of the cone over a link** extends to an invariant smooth field of linear maps. -/
theorem exists_linkFrame_extension (hp : ∀ s, K 0 s ≠ p) :
    ∃ N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase, ContDiffOn ℝ ∞ N {x | x.2 ≠ 0} ∧
      (∀ c : ℝ, 0 < c → ∀ x e, N (scaleFibre c x) e = scaleFibre c (N x e)) ∧
        ∀ x ∈ conormalCone K ∪ fibreCone p, N x = linkFrame K p x := by
  have h₁ : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  have hd {s t : ℝ} (h : K 0 s = K 0 t) :
      deriv (K 0) s = deriv (K 0) t ∧ deriv (deriv (K 0)) s = deriv (deriv (K 0)) t := by
    have hs := deriv_parameter K s
    rw [h] at hs
    exact ⟨hs.1.symm.trans (deriv_parameter K t).1, hs.2.symm.trans (deriv_parameter K t).2⟩
  obtain ⟨F, hF, -, hFK, hFp⟩ := exists_field hp h₁ fun s t h => (hd h).1
  obtain ⟨G, hG, -, hGK, -⟩ := exists_field hp (contDiff_infty_iff_deriv.1 h₁).2
    fun s t h => (hd h).2
  have hc : IsCompact (range (K 0)) :=
    (K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous
  obtain ⟨m, hm, hmF⟩ := hc.exists_forall_le' (f := fun q => ‖F q‖) hF.continuous.norm.continuousOn
    (a := 0) (by
      rintro _ ⟨s, rfl⟩
      rw [hFK]
      exact norm_pos_iff.2 (K.deriv_ne_zero 0 s))
  -- a function that is one on the knot and vanishes near the zeros of the field
  let χ (q : Space) : ℝ := Real.smoothTransition (2 * ‖F q‖ ^ 2 / m ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (hF.norm_sq ℝ)).div_const _).sub contDiff_const)
  have hχ0 : ∀ q, F q = 0 → ∀ᶠ q' in 𝓝 q, χ q' = 0 := fun q hq => by
    have h1 : Tendsto (fun q' => 2 * ‖F q'‖ ^ 2 / m ^ 2 - 1) (𝓝 q) (𝓝 (-1)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [hq])
    exact (h1.eventually_le_const (by norm_num)).mono fun q' h =>
      Real.smoothTransition.zero_of_nonpos h
  let e (x : Phase) : Fin 3 → Phase :=
    ![(F x.1, (-⟪x.2, G x.1⟫ / ⟪F x.1, F x.1⟫) • F x.1), (0, cross (‖F x.1‖⁻¹ • F x.1) x.2),
      (0, x.2)]
  have hz (A : (Fin 3 → ℝ) →L[ℝ] Phase) : (0 : ℝ) • A = 0 := zero_smul ℝ A
  refine ⟨fun x => χ x.1 • ∑ i, (ContinuousLinearMap.proj i).smulRight (e x i) +
    (1 - χ x.1) • (-‖x.2‖) • (ContinuousLinearMap.inr ℝ Space Space).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap, ?_, fun c hc x ξ => ?_,
    fun x hx => ?_⟩
  · refine fun x hx => ContDiffAt.contDiffWithinAt ?_
    have hy : ContDiffAt ℝ ∞ (fun x : Phase => x.2) x := contDiffAt_snd
    have hχx : ContDiffAt ℝ ∞ (fun x : Phase => χ x.1) x := hχ.contDiffAt.comp x contDiffAt_fst
    refine ContDiffAt.add ?_ ((contDiffAt_const.sub hχx).smul
      ((hy.norm ℝ hx).neg.smul contDiffAt_const))
    by_cases h0 : F x.1 = 0
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (hχ0 _ h0)] with x' hx'
      rw [hx', hz]
    · have hFx : ContDiffAt ℝ ∞ (fun x : Phase => F x.1) x := hF.contDiffAt.comp x contDiffAt_fst
      have hGx : ContDiffAt ℝ ∞ (fun x : Phase => G x.1) x := hG.contDiffAt.comp x contDiffAt_fst
      refine hχx.smul (ContDiffAt.sum fun i _ => ((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ)
        Phase (ContinuousLinearMap.proj i)).contDiff.contDiffAt).comp x ?_)
      fin_cases i
      · exact hFx.prodMk (((hy.inner ℝ hGx).neg.div (hFx.inner ℝ hFx) (by simpa using h0)).smul hFx)
      · exact contDiffAt_const.prodMk (contDiff_cross.contDiffAt.comp x
          ((((hFx.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hFx).prodMk hy))
      · exact contDiffAt_const.prodMk hy
  · refine Prod.ext ?_ ?_
    · simp [e, scaleFibre, Fin.sum_univ_three]
    · simp [e, scaleFibre, Fin.sum_univ_three, cross_smul_right, norm_smul, abs_of_pos hc,
        real_inner_smul_left]
      module
  · rcases hx with ⟨hx, s, hs, hxs⟩ | ⟨hx, -⟩
    · have h1 : χ x.1 = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        have h2 := hmF _ ⟨s, hs⟩
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        nlinarith
      dsimp only
      rw [h1, one_smul, sub_self, hz, add_zero, linkFrame, if_neg (hs ▸ hp s)]
      have h2 := deriv_parameter K s
      rw [hs] at h2
      simp only [FurtherNotions.ConormalCone.coneFrame_eq ⟨hx, s, hs, hxs⟩, e, ← hs, hFK, hGK]
      simp only [hs, h2]
    · have h1 : χ x.1 = 0 := (hχ0 _ (hx ▸ hFp)).self_of_nhds
      dsimp only
      rw [h1, hz, zero_add, sub_zero, one_smul, linkFrame, if_pos hx]

end KnotContact

end
