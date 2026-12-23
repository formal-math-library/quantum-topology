/-
Parallel functions of a linear connection which is flat along the slices of an open set.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Analysis.LineTransport
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Parallel functions

A linear connection on functions with values in a vector space `V` is given by a one-form `Γ` with
values in the endomorphisms of `V`; here it is only defined in the directions of the slices
`x + j s` of a vector space, `j` a linear map.  The function `f` is parallel when its derivative
along `j s` is `-Γ s f`.  If the connection is flat along the slices, and each slice of an open set
is star-shaped about a centre, there is a parallel function with given values at the centres.  If
the slices are the whole space this is the theorem that a flat connection is trivial.

## Main definitions

* `FurtherProofs.PropertyP.IsFlatAlong`, `FurtherProofs.PropertyP.IsParallelAlong`.

## Main results

* `FurtherProofs.PropertyP.exists_isParallelAlong`: existence.
* `FurtherProofs.PropertyP.IsParallelAlong.eq_of_isPreconnected`: uniqueness.
-/

open scoped ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function `f` is smooth on `W` and parallel there in the directions of `j`. -/
structure IsParallelAlong (j : S →L[ℝ] F) (Γ : F → S →L[ℝ] V →L[ℝ] V) (W : Set F) (f : F → V) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ f W
  fderiv_eq (x : F) (s : S) : x ∈ W → fderiv ℝ f x (j s) = -Γ x s (f x)

/-- The connection `Γ` is smooth on `W` and flat there in the directions of `j`. -/
structure IsFlatAlong (j : S →L[ℝ] F) (Γ : F → S →L[ℝ] V →L[ℝ] V) (W : Set F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Γ W
  curvature_eq_zero (x : F) (s s' : S) (v : V) : x ∈ W →
    fderiv ℝ Γ x (j s) s' v - fderiv ℝ Γ x (j s') s v + (Γ x s (Γ x s' v) - Γ x s' (Γ x s v)) = 0

/-- A solution of a linear equation on `[0, 1]` which vanishes at `0` vanishes. -/
theorem eq_zero_of_linear {A : ℝ → V →L[ℝ] V} {K : ℝ} (hA : ∀ τ ∈ Icc (0 : ℝ) 1, ‖A τ‖ ≤ K)
    {g : ℝ → V} (hg : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (A τ (g τ)) (Icc 0 1) τ)
    (h0 : g 0 = 0) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : g τ = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun x hx => (hg x hx).continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) h0
    (fun x hx => (A x).le_of_opNorm_le (hA x (Ico_subset_Icc_self hx)) _) τ hτ

variable {j : S →L[ℝ] F} {Γ : F → S →L[ℝ] V →L[ℝ] V} {W : Set F} {f g : F → V}

section Existence

/-- The derivative of a function along a segment. -/
theorem hasDerivAt_segment {f : F → V} {x : F} {τ : ℝ} (v : F)
    (hf : DifferentiableAt ℝ f (x - (1 - τ) • v)) :
    HasDerivAt (fun σ : ℝ => f (x - (1 - σ) • v)) (fderiv ℝ f (x - (1 - τ) • v) v) τ := by
  have h : HasDerivAt (fun σ : ℝ => x - (1 - σ) • v) v τ := by
    have h1 : HasDerivAt (fun σ : ℝ => 1 - σ) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    simpa using (h1.smul_const v).const_sub x
  exact hf.hasFDerivAt.comp_hasDerivAt τ h

/-- **Parallel functions from radial ones.**  If the slices of the open set `W` are star-shaped
about the zeros of `σ`, a function which is parallel in the radial directions of a flat connection
is parallel. -/
theorem isParallelAlong_of_radial (hΓ : IsFlatAlong j Γ W) (hW : IsOpen W) {σ : F → S}
    (hσ : ∀ x s, σ (x + j s) = σ x + s)
    (hstar : ∀ x ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1, x - (1 - τ) • j (σ x) ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hrad : ∀ x ∈ W, fderiv ℝ f x (j (σ x)) = -Γ x (σ x) (f x)) :
    IsParallelAlong j Γ W f := by
  have hfa : ∀ z ∈ W, ContDiffAt ℝ ∞ f z := fun z hz => hf.contDiffAt (hW.mem_nhds hz)
  have hd1 : ∀ z ∈ W, DifferentiableAt ℝ f z := fun z hz => (hfa z hz).differentiableAt (by simp)
  have hd2 : ∀ z ∈ W, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz =>
    ((hfa z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hΓd : ∀ z ∈ W, DifferentiableAt ℝ Γ z := fun z hz =>
    (hΓ.contDiffOn.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  -- the derivative of the radial equation
  have hE : ∀ z ∈ W, ∀ s, fderiv ℝ (fderiv ℝ f) z (j s) (j (σ z)) + fderiv ℝ f z (j s) +
      (fderiv ℝ Γ z (j s) (σ z) (f z) + Γ z s (f z) + Γ z (σ z) (fderiv ℝ f z (j s))) = 0 := by
    intro z hz s
    have hc : HasDerivAt (fun l : ℝ => z + l • j s) (j s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (j s)).const_add z
    have hcs : HasDerivAt (fun l : ℝ => σ z + l • s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add (σ z)
    have hcj : HasDerivAt (fun l : ℝ => j (σ z + l • s)) (j s) 0 :=
      j.hasFDerivAt.comp_hasDerivAt 0 hcs
    have hz0 : z = z + (0 : ℝ) • j s := by simp
    have h1 : HasDerivAt (fun l : ℝ => fderiv ℝ f (z + l • j s))
        (fderiv ℝ (fderiv ℝ f) z (j s)) 0 :=
      (hd2 z hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hz0
    have h2 : HasDerivAt (fun l : ℝ => Γ (z + l • j s)) (fderiv ℝ Γ z (j s)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := Γ) 0 (hΓd z hz).hasFDerivAt hc hz0
    have h3 : HasDerivAt (fun l : ℝ => f (z + l • j s)) (fderiv ℝ f z (j s)) 0 :=
      (hd1 z hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hz0
    have h4 := (h1.clm_apply hcj).add ((h2.clm_apply hcs).clm_apply h3)
    have hev : ∀ᶠ l in 𝓝 (0 : ℝ), z + l • j s ∈ W :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hz)
    have h5 : HasDerivAt ((fun l : ℝ => fderiv ℝ f (z + l • j s) (j (σ z + l • s))) +
        fun l : ℝ => Γ (z + l • j s) (σ z + l • s) (f (z + l • j s))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (hev.mono fun l hl => by
        have h7 := hrad _ hl
        rw [← map_smul, hσ] at h7
        simp only [Pi.add_apply, ← map_smul, h7, neg_add_cancel])
    simpa using h4.unique h5
  refine ⟨hf, fun x s hx => ?_⟩
  set w := σ x with hw
  let p : ℝ → F := fun τ => x - (1 - τ) • j w
  have hσp : ∀ τ, σ (p τ) = τ • w := fun τ => by
    have h := hσ x (-(1 - τ) • w)
    rw [map_smul, neg_smul, ← sub_eq_add_neg] at h
    rw [show p τ = x - (1 - τ) • j w from rfl, h, ← hw, neg_smul, sub_smul, one_smul]
    abel
  have hp : ∀ τ ∈ Icc (0 : ℝ) 1, p τ ∈ W := hstar x hx
  have hpd : ∀ τ, HasDerivAt p (j w) τ := fun τ => by
    have h1 : HasDerivAt (fun σ : ℝ => 1 - σ) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    simpa using (h1.smul_const (j w)).const_sub x
  let B : F → V := fun z => fderiv ℝ f z (j s) + Γ z s (f z)
  have hg : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ => τ • B (p τ)) (-Γ (p τ) w (τ • B (p τ))) (Icc 0 1) τ := by
    intro τ hτ
    have hz := hp τ hτ
    set z := p τ with hzdef
    have h1 : HasDerivAt (fun τ => fderiv ℝ f (p τ)) (fderiv ℝ (fderiv ℝ f) z (j w)) τ :=
      (hd2 z hz).hasFDerivAt.comp_hasDerivAt τ (hpd τ)
    have h2 : HasDerivAt (fun τ => Γ (p τ)) (fderiv ℝ Γ z (j w)) τ :=
      HasFDerivAt.comp_hasDerivAt (l := Γ) τ (hΓd z hz).hasFDerivAt (hpd τ)
    have h3 : HasDerivAt (fun τ => f (p τ)) (fderiv ℝ f z (j w)) τ :=
      (hd1 z hz).hasFDerivAt.comp_hasDerivAt τ (hpd τ)
    have h4 := (hasDerivAt_id τ).smul ((h1.clm_apply (hasDerivAt_const τ (j s))).add
      ((h2.clm_apply (hasDerivAt_const τ s)).clm_apply h3))
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    have e1 := hE z hz s
    have e2 := hrad z hz
    have e3 := hΓ.curvature_eq_zero z w s (f z) hz
    have e4 := ((hfa z hz).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq (j w) (j s)
    rw [hσp τ] at e1 e2
    simp only [map_smul, smul_apply, ← smul_neg] at e1 e2
    have e5 : τ • Γ z s (fderiv ℝ f z (j w)) = -(τ • Γ z s (Γ z w (f z))) := by
      rw [← map_smul, e2, map_smul, map_neg, smul_neg]
    simp only [id_eq, map_zero, add_zero, one_smul, Pi.add_apply, map_smul, ← hzdef, B, map_add,
      smul_add]
    linear_combination (norm := module) e1 + τ • e3 + τ • e4 + e5
  have hcont : ContinuousOn (fun τ => -Γ (p τ) w) (Icc 0 1) :=
    ((hΓ.contDiffOn.continuousOn.comp (fun τ _ => (hpd τ).continuousAt.continuousWithinAt)
      hp).clm_apply continuousOn_const).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have h := eq_zero_of_linear hK hg (zero_smul ℝ _) (right_mem_Icc.2 zero_le_one)
  rw [one_smul, show p 1 = x by simp [p]] at h
  exact eq_neg_of_add_eq_zero_left h

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ S] [FiniteDimensional ℝ V]

/-- **Existence of parallel functions.**  If the slices of the open set `W` are star-shaped about
the zeros of `σ`, a flat connection has a parallel function with given values there. -/
theorem exists_isParallelAlong (hΓ : IsFlatAlong j Γ W) (hW : IsOpen W) {σ : F → S}
    (hσ : ∀ x s, σ (x + j s) = σ x + s) (hσs : ContDiff ℝ ∞ σ)
    (hstar : ∀ x ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1, x - (1 - τ) • j (σ x) ∈ W) {h : F → V}
    (hh : ContDiffOn ℝ ∞ h W) :
    ∃ f : F → V, IsParallelAlong j Γ W f ∧ ∀ x ∈ W, σ x = 0 → f x = h x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let O : Set (F × V) := W ×ˢ univ
  let L : F × V → S →L[ℝ] F × V := fun p => j.prod (-(Γ p.1).flip p.2)
  have hO : IsOpen O := hW.prod isOpen_univ
  have hL : ContDiffOn ℝ ∞ L O := contDiffOn_clm_apply.2 fun s =>
    contDiffOn_const.prodMk ((((hΓ.contDiffOn.comp contDiffOn_fst fun _ hp => hp.1).clm_apply
      contDiffOn_const).clm_apply contDiffOn_snd).neg)
  let f : F → V := fun x => (LineTransport.endPoint O L (x - j (σ x), h (x - j (σ x))) (σ x)).2
  have hbase : ∀ x ∈ W, x - j (σ x) ∈ W := fun x hx => by
    simpa using hstar x hx 0 (left_mem_Icc.2 zero_le_one)
  -- the solution along the ray to a point
  have key : ∀ x ∈ W, ∃ y : ℝ → V, y 0 = h (x - j (σ x)) ∧
      LineTransport.IsCurve O L (σ x) fun τ => (x - (1 - τ) • j (σ x), y τ) := by
    intro x hx
    let c : ℝ → F := fun τ => x - (1 - (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ)) • j (σ x)
    have hc : Continuous c := by fun_prop
    have hcW : ∀ τ, c τ ∈ W := fun τ => hstar x hx _ (projIcc (0 : ℝ) 1 zero_le_one τ).2
    have hA : Continuous fun τ => -Γ (c τ) (σ x) :=
      ((hΓ.contDiffOn.continuousOn.comp_continuous hc hcW).clm_apply continuous_const).neg
    obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hA
    refine ⟨fun τ => G τ (h (x - j (σ x))), by simp [hG0], fun τ hτ =>
      ⟨⟨hstar x hx τ hτ, trivial⟩, ?_⟩⟩
    have hcτ : c τ = x - (1 - τ) • j (σ x) := by simp [c, projIcc_of_mem zero_le_one hτ]
    have h1 := (hG τ).clm_apply (hasDerivAt_const τ (h (x - j (σ x))))
    rw [hcτ] at h1
    have h2 : HasDerivAt (fun τ : ℝ => x - (1 - τ) • j (σ x)) (j (σ x)) τ := by
      have h3 : HasDerivAt (fun σ : ℝ => 1 - σ) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub 1
      simpa using (h3.smul_const (j (σ x))).const_sub x
    refine (h2.prodMk h1).congr_deriv ?_
    simp [L]
  choose! y hy0 hy using key
  have hσ' : ∀ (x : F) (τ : ℝ), σ (x - (1 - τ) • j (σ x)) = τ • σ x := fun x τ => by
    have h1 := hσ x (-(1 - τ) • σ x)
    rw [map_smul, neg_smul, ← sub_eq_add_neg] at h1
    rw [h1, neg_smul, sub_smul, one_smul]
    abel
  have hfy : ∀ x ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1, f (x - (1 - τ) • j (σ x)) = y x τ := by
    intro x hx τ hτ
    have h1 : LineTransport.IsCurve O L (τ • σ x) fun r =>
        (x - (1 - r * τ) • j (σ x), y x (r * τ)) := fun r hr => by
      obtain ⟨h2, h3⟩ := hy x hx (r * τ) ⟨mul_nonneg hr.1 hτ.1, mul_le_one₀ hr.2 hτ.1 hτ.2⟩
      refine ⟨h2, ?_⟩
      have h4 := h3.scomp r ((hasDerivAt_id r).mul_const τ)
      rw [one_mul, ← map_smul] at h4
      exact h4
    have hb : x - (1 - τ) • j (σ x) - j (τ • σ x) = x - j (σ x) := by
      rw [map_smul, sub_smul, one_smul]
      abel
    have h5 := LineTransport.endPoint_eq hO hL h1 (x := (x - j (σ x), h (x - j (σ x))))
      (by simp [hy0 x hx])
    simp only [f, hσ', hb, h5, one_mul]
  have hf : ContDiffOn ℝ ∞ f W := fun x hx => by
    have h1 := LineTransport.contDiffAt_endPoint hO hL (hy x hx)
    simp only [sub_zero, one_smul, hy0 x hx] at h1
    have h2 : ContDiffAt ℝ ∞ (fun x => x - j (σ x)) x :=
      (contDiff_id.sub (j.contDiff.comp hσs)).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun x => h (x - j (σ x))) x :=
      (hh.contDiffAt (hW.mem_nhds (hbase x hx))).comp x h2
    exact (ContDiffAt.snd (h1.comp x ((h2.prodMk h3).prodMk hσs.contDiffAt))).contDiffWithinAt
  refine ⟨f, isParallelAlong_of_radial hΓ hW hσ hstar hf fun x hx => ?_, fun x hx h0 => ?_⟩
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have h2 : x - (1 - (1 : ℝ)) • j (σ x) = x := by simp
    have h3 := (hasDerivAt_segment (τ := 1) (j (σ x)) (by
      rw [h2]
      exact (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))).hasDerivWithinAt
      (s := Icc 0 1)
    have h4 := ((ContinuousLinearMap.snd ℝ F V).hasFDerivAt.comp_hasDerivAt 1
      (hy x hx 1 h1).2).hasDerivWithinAt (s := Icc 0 1)
    have h5 := (uniqueDiffOn_Icc_zero_one 1 h1).eq_deriv _ h3
      (h4.congr (fun τ hτ => hfy x hx τ hτ) (hfy x hx 1 h1))
    have h6 := hfy x hx 1 h1
    rw [h2] at h5 h6
    rw [h5, h6]
    simp [L]
  · have h1 := hfy x hx 0 (left_mem_Icc.2 zero_le_one)
    simpa [h0, hy0 x hx] using h1

end Existence

/-- **Uniqueness of parallel functions.**  Two parallel functions which agree at a point agree on
every connected open part of its slice. -/
theorem IsParallelAlong.eq_of_isPreconnected (hf : IsParallelAlong j Γ W f)
    (hg : IsParallelAlong j Γ W g) (hW : IsOpen W) (hΓ : ContinuousOn Γ W) {U : Set S}
    (hU : IsOpen U) (hc : IsPreconnected U) {x : F} (hUW : ∀ s ∈ U, x + j s ∈ W) {s₀ : S}
    (hs₀ : s₀ ∈ U) (h₀ : f (x + j s₀) = g (x + j s₀)) {s : S} (hs : s ∈ U) :
    f (x + j s) = g (x + j s) := by
  let d : S → V := fun s => f (x + j s) - g (x + j s)
  have hd : ∀ s ∈ U, HasFDerivAt d (-((Γ (x + j s)).flip (d s))) s := fun s hs => by
    have h1 : HasFDerivAt (fun s => x + j s) j s := j.hasFDerivAt.const_add x
    have h2 : ∀ {f : F → V}, IsParallelAlong j Γ W f →
        HasFDerivAt (fun s => f (x + j s)) (-((Γ (x + j s)).flip (f (x + j s)))) s := by
      intro f hf
      refine ((((hf.contDiffOn.contDiffAt (hW.mem_nhds (hUW s hs))).differentiableAt
        (by simp)).hasFDerivAt.comp s h1).congr_fderiv ?_)
      ext v
      simp [hf.fderiv_eq _ _ (hUW s hs)]
    refine ((h2 hf).sub (h2 hg)).congr_fderiv ?_
    ext v
    simp [d]
    abel
  have hloc : ∀ s₁ ∈ U, ∃ r > 0, ball s₁ r ⊆ U ∧
      ∀ s ∈ ball s₁ r, ∀ s' ∈ ball s₁ r, d s = 0 → d s' = 0 := by
    intro s₁ hs₁
    have hcont : ContinuousAt (fun s => Γ (x + j s)) s₁ :=
      ContinuousAt.comp (f := fun s => x + j s) (g := Γ)
        (hΓ.continuousAt (hW.mem_nhds (hUW s₁ hs₁))) (by fun_prop)
    have hnorm := ContinuousAt.norm (E := S →L[ℝ] V →L[ℝ] V) hcont
    have hev : ∀ᶠ s in 𝓝 s₁, ‖Γ (x + j s)‖ < ‖Γ (x + j s₁)‖ + 1 :=
      hnorm.tendsto.eventually_lt_const (lt_add_one _)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds hs₁) hev)
    refine ⟨r, hr, fun s hs => (hball hs).1, fun s hs s' hs' h0 => ?_⟩
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, s + τ • (s' - s) ∈ ball s₁ r := fun τ hτ =>
      (convex_ball s₁ r).add_smul_sub_mem hs hs' hτ
    have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => s + τ • (s' - s)) (s' - s) τ := fun τ => by
      simpa using ((hasDerivAt_id τ).smul_const (s' - s)).const_add s
    have h1 := eq_zero_of_linear (A := fun τ => -Γ (x + j (s + τ • (s' - s))) (s' - s))
      (K := (‖Γ (x + j s₁)‖ + 1) * ‖s' - s‖) (g := fun τ => d (s + τ • (s' - s)))
      (fun τ hτ => by
        rw [norm_neg]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hball (hmem τ hτ)).2.le (norm_nonneg _)))
      (fun τ hτ => HasDerivAt.hasDerivWithinAt
        (HasFDerivAt.comp_hasDerivAt τ (hd _ (hball (hmem τ hτ)).1) (hline τ)))
      (by simpa using h0) (right_mem_Icc.2 zero_le_one)
    simpa using h1
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hc
  have hclopen : IsClopen {s : U | d s = 0} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    all_goals
      obtain ⟨r, hr, -, h⟩ := hloc s s.2
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (s : S) hr)) fun s' hs' => ?_
    · exact fun h0 => hs (h _ hs' _ (mem_ball_self hr) h0)
    · exact h _ (mem_ball_self hr) _ hs' hs
  have huniv := hclopen.eq_univ ⟨⟨s₀, hs₀⟩, sub_eq_zero.2 h₀⟩
  exact sub_eq_zero.1 (huniv.symm ▸ mem_univ (⟨s, hs⟩ : U) : (⟨s, hs⟩ : U) ∈ {s : U | d s = 0})

end FurtherProofs.PropertyP
