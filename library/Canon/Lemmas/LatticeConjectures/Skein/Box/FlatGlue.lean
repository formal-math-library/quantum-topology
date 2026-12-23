/-
Gluing smooth families of curves that agree near the joint at every time.
-/
import Canon.Lemmas.RibbonGraph.MergeFamily
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gluing smooth families along a line

Two smooth maps of a time and a parameter that agree, at every time, on one side of the parameter
`a` near `a` glue along the line of that parameter to a smooth map, although the neighbourhoods
on which they agree need not be uniform in the time. Hence curves that depend smoothly on a time
and fit together at their matched ends at every time merge along chains to curves that depend
smoothly on the time and the parameter together.

## Main results

* `LatticeConjectures.Skein.contDiff_ite_of_eventuallyEq`: the gluing along a line.
* `LatticeConjectures.Skein.contDiff_merged_family`: merging along chains.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the parameter of a map of a time and a parameter. -/
private def sndDeriv (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (0, 1)

/-- The derivative in the time of a map of a time and a parameter. -/
private def fstDeriv (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (1, 0)

private theorem contDiff_sndDeriv {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sndDeriv f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_fstDeriv {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fstDeriv f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_iterate_sndDeriv {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (sndDeriv^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iterate_succ_apply']; exact contDiff_sndDeriv ih

private theorem sndDeriv_fstDeriv {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    sndDeriv (fstDeriv f) = fstDeriv (sndDeriv f) := by
  funext p
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := fun v w => by
    rw [fderiv_clm_apply (hd p) (differentiableAt_const v)]
    simp
  have hs : IsSymmSndFDerivAt ℝ f p := hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  unfold sndDeriv fstDeriv
  rw [e, e]
  exact hs.eq _ _

private theorem iterate_sndDeriv_fstDeriv {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    sndDeriv^[n] (fstDeriv f) = fstDeriv (sndDeriv^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih,
      sndDeriv_fstDeriv (contDiff_iterate_sndDeriv hf n)]

private theorem hasDerivAt_fst_line {f : ℝ × ℝ → E} (hf : Differentiable ℝ f) (t s : ℝ) :
    HasDerivAt (fun u => f (u, s)) (fstDeriv f (t, s)) t :=
  (hf (t, s)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

private theorem hasDerivAt_snd_line {f : ℝ × ℝ → E} (hf : Differentiable ℝ f) (t s : ℝ) :
    HasDerivAt (fun u => f (t, u)) (sndDeriv f (t, s)) s :=
  (hf (t, s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

/-- All derivatives in the parameter vanish on the line of the parameter `a`. -/
private def IsFlatAlong (a : ℝ) (f : ℝ × ℝ → E) : Prop :=
  ∀ (n : ℕ) (t : ℝ), (sndDeriv^[n] f) (t, a) = 0

private theorem IsFlatAlong.sndDeriv {a : ℝ} {f : ℝ × ℝ → E} (h : IsFlatAlong a f) :
    IsFlatAlong a (sndDeriv f) := fun n t => by
  rw [← iterate_succ_apply]
  exact h (n + 1) t

private theorem IsFlatAlong.fstDeriv {a : ℝ} {f : ℝ × ℝ → E} (h : IsFlatAlong a f)
    (hf : ContDiff ℝ ∞ f) : IsFlatAlong a (fstDeriv f) := fun n t => by
  rw [iterate_sndDeriv_fstDeriv hf]
  have h0 := hasDerivAt_fst_line
    ((contDiff_iterate_sndDeriv hf n).differentiable (by simp)) t a
  simp only [h n] at h0
  exact h0.unique (hasDerivAt_const t 0)

private theorem isFlatAlong_of_eventually {a : ℝ} {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f)
    {S : Set ℝ} (hS : IsOpen S) (ha : a ∈ closure S)
    (h : ∀ t, ∀ᶠ s in 𝓝[S] a, f (t, s) = 0) : IsFlatAlong a f := by
  intro n t
  obtain ⟨V, hV, haV, hVS⟩ := mem_nhdsWithin.1 (h t)
  have key : ∀ n, ∀ s ∈ V ∩ S, (sndDeriv^[n] f) (t, s) = 0 := by
    intro n
    induction n with
    | zero => exact fun s hs => hVS hs
    | succ n ih =>
      intro s hs
      rw [iterate_succ_apply']
      refine (hasDerivAt_snd_line
        ((contDiff_iterate_sndDeriv hf n).differentiable (by simp)) t s).unique ?_
      exact (hasDerivAt_const s (0 : E)).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((hV.inter hS).mem_nhds hs) ih)
  have : (𝓝[S] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha
  refine tendsto_nhds_unique (l := 𝓝[S] a)
    ((((contDiff_iterate_sndDeriv hf n).continuous.comp
      (Continuous.prodMk_right t)).continuousAt (x := a)).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [inter_mem_nhdsWithin S (hV.mem_nhds haV)] with s hs
  exact (key n s ⟨hs.2, hs.1⟩).symm

private theorem IsFlatAlong.contDiff_cut {a : ℝ} : ∀ (n : ℕ) {f : ℝ × ℝ → E},
    ContDiff ℝ ∞ f → IsFlatAlong a f →
      ContDiff ℝ n fun p : ℝ × ℝ => if p.2 ≤ a then f p else 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf h
    refine contDiff_zero.2 ?_
    refine hf.continuous.if_le continuous_const continuous_snd continuous_const fun p hp => ?_
    rw [show p = (p.1, a) from Prod.ext rfl hp]
    exact h 0 p.1
  | succ n ih =>
    intro f hf h
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    have key : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => if p.2 ≤ a then f p else 0)
        (if p.2 ≤ a then fderiv ℝ f p else 0) p := by
      intro p
      rcases lt_trichotomy p.2 a with hp | hp | hp
      · rw [if_pos hp.le]
        refine (hd p).hasFDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
        exact if_pos (le_of_lt (show q.2 < a from hq))
      · obtain ⟨t, s⟩ := p
        obtain rfl : s = a := hp
        have h0 : f (t, s) = 0 := h 0 t
        have hD : fderiv ℝ f (t, s) = 0 := by
          refine ContinuousLinearMap.ext fun v => ?_
          rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
            map_add, map_smul, map_smul]
          have h1 : Skein.fstDeriv f (t, s) = 0 := h.fstDeriv hf 0 t
          have h2 : Skein.sndDeriv f (t, s) = 0 := h 1 t
          rw [Skein.fstDeriv] at h1
          rw [Skein.sndDeriv] at h2
          simp [h1, h2]
        rw [if_pos le_rfl, hD, hasFDerivAt_iff_isLittleO]
        have hlo := hasFDerivAt_iff_isLittleO.1 (hd (t, s)).hasFDerivAt
        simp only [hD, h0, zero_apply, sub_zero] at hlo
        simp only [zero_apply, sub_zero, le_refl, if_true, h0]
        refine (Asymptotics.isBigO_of_le _ fun q => ?_).trans_isLittleO hlo
        split_ifs <;> simp
      · rw [if_neg hp.not_ge]
        refine (hasFDerivAt_const (0 : E) p).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
        exact if_neg (not_le.2 (show a < q.2 from hq))
    push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun p => (key p).differentiableAt, by simp, contDiff_clm_apply_iff.2 fun v => ?_⟩
    have hcut : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => if p.2 ≤ a then f p else 0) p v =
        v.1 • (if p.2 ≤ a then Skein.fstDeriv f p else 0) +
          v.2 • (if p.2 ≤ a then Skein.sndDeriv f p else 0) := fun p => by
      rw [(key p).fderiv]
      split_ifs
      · unfold Skein.fstDeriv Skein.sndDeriv
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg _ (by ext <;> simp)
      · simp
    simp only [hcut]
    exact ((ih (contDiff_fstDeriv hf) (h.fstDeriv hf)).const_smul _).add
      ((ih (contDiff_sndDeriv hf) h.sndDeriv).const_smul _)

/-- **Gluing along a line.** Two smooth maps of a time and a parameter that at every time agree
near the parameter `a` on an open side `S` of it glue along the line of that parameter to a
smooth map. The neighbourhoods on which they agree need not be uniform in the time. -/
theorem contDiff_ite_of_eventuallyEq {F G : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) {a : ℝ} {S : Set ℝ} (hS : IsOpen S) (ha : a ∈ closure S)
    (h : ∀ t, ∀ᶠ s in 𝓝[S] a, F (t, s) = G (t, s)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => if p.2 ≤ a then F p else G p := by
  have hflat : IsFlatAlong a fun p => F p - G p :=
    isFlatAlong_of_eventually (hF.sub hG) hS ha fun t => (h t).mono fun s hs => sub_eq_zero.2 hs
  have e : (fun p : ℝ × ℝ => if p.2 ≤ a then F p else G p) =
      fun p => G p + if p.2 ≤ a then F p - G p else 0 :=
    funext fun p => by split_ifs <;> simp
  rw [e]
  exact hG.add (contDiff_infty.2 fun n => hflat.contDiff_cut n (hF.sub hG))

section Merging

open RibbonGraphB.Matching

variable {P : Type*} [Finite P] {M : Matching P}

/-- **Merging families along chains.** When the curves `γ τ p` depend smoothly on the time and
the parameter together and fit together at their matched ends at every time, the curve of a chain
depends smoothly on the time and the parameter together. -/
theorem contDiff_merged_family {γ : ℝ → P → ℝ → E} (hγ : ∀ τ, M.Fits (γ τ))
    (hsm : ∀ p, ContDiff ℝ ∞ fun z : ℝ × ℝ => γ z.1 p z.2) (R : M.Chain) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => M.merged (γ z.1) R z.2 := by
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  set L : ℝ := (M.len R : ℝ) with hL
  set m : ℤ := ⌊L * z₀.2⌋ with hm
  have htrav : ∀ (x : P × Bool) (c : ℝ),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => trav (γ z.1) x (z.2 + c) := fun x c => by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, if x.2 then 1 - (z.2 + c) else z.2 + c) := by
      split_ifs <;> fun_prop
    exact (hsm x.1).comp h1
  let A : ℝ × ℝ → E := fun z =>
    trav (γ z.1) (M.piece R (M.ind R (m - 1))) (z.2 + (m - M.off R (m - 1)))
  let B : ℝ × ℝ → E := fun z => trav (γ z.1) (M.piece R (M.ind R m)) (z.2 + (m - M.off R m))
  have htr : ∀ t, ∀ᶠ w in 𝓝 (0 : ℝ), A (t, w) = B (t, w) := fun t =>
    ((hγ t).transition R m).mono fun w hw => by
      rwa [show (m : ℝ) + w - M.off R (m - 1) = w + (m - M.off R (m - 1)) by ring,
        show (m : ℝ) + w - M.off R m = w + (m - M.off R m) by ring] at hw
  have hglue : ContDiff ℝ ∞ fun z : ℝ × ℝ => if z.2 ≤ 0 then A z else B z :=
    contDiff_ite_of_eventuallyEq (htrav _ _) (htrav _ _) isOpen_Iio
      (by rw [closure_Iio]; exact le_refl (0 : ℝ))
      fun t => (htr t).filter_mono nhdsWithin_le_nhds
  refine ((hglue.comp (g := fun z : ℝ × ℝ => if z.2 ≤ 0 then A z else B z)
    (f := fun z : ℝ × ℝ => (z.1, L * z.2 - m))
    (by fun_prop)).contDiffAt (x := z₀)).congr_of_eventuallyEq ?_
  have hcont : Continuous fun z : ℝ × ℝ => L * z.2 := continuous_const.mul continuous_snd
  filter_upwards [hcont.continuousAt.eventually
      (lt_mem_nhds (show (m : ℝ) - 1 < L * z₀.2 by linarith [Int.floor_le (L * z₀.2)])),
    hcont.continuousAt.eventually
      (gt_mem_nhds (show L * z₀.2 < (m : ℝ) + 1 from Int.lt_floor_add_one _))] with z h1 h2
  change M.merged (γ z.1) R z.2 = if L * z.2 - m ≤ 0 then _ else _
  unfold Matching.merged
  rcases lt_trichotomy (L * z.2) m with hlt | heq | hgt
  · rw [if_pos (by linarith), show ⌊L * z.2⌋ = m - 1 by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith]
    exact congrArg _ (by ring)
  · rw [if_pos (by linarith), show ⌊L * z.2⌋ = m by rw [heq, Int.floor_intCast]]
    change _ = A (z.1, L * z.2 - m)
    rw [show L * z.2 - m = (0 : ℝ) by linarith, (htr z.1).self_of_nhds]
    exact congrArg _ (by linarith)
  · rw [if_neg (by linarith), show ⌊L * z.2⌋ = m by
      rw [Int.floor_eq_iff]; constructor <;> linarith]
    exact congrArg _ (by ring)

end Merging

end LatticeConjectures.Skein
