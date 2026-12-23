/-
Linking numbers of curves with their push-offs along two normal fields that differ by a twist.
-/
import Canon.Lemmas.Knot.SeifertJump

/-!
# Push-offs along two normal fields that differ by a twist

Let `c` be a closed curve of `ℝ³` and `ν₀`, `ν₁` two vector fields that agree along `c` except
on a straight segment of it, along which `ν₁` turns once about the segment relative to `ν₀`.
Then the linking numbers of `c` with its push-offs along the two fields differ by `1`, while the
linking numbers with curves that stay away from the segment do not see the difference.  This
compares the Seifert matrices of two surfaces that differ by a full twist in a band.

## Main results

* `Knot.linkingIntegral_pushOff_eq_of_convex`: two fields that differ along `c` only where the
  push-offs lie in a convex set give the same Gauss integral with a curve that avoids the set.
* `Knot.linkingIntegral_pushOff_sub_of_twist`,
  `Knot.eventually_curveLinkingNumber_pushOff_sub_of_twist`: the self-linking integral and the
  self-linking number jump by `± 4π` and `± 1` across a twist.
* `Knot.IsSeifertMatrix.OfCurves.exists_bordered_of_twist`,
  `Knot.IsSeifertMatrix.OfCurves.exists_bordered_of_frame`: the two matrices of linking numbers
  are one matrix bordered by the same row and column, with corner entries that differ by `1`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Knot

/-- The triple product of `e`, of `e` plus a multiple of `W` and of a multiple of `n`. -/
theorem tripleProduct_add_smul_zero_sub (e W n : EuclideanSpace ℝ (Fin 3)) (ε φ : ℝ) :
    tripleProduct (φ • e) (φ • e + (ε / 2) • W) (0 - ε • (n + n)) =
      -(ε ^ 2 * φ) * tripleProduct e W n := by
  simp only [Vassiliev.tripleProduct_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, smul_eq_mul]
  ring

/-- **Push-offs along two fields that agree off a convex set.**  Let `a`, `c` be smooth closed
curves and `ν₀`, `ν₁` smooth vector fields, and let `K` be a convex set that `a` does not meet.
If the push-offs of `c` by `ε` along `ν₀` and `ν₁` lie in `K` wherever the two fields differ
along `c`, and the push-off along `ν₀` does not meet `a`, then `a` has the same Gauss linking
integral with both push-offs: they are joined by the push-offs along the convex combinations of
the two fields, which do not meet `a`. -/
theorem linkingIntegral_pushOff_eq_of_convex {a c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpc : Function.Periodic c (2 * Real.pi))
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) (haK : ∀ s, a s ∉ K) {ε : ℝ}
    (hmem : ∀ t, ν₀ (c t) ≠ ν₁ (c t) → c t + ε • ν₀ (c t) ∈ K ∧ c t + ε • ν₁ (c t) ∈ K)
    (hoff : ∀ s t, a s ≠ c t + ε • ν₀ (c t)) :
    linkingIntegral a (IsSeifertMatrix.pushOff ν₀ ε c) =
      linkingIntegral a (IsSeifertMatrix.pushOff ν₁ ε c) := by
  have hg₂ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      c p.2 + ε • ((1 - p.1) • ν₀ (c p.2) + p.1 • ν₁ (c p.2)) :=
    ((hc.comp contDiff_snd).add
      ((((contDiff_const.sub contDiff_fst).smul (hν₀.comp (hc.comp contDiff_snd))).add
        (contDiff_fst.smul (hν₁.comp (hc.comp contDiff_snd)))).const_smul ε)).of_le
      ENat.LEInfty.out
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ s => a s)
    (g₂ := fun u t => c t + ε • ((1 - u) • ν₀ (c t) + u • ν₁ (c t)))
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out) hg₂ (fun _ s => hpa s)
    (fun u t => by simp only [hpc t]) (u := 0) (u' := 1) (fun v hv s t h => by
      rw [Set.uIcc_of_le zero_le_one] at hv
      by_cases heq : ν₀ (c t) = ν₁ (c t)
      · refine hoff s t ?_
        rw [h, ← heq, ← add_smul]
        simp
      · obtain ⟨h0, h1⟩ := hmem t heq
        refine haK s ?_
        have hcomb : c t + ε • ((1 - v) • ν₀ (c t) + v • ν₁ (c t)) =
            (1 - v) • (c t + ε • ν₀ (c t)) + v • (c t + ε • ν₁ (c t)) := by
          module
        rw [h, hcomb]
        exact hK h0 h1 (by linarith [hv.2]) hv.1 (by ring))
  simp only [one_smul, zero_smul, sub_zero, sub_self, add_zero, zero_add] at key
  exact key

/-- **The jump of the self-linking integral across a twist, for one push-off distance.**  Let `c`
be a smooth closed curve that runs along a straight segment `p + f t • e` for the parameters
in `[t₁, t₂]`, and let `ν₀`, `ν₁` be smooth vector fields that are orthogonal to `e`
along the inner part `[t₁', t₂']` of the segment and agree along the rest of the curve.  Suppose
that along the inner part a convex combination of the two fields vanishes only half way between
them and only at the parameter `t₀`, where `ν₀ = -ν₁`, and that `e`, the derivative of
`ν₀ + ν₁` along the curve at `t₀` and `ν₁` have non-zero triple product `D`.  If the push-off of
`c` by `ε > 0` along `ν₀` off the inner part does not meet `c`, and the push-offs of the inner
part along the convex combinations do not meet the part of `c` off the segment, then the Gauss
linking integral of `c` with its push-off along `ν₁` exceeds that with its push-off along `ν₀`
by `4π` times the sign of `-D`: the push-offs along the convex combinations pass through `c`
once. -/
theorem linkingIntegral_pushOff_sub_of_twist {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) (hpc : Function.Periodic c (2 * Real.pi))
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁)
    {t₁ t₁' t₀ t₂' t₂ : ℝ} (h1 : t₁ < t₁') (h1' : t₁' < t₀) (h2' : t₀ < t₂') (h2 : t₂' < t₂)
    {p e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Icc t₁ t₂)) {φ : ℝ} (hφ : 0 < φ) (hfd : HasDerivAt f φ t₀)
    (hstr : ∀ t ∈ Icc t₁ t₂, c t = p + f t • e)
    (h₀e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₀ (c t)) e = 0)
    (h₁e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₁ (c t)) e = 0)
    (hagree : ∀ t ∈ Icc t₂' (t₁' + 2 * Real.pi), ν₀ (c t) = ν₁ (c t))
    (hanti : ∀ t ∈ Icc t₁' t₂', ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • ν₀ (c t) + u • ν₁ (c t) = 0 → u = 1 / 2 ∧ t = t₀)
    (hmid : ν₀ (c t₀) + ν₁ (c t₀) = 0)
    (hD : tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hoff : ∀ s, ∀ t ∈ Icc t₂' (t₁' + 2 * Real.pi), c s ≠ c t + ε • ν₀ (c t))
    (hfar : ∀ s ∈ Icc t₂ (t₁ + 2 * Real.pi), ∀ t ∈ Icc t₁' t₂', ∀ u ∈ Icc (0 : ℝ) 1,
      c s ≠ c t + ε • ((1 - u) • ν₀ (c t) + u • ν₁ (c t))) :
    linkingIntegral c (IsSeifertMatrix.pushOff ν₁ ε c) -
        linkingIntegral c (IsSeifertMatrix.pushOff ν₀ ε c) =
      4 * Real.pi * Real.sign
        (-tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set W := deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀ with hW
  set n₁ := ν₁ (c t₀) with hn₁
  have hn₀ : ν₀ (c t₀) = -n₁ := eq_neg_of_add_eq_zero_left hmid
  have hg₂ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      c p.2 + ε • ((1 / 2 - p.1) • ν₀ (c p.2) + (1 / 2 + p.1) • ν₁ (c p.2)) :=
    ((hc.comp contDiff_snd).add
      ((((contDiff_const.sub contDiff_fst).smul (hν₀.comp (hc.comp contDiff_snd))).add
        ((contDiff_const.add contDiff_fst).smul (hν₁.comp (hc.comp contDiff_snd)))).const_smul
          ε)).of_le ENat.LEInfty.out
  -- the derivatives at the crossing
  have ht₀ : t₀ ∈ Ioo t₁ t₂ := ⟨h1.trans h1', h2'.trans h2⟩
  have e0 : deriv c t₀ = φ • e := by
    have hev : c =ᶠ[𝓝 t₀] fun t => p + f t • e := by
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
      exact hstr t ⟨ht.1.le, ht.2.le⟩
    exact (((hfd.smul_const e).const_add p).congr_of_eventuallyEq hev).deriv
  have hsum : DifferentiableAt ℝ (fun t => ν₀ (c t) + ν₁ (c t)) t₀ :=
    ((hν₀.comp hc).add (hν₁.comp hc)).differentiable (by simp) t₀
  have e1 : deriv (fun t => c t + ε • ((1 / 2 - (0 : ℝ)) • ν₀ (c t) + (1 / 2 + (0 : ℝ)) • ν₁ (c t)))
      t₀ = φ • e + (ε / 2) • W := by
    have hfun : (fun t => c t + ε • ((1 / 2 - (0 : ℝ)) • ν₀ (c t) + (1 / 2 + (0 : ℝ)) • ν₁ (c t)))
        = fun t => c t + (ε / 2) • (ν₀ (c t) + ν₁ (c t)) := by
      funext t
      module
    rw [hfun]
    have hcd : HasDerivAt c (φ • e) t₀ := by
      rw [← e0]
      exact (hc.differentiable (by simp) t₀).hasDerivAt
    exact (hcd.add (hsum.hasDerivAt.const_smul (ε / 2))).deriv
  have e3 : deriv (fun v : ℝ => c t₀ + ε • ((1 / 2 - v) • ν₀ (c t₀) + (1 / 2 + v) • ν₁ (c t₀))) 0
      = ε • (n₁ + n₁) := by
    have hfun : (fun v : ℝ => c t₀ + ε • ((1 / 2 - v) • ν₀ (c t₀) + (1 / 2 + v) • ν₁ (c t₀)))
        = fun v : ℝ => c t₀ + v • (ε • (n₁ + n₁)) := by
      funext v
      rw [hn₀]
      module
    rw [hfun]
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (ε • (n₁ + n₁))).const_add (c t₀)
    have h' : HasDerivAt (fun v : ℝ => c t₀ + v • (ε • (n₁ + n₁))) (ε • (n₁ + n₁)) 0 := by
      simpa using h
    exact h'.deriv
  have key := linkingIntegral_sub_eq_of_crossing (g₁ := fun _ s => c s)
    (g₂ := fun u t => c t + ε • ((1 / 2 - u) • ν₀ (c t) + (1 / 2 + u) • ν₁ (c t)))
    (a := -(1 / 2)) (b := 1 / 2) (s₀ := t₀) (t₀ := t₀) (by norm_num) (by norm_num)
    ((hc.comp contDiff_snd).of_le ENat.LEInfty.out) hg₂ (fun _ s => hpc s)
    (fun u t => by simp only [hpc t])
    (by
      simp only [sub_zero, add_zero]
      rw [← smul_add, hmid, smul_zero, smul_zero, add_zero])
    (fun u hu s t h => by
      -- reduce the parameter of the push-off to one period
      set t' := toIcoMod hpi t₁' t with ht'
      have ht'mem : t' ∈ Ico t₁' (t₁' + 2 * Real.pi) := toIcoMod_mem_Ico hpi t₁' t
      have hct : c t = c t' := by
        rw [ht', toIcoMod, hpc.sub_zsmul_eq]
      rw [hct] at h
      have hu01 : 1 / 2 + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu1 : 1 - (1 / 2 + u) = 1 / 2 - u := by ring
      by_cases hcase : t₂' ≤ t'
      · exfalso
        have hag := hagree t' ⟨hcase, ht'mem.2.le⟩
        refine hoff s t' ⟨hcase, ht'mem.2.le⟩ ?_
        rw [h, ← hag, ← add_smul]
        norm_num
      · have ht'in : t' ∈ Icc t₁' t₂' := ⟨ht'mem.1, (not_le.1 hcase).le⟩
        set s' := toIcoMod hpi t₁ s with hs'
        have hs'mem : s' ∈ Ico t₁ (t₁ + 2 * Real.pi) := toIcoMod_mem_Ico hpi t₁ s
        have hcs : c s = c s' := by
          rw [hs', toIcoMod, hpc.sub_zsmul_eq]
        rw [hcs] at h
        by_cases hcase2 : s' ≤ t₂
        · have hs1 := hstr s' ⟨hs'mem.1, hcase2⟩
          have ht1 := hstr t' ⟨h1.le.trans ht'in.1, ht'in.2.trans h2.le⟩
          have hinner : (f s' - f t') * inner ℝ e e = 0 := by
            have hh := congrArg (fun x => inner ℝ x e) h
            simp only [inner_add_left, inner_smul_left, h₀e t' ht'in, h₁e t' ht'in,
              mul_zero, add_zero, RCLike.conj_to_real] at hh
            rw [hs1, ht1] at hh
            simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hh
            linarith
          have hst : s' = t' := by
            have hee : inner ℝ e e ≠ 0 := by
              rw [real_inner_self_eq_norm_sq]
              exact pow_ne_zero 2 (norm_ne_zero_iff.2 he)
            have := (mul_eq_zero.1 hinner).resolve_right hee
            exact hf.injOn ⟨hs'mem.1, hcase2⟩ ⟨h1.le.trans ht'in.1, ht'in.2.trans h2.le⟩
              (by linarith)
          have hm : (1 - (1 / 2 + u)) • ν₀ (c t') + (1 / 2 + u) • ν₁ (c t') = 0 := by
            rw [hst] at h
            have h0 : ε • ((1 / 2 - u) • ν₀ (c t') + (1 / 2 + u) • ν₁ (c t')) = 0 := by
              have := h.symm
              rwa [add_eq_left] at this
            rw [hu1]
            exact (smul_eq_zero.1 h0).resolve_left hε.ne'
          obtain ⟨hu0, htt⟩ := hanti t' ht'in _ hu01 hm
          refine ⟨by linarith, ⟨toIcoDiv hpi t₁ s, ?_⟩, ⟨toIcoDiv hpi t₁' t, ?_⟩⟩
          · have := toIcoMod_add_toIcoDiv_zsmul hpi t₁ s
            rw [← hs', hst, htt, zsmul_eq_mul] at this
            linarith
          · have := toIcoMod_add_toIcoDiv_zsmul hpi t₁' t
            rw [← ht', htt, zsmul_eq_mul] at this
            linarith
        · exfalso
          refine hfar s' ⟨(not_le.1 hcase2).le, hs'mem.2.le⟩ t' ht'in _ hu01 ?_
          rw [hu1]
          exact h)
    (by
      simp only [e0, e1, e3, deriv_const]
      rw [tripleProduct_add_smul_zero_sub]
      exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hε.ne') hφ.ne')) hD)
  simp only [e0, e1, e3, deriv_const] at key
  rw [tripleProduct_add_smul_zero_sub] at key
  have hsign : Real.sign (-(ε ^ 2 * φ) * tripleProduct e W n₁) =
      Real.sign (-tripleProduct e W n₁) := by
    have hε2 : 0 < ε ^ 2 * φ := mul_pos (pow_pos hε 2) hφ
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · rw [Real.sign_of_pos (by nlinarith), Real.sign_of_pos (by linarith)]
    · rw [Real.sign_of_neg (by nlinarith), Real.sign_of_neg (by linarith)]
  rw [hsign] at key
  have hb : (fun t => c t + ε •
      ((1 / 2 - (1 / 2 : ℝ)) • ν₀ (c t) + (1 / 2 + (1 / 2 : ℝ)) • ν₁ (c t))) =
        IsSeifertMatrix.pushOff ν₁ ε c := by
    funext t
    simp only [IsSeifertMatrix.pushOff]
    norm_num
  have ha : (fun t => c t + ε • ((1 / 2 - (-(1 / 2) : ℝ)) • ν₀ (c t) +
      (1 / 2 + (-(1 / 2) : ℝ)) • ν₁ (c t))) = IsSeifertMatrix.pushOff ν₀ ε c := by
    funext t
    simp only [IsSeifertMatrix.pushOff]
    norm_num
  rw [hb, ha] at key
  exact key

/-- **The self-linking number across a twist.**  Let `F₀` be a compact smooth surface in `ℝ³`
with boundary curve `C₀` and smooth unit normal field `ν₀`, let `c` be a smooth closed curve of
`F₀` that runs along a straight segment `p + f t • e` for the parameters in `[t₁, t₂]` and does
not come back to the inner part `[t₁', t₂']` of the segment, and let `ν₁` be a second smooth
field, of length at most one and orthogonal to `e` along the inner part and equal to `ν₀` along
the rest of the curve.  Suppose that along the inner part a convex combination of the two fields
vanishes only half way between them and only at the parameter `t₀`, where `ν₀ = -ν₁`, and that
`e`, the derivative of `ν₀ + ν₁` along the curve at `t₀` and `ν₁` have non-zero triple product
`D`.  Then, for every small enough `ε > 0`, the linking number of `c` with its push-off by `ε`
along `ν₁` exceeds that with its push-off along `ν₀` by `1` if `D < 0` and by `-1` if `D > 0`. -/
theorem eventually_curveLinkingNumber_pushOff_sub_of_twist
    {F₀ C₀ : Set (EuclideanSpace ℝ (Fin 3))} (hF₀ : IsCompact F₀)
    (hint : ∀ p ∈ F₀ \ C₀, IsSurfaceAt F₀ p) (hedge : ∀ p ∈ C₀, IsSurfaceWithEdgeAt F₀ C₀ p)
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁) (hunit : ∀ p ∈ F₀, ‖ν₀ p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F₀) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν₀ (γ 0)) w = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hpc : Function.Periodic c (2 * Real.pi)) (hcF : ∀ t, c t ∈ F₀)
    {t₁ t₁' t₀ t₂' t₂ : ℝ} (h1 : t₁ < t₁') (h1' : t₁' < t₀) (h2' : t₀ < t₂') (h2 : t₂' < t₂)
    {p e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Icc t₁ t₂)) {φ : ℝ} (hφ : 0 < φ) (hfd : HasDerivAt f φ t₀)
    (hstr : ∀ t ∈ Icc t₁ t₂, c t = p + f t • e)
    (hback : ∀ s ∈ Icc t₂ (t₁ + 2 * Real.pi), ∀ t ∈ Icc t₁' t₂', c s ≠ c t)
    (h₀e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₀ (c t)) e = 0)
    (h₁e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₁ (c t)) e = 0)
    (hle : ∀ t ∈ Icc t₁' t₂', ‖ν₁ (c t)‖ ≤ 1)
    (hagree : ∀ t ∈ Icc t₂' (t₁' + 2 * Real.pi), ν₀ (c t) = ν₁ (c t))
    (hanti : ∀ t ∈ Icc t₁' t₂', ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • ν₀ (c t) + u • ν₁ (c t) = 0 → u = 1 / 2 ∧ t = t₀)
    (hmid : ν₀ (c t₀) + ν₁ (c t₀) = 0)
    (hD : tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber c (IsSeifertMatrix.pushOff ν₁ ε c) -
        curveLinkingNumber c (IsSeifertMatrix.pushOff ν₀ ε c) =
          if tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) < 0 then 1
          else -1 := by
  have hoffF := eventually_forall_add_smul_notMem hF₀ hint hedge hν₀.continuous.continuousOn
    hunit ho
  -- the part of the curve off the segment stays away from the inner part of the segment
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ s ∈ Icc t₂ (t₁ + 2 * Real.pi), ∀ t ∈ Icc t₁' t₂',
      δ ≤ ‖c s - c t‖ := by
    rcases (Icc t₂ (t₁ + 2 * Real.pi) ×ˢ Icc t₁' t₂').eq_empty_or_nonempty with hK | hK
    · refine ⟨1, one_pos, fun s hs t ht => ?_⟩
      have : (s, t) ∈ Icc t₂ (t₁ + 2 * Real.pi) ×ˢ Icc t₁' t₂' := ⟨hs, ht⟩
      rw [hK] at this
      exact absurd this (Set.notMem_empty _)
    · have hcont : ContinuousOn (fun q : ℝ × ℝ => ‖c q.1 - c q.2‖)
          (Icc t₂ (t₁ + 2 * Real.pi) ×ˢ Icc t₁' t₂') :=
        ((hc.continuous.comp continuous_fst).sub (hc.continuous.comp continuous_snd)).norm
          |>.continuousOn
      obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK hcont
      refine ⟨‖c q.1 - c q.2‖, norm_pos_iff.2 (sub_ne_zero.2 (hback q.1 hq.1 q.2 hq.2)),
        fun s hs t ht => ?_⟩
      exact isMinOn_iff.1 hmin (s, t) ⟨hs, ht⟩
  filter_upwards [hoffF, Ioo_mem_nhdsGT hδ] with ε hεoff hε
  have key := linkingIntegral_pushOff_sub_of_twist hc hpc hν₀ hν₁ h1 h1' h2' h2 he hf hφ hfd hstr
    h₀e h₁e hagree hanti hmid hD hε.1
    (fun s t _ h => hεoff (c t) (hcF t) (h ▸ hcF s))
    (fun s hs t ht u hu h => by
      have hn : ‖c s - c t‖ ≤ ε := by
        rw [h, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.1.le]
        have h0 : ‖(1 - u) • ν₀ (c t) + u • ν₁ (c t)‖ ≤ 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2),
            Real.norm_of_nonneg hu.1, hunit _ (hcF t)]
          have := hle t ht
          nlinarith [hu.1, hu.2]
        nlinarith [hε.1]
      linarith [hδle s hs t ht, hε.2])
  set D := tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) with hDdef
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hdiv : linkingIntegral c (IsSeifertMatrix.pushOff ν₁ ε c) / (4 * Real.pi) =
      linkingIntegral c (IsSeifertMatrix.pushOff ν₀ ε c) / (4 * Real.pi) +
        ((if D < 0 then 1 else -1 : ℤ) : ℝ) := by
    have h : linkingIntegral c (IsSeifertMatrix.pushOff ν₁ ε c) =
        linkingIntegral c (IsSeifertMatrix.pushOff ν₀ ε c) + 4 * Real.pi * Real.sign (-D) := by
      linarith [key]
    rw [h, add_div, mul_div_cancel_left₀ _ hpi]
    congr 1
    split_ifs with hlt
    · rw [Real.sign_of_pos (neg_pos.2 hlt)]
      simp
    · have hpos : 0 < D := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hD)
      rw [Real.sign_of_neg (neg_neg_of_pos hpos)]
      simp
  unfold curveLinkingNumber
  rw [hdiv, round_add_intCast]
  ring

/-- **Seifert matrices across a twist.**  Let `F₀` be a compact smooth surface in `ℝ³` with
boundary curve `C₀` and smooth unit normal field `ν₀`, and `ν₁` a second smooth field.  Let
`a₁, …, aᵣ` be smooth closed curves of `F₀` along which the two fields agree and which stay out
of a convex set `K`, and let `c` be a smooth closed curve of `F₀` along which the two fields
differ only on a straight segment, where the small push-offs of `c` along both fields lie in
`K` and the field `ν₁` turns once about the segment relative to `ν₀`, as in
`Knot.eventually_curveLinkingNumber_pushOff_sub_of_twist`.  If `S'` is the matrix of the linking
numbers of the curves `aᵢ` with their push-offs along `ν₀`, then the matrices of the linking
numbers of the curves `a₁, …, aᵣ, c` with their push-offs along `ν₀` and along `ν₁` are `S'`
bordered by the same column `u` and the same row `v`, with corner entries `m` and `m ± 1`. -/
theorem IsSeifertMatrix.OfCurves.exists_bordered_of_twist
    {F₀ C₀ : Set (EuclideanSpace ℝ (Fin 3))} (hF₀ : IsCompact F₀)
    (hint : ∀ p ∈ F₀ \ C₀, IsSurfaceAt F₀ p) (hedge : ∀ p ∈ C₀, IsSurfaceWithEdgeAt F₀ C₀ p)
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁) (hunit : ∀ p ∈ F₀, ‖ν₀ p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F₀) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν₀ (γ 0)) w = 0)
    {r : ℕ} {a : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hpa : ∀ i, Function.Periodic (a i) (2 * Real.pi)) (haF : ∀ i t, a i t ∈ F₀)
    (haν : ∀ i t, ν₀ (a i t) = ν₁ (a i t))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) (haK : ∀ i t, a i t ∉ K)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hpc : Function.Periodic c (2 * Real.pi)) (hcF : ∀ t, c t ∈ F₀)
    {t₁ t₁' t₀ t₂' t₂ : ℝ} (h1 : t₁ < t₁') (h1' : t₁' < t₀) (h2' : t₀ < t₂') (h2 : t₂' < t₂)
    (hcK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc t₁' t₂', ν₀ (c t) ≠ ν₁ (c t) →
      c t + ε • ν₀ (c t) ∈ K ∧ c t + ε • ν₁ (c t) ∈ K)
    (hle : ∀ t ∈ Icc t₁' t₂', ‖ν₁ (c t)‖ ≤ 1)
    {p e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Icc t₁ t₂)) {φ : ℝ} (hφ : 0 < φ) (hfd : HasDerivAt f φ t₀)
    (hstr : ∀ t ∈ Icc t₁ t₂, c t = p + f t • e)
    (hback : ∀ s ∈ Icc t₂ (t₁ + 2 * Real.pi), ∀ t ∈ Icc t₁' t₂', c s ≠ c t)
    (h₀e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₀ (c t)) e = 0)
    (h₁e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₁ (c t)) e = 0)
    (hagree : ∀ t ∈ Icc t₂' (t₁' + 2 * Real.pi), ν₀ (c t) = ν₁ (c t))
    (hanti : ∀ t ∈ Icc t₁' t₂', ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • ν₀ (c t) + u • ν₁ (c t) = 0 → u = 1 / 2 ∧ t = t₀)
    (hmid : ν₀ (c t₀) + ν₁ (c t₀) = 0)
    (hD : tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) ≠ 0)
    {S' : Matrix (Fin r) (Fin r) ℤ} (hS' : IsSeifertMatrix.OfCurves ν₀ a S')
    {A : Fin (r + 1) → ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ∀ i, A (Fin.castSucc i) = a i)
    (hAc : A (Fin.last r) = c) :
    ∃ (u v : Fin r → ℤ) (m : ℤ),
      IsSeifertMatrix.OfCurves ν₀ A (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S' (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => m))) ∧
      IsSeifertMatrix.OfCurves ν₁ A (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S' (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => m +
            if tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) < 0 then 1
            else -1))) := by
  have hoffF := eventually_forall_add_smul_notMem hF₀ hint hedge hν₀.continuous.continuousOn
    hunit ho
  choose u hu using fun i => exists_eventually_curveLinkingNumber_add_smul_eq hν₀ hoffF (ha i) hc
    (hpa i) hpc (haF i) hcF
  choose v hv using fun j => exists_eventually_curveLinkingNumber_add_smul_eq hν₀ hoffF hc (ha j)
    hpc (hpa j) hcF (haF j)
  obtain ⟨m, hm⟩ := exists_eventually_curveLinkingNumber_add_smul_eq hν₀ hoffF hc hc hpc hpc hcF
    hcF
  have htw := eventually_curveLinkingNumber_pushOff_sub_of_twist hF₀ hint hedge hν₀ hν₁ hunit ho
    hc hpc hcF h1 h1' h2' h2 he hf hφ hfd hstr hback h₀e h₁e hle hagree hanti hmid hD
  have hAr : ∀ j : Fin 1, A (finSumFinEquiv (Sum.inr j)) = c := fun j => by
    have : (finSumFinEquiv (Sum.inr j) : Fin (r + 1)) = Fin.last r := by
      ext
      simp
    rw [this, hAc]
  have hAl : ∀ i : Fin r, A (finSumFinEquiv (Sum.inl i)) = a i := fun i => hA i
  have hpush : ∀ (ε : ℝ) (j : Fin r),
      IsSeifertMatrix.pushOff ν₁ ε (a j) = IsSeifertMatrix.pushOff ν₀ ε (a j) := fun ε j => by
    funext t
    simp only [IsSeifertMatrix.pushOff, haν j t]
  refine ⟨u, v, m, ?_, ?_⟩
  · filter_upwards [hS', Filter.eventually_all.2 hu, Filter.eventually_all.2 hv, hm]
      with ε hεS hεu hεv hεm i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hAl, hAr]
    · exact hεS i j
    · exact (hεu i).symm
    · exact (hεv j).symm
    · exact hεm.symm
  · filter_upwards [hS', Filter.eventually_all.2 hu, Filter.eventually_all.2 hv, hm, htw, hoffF,
      hcK] with ε hεS hεu hεv hεm hεtw hεoff hεK i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hAl, hAr]
    · rw [hpush]
      exact hεS i j
    · rw [← hεu i]
      have hinner : ∀ t, ν₀ (c t) ≠ ν₁ (c t) →
          c t + ε • ν₀ (c t) ∈ K ∧ c t + ε • ν₁ (c t) ∈ K := fun t hne => by
        have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        have hmem : toIcoMod hpi t₁' t ∈ Ico t₁' (t₁' + 2 * Real.pi) := toIcoMod_mem_Ico hpi t₁' t
        have hct : c t = c (toIcoMod hpi t₁' t) := by
          rw [toIcoMod, hpc.sub_zsmul_eq]
        rw [hct] at hne ⊢
        have hlt : toIcoMod hpi t₁' t < t₂' := by
          by_contra hge
          exact hne (hagree _ ⟨not_lt.1 hge, hmem.2.le⟩)
        exact hεK _ ⟨hmem.1, hlt.le⟩ hne
      have key := linkingIntegral_pushOff_eq_of_convex (ha i) hc (hpa i) hpc hν₀ hν₁
        hK (haK i) (ε := ε) hinner
        (fun s t h => hεoff (c t) (hcF t) (h ▸ haF i s))
      unfold curveLinkingNumber
      rw [← key]
      rfl
    · rw [hpush]
      exact (hεv j).symm
    · have h0 : curveLinkingNumber c (IsSeifertMatrix.pushOff ν₀ ε c) = m := hεm
      rw [← h0, ← hεtw]
      ring

/-- The triple product of `e`, a multiple of `e₃` and a multiple of `e₂`. -/
theorem tripleProduct_smul_smul_swap (e e₂ e₃ : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    tripleProduct e (a • e₃) (b • e₂) = -(a * b) * tripleProduct e e₂ e₃ := by
  simp only [Vassiliev.tripleProduct_eq, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Seifert matrices across a half twist, in a frame.**  Let `F₀` be a compact smooth surface
in `ℝ³` with boundary curve `C₀` and smooth unit normal field `ν₀`, and `ν₁` a second smooth
field.  Let `a₁, …, aᵣ` be smooth closed curves of `F₀` along which the two fields agree and
which stay out of a convex set `K`, and let `c` be a smooth closed curve of `F₀` that runs
along a straight segment `p + f t • e` for the parameters in `[t₁, t₂]`, does not come back to
the inner part `[t₁', t₂']` of the segment, where its small push-offs along the two fields lie
in `K` wherever the fields differ, and along the rest of which the two fields agree.  Let `e₂`,
`e₃` be orthogonal unit vectors orthogonal to `e`, the frame `(e, e₂, e₃)` being positive, and
suppose that along the inner part `ν₀ = x e₃ - y e₂` and `ν₁ = x e₃ + y e₂`, where the
coefficient `x` vanishes only at `t₀`, with a positive derivative, and `y` is positive at `t₀`:
the two fields turn from `-e₃` to `e₃` on opposite sides of `e`.  If `S'` is the matrix of
the linking numbers of the curves `aᵢ` with their push-offs along `ν₀`, then the matrices of
the linking numbers of the curves `a₁, …, aᵣ, c` with their push-offs along `ν₀` and along
`ν₁` are `S'` bordered by the same column `u` and the same row `v`, with corner entries `m`
and `m + 1`. -/
theorem IsSeifertMatrix.OfCurves.exists_bordered_of_frame
    {F₀ C₀ : Set (EuclideanSpace ℝ (Fin 3))} (hF₀ : IsCompact F₀)
    (hint : ∀ p ∈ F₀ \ C₀, IsSurfaceAt F₀ p) (hedge : ∀ p ∈ C₀, IsSurfaceWithEdgeAt F₀ C₀ p)
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁) (hunit : ∀ p ∈ F₀, ‖ν₀ p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F₀) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν₀ (γ 0)) w = 0)
    {r : ℕ} {a : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hpa : ∀ i, Function.Periodic (a i) (2 * Real.pi)) (haF : ∀ i t, a i t ∈ F₀)
    (haν : ∀ i t, ν₀ (a i t) = ν₁ (a i t))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) (haK : ∀ i t, a i t ∉ K)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hpc : Function.Periodic c (2 * Real.pi)) (hcF : ∀ t, c t ∈ F₀)
    {t₁ t₁' t₀ t₂' t₂ : ℝ} (h1 : t₁ < t₁') (h1' : t₁' < t₀) (h2' : t₀ < t₂') (h2 : t₂' < t₂)
    (hcK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc t₁' t₂', ν₀ (c t) ≠ ν₁ (c t) →
      c t + ε • ν₀ (c t) ∈ K ∧ c t + ε • ν₁ (c t) ∈ K)
    {p e : EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Icc t₁ t₂)) {φ : ℝ} (hφ : 0 < φ) (hfd : HasDerivAt f φ t₀)
    (hstr : ∀ t ∈ Icc t₁ t₂, c t = p + f t • e)
    (hback : ∀ s ∈ Icc t₂ (t₁ + 2 * Real.pi), ∀ t ∈ Icc t₁' t₂', c s ≠ c t)
    (hagree : ∀ t ∈ Icc t₂' (t₁' + 2 * Real.pi), ν₀ (c t) = ν₁ (c t))
    {e₂ e₃ : EuclideanSpace ℝ (Fin 3)} (he₂ : inner ℝ e₂ e = 0) (he₃ : inner ℝ e₃ e = 0)
    (h23 : inner ℝ e₂ e₃ = 0) (hn₂ : ‖e₂‖ = 1) (hn₃ : ‖e₃‖ = 1)
    (hpos : 0 < tripleProduct e e₂ e₃) {x y : ℝ → ℝ}
    (hx₀ : ∀ t ∈ Icc t₁' t₂', ν₀ (c t) = x t • e₃ - y t • e₂)
    (hx₁ : ∀ t ∈ Icc t₁' t₂', ν₁ (c t) = x t • e₃ + y t • e₂)
    (hx : ∀ t ∈ Icc t₁' t₂', x t = 0 → t = t₀) (hxt₀ : x t₀ = 0) {α : ℝ} (hα : 0 < α)
    (hxd : HasDerivAt x α t₀) (hy : 0 < y t₀)
    (hxy : ∀ t ∈ Icc t₁' t₂', x t ^ 2 + y t ^ 2 ≤ 1)
    {S' : Matrix (Fin r) (Fin r) ℤ} (hS' : IsSeifertMatrix.OfCurves ν₀ a S')
    {A : Fin (r + 1) → ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ∀ i, A (Fin.castSucc i) = a i)
    (hAc : A (Fin.last r) = c) :
    ∃ (u v : Fin r → ℤ) (m : ℤ),
      IsSeifertMatrix.OfCurves ν₀ A (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S' (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => m))) ∧
      IsSeifertMatrix.OfCurves ν₁ A (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S' (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => m + 1))) := by
  have he : e ≠ 0 := by
    rintro rfl
    simp [Vassiliev.tripleProduct_eq] at hpos
  have ht₀ : t₀ ∈ Icc t₁' t₂' := ⟨h1'.le, h2'.le⟩
  have h22 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  have h33 : inner ℝ e₃ e₃ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn₃, one_pow]
  have h32 : inner ℝ e₃ e₂ = (0 : ℝ) := by rw [real_inner_comm, h23]
  have h₀e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₀ (c t)) e = 0 := fun t ht => by
    rw [hx₀ t ht, inner_sub_left, inner_smul_left, inner_smul_left, he₂, he₃]
    simp
  have h₁e : ∀ t ∈ Icc t₁' t₂', inner ℝ (ν₁ (c t)) e = 0 := fun t ht => by
    rw [hx₁ t ht, inner_add_left, inner_smul_left, inner_smul_left, he₂, he₃]
    simp
  have hle : ∀ t ∈ Icc t₁' t₂', ‖ν₁ (c t)‖ ≤ 1 := fun t ht => by
    have hsq : ‖ν₁ (c t)‖ ^ 2 = x t ^ 2 + y t ^ 2 := by
      rw [hx₁ t ht, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h22, h33,
        h23, h32, RCLike.conj_to_real]
      ring
    have h1 := hxy t ht
    rw [← hsq] at h1
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  have hanti : ∀ t ∈ Icc t₁' t₂', ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • ν₀ (c t) + u • ν₁ (c t) = 0 → u = 1 / 2 ∧ t = t₀ := fun t ht u _ h => by
    rw [hx₀ t ht, hx₁ t ht] at h
    have h3 := congrArg (fun z => inner ℝ z e₃) h
    simp only [inner_add_left, inner_sub_left, inner_smul_left, h33, h23, inner_zero_left,
      RCLike.conj_to_real] at h3
    have hxt : x t = 0 := by linarith
    have htt : t = t₀ := hx t ht hxt
    subst htt
    have h2 := congrArg (fun z => inner ℝ z e₂) h
    simp only [inner_add_left, inner_sub_left, inner_smul_left, h22, h32, inner_zero_left,
      RCLike.conj_to_real] at h2
    refine ⟨?_, rfl⟩
    have h2' : (2 * u - 1) * y t = 0 := by linarith
    have := (mul_eq_zero.1 h2').resolve_right hy.ne'
    linarith
  have hmid : ν₀ (c t₀) + ν₁ (c t₀) = 0 := by
    rw [hx₀ t₀ ht₀, hx₁ t₀ ht₀, hxt₀]
    simp
  have hW : deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀ = (2 * α) • e₃ := by
    have hev : (fun t => ν₀ (c t) + ν₁ (c t)) =ᶠ[𝓝 t₀] fun t => (2 * x t) • e₃ := by
      filter_upwards [Icc_mem_nhds h1' h2'] with t ht
      rw [hx₀ t ht, hx₁ t ht]
      module
    have hd : HasDerivAt (fun t => (2 * x t) • e₃) ((2 * α) • e₃) t₀ :=
      (hxd.const_mul 2).smul_const e₃
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hn₁ : ν₁ (c t₀) = y t₀ • e₂ := by
    rw [hx₁ t₀ ht₀, hxt₀]
    simp
  have hDneg : tripleProduct e (deriv (fun t => ν₀ (c t) + ν₁ (c t)) t₀) (ν₁ (c t₀)) < 0 := by
    rw [hW, hn₁, tripleProduct_smul_smul_swap]
    have : 0 < 2 * α * y t₀ * tripleProduct e e₂ e₃ := by positivity
    linarith
  have key := IsSeifertMatrix.OfCurves.exists_bordered_of_twist hF₀ hint hedge hν₀ hν₁ hunit ho
    ha hpa haF haν hK haK hc hpc hcF h1 h1' h2' h2 hcK hle he hf hφ hfd hstr hback h₀e h₁e
    hagree hanti hmid hDneg.ne hS' hA hAc
  rw [if_pos hDneg] at key
  exact key

end Knot
