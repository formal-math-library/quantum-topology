/-
The seam of a family of arcs whose image under the gluing map is a link.
-/
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Canon.Lemmas.Knot.TangleClosure.LinearEnds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The seam of a closure

If the arcs of a tangle, with heights linear near their ends, glue to a link, then every top end
lies over a bottom end and the horizontal positions continue smoothly through the seam: in the
chart around the seam the link is a curve whose height has non-zero derivative, as the horizontal
position moves at most proportionally to the height.

## Main results

* `Knot.ArcFamily.exists_seam`: the permutation of the ends and the smoothness across the seam.
-/

open Set Filter Topology Asymptotics Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot

namespace ArcFamily

variable {n : ℕ} (b : ArcFamily n)

/-- The arcs lie over the open disc. -/
theorem norm_fst_lt (u : ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(b.arc u i s).1‖ < 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact mem_ball_zero_iff.1 (b.isArcMotion.zero_mem u i).1
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact mem_ball_zero_iff.1 (b.isArcMotion.one_mem u i).1
  exact mem_ball_zero_iff.1 (b.isArcMotion.mem_openCylinder u i s ⟨h0, h1⟩).1

/-- An arc has a whole height only at its ends. -/
theorem eq_zero_or_one_of_height {u : ℝ} {i : Fin n} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {m : ℤ}
    (h : (b.arc u i s).2 = m) : s = 0 ∨ s = 1 := by
  by_contra hne
  rw [not_or] at hne
  have hI := (b.isArcMotion.mem_openCylinder u i s
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩).2
  rw [h] at hI
  have h0 : (0 : ℤ) < m := by exact_mod_cast hI.1
  have h1 : m < 1 := by exact_mod_cast hI.2
  omega

/-- The bottom ends are at different points of the disc. -/
theorem eq_of_fst_zero_eq {u : ℝ} {i j : Fin n} (h : (b.arc u i 0).1 = (b.arc u j 0).1) :
    i = j :=
  (b.isArcMotion.injective u i j 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
    (Prod.ext h (by rw [b.height_zero, b.height_zero]))).1

/-- The top ends are at different points of the disc. -/
theorem eq_of_fst_one_eq {u : ℝ} {i j : Fin n} (h : (b.arc u i 1).1 = (b.arc u j 1).1) :
    i = j :=
  (b.isArcMotion.injective u i j 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    (Prod.ext h (by rw [b.height_one, b.height_one]))).1

/-- Near the image of an end the glued arcs consist of short end pieces over the same point. -/
theorem eventually_end_zone {z : ℂ} (hz : ‖z‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ v in 𝓝 (closureMap (z, 0)), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, closureMap (b.arc 0 i s) = v →
      s < δ ∧ (b.arc 0 i 0).1 = z ∨ 1 - δ < s ∧ (b.arc 0 i 1).1 = z := by
  refine eventually_all.2 fun i => ?_
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => closureMap
    (IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict (b.arc 0 i)) s) with hf
  have hfc : Continuous f := contDiff_closureMap.continuous.comp
    (continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1
      (b.isArcMotion.contDiffOn_arc 0 i).continuousOn))
  have hfeq : ∀ s ∈ Icc (0 : ℝ) 1, f s = closureMap (b.arc 0 i s) := fun s hs => by
    simp [hf, IccExtend_of_mem _ _ hs]
  refine (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun v s => f s = v →
    s < δ ∧ (b.arc 0 i 0).1 = z ∨ 1 - δ < s ∧ (b.arc 0 i 1).1 = z) fun s hs => ?_).mono
      fun v hv s hs he => hv s hs ((hfeq s hs).trans he)
  by_cases h : f s = closureMap (z, 0)
  · rw [hfeq s hs] at h
    obtain ⟨h1, m, hm⟩ := (closureMap_eq_iff (b.norm_fst_lt 0 i hs) hz).1 h
    rw [zero_add] at hm
    rcases b.eq_zero_or_one_of_height hs hm with rfl | rfl
    · filter_upwards [(continuous_snd.tendsto _).eventually (eventually_lt_nhds hδ)] with p hp _
      exact Or.inl ⟨hp, h1⟩
    · filter_upwards [(continuous_snd.tendsto _).eventually
        (eventually_gt_nhds (show 1 - δ < (1 : ℝ) by linarith))] with p hp _
      exact Or.inr ⟨hp, h1⟩
  · filter_upwards [(isOpen_ne_fun (hfc.comp continuous_snd) continuous_fst).mem_nhds
      (show f s ≠ closureMap (z, 0) from h)] with p hp he
    exact absurd he hp

/-- The horizontal position moves at most proportionally to the parameter. -/
theorem exists_end_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(b.arc 0 i s).1 - (b.arc 0 i 0).1‖ ≤ C * s ∧
        ‖(b.arc 0 i s).1 - (b.arc 0 i 1).1‖ ≤ C * (1 - s) := by
  have hd : ∀ i, ContDiffOn ℝ ∞ (fun s => (b.arc 0 i s).1) (Icc 0 1) := fun i =>
    contDiff_fst.comp_contDiffOn (b.isArcMotion.contDiffOn_arc 0 i)
  choose C hC using fun i => isCompact_Icc.exists_bound_of_continuousOn
    ((hd i).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  refine ⟨∑ i, max (C i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i s hs => ?_⟩
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin (fun s => (b.arc 0 i s).1) (Icc 0 1) x‖ ≤
      ∑ i, max (C i) 0 := fun x hx => ((hC i x hx).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ i))
  have hle := fun y (hy : y ∈ Icc (0 : ℝ) 1) =>
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      ((hd i).differentiableOn (by simp)) hb hy hs
  refine ⟨?_, ?_⟩
  · have := hle 0 (left_mem_Icc.2 zero_le_one)
    rwa [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
  · have := hle 1 (right_mem_Icc.2 zero_le_one)
    rwa [Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2]), neg_sub] at this

/-- Over every top end there is a bottom end, and the two pieces join smoothly. -/
theorem exists_seam_at {k η : ℝ} (h : b.HasLinearEnds k η) {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : L.carrier = closureMap '' b.carrier 0) (i₀ : Fin n) :
    ∃ j, (b.arc 0 i₀ 1).1 = (b.arc 0 j 0).1 ∧ ContDiffAt ℝ ∞
      (fun x => if 0 ≤ x then (b.arc 0 j x).1 else (b.arc 0 i₀ (1 + x)).1) 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hk := h.slope_pos
  set z : ℂ := (b.arc 0 i₀ 1).1 with hz0
  have hz : ‖z‖ < 1 := b.norm_fst_lt 0 i₀ h1
  obtain ⟨j₀, t₀, ht₀⟩ : ∃ (j : Fin m) (t : ℝ), L.toFun j t = closureMap (z, 0) := by
    have hq : closureMap (z, 0) ∈ L.carrier := by
      refine hL ▸ ⟨b.arc 0 i₀ 1, mem_iUnion.2 ⟨i₀, 1, h1, rfl⟩, ?_⟩
      rw [show b.arc 0 i₀ 1 = (z, (0 : ℝ) + ((1 : ℤ) : ℝ)) from
        Prod.ext rfl (by simp [b.height_one]), closureMap_add_int (z, 0)]
    simpa [Link.carrier] using hq
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := L.toFun j₀ with hf
  have hfs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 (L.contMDiff' j₀)
  set c : ℝ → ℂ × ℝ := fun t => closureChart 0 (f t) with hc
  have hcs : ContDiffAt ℝ ∞ c t₀ := (contDiffAt_closureChart
    (by rw [ht₀]; exact chartX_closureMap_pos hz (by norm_num))).comp t₀ hfs.contDiffAt
  have hc0 : c t₀ = (z, 0) := by
    simp only [hc, ht₀]
    exact closureChart_closureMap hz (by norm_num)
  set δ := min η (1 / (8 * k)) with hδ
  have hδ0 : 0 < δ := lt_min h.zone_pos (by positivity)
  have hδk : k * δ ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le).trans_eq (by field_simp)
  set A : ℝ → Prop := fun t => ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
    (b.arc 0 i 0).1 = z ∧ c t = ((b.arc 0 i s).1, k * s)
  set B : ℝ → Prop := fun t => ∃ i, ∃ s ∈ Icc (0 : ℝ) 1,
    (b.arc 0 i 1).1 = z ∧ c t = ((b.arc 0 i s).1, -(k * (1 - s)))
  -- near `t₀` the chart reads off an end piece over `z`
  have hE : ∀ᶠ t in 𝓝 t₀, closureMap (c t) = f t ∧ (A t ∨ B t) := by
    filter_upwards [(ht₀ ▸ hfs.continuous.tendsto t₀ :
      Tendsto f (𝓝 t₀) (𝓝 (closureMap (z, 0)))).eventually (b.eventually_end_zone hz hδ0)]
      with t ht
    obtain ⟨x, hx, hxe⟩ : f t ∈ closureMap '' b.carrier 0 :=
      hL ▸ mem_iUnion.2 ⟨j₀, t, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    rcases ht i s hs hxe with ⟨hsδ, hi⟩ | ⟨hsδ, hi⟩
    · have hh : (b.arc 0 i s).2 = k * s :=
        h.bottom i s ⟨hs.1, hsδ.le.trans (min_le_left _ _)⟩
      have hce : c t = ((b.arc 0 i s).1, k * s) := by
        rw [← hh, hc, Prod.mk.eta]
        show closureChart 0 (f t) = _
        rw [← hxe, closureChart_closureMap (b.norm_fst_lt 0 i hs)]
        rw [hh, sub_zero, abs_of_nonneg (mul_nonneg hk.le hs.1)]
        nlinarith
      exact ⟨by rw [hce, ← hh, Prod.mk.eta, hxe], Or.inl ⟨i, s, hs, hi, hce⟩⟩
    · have hh : (b.arc 0 i s).2 = -(k * (1 - s)) + ((1 : ℤ) : ℝ) := by
        rw [h.top i s ⟨by linarith [min_le_left η (1 / (8 * k))], hs.2⟩, Int.cast_one]
        ring
      have hsh : closureMap (b.arc 0 i s) = closureMap ((b.arc 0 i s).1, -(k * (1 - s))) := by
        conv_lhs => rw [← Prod.mk.eta (p := b.arc 0 i s), hh]
        exact closureMap_add_int ((b.arc 0 i s).1, -(k * (1 - s))) 1
      have hce : c t = ((b.arc 0 i s).1, -(k * (1 - s))) := by
        show closureChart 0 (f t) = _
        rw [← hxe, hsh, closureChart_closureMap (p := ((b.arc 0 i s).1, -(k * (1 - s))))
          (b.norm_fst_lt 0 i hs)]
        rw [sub_zero, abs_neg, abs_of_nonneg (mul_nonneg hk.le (by linarith [hs.2]))]
        nlinarith
      exact ⟨by rw [hce, ← hsh, hxe], Or.inr ⟨i, s, hs, hi, hce⟩⟩
  -- the height has non-zero derivative there
  obtain ⟨C, hC0, hC⟩ := b.exists_end_bound
  have hcd : HasDerivAt c (deriv c t₀) t₀ := (hcs.differentiableAt (by simp)).hasDerivAt
  have hZd : HasDerivAt (fun t => (c t).1) (deriv c t₀).1 t₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hcd
  have hHd : HasDerivAt (fun t => (c t).2) (deriv c t₀).2 t₀ :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hcd
  have hne : (deriv c t₀).2 ≠ 0 := by
    intro h2
    have hO : (fun t => (c t).1 - z) =O[𝓝 t₀] fun t => (c t).2 := by
      refine IsBigO.of_bound (C / k) (hE.mono fun t ht => ?_)
      rcases ht.2 with ⟨i, s, hs, hi, e⟩ | ⟨i, s, hs, hi, e⟩
      · rw [e, ← hi]
        refine (hC i s hs).1.trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le hs.1)]
        field_simp
      · rw [e, ← hi]
        refine (hC i s hs).2.trans (le_of_eq ?_)
        rw [norm_neg, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hk.le (by linarith [hs.2]))]
        field_simp
    have ho : (fun t => (c t).2) =o[𝓝 t₀] fun t => t - t₀ := by
      have := hasDerivAt_iff_isLittleO.1 (h2 ▸ hHd)
      simpa [hc0] using this
    have hZ0 : HasDerivAt (fun t => (c t).1) 0 t₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [hc0] using hO.trans_isLittleO ho
    have hv : deriv c t₀ = 0 := Prod.ext (hZd.unique hZ0) h2
    have hd : deriv f t₀ = 0 := by
      rw [← Filter.EventuallyEq.deriv_eq
        (show (fun t => closureMap (c t)) =ᶠ[𝓝 t₀] f from hE.mono fun t ht => ht.1)]
      have := (contDiff_closureMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₀ hcd
      rw [hv, map_zero] at this
      exact this.deriv
    apply L.mfderiv_ne_zero' j₀ t₀
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
    simp [← hf, hd]
    rfl
  -- the parameter of the curve as a function of the height
  set g : ℝ → ℝ := fun t => (c t).2 / k with hg
  have hgs : ContDiffAt ℝ ∞ g t₀ := (contDiff_snd.contDiffAt.comp t₀ hcs).div_const k
  have hg' : HasFDerivAt g ((ContinuousLinearEquiv.smulLeft
      (Units.mk0 ((deriv c t₀).2 / k) (div_ne_zero hne hk.ne')) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ := by
    refine (hHd.div_const k).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hg0 : g t₀ = 0 := by simp [hg, hc0]
  set ρ := hgs.localInverse hg' (by simp) with hρdef
  have hρs : ContDiffAt ℝ ∞ ρ 0 := hg0 ▸ hgs.to_localInverse hg' (by simp)
  have hρ0 : ρ 0 = t₀ := hg0 ▸ hgs.localInverse_apply_image hg' (by simp)
  have hinv : ∀ᶠ x in 𝓝 (0 : ℝ), g (ρ x) = x :=
    hg0 ▸ (hgs.hasStrictFDerivAt' hg' (by simp)).eventually_right_inverse
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), g (ρ x) = x ∧ (A (ρ x) ∨ B (ρ x)) :=
    hinv.and ((hρs.continuousAt.tendsto.eventually (hρ0.symm ▸ hE)).mono fun x hx => hx.2)
  obtain ⟨x, ⟨hgx, hAB⟩, hx⟩ : ∃ x, (g (ρ x) = x ∧ (A (ρ x) ∨ B (ρ x))) ∧ 0 < x :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨j, hj⟩ : ∃ j, (b.arc 0 j 0).1 = z := by
    rcases hAB with ⟨j, -, -, hj, -⟩ | ⟨i, s, hs, -, e⟩
    · exact ⟨j, hj⟩
    · simp only [hg, e] at hgx
      rw [neg_div, mul_div_cancel_left₀ _ hk.ne'] at hgx
      linarith [hs.2]
  refine ⟨j, hj.symm, (contDiff_fst.contDiffAt.comp (0 : ℝ)
    ((hρ0.symm ▸ hcs).comp (0 : ℝ) hρs)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hev] with x hx
  rcases hx.2 with ⟨i, s, hs, hi, e⟩ | ⟨i, s, hs, hi, e⟩
  · obtain rfl := b.eq_of_fst_zero_eq (hi.trans hj.symm)
    have hsx : s = x := by simpa [hg, e, hk.ne'] using hx.1
    subst hsx
    simp [e, hs.1]
  · obtain rfl := b.eq_of_fst_one_eq hi
    have hsx : s = 1 + x := by
      have := hx.1
      simp only [hg, e] at this
      rw [neg_div, mul_div_cancel_left₀ _ hk.ne'] at this
      linarith
    subst hsx
    simp only [Function.comp_apply, e]
    split_ifs with h0
    · obtain rfl : x = 0 := le_antisymm (by linarith [hs.2]) h0
      simp [hj]
      rfl
    · rfl

/-- **The seam of a closure.**  If the arcs at time `0` glue to a link, the top ends are the
bottom ends in some order and the horizontal positions continue smoothly through the seam. -/
theorem exists_seam {k η : ℝ} (h : b.HasLinearEnds k η) {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : L.carrier = closureMap '' b.carrier 0) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, (b.arc 0 i 1).1 = (b.arc 0 (σ i) 0).1) ∧
      ∀ i, ContDiffAt ℝ ∞
        (fun x => if 0 ≤ x then (b.arc 0 (σ i) x).1 else (b.arc 0 i (1 + x)).1) 0 := by
  choose j hj hs using b.exists_seam_at h L hL
  have hinj : Function.Injective j := fun a c e => b.eq_of_fst_one_eq (by rw [hj a, hj c, e])
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 hinj), hj, hs⟩

end ArcFamily

end Knot
