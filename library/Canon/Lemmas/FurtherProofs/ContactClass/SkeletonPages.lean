/-
Almost every page avoids the intersection of a Legendrian curve with the skeleton.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedLiouville
import Canon.Lemmas.FurtherProofs.ContactClass.SlabChart
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Legendrian curves and the skeletons of the pages

In a slab chart the Liouville form vanishes along the skeleton of the page.  So a Legendrian curve
moves along the page whenever it meets the skeleton at times with an accumulation point, and the
angles of the pages on which it meets the skeleton are a null set.

## Main results

* `ContactClass.BandedPlane.im_pow_eq_zero_of_mem_skeleton`: the skeleton in the disc.
* `ContactClass.BandedPlane.re_eq_zero_of_mem_skeleton`: the skeleton in the bands.
* `ContactClass.BandedPlane.IsSlabChart.volume_image_skeleton`: the heights at which the curve meets
  the skeletons are a null set.
* `ContactClass.BandedPlane.IsSlabChart.exists_notMem_skeleton`: some page between any two avoids
  the points in which the curve meets the skeletons.
-/

open Set Function Filter Complex MeasureTheory FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology Real

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}

/-- A point of a band lies in its middle exactly if the power of the glued point is real. -/
theorem im_gluePoint_pow_eq_zero_iff (i : Fin d) {z : ℂ} (hz : z ∈ band d) :
    (gluePoint e i z ^ (2 * d)).im = 0 ↔ z.re = 0 := by
  have hd : 0 < d := Fin.pos i
  have h1 := abs_lt.1 hz.2
  have key : ∀ {j : ℕ} {w : ℂ}, w ∈ band d → ((endMap d j w ^ (2 * d)).im = 0 ↔ w.re = 0) :=
    fun {j w} hw => by
      have h2 := abs_lt.1 hw.2
      have h3 : |2 * d * w.re| < π := by
        rw [abs_mul, abs_of_pos (by positivity), ← lt_div_iff₀' (by positivity)]
        exact hw.1
      rw [endMap_pow hd (h2.2.trans_le (by norm_num)), im_ofReal_mul, exp_ofReal_mul_I_im,
        mul_eq_zero_iff_left (pow_ne_zero d
            ((sub_pos.2 (h2.2.trans_le (by norm_num))).ne' : (5 : ℝ) - w.im ≠ 0)),
        Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h3).1 (abs_lt.1 h3).2,
        mul_eq_zero_iff_left (by positivity)]
  unfold gluePoint
  split_ifs
  · exact key hz
  · rw [key (neg_mem_band hz), neg_re, neg_eq_zero]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- In the disc the skeleton consists of radii on which the power is real. -/
theorem BandedPlane.im_pow_eq_zero_of_mem_skeleton (B : BandedPlane e Y) {ζ : ℂ}
    (hζ : normSq ζ < 5) (h : B.disc ζ ∈ B.skeleton) :
    (ζ ^ (2 * d)).im = 0 ∧ (ζ = 0 ∨ 0 < d) := by
  rcases h with ⟨w, ⟨hw, h⟩, hwζ⟩ | h
  · obtain rfl := B.injOn_disc hw hζ hwζ
    rcases h with rfl | ⟨j, hj⟩
    · refine ⟨?_, Or.inl rfl⟩
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · simp [hd.ne']
    · have hd : 0 < d := by have := j.2; lia
      refine ⟨?_, Or.inr hd⟩
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have h1 : exp ((π * j / d : ℝ) * I) ^ (2 * d) = 1 := by
        rw [← exp_nat_mul, exp_eq_one_iff]
        refine ⟨(j : ℕ), ?_⟩
        push_cast
        field_simp
      rw [hj, mul_pow, h1, mul_one, ← ofReal_pow, ofReal_im]
  · obtain ⟨i, z, ⟨hz, h0⟩, hzζ⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := (B.disc_eq_strip_iff ζ hζ i z hz).1 hzζ.symm
    exact ⟨(im_gluePoint_pow_eq_zero_iff i hz).2 h0, Or.inr (Fin.pos i)⟩

/-- In a band the skeleton is the middle. -/
theorem BandedPlane.re_eq_zero_of_mem_skeleton (B : BandedPlane e Y) {i : Fin d} {z : ℂ}
    (hz : z ∈ band d) (h : B.strip i z ∈ B.skeleton) : z.re = 0 := by
  rcases id h with ⟨ζ, ⟨hζ, -⟩, hζz⟩ | h
  · obtain ⟨-, hg⟩ := (B.disc_eq_strip_iff ζ hζ i z hz).1 hζz
    rw [← im_gluePoint_pow_eq_zero_iff (e := e) i hz, hg]
    exact (B.im_pow_eq_zero_of_mem_skeleton hζ (hζz ▸ h)).1
  · obtain ⟨j, w, ⟨hw, h0⟩, hwz⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := B.eq_of_strip_eq j i w hw z hz hwz
    exact h0

/-- A curve through a chart whose points at times that accumulate satisfy an equation has a velocity
that satisfies the derivative of the equation. -/
theorem exists_mfderiv_eq_of_accPt {φ : ℂ → Y} {z : ℂ}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z) {c : ℝ → Y} {u : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c u) (hz : φ z = c u) {g : ℂ → ℝ} {g' : ℂ →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' z) {A : Set ℝ} (hu : u ∈ A) (hA : AccPt u (𝓟 A))
    (h0 : ∀ᶠ w in 𝓝 z, φ w ∈ c '' A → g w = 0) :
    ∃ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ z v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c u (1 : ℝ) ∧ g' v = 0 := by
  obtain ⟨ζ, hζ, rfl, hev⟩ :
      ∃ ζ : ℝ → ℂ, DifferentiableAt ℝ ζ u ∧ ζ u = z ∧ φ ∘ ζ =ᶠ[𝓝 u] c := by
    have hinv : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) hφ.localInverse (c u) :=
      hz ▸ hφ.localInverse_mdifferentiableAt (by simp)
    refine ⟨hφ.localInverse ∘ c, (hinv.comp u hc).differentiableAt, ?_, ?_⟩
    · rw [comp_apply, ← hz]
      exact hφ.localInverse_left_inv hφ.localInverse_mem_target
    · filter_upwards [hc.continuousAt.preimage_mem_nhds
        (hφ.localInverse_open_source.mem_nhds (hz ▸ hφ.localInverse_mem_source))] with t ht
        using hφ.localInverse_right_inv ht
  refine ⟨deriv ζ u, ?_, hA.uniqueDiffWithinAt.eq_deriv _
    (hg.comp_hasDerivAt u hζ.hasDerivAt).hasDerivWithinAt
    ((hasDerivWithinAt_const u A (0 : ℝ)).congr_of_eventuallyEq ?_
      (h0.self_of_nhds ⟨u, hu, hz.symm⟩))⟩
  · have h1 := mfderiv_comp_apply u (g := φ) (f := ζ) (hφ.mdifferentiableAt (by simp))
      hζ.mdifferentiableAt (1 : ℝ)
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at h1
    exact h1.symm
  · filter_upwards [(hζ.continuousAt.tendsto.eventually h0).filter_mono nhdsWithin_le_nhds,
      hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht' htA
    exact ht ⟨t, htA, ht'.symm⟩

variable [IsManifold (𝓡 2) ∞ Y] {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- A curve that meets the skeleton at times that accumulate is tangent to the kernel of the
Liouville form. -/
theorem BandedPlane.IsLiouville.apply_mfderiv_eq_zero {B : BandedPlane e Y} (hB : B.IsLiouville lam)
    {c : ℝ → Y} {u : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c u) (h : 0 ≤ B.height (c u))
    {A : Set ℝ} (hu : u ∈ A) (hA : AccPt u (𝓟 A)) (hs : c '' A ⊆ B.skeleton) :
    lam (c u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c u (1 : ℝ)] = 0 := by
  have hpoint : ∀ {y y' : Y}, y = y' → ∀ w : EuclideanSpace ℝ (Fin 2),
      lam y ![w] = lam y' ![w] := by
    rintro y _ rfl w
    rfl
  rcases B.exists_eq_of_nonneg h with ⟨ζ, hζ, hζc⟩ | ⟨i, z, hz, hcos, hzc⟩
  · have hζ5 : normSq ζ < 5 := hζ.trans_le (by norm_num)
    obtain ⟨v, hv, hv0⟩ := exists_mfderiv_eq_of_accPt (B.isLocalDiffeomorphAt_disc ζ hζ5) hc hζc
      (g := fun w => (w ^ (2 * d)).im)
      (imCLM.hasFDerivAt.comp ζ ((hasDerivAt_pow (2 * d) ζ).hasFDerivAt.restrictScalars ℝ)) hu hA
      (by
        filter_upwards [(isOpen_lt continuous_normSq continuous_const).mem_nhds hζ5] with w hw hwA
        exact (B.im_pow_eq_zero_of_mem_skeleton hw (hs hwA)).1)
    refine (hpoint hζc.symm _).trans ?_
    rw [← hv, hB.apply_disc ζ hζ.le]
    obtain ⟨h1, rfl | hd⟩ := B.im_pow_eq_zero_of_mem_skeleton hζ5 (hζc ▸ hs ⟨u, hu, rfl⟩)
    · simp
    rcases eq_or_ne ζ 0 with rfl | h0
    · simp
    have h2 : ζ ^ (2 * d - 1) ≠ 0 := pow_ne_zero _ h0
    have h3 : (v * ((2 * d : ℕ) * ζ ^ (2 * d - 1))).im = 0 := hv0
    rw [mul_left_comm, ← ofReal_natCast, im_ofReal_mul, mul_eq_zero_iff_left (by positivity),
      mul_im] at h3
    rw [← Nat.sub_add_cancel (show 1 ≤ 2 * d by lia), pow_succ, mul_im] at h1
    generalize ζ ^ (2 * d - 1) = w at *
    by_contra h4
    refine h2 (Complex.ext ?_ ?_) <;> refine (mul_eq_zero_iff_right h4).1 ?_
    · linear_combination ζ.re * h3 - v.re * h1
    · linear_combination v.im * h1 - ζ.im * h3
  · obtain ⟨v, hv, hv0⟩ := exists_mfderiv_eq_of_accPt (B.isLocalDiffeomorphAt_strip i z hz) hc hzc
      reCLM.hasFDerivAt hu hA (by
        filter_upwards [(isOpen_band d).mem_nhds hz] with w hw hwA
        exact B.re_eq_zero_of_mem_skeleton hw (hs hwA))
    have h0 := B.re_eq_zero_of_mem_skeleton hz (hzc ▸ hs ⟨u, hu, rfl⟩)
    refine (hpoint hzc.symm _).trans ?_
    rw [← hv, hB.apply_strip i z hz hcos, h0, show v.re = 0 from hv0]
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ} {q : M → Y}

/-- The heights at which a Legendrian curve meets the skeletons of the pages are a null set. -/
theorem BandedPlane.IsSlabChart.volume_image_skeleton {B : BandedPlane e Y}
    (hW : B.IsSlabChart lam α C W τ q) (hB : B.IsLiouville lam) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hα : ∀ u, α (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)] = 0) :
    volume ((τ ∘ γ) '' {u | γ u ∈ W ∧ q (γ u) ∈ B.skeleton}) = 0 := by
  set A : Set ℝ := {u | γ u ∈ W ∧ q (γ u) ∈ B.skeleton}
  have hA : ∀ u ∈ A, HasFDerivWithinAt (τ ∘ γ) (0 : ℝ →L[ℝ] ℝ) A u := fun u hu => by
    by_cases hacc : AccPt u (𝓟 A)
    · have hn := hW.isOpen.mem_nhds hu.1
      have hγu := (hγ u).mdifferentiableAt (by simp)
      have hτ := (hW.contMDiffOn_fst.contMDiffAt hn).mdifferentiableAt (by simp)
      have hq := (hW.contMDiffOn_snd.contMDiffAt hn).mdifferentiableAt (by simp)
      have key : ∀ {x y z : ℝ}, x = C * y + z → x = 0 → z = 0 → y = 0 := fun h hx hz => by
        rwa [hx, hz, add_zero, eq_comm, mul_eq_zero_iff_left hW.pos.ne'] at h
      have h1 := key (hW.apply_eq _ hu.1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ))) (hα u)
        ((congrArg (fun w => lam (q (γ u)) ![w]) (mfderiv_comp_apply u hq hγu (1 : ℝ))).symm.trans
          (hB.apply_mfderiv_eq_zero (hq.comp u hγu) (hW.height_pos _ hu.1).le hu hacc
            (image_subset_iff.2 fun t ht => ht.2)))
      have h2 := (mfderiv_comp_apply u hτ hγu (1 : ℝ)).trans h1
      rw [mfderiv_eq_fderiv] at h2
      have h3 := (hτ.comp u hγu).differentiableAt.hasFDerivAt
      rw [show fderiv ℝ (τ ∘ γ) u = 0 from ContinuousLinearMap.ext_ring h2] at h3
      exact h3.hasFDerivWithinAt
    · exact .of_not_accPt hacc
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hA fun _ _ => by simp

/-- On almost every page a Legendrian curve misses the skeleton. -/
theorem BandedPlane.IsSlabChart.exists_notMem_skeleton {B : BandedPlane e Y}
    (hW : B.IsSlabChart lam α C W τ q) (hB : B.IsLiouville lam) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hα : ∀ u, α (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)] = 0) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ u, γ u ∈ W → τ (γ u) = c → q (γ u) ∉ B.skeleton := by
  by_contra! h
  refine (measure_mono_null (fun c hc => ?_) (hW.volume_image_skeleton hB hγ hα) :
    volume (Ioo a b) = 0).not_gt ?_
  · obtain ⟨u, hu, rfl, hs⟩ := h c hc
    exact ⟨u, ⟨hu, hs⟩, rfl⟩
  · simpa using hab

end ContactClass
