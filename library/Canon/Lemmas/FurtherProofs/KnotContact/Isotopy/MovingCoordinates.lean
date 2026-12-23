/-
Maps that converge in coordinates that converge, too.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmoothCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth limits in moving coordinates

Let coordinate systems converge with all derivatives.  Then maps do so if they do in these
coordinates.  The derivatives are read in the coordinates, so nothing is said about the inverse
functions of the coordinates but that their values converge.

## Main results

* `KnotContact.contDiffAt_of_comp`: maps that are smooth in coordinates.
* `KnotContact.eventually_exists_eq_of_isSmoothLimit`: the values of the inverse functions converge.
* `KnotContact.tendsto_iteratedFDeriv_of_comp`: maps that converge in coordinates that converge.
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace KnotContact

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} {A : Set E} {Φ : ℕ → E → F}
  {Φ₀ : E → F}

/-- The values converge at points that converge. -/
theorem IsSmoothLimit.tendsto_prod (h : IsSmoothLimit A Φ Φ₀) (hx : x ∈ A) :
    Tendsto (fun y : ℕ × E => Φ y.1 y.2) (atTop ×ˢ 𝓝 x) (𝓝 (Φ₀ x)) := by
  have h1 := h.tendsto.tendstoLocallyUniformlyOn
  rw [inter_univ] at h1
  simpa [h.isOpen.nhdsWithin_eq hx] using
    Compactness.tendsto_prod_nhdsWithin h1 h.contDiffOn_lim.continuousOn hx

/-- Smooth limits only depend on the values. -/
theorem IsSmoothLimit.congr {Φ' : ℕ → E → F} {Φ₀' : E → F} (h : IsSmoothLimit A Φ Φ₀)
    (h' : ∀ n, EqOn (Φ' n) (Φ n) A) (h₀ : EqOn Φ₀' Φ₀ A) : IsSmoothLimit A Φ' Φ₀' := by
  have h1 := h.contDiffOn_lim.congr h₀
  refine ⟨h.isOpen, fun n => (h.contDiffOn n).congr (h' n), h1,
    (tendstoSmoothlyOn_iff h.isOpen h1).2 fun x hx k => ?_⟩
  rw [iteratedFDerivWithin_congr h₀ hx]
  refine ((tendstoSmoothlyOn_iff h.isOpen h.contDiffOn_lim).1 h.tendsto x hx k).congr' ?_
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with y hy
  exact (iteratedFDerivWithin_congr (h' y.1) hy k).symm

/-- Smooth limits, read at points that converge. -/
theorem isSmoothLimit_iff (hA : IsOpen A) (hΦ : ∀ n, ContDiffOn ℝ ∞ (Φ n) A)
    (hΦ₀ : ContDiffOn ℝ ∞ Φ₀ A) : IsSmoothLimit A Φ Φ₀ ↔ ∀ x ∈ A, ∀ k,
      Tendsto (fun y : ℕ × E => iteratedFDeriv ℝ k (Φ y.1) y.2) (atTop ×ˢ 𝓝 x)
        (𝓝 (iteratedFDeriv ℝ k Φ₀ x)) := by
  have h1 (k : ℕ) {x : E} (hx : x ∈ A) : Tendsto (fun y : ℕ × E =>
      iteratedFDerivWithin ℝ k (Φ y.1) A y.2) (atTop ×ˢ 𝓝[A] x)
        (𝓝 (iteratedFDerivWithin ℝ k Φ₀ A x)) ↔ Tendsto (fun y : ℕ × E =>
          iteratedFDeriv ℝ k (Φ y.1) y.2) (atTop ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ k Φ₀ x)) := by
    rw [hA.nhdsWithin_eq hx, iteratedFDerivWithin_of_isOpen k hA hx]
    refine tendsto_congr' ?_
    filter_upwards [tendsto_snd.eventually (hA.mem_nhds hx)] with y hy using
      iteratedFDerivWithin_of_isOpen k hA hy
  have h2 := tendstoSmoothlyOn_iff (f := Φ) hA hΦ₀
  exact ⟨fun h x hx k => (h1 k hx).1 (h2.1 h.tendsto x hx k), fun h =>
    ⟨hA, hΦ, hΦ₀, h2.2 fun x hx k => (h1 k hx).2 (h x hx k)⟩⟩

variable [CompleteSpace E]

/-- A map is smooth where it is so in coordinates. -/
theorem contDiffAt_of_comp {φ : E → F} {f : F → G} (hφ : ContDiffAt ℝ ∞ φ x)
    (hi : (fderiv ℝ φ x).IsInvertible) (h : ContDiffAt ℝ ∞ (fun y => f (φ y)) x) :
    ContDiffAt ℝ ∞ f (φ x) := by
  obtain ⟨L, hL⟩ := hi
  have hd : HasFDerivAt φ (L : E →L[ℝ] F) x := hL ▸ (hφ.differentiableAt (by simp)).hasFDerivAt
  have h1 : ContDiffAt ℝ ∞ (fun y => f (φ y)) (hφ.localInverse hd (by simp) (φ x)) := by
    rwa [hφ.localInverse_apply_image]
  refine (h1.comp (φ x) (hφ.to_localInverse hd (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(hφ.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse] with y hy
  exact (congrArg f hy).symm

/-- Near a point where the limit is a coordinate system the maps take all values near the limit. -/
theorem eventually_exists_eq_of_isSmoothLimit (h : IsSmoothLimit A Φ Φ₀) (hx : x ∈ A)
    (hi : (fderiv ℝ Φ₀ x).IsInvertible) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in atTop ×ˢ 𝓝 (Φ₀ x), ∃ z ∈ U, Φ y.1 z = y.2 := by
  obtain ⟨L, hL⟩ := hi
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact .of_forall fun y => ⟨x, mem_of_mem_nhds hU, L.symm.injective (Subsingleton.elim _ _)⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ‖(L.symm : F →L[ℝ] E)‖₊⁻¹ / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ half_pos (inv_pos.2 L.nnnorm_symm_pos)
  obtain ⟨N, hN, V, hV, h1⟩ := eventually_prod_iff.1
    ((h.fderiv.tendsto_prod hx).eventually (closedBall_mem_nhds _ hc0))
  obtain ⟨ε, hε, hεV⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hV (inter_mem hU
    (h.isOpen.mem_nhds hx)))
  have h2 : Tendsto (fun y : ℕ × F => dist y.2 (Φ y.1 x)) (atTop ×ˢ 𝓝 (Φ₀ x)) (𝓝 0) := by
    have h3 : Tendsto (fun y : ℕ × F => (y.1, x)) (atTop ×ˢ 𝓝 (Φ₀ x)) (atTop ×ˢ 𝓝 x) :=
      tendsto_fst.prodMk tendsto_const_nhds
    simpa using (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 (Φ₀ x))).dist
      ((h.tendsto_prod hx).comp h3)
  filter_upwards [tendsto_fst.eventually hN, h2.eventually_le_const
    (show 0 < (c : ℝ) * ε from mul_pos hc0 hε)] with y hy hy'
  have h3 : ApproximatesLinearOn (Φ y.1) (L : E →L[ℝ] F) (closedBall x ε) c := fun z hz z' hz' =>
    (convex_closedBall x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun w hw => (((h.contDiffOn y.1).contDiffAt (h.isOpen.mem_nhds
        (hεV hw).2.2)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => by simpa [dist_eq_norm, hL] using h1 hy (hεV hw).1) hz' hz
  obtain ⟨z, hz, hzy⟩ := h3.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse
    hε.le subset_rfl (a := y.2) (by
      have h4 : ((L.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) = c := by
        rw [hc]
        change (‖(L.symm : F →L[ℝ] E)‖₊ : ℝ)⁻¹ - _ = _
        push_cast
        ring
      rwa [h4])
  exact ⟨z, (hεV hz).2.1, hzy⟩

/-- Maps converge with all derivatives if they do so in coordinates that converge. -/
theorem tendsto_iteratedFDeriv_of_comp {f : ℕ → F → G} {f₀ : F → G} (h : IsSmoothLimit A Φ Φ₀)
    (hi : ∀ n, ∀ x ∈ A, (fderiv ℝ (Φ n) x).IsInvertible)
    (hi₀ : ∀ x ∈ A, (fderiv ℝ Φ₀ x).IsInvertible)
    (hf : IsSmoothLimit A (fun n x => f n (Φ n x)) fun x => f₀ (Φ₀ x)) (hx : x ∈ A) (k : ℕ) :
    Tendsto (fun y : ℕ × F => iteratedFDeriv ℝ k (f y.1) y.2) (atTop ×ˢ 𝓝 (Φ₀ x))
      (𝓝 (iteratedFDeriv ℝ k f₀ (Φ₀ x))) := by
  have key : IsSmoothLimit A (fun n x => iteratedFDeriv ℝ k (f n) (Φ n x))
      fun x => iteratedFDeriv ℝ k f₀ (Φ₀ x) := by
    induction k with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact hf.comp_left (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff
    | succ k ih =>
      have h1 (g : F → G) (φ : E → F) (hφ : ContDiffOn ℝ ∞ φ A)
          (hiφ : ∀ x ∈ A, (fderiv ℝ φ x).IsInvertible)
          (hg : ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k g (φ x)) A) :
          EqOn (fun x => iteratedFDeriv ℝ (k + 1) g (φ x)) (fun x =>
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => F) G).symm
              ((fderiv ℝ (fun x => iteratedFDeriv ℝ k g (φ x)) x).comp
                (fderiv ℝ φ x).inverse)) A := fun x hx => by
        have h2 := hφ.contDiffAt (h.isOpen.mem_nhds hx)
        have h3 := (contDiffAt_of_comp h2 (hiφ x hx)
          (hg.contDiffAt (h.isOpen.mem_nhds hx))).differentiableAt (by simp)
        have h4 : (fderiv ℝ (fun x => iteratedFDeriv ℝ k g (φ x)) x).comp (fderiv ℝ φ x).inverse =
            fderiv ℝ (iteratedFDeriv ℝ k g) (φ x) := ContinuousLinearMap.ext fun v => by
          rw [fderiv_fun_comp x h3 (h2.differentiableAt (by simp))]
          exact congrArg _ ((hiφ x hx).self_apply_inverse v)
        simp only [h4]
        exact congrFun iteratedFDeriv_succ_eq_comp_left (φ x)
      exact ((ih.fderiv.clm_comp (h.fderiv.inverse hi hi₀)).comp_left
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => F) G).symm.contDiff).congr
          (fun n => h1 _ _ (h.contDiffOn n) (hi n) (ih.contDiffOn n))
            (h1 _ _ h.contDiffOn_lim hi₀ ih.contDiffOn_lim)
  refine tendsto_def.2 fun W hW => ?_
  obtain ⟨N, hN, V, hV, h1⟩ := eventually_prod_iff.1 ((key.tendsto_prod hx).eventually hW)
  filter_upwards [tendsto_fst.eventually hN,
    eventually_exists_eq_of_isSmoothLimit h hx (hi₀ x hx) hV]
  rintro ⟨n, y⟩ hn ⟨z, hz, hzy : Φ n z = y⟩
  subst hzy
  exact h1 hn hz

end KnotContact

end
