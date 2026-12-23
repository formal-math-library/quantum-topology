/-
Adjusting the germ of a curve at a transverse crossing of a surface.
-/
import Canon.Lemmas.Knot.SumPrinciple.CrossesAt
import Canon.Lemmas.Knot.SumPrinciple.GermAdjust
import Canon.Lemmas.Knot.SumPrinciple.Transversal
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Adjusting a germ at a crossing

Let `τ` be a chart of `ℝ³` that flattens a surface `S` to the plane `x₀ = 0`, and let `c` be a
curve in the chart through a point of the plane, with nonzero velocity in the first coordinate.
If a curve `h` crosses `S` (`Knot.CrossesAt`) at the same parameter and at the same point as
`τ ∘ c`, and on the same side of the surface as `τ ∘ c` at parameters arbitrarily close to it,
then a diffeomorphism supported in a prescribed neighbourhood of the point and preserving `S`
carries `τ (c t)` to `h t` for all `t` near the parameter
(`Knot.CrossesAt.exists_germ_adjustment`).

The velocity of `h` read in the chart `τ` is transverse to the plane because it is so in the
chart of the crossing (`Knot.deriv_apply_zero_ne_zero_of_flattening`), and it points to the same
side as the velocity of `c` by the side condition (`Knot.mul_pos_of_frequently_mul_pos`); then
`Knot.exists_germ_adjustment_of_boxChart` applies.
-/

open scoped ContDiff Topology
open Set Filter

namespace Knot

/-- Two real functions that vanish at `t₀` with nonzero derivatives there, and whose product is
positive at parameters arbitrarily close to `t₀`, have derivatives of the same sign. -/
theorem mul_pos_of_frequently_mul_pos {f φ : ℝ → ℝ} {d e t₀ : ℝ} (hf : HasDerivAt f d t₀)
    (hφ : HasDerivAt φ e t₀) (hf0 : f t₀ = 0) (hφ0 : φ t₀ = 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h : ∃ᶠ t in 𝓝[≠] t₀, 0 < f t * φ t) : 0 < d * e := by
  by_contra hneg
  have hlt : d * e < 0 := lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hd he)
  have hten : Tendsto (fun t => slope f t₀ t * slope φ t₀ t) (𝓝[≠] t₀) (𝓝 (d * e)) :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mul (hasDerivAt_iff_tendsto_slope.1 hφ)
  have hev : ∀ᶠ t in 𝓝[≠] t₀, slope f t₀ t * slope φ t₀ t < 0 :=
    hten.eventually (gt_mem_nhds hlt)
  obtain ⟨t, ⟨hpos, hslope⟩, htne⟩ :=
    ((h.and_eventually hev).and_eventually self_mem_nhdsWithin).exists
  have htne' : t - t₀ ≠ 0 := sub_ne_zero.2 htne
  rw [slope_def_field, slope_def_field, hf0, hφ0, sub_zero, sub_zero, div_mul_div_comm] at hslope
  exact absurd hslope (not_lt.2 (div_nonneg hpos.le (mul_self_pos.2 htne').le))

/-- The lift of a curve through a smooth injective map `κ` with nowhere vanishing Jacobian
determinant: if the curve `j` passes at `t₀` through `κ c` with velocity the image of `v` under
the derivative of `κ` at `c`, then its lift has velocity `v` at `t₀`. -/
theorem hasDerivAt_invFun_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {κ : F → F} (hκ : ContDiff ℝ ∞ κ) (hκi : Function.Injective κ)
    (hκd : ∀ x, (fderiv ℝ κ x).det ≠ 0) {j : ℝ → F} {t₀ : ℝ} {c v : F}
    (hj : DifferentiableAt ℝ j t₀) (hc : κ c = j t₀) (hv : fderiv ℝ κ c v = deriv j t₀) :
    HasDerivAt (fun t => Function.invFun κ (j t)) v t₀ := by
  have hσκ : ∀ x, Function.invFun κ (κ x) = x := Function.leftInverse_invFun hκi
  have hσs : ContDiffAt ℝ ∞ (Function.invFun κ) (j t₀) :=
    hc ▸ SmoothPush.contDiffAt_invFun hκ hκi hκd c
  have hσd : HasFDerivAt (Function.invFun κ) (fderiv ℝ (Function.invFun κ) (j t₀)) (j t₀) :=
    (hσs.differentiableAt (by simp)).hasFDerivAt
  have hg : HasDerivAt (fun t => Function.invFun κ (j t))
      (fderiv ℝ (Function.invFun κ) (j t₀) (deriv j t₀)) t₀ :=
    hσd.comp_hasDerivAt t₀ hj.hasDerivAt
  have hchain : fderiv ℝ (Function.invFun κ) (j t₀) (deriv j t₀) = v := by
    have h2 : HasFDerivAt (Function.invFun κ) (fderiv ℝ (Function.invFun κ) (j t₀)) (κ c) := by
      rw [hc]
      exact hσd
    have h1 : HasFDerivAt (fun x => Function.invFun κ (κ x))
        ((fderiv ℝ (Function.invFun κ) (j t₀)).comp (fderiv ℝ κ c)) c :=
      h2.comp c ((hκ.differentiable (by simp)) c).hasFDerivAt
    have h3 : HasFDerivAt (fun x => Function.invFun κ (κ x)) (ContinuousLinearMap.id ℝ F) c := by
      have h4 : (fun x => Function.invFun κ (κ x)) = id := funext hσκ
      rw [h4]
      exact hasFDerivAt_id c
    have h5 := congrArg (fun L : F →L[ℝ] F => L v) (h1.unique h3)
    rw [← hv]
    simpa using h5
  rwa [hchain] at hg

/-- **Germ adjustment at a crossing.**  Let `τ` be a smooth injective map of `ℝ³` with positive
Jacobian determinant under which the set `S` corresponds to the plane `x₀ = 0`, let `c` be a
smooth curve that passes through the plane at `t₀` with nonzero derivative of its first
coordinate, and let `h` be a smooth curve that crosses `S` at `t₀`, at the point `τ (c t₀)`.
Suppose that at parameters arbitrarily close to `t₀` the curve `h` is on the same side of the
plane, read in `τ`, as `c`.  Then for every open set `O` containing the point there is a smooth
injective map `Ψ` of `ℝ³` with positive Jacobian determinant which preserves `S`, is the
identity outside `O`, and carries `τ (c t)` to `h t` for all `t` near `t₀`. -/
theorem CrossesAt.exists_germ_adjustment {S : Set (EuclideanSpace ℝ (Fin 3))}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : ContDiff ℝ ∞ τ)
    (hτi : Function.Injective τ) (hτd : ∀ x, 0 < (fderiv ℝ τ x).det)
    (hτS : ∀ x, τ x ∈ S ↔ x 0 = 0) {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : ContDiff ℝ ∞ h) {t₀ : ℝ} (hc0 : c t₀ 0 = 0)
    (hcd : deriv (fun t => c t 0) t₀ ≠ 0) (hch : τ (c t₀) = h t₀) (hcross : CrossesAt S h t₀)
    (hside : ∃ᶠ t in 𝓝[≠] t₀, ∃ x, h t = τ x ∧ 0 < x 0 * c t 0)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hcO : h t₀ ∈ O) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Ψ ∧
      Function.Injective Ψ ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y ∈ S ↔ y ∈ S) ∧
      (∀ y, y ∉ O → Ψ y = y) ∧ ∀ᶠ t in 𝓝 t₀, Ψ (τ (c t)) = h t := by
  obtain ⟨κ', c', v', hκ', hc'0, hκ'c', hv', hv'0⟩ := hcross
  have hdτ : ∀ x, (fderiv ℝ τ x).det ≠ 0 := fun x => (hτd x).ne'
  have hdκ : ∀ x, (fderiv ℝ κ' x).det ≠ 0 := fun x => (hκ'.det_pos x).ne'
  have hhd : DifferentiableAt ℝ h t₀ := (hh.differentiable (by simp)) t₀
  have hcdiff : DifferentiableAt ℝ c t₀ := (hc.differentiable (by simp)) t₀
  have hproj : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)},
      HasDerivAt γ w t₀ → HasDerivAt (fun t => γ t 0) (w 0) t₀ := fun hγ =>
    (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγ
  -- the velocity of `h` read in the chart `τ`
  obtain ⟨vh, hvh⟩ : ∃ vh, fderiv ℝ τ (c t₀) vh = deriv h t₀ :=
    ⟨((fderiv ℝ τ (c t₀)).toContinuousLinearEquivOfDetNeZero (hdτ _)).symm (deriv h t₀),
      ((fderiv ℝ τ (c t₀)).toContinuousLinearEquivOfDetNeZero (hdτ _)).apply_symm_apply _⟩
  -- the lifts of `h` through the two charts
  have hF : HasDerivAt (fun t => Function.invFun τ (h t)) vh t₀ :=
    hasDerivAt_invFun_comp hτ hτi hdτ hhd hch hvh
  have hF' : HasDerivAt (fun t => Function.invFun κ' (h t)) v' t₀ :=
    hasDerivAt_invFun_comp hκ'.contDiff hκ'.injective hdκ hhd hκ'c' hv'
  have hrτ : ∀ᶠ t in 𝓝 t₀, h t ∈ range τ :=
    hhd.continuousAt.eventually
      ((SmoothPush.isOpenMap_of_det_ne_zero hτ hdτ).isOpen_range.mem_nhds ⟨c t₀, hch⟩)
  have hrκ : ∀ᶠ t in 𝓝 t₀, h t ∈ range κ' :=
    hhd.continuousAt.eventually
      ((SmoothPush.isOpenMap_of_det_ne_zero hκ'.contDiff hdκ).isOpen_range.mem_nhds ⟨c', hκ'c'⟩)
  have hf : HasDerivAt (fun t => Function.invFun τ (h t) 0) (vh 0) t₀ := hproj hF
  have hf0 : Function.invFun τ (h t₀) 0 = 0 := by
    rw [← hch, Function.leftInverse_invFun hτi]
    exact hc0
  -- the velocity of `h` in the chart `τ` is transverse to the plane
  have hvh0 : vh 0 ≠ 0 := by
    have h1 : deriv (fun s => Function.invFun τ (h s) 0) t₀ ≠ 0 := by
      refine deriv_apply_zero_ne_zero_of_flattening (G := τ) (τ := κ') (S := S)
        (γ := fun t => Function.invFun τ (h t)) (c := fun t => Function.invFun κ' (h t))
        hκ'.contDiff.contDiffAt (hdκ _) ((hτ.differentiable (by simp)) _)
        (Eventually.of_forall hτS) (Eventually.of_forall hκ'.mem_iff) hF.differentiableAt
        hF'.differentiableAt ?_ ?_ ?_
      · filter_upwards [hrτ, hrκ] with s h1 h2
        rw [Function.invFun_eq h1, Function.invFun_eq h2]
      · show Function.invFun κ' (h t₀) 0 = 0
        rw [← hκ'c', Function.leftInverse_invFun hκ'.injective]
        exact hc'0
      · rw [(hproj hF').deriv]
        exact hv'0
    rwa [hf.deriv] at h1
  -- the velocities of `c` and of `h` point to the same side
  have hφ : HasDerivAt (fun t => c t 0) (deriv c t₀ 0) t₀ := hproj hcdiff.hasDerivAt
  have hcd' : deriv c t₀ 0 ≠ 0 := by
    rwa [hφ.deriv] at hcd
  have hsign : 0 < deriv c t₀ 0 * vh 0 := by
    refine mul_pos_of_frequently_mul_pos hφ hf hc0 hf0 hcd' hvh0 (hside.mono ?_)
    rintro t ⟨x, hx, hpos⟩
    show 0 < c t 0 * Function.invFun τ (h t) 0
    rw [hx, Function.leftInverse_invFun hτi, mul_comm]
    exact hpos
  -- the adjustment
  have hvg : fderiv ℝ τ (c t₀) (deriv c t₀) = deriv (fun t => τ (c t)) t₀ :=
    (((hτ.differentiable (by simp)) (c t₀)).hasFDerivAt.comp_hasDerivAt t₀
      hcdiff.hasDerivAt).deriv.symm
  obtain ⟨Ψ, hΨ, hΨi, hΨd, hΨS, hΨO, -, hΨg⟩ :=
    exists_germ_adjustment_of_boxChart hτ hτi hτd hτS (g := fun t => τ (c t)) (hτ.comp hc) hh
      hch rfl hc0 hvg hvh hsign hO (by rw [hch]; exact hcO)
  exact ⟨Ψ, hΨ, hΨi, hΨd, hΨS, hΨO, hΨg⟩

end Knot
