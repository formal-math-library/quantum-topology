/-
Adjusting the germ of a curve where it crosses a level plane, inside a chart of the level.
-/
import Canon.Lemmas.Knot.SumPrinciple.GermAdjust

/-!
# Adjusting a germ at a level plane

Let `κ` be a chart of `ℝ³` which carries the kernel of a linear functional `ℓ` onto the part of
the level plane `x₀ = a` in its image, and the half-space `ℓ > 0` to the side of the plane on
which a curve `h`, crossing the plane with vertical speed `d ≠ 0`, arrives.  If a curve `c` in
the chart crosses the kernel of `ℓ` upwards at the point that `κ` sends to the crossing point of
`h`, then a map of `ℝ³` supported near that point, which preserves the level plane, carries the
germ of `κ ∘ c` to the germ of `h` (`Knot.exists_levelGerm_adjustment`).

The only point beyond `GermAdjust.exists_germ_adjustment_of_chart` is that the velocity of `h`,
read in the chart, lies on the positive side of the kernel of `ℓ`.  This follows from a lemma of
calculus (`pos_of_fderiv_pos_of_eventually_nonneg`): a function that vanishes at a point and is
nonnegative near it on the upper side of a hyperplane through the point has a derivative that is
nonnegative on the upper half-space, so a vector on which the derivative is positive lies in
the open upper half-space.
-/

open scoped ContDiff Topology
open Filter

/-- **Transfer of transversality.**  Let `G` be a function that vanishes at `x₀` and is
nonnegative, near `x₀`, at the points where the linear functional `ℓ` is larger than at `x₀`; let
`ℓ` be nonzero.  Then every vector `v` on which the derivative of `G` at `x₀` is positive lies in
the open half-space `ℓ > 0`. -/
theorem pos_of_fderiv_pos_of_eventually_nonneg {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : F → ℝ} {ℓ : F →L[ℝ] ℝ} {x₀ v w : F} (hG : DifferentiableAt ℝ G x₀)
    (hG0 : G x₀ = 0) (hsign : ∀ᶠ x in 𝓝 x₀, ℓ x₀ < ℓ x → 0 ≤ G x) (hw : 0 < ℓ w)
    (hpos : 0 < fderiv ℝ G x₀ v) : 0 < ℓ v := by
  -- the derivative is nonnegative on the open upper half-space
  have hnonneg : ∀ u : F, 0 < ℓ u → 0 ≤ fderiv ℝ G x₀ u := by
    intro u hu
    have hline : HasDerivAt (fun ε : ℝ => x₀ + ε • u) u 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ε • u) ((1 : ℝ) • u) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const u
      simpa using h1.const_add x₀
    have hG' : HasFDerivAt G (fderiv ℝ G x₀) (x₀ + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact hG.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ => G (x₀ + ε • u)) (fderiv ℝ G x₀ u) 0 :=
      hG'.comp_hasDerivAt 0 hline
    have hslope := hcomp.tendsto_slope_zero_right
    have hcont : Tendsto (fun ε : ℝ => x₀ + ε • u) (𝓝 0) (𝓝 x₀) := by
      have hc : Continuous fun ε : ℝ => x₀ + ε • u := by fun_prop
      simpa using hc.tendsto 0
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ε⁻¹ • (G (x₀ + (0 + ε) • u) - G (x₀ + (0 : ℝ) • u)) := by
      filter_upwards [(hcont.eventually hsign).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with ε hε hε0
      have hε0' : (0 : ℝ) < ε := hε0
      have h1 : ℓ x₀ < ℓ (x₀ + ε • u) := by
        rw [map_add, map_smul, smul_eq_mul]
        have := mul_pos hε0' hu
        linarith
      have h2 := hε h1
      rw [zero_add, zero_smul, add_zero, hG0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hε0'.le) h2
    exact ge_of_tendsto hslope hev
  by_contra hv
  have hv' : ℓ v ≤ 0 := not_lt.1 hv
  -- the vectors `ε • w - v` lie in the open upper half-space
  have hkey : ∀ ε : ℝ, 0 < ε → fderiv ℝ G x₀ v ≤ ε * fderiv ℝ G x₀ w := by
    intro ε hε
    have h1 : 0 < ℓ (ε • w - v) := by
      rw [map_sub, map_smul, smul_eq_mul]
      have := mul_pos hε hw
      linarith
    have h2 := hnonneg _ h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    linarith
  by_cases hLw : fderiv ℝ G x₀ w ≤ 0
  · have := hkey 1 one_pos
    linarith
  · have hLw' : 0 < fderiv ℝ G x₀ w := not_le.1 hLw
    have := hkey (fderiv ℝ G x₀ v / (2 * fderiv ℝ G x₀ w)) (by positivity)
    have h2 : fderiv ℝ G x₀ v / (2 * fderiv ℝ G x₀ w) * fderiv ℝ G x₀ w =
        fderiv ℝ G x₀ v / 2 := by
      field_simp
    rw [h2] at this
    linarith

namespace Knot

/-- **Adjusting a germ at a level plane.**  Let `κ` be a smooth injective map of `ℝ³` with
positive Jacobian determinant which carries the kernel of the linear functional `ℓ` onto the part
of the plane `x₀ = a` in its image and the half-space `ℓ > 0` to the side of the plane on which
`d * (x₀ - a)` is positive.  Let `c` be a smooth curve that crosses the kernel of `ℓ` upwards at
the parameter `t₀`, and `h` a smooth curve through the point `κ (c t₀)` at the parameter `t₀`
whose first coordinate has the derivative `d ≠ 0` there.  Then for every open set `O` containing
the point there is a smooth injective map `Ψ` of `ℝ³` with positive Jacobian determinant which
preserves the plane `x₀ = a`, is the identity outside `O`, and carries `κ (c t)` to `h t` for all
`t` near `t₀`. -/
theorem exists_levelGerm_adjustment {a d : ℝ}
    {κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ)
    (hκi : Function.Injective κ) (hκd : ∀ x, 0 < (fderiv ℝ κ x).det)
    {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hκa : ∀ x, κ x 0 = a ↔ ℓ x = 0)
    (hκpos : ∀ x, 0 < d * (κ x 0 - a) ↔ 0 < ℓ x) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : ContDiff ℝ ∞ h) {t₀ : ℝ}
    (hc0 : ℓ (c t₀) = 0) (hcd : 0 < ℓ (deriv c t₀)) (hch : κ (c t₀) = h t₀)
    (hhd : deriv (fun t => h t 0) t₀ = d) (hd : d ≠ 0) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hcO : h t₀ ∈ O) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Ψ ∧
      Function.Injective Ψ ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y 0 = a ↔ y 0 = a) ∧
      (∀ y, y ∉ O → Ψ y = y) ∧ ∀ᶠ t in 𝓝 t₀, Ψ (κ (c t)) = h t := by
  have hκdiff : DifferentiableAt ℝ κ (c t₀) := hκ.differentiable (by simp) (c t₀)
  -- the velocity of `h` read in the chart
  set e := (fderiv ℝ κ (c t₀)).toContinuousLinearEquivOfDetNeZero (hκd (c t₀)).ne' with he
  set vh : EuclideanSpace ℝ (Fin 3) := e.symm (deriv h t₀) with hvh
  have hvh' : fderiv ℝ κ (c t₀) vh = deriv h t₀ := by
    have h1 : e vh = deriv h t₀ := e.apply_symm_apply _
    simpa [he, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using h1
  -- the velocity of `κ ∘ c`
  have hvg : fderiv ℝ κ (c t₀) (deriv c t₀) = deriv (fun t => κ (c t)) t₀ :=
    ((hκdiff.hasFDerivAt).comp_hasDerivAt t₀
      (hc.differentiable (by simp) t₀).hasDerivAt).deriv.symm
  -- the first coordinate of the velocity of `h`
  have hh0 : deriv h t₀ 0 = d := by
    have h1 : HasDerivAt (fun t => h t 0) (deriv h t₀ 0) t₀ :=
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀
        (hh.differentiable (by simp) t₀).hasDerivAt
    rw [← h1.deriv, hhd]
  -- the velocity of `h` lies on the positive side of the kernel of `ℓ`
  have hpos : 0 < ℓ vh := by
    have hGd : HasFDerivAt (fun x => d * (κ x 0 - a))
        (d • ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ κ (c t₀)))) (c t₀) := by
      have h1 : HasFDerivAt (fun x => κ x 0)
          ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
            (fderiv ℝ κ (c t₀))) (c t₀) :=
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
          (c t₀) hκdiff.hasFDerivAt
      exact (h1.sub_const a).const_mul d
    refine pos_of_fderiv_pos_of_eventually_nonneg (G := fun x => d * (κ x 0 - a))
      (w := deriv c t₀) hGd.differentiableAt ?_ (Eventually.of_forall fun x hx => ?_) hcd ?_
    · rw [(hκa (c t₀)).2 hc0, sub_self, mul_zero]
    · rw [hc0] at hx
      exact ((hκpos x).2 hx).le
    · rw [hGd.fderiv]
      have h2 : (d • ((EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ κ (c t₀)))) vh =
          d * (fderiv ℝ κ (c t₀) vh) 0 := rfl
      rw [h2, hvh', hh0]
      exact mul_self_pos.2 hd
  obtain ⟨Ψ, hΨ, hΨi, hΨd, hΨS, hΨO, -, hΨe⟩ :=
    GermAdjust.exists_germ_adjustment_of_chart (S := {y : EuclideanSpace ℝ (Fin 3) | y 0 = a}) ℓ
      hκ hκi hκd hκa (g := fun t => κ (c t)) (h := h) (hκ.comp hc) hh hch (c := c t₀) rfl hc0
      hvg hvh' (mul_pos hcd hpos) hO (by rw [hch]; exact hcO)
  exact ⟨Ψ, hΨ, hΨi, hΨd, hΨS, hΨO, hΨe⟩

end Knot
