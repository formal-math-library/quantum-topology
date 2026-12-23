import Canon.Lemmas.Bordism.CylinderReparam

/-!
# Symmetric reparametrisations of the interval

The average of a cylinder reparametrisation and its mirror image is again one, and it commutes with
the reversal of the interval. So it also reparametrises quotients of a cylinder by a map that
reverses the interval, such as the Möbius band.

## Main results

* `BordismB.exists_isCylinderReparam_one_sub`: a reparametrisation that commutes with the reversal.
* `BordismB.IsCylinderReparam.isLocalDiffeomorph_prodIcc`: the map of `[0, 1] × X` that it induces
  is a local diffeomorphism.
-/

open scoped ContDiff Topology Manifold
open Set Filter Manifold

namespace BordismB

/-- Some cylinder reparametrisation commutes with the reversal of the interval. -/
theorem exists_isCylinderReparam_one_sub :
    ∃ β : ℝ → ℝ, IsCylinderReparam β ∧ ∀ u, β (1 - u) = 1 - β u := by
  obtain ⟨α, hα⟩ := exists_isCylinderReparam
  have hd : ∀ u, HasDerivAt (fun u => (α u + (1 - α (1 - u))) / 2)
      ((deriv α u + deriv α (1 - u)) / 2) u := fun u => by
    have h1 : HasDerivAt α (deriv α u) u :=
      (hα.contDiff.differentiable (by simp) u).hasDerivAt
    have h2 : HasDerivAt α (deriv α (1 - u)) (1 - u) :=
      (hα.contDiff.differentiable (by simp) (1 - u)).hasDerivAt
    have h3 := h2.comp_const_sub 1 u
    exact (h1.add (h3.const_sub 1)).div_const 2 |>.congr_deriv (by ring)
  have hc : ContDiff ℝ ∞ (fun u => (α u + (1 - α (1 - u))) / 2) :=
    (hα.contDiff.add (contDiff_const.sub (hα.contDiff.comp (contDiff_const.sub contDiff_id))))
      |>.div_const 2
  have ht : Tendsto α atTop atTop := tendsto_atTop_atTop_of_monotone hα.strictMono.monotone
    fun b => (hα.surjective b).imp fun _ h => h.ge
  have hb : Tendsto α atBot atBot := tendsto_atBot_atBot_of_monotone hα.strictMono.monotone
    fun b => (hα.surjective b).imp fun _ h => h.le
  refine ⟨fun u => (α u + (1 - α (1 - u))) / 2, ⟨hc, fun u => ?_, fun u hu => ?_, fun u hu => ?_,
    hc.continuous.surjective ?_ ?_⟩, fun u => ?_⟩
  · rw [(hd u).deriv]
    have h1 := hα.deriv_pos u
    have h2 := hα.deriv_pos (1 - u)
    linarith
  · have h1 := hα.eq_left u hu
    have h2 := hα.eq_right (1 - u) (by rwa [sub_sub_cancel])
    rw [sub_sub_cancel] at h2
    simp only [h1, h2]
    ring
  · have h1 := hα.eq_right u hu
    have h2 := hα.eq_left (1 - u) hu
    simp only [h1, h2]
    ring
  · simp only [sub_eq_add_neg]
    exact (ht.atTop_add_atTop (tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp
      (hb.comp (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))))
        |>.atTop_div_const two_pos
  · simp only [sub_eq_add_neg]
    exact (hb.atBot_add_atBot (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (ht.comp (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop)))))
        |>.atBot_div_const two_pos
  · simp only [sub_sub_cancel]
    ring

namespace IsCylinderReparam

variable {β : ℝ → ℝ} (h : IsCylinderReparam β) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X]
include h

/-- The map `(u, x) ↦ (β u, x)` of `[0, 1] × X` induced by a cylinder reparametrisation is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_prodIcc :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : Icc (0 : ℝ) 1 × X => (projIcc 0 1 zero_le_one (β p.1), p.2)) := fun q =>
  (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := I) (N := X)
    isRealCoord_Icc (U := univ) (V := univ) isOpen_univ isOpen_univ (φ := β)
    (ψ := Function.invFun β) h.contDiff.contDiffOn
    ((MonotoneInterpolation.contDiffOn_invFun h.contDiff h.deriv_pos).mono
      fun s _ => h.surjective s)
    (fun t _ ht => ⟨mem_univ _, h.nonneg ht.1, h.le_one ht.2⟩)
    (fun s _ hs => ⟨mem_univ _, by
      obtain ⟨u, hu, rfl⟩ := h.exists_eq hs
      rwa [h.invFun_apply]⟩)
    (fun t _ _ => h.invFun_apply t)
    (fun s _ _ => MonotoneInterpolation.apply_invFun (h.surjective s)) (mem_univ _)

end IsCylinderReparam

end BordismB
