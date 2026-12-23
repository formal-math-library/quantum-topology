/-
Folds of the difference of two support functions, and folds of the distance.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Elimination
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.UnitChart

/-!
# Folds of the distance

## Main results

* `KnotContact.isFoldPoint_inner_iff`: the critical value of the products with the unit vectors near
  a direction has a simple fold exactly if the length has one.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {e : Fin 3 → Space}

/-- The second derivative in the second variable. -/
private theorem fderiv_fderiv_inr {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {h : E × E' → ℝ} (hh : ContDiff ℝ ∞ h) (x : E)
    (y w w' : E') : fderiv ℝ (fderiv ℝ h) (x, y) (0, w) (0, w') =
      fderiv ℝ (fderiv ℝ fun y => h (x, y)) y w w' := by
  have h1 : (fderiv ℝ fun y => h (x, y)) = fun y => (fderiv ℝ h (x, y)).comp (.inr ℝ E E') :=
    funext fun y => ((hh.differentiable (by simp) _).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right x y)).fderiv
  have h2 : HasFDerivAt (fun y => fderiv ℝ h (x, y)) _ y :=
    ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right x y)
  rw [h1, (h2.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E E') y)).fderiv]
  simp

/-- The directions near a unit vector have a nondegenerate maximum of the product there. -/
private theorem eq_zero_of_forall (he : Orthonormal ℝ e) {b : ℝ} (hb : 0 < b) {w : ℝ × ℝ}
    (hw : ∀ w', fderiv ℝ (fderiv ℝ fun u => ⟪b • e 0, unitChart e u⟫) 0 w w' = 0) : w = 0 := by
  have hE := contDiff_unitChart he
  have h1 : ∀ u, HasFDerivAt (unitChart e) (fderiv ℝ (unitChart e) u) u := fun u =>
    (hE.differentiable (by simp) u).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ (unitChart e)) (fderiv ℝ (fderiv ℝ (unitChart e)) 0) 0 :=
    ((hE.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt
  have h3 : (fun u => ⟪unitChart e u, fderiv ℝ (unitChart e) u w⟫) = fun _ => 0 :=
    funext fun u => inner_fderiv_unitChart he u w
  have h4 := DFunLike.congr_fun (((h1 0).inner ℝ (h2.clm_apply (hasFDerivAt_const w 0))).unique
    (h3 ▸ hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))) w
  have h5 : (fderiv ℝ fun u => ⟪b • e 0, unitChart e u⟫) = fun u =>
      (innerSL ℝ (b • e 0)).comp (fderiv ℝ (unitChart e) u) :=
    funext fun u => ((innerSL ℝ (b • e 0)).hasFDerivAt.comp u (h1 u)).fderiv
  have h6 := hw w
  rw [h5, ((hasFDerivAt_const (innerSL ℝ (b • e 0)) 0).clm_comp h2).fderiv] at h6
  rw [(hasFDerivAt_unitChart he).fderiv] at h4
  simp [unitChart_zero he, hb.ne'] at h4 h6
  rw [h6, zero_add, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h4
  have h7 (i : Fin 3) : ⟪e i, w.1 • e 1 + w.2 • e 2⟫ = 0 := by rw [h4, inner_zero_right]
  have h8 := h7 1
  have h9 := h7 2
  simp [inner_add_right, inner_smul_right, he.inner_eq_zero, he.1] at h8 h9
  exact Prod.ext h8 h9

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Folds of the distance.**  The products of the vectors `D t x` with the unit vectors near the
direction of `D t₀ x₀` have nondegenerate critical points `β t u`, and `x₀ = β t₀ 0`.  Then the
critical value has a simple fold exactly if the length has one. -/
theorem isFoldPoint_inner_iff {D : ℝ → X → Space} (hD : ContDiff ℝ ∞ fun y : ℝ × X => D y.1 y.2)
    (he : Orthonormal ℝ e) {t₀ : ℝ} {b : ℝ} (hb : 0 < b) {β : ℝ → ℝ × ℝ → X}
    (h0 : D t₀ (β t₀ 0) = b • e 0) (hβ : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => β y.1 y.2)
    (hc : ∀ᶠ y in 𝓝 (t₀, (0 : ℝ × ℝ)), ∀ w,
      ⟪fderiv ℝ (D y.1) (β y.1 y.2) w, unitChart e y.2⟫ = 0)
    (hn : ∀ w, (∀ w', fderiv ℝ (fderiv ℝ fun x => ⟪D t₀ x, e 0⟫) (β t₀ 0) w w' = 0) → w = 0) :
    IsFoldPoint (fun t u => ⟪D t (β t u), unitChart e u⟫) t₀ 0 ↔
      IsFoldPoint (fun t x => ‖D t x‖) t₀ (β t₀ 0) := by
  have hE := contDiff_unitChart he
  obtain ⟨U, hUc, hU, h0U⟩ := mem_nhds_iff.1 hc
  let f (t : ℝ) (z : (ℝ × ℝ) × X) : ℝ := ⟪D t z.2, unitChart e z.1⟫
  have hf : ContDiff ℝ ∞ fun y : ℝ × (ℝ × ℝ) × X => f y.1 y.2 :=
    (hD.comp (contDiff_fst.prodMk contDiff_snd.snd)).inner ℝ (hE.comp contDiff_snd.fst)
  have hDs : ∀ t, ContDiff ℝ ∞ (D t) := fun t => hD.comp (contDiff_prodMk_right t)
  have hft : ∀ t, ContDiff ℝ ∞ (f t) := fun t =>
    ((hDs t).comp contDiff_snd).inner ℝ (hE.comp contDiff_fst)
  have hDt : ∀ t x, HasFDerivAt (D t) (fderiv ℝ (D t) x) x := fun t x =>
    ((hDs t).differentiable (by simp) x).hasFDerivAt
  refine (isFoldPoint_graph_iff (f := f) hU isOpen_univ h0U hf.contDiffOn hβ.contDiffOn
    (fun y hy => ⟨mem_univ _, fun w => ?_⟩) fun w hw => hn w fun w' => ?_).symm.trans ?_
  · rw [fderiv_zero_prod ((hft y.1).differentiable (by simp) _)]
    refine (DFunLike.congr_fun ((hDt _ _).inner ℝ
      (hasFDerivAt_const (unitChart e y.2) _)).fderiv w).trans ?_
    simpa using hUc hy w
  · rw [← unitChart_zero he, ← hw w', fderiv_fderiv_inr (hft t₀)]
  let g (t : ℝ) (z : X × ℝ × ℝ) : ℝ := ⟪D t z.1, unitChart e z.2⟫
  have hg : ContDiff ℝ ∞ fun y : ℝ × X × ℝ × ℝ => g y.1 y.2 :=
    (hD.comp (contDiff_fst.prodMk contDiff_snd.fst)).inner ℝ (hE.comp contDiff_snd.snd)
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t =>
    ((hDs t).comp contDiff_fst).inner ℝ (hE.comp contDiff_snd)
  let γ (t : ℝ) (x : X) : ℝ × ℝ := (⟪e 1, D t x⟫ / ⟪e 0, D t x⟫, ⟪e 2, D t x⟫ / ⟪e 0, D t x⟫)
  have hγ0 : γ t₀ (β t₀ 0) = 0 := by
    simp [γ, h0, inner_smul_right, he.inner_eq_zero]
  have hin : ∀ i, ContDiff ℝ ∞ fun y : ℝ × X => ⟪e i, D y.1 y.2⟫ := fun i =>
    contDiff_const.inner ℝ hD
  have hV : IsOpen {y : ℝ × X | 0 < ⟪e 0, D y.1 y.2⟫} :=
    isOpen_lt continuous_const (hin 0).continuous
  have hγ : ContDiffOn ℝ ∞ (fun y : ℝ × X => γ y.1 y.2) {y | 0 < ⟪e 0, D y.1 y.2⟫} :=
    ((hin 1).contDiffOn.div (hin 0).contDiffOn fun y hy => hy.ne').prodMk
      ((hin 2).contDiffOn.div (hin 0).contDiffOn fun y hy => hy.ne')
  have h0V : (t₀, β t₀ 0) ∈ {y : ℝ × X | 0 < ⟪e 0, D y.1 y.2⟫} := by
    simp [h0, inner_smul_right, he.1, hb]
  have hpos : ∀ y : ℝ × X, 0 < ⟪e 0, D y.1 y.2⟫ → ‖D y.1 y.2‖ ≠ 0 := fun y hy =>
    norm_ne_zero_iff.2 fun h => by simp [h] at hy
  have h1 := isFoldPoint_graph_iff (f := g) hV isOpen_univ h0V hg.contDiffOn hγ
    (fun y hy => ⟨mem_univ _, fun w => ?_⟩) fun w hw => ?_
  · rw [hγ0] at h1
    have h2 : ∀ᶠ y in 𝓝 (t₀, β t₀ 0), g y.1 (y.2, γ y.1 y.2) = ‖D y.1 y.2‖ := by
      filter_upwards [hV.mem_nhds h0V] with y hy
      simp only [g, γ]
      rw [unitChart_eq he hy, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (hpos y hy)]
    exact ((isFoldPoint_comp_iff (ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) X) (f := g)).trans
      h1).trans ⟨fun h => h.congr h2, fun h => h.congr (h2.mono fun y hy => hy.symm)⟩
  · rw [fderiv_zero_prod ((hgt y.1).differentiable (by simp) _)]
    refine (DFunLike.congr_fun ((hasFDerivAt_const (D y.1 y.2) _).inner ℝ
      (hE.differentiable (by simp) _).hasFDerivAt).fderiv w).trans ?_
    have h2 := inner_fderiv_unitChart he (γ y.1 y.2) w
    nth_rw 1 [unitChart_eq he hy] at h2
    simpa [inner_smul_left, norm_ne_zero_iff.1 (hpos y hy)] using h2
  · rw [hγ0] at hw
    refine eq_zero_of_forall he hb fun w' => ?_
    rw [← h0, ← hw w', fderiv_fderiv_inr (hgt t₀)]

end KnotContact

end
