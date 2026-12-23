/-
Signs of moving classes of operators and isomorphisms which move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving

/-!
# Moving classes and moving isomorphisms

Classes of comparable operators and their signs move with a parameter.  Isomorphisms which move with
the parameter as well carry them to other classes.  If the signs correspond for one parameter, then
they correspond for all parameters.

## Main results

* `FurtherProofs.InstantonKnot.Orients.carried_eq`: one operator is enough to compare signs before
  and after isomorphisms.
* `FurtherProofs.InstantonKnot.OrientsMoving.isMultiple_carried_moving`: **signs which correspond
  for one parameter** correspond for all parameters.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace E] [CompleteSpace F]

/-- **One operator is enough** to compare signs before and after isomorphisms. -/
theorem Orients.carried_eq {𝒟 : Set (E →L[ℝ] F)} {𝒟' : Set (G →L[ℝ] H)} {σ : BorderFunction E F}
    {σ' : BorderFunction G H} {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {m n p q : ℕ}
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} {T : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hσ : Orients 𝒟 σ) (hσ' : Orients 𝒟' σ') (h𝒟 : IsOperatorClass 𝒟)
    (h : ∀ K ∈ 𝒟, b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ 𝒟')
    (hT : corner T ∈ 𝒟) (iT : T.IsInvertible) (h₀ : σ' (InstantonKnot.carried a b T) = σ T)
    (hS : corner S ∈ 𝒟) (iS : S.IsInvertible) : σ' (InstantonKnot.carried a b S) = σ S := by
  rw [hσ.eq_mul_sign hT hS iT iS, ← h₀, hσ'.eq_mul_sign (S := InstantonKnot.carried a b T)
    (by rw [corner_carried]; exact h _ hT) (by rw [corner_carried]; exact h _ hS)
      (isInvertible_carried iT) (isInvertible_carried iS)]
  exact congrArg _ (sign_comp_prodMap iT iS (h𝒟.sub_mem hT hS) ⟨a.symm, rfl⟩ ⟨b, rfl⟩)

variable {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] [CompleteSpace G]
  [CompleteSpace H] {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
  {σ : Z → BorderFunction E F} {D' : Z → G →L[ℝ] H} {𝒟' : Z → Set (G →L[ℝ] H)}
  {σ' : Z → BorderFunction G H} {a : Z → E ≃L[ℝ] G} {b : Z → F ≃L[ℝ] H}

/-- **Signs which correspond for one parameter** correspond for all parameters, also if the
isomorphisms depend on the parameter. -/
theorem OrientsMoving.isMultiple_carried_moving (h : OrientsMoving D 𝒟 σ)
    (h' : OrientsMoving D' 𝒟' σ') (ha : Continuous fun z => (a z).symm.toContinuousLinearMap)
    (hb : Continuous fun z => (b z).toContinuousLinearMap)
    (h𝒟 : ∀ z, ∀ T ∈ 𝒟 z, (b z).toContinuousLinearMap ∘L T ∘L (a z).symm.toContinuousLinearMap ∈
      𝒟' z) {c : ℤ} {z₀ : Z}
    (hc : IsMultiple c (𝒟 z₀) (σ z₀) ((σ' z₀).carried (a z₀).symm (b z₀).symm)) (z : Z) :
    IsMultiple c (𝒟 z) (σ z) ((σ' z).carried (a z).symm (b z).symm) := by
  have h1 (z : Z) : Orients (𝒟 z) ((σ' z).carried (a z).symm (b z).symm) := by
    have h1 := (h'.orients z).carried (a := (a z).symm) (b := (b z).symm) (h'.isOperatorClass z)
    exact ⟨fun hS hS' => h1.mul_eq_sign (h𝒟 z _ hS) (h𝒟 z _ hS')⟩
  choose s hs hs' using fun z => (h.orients z).exists_isMultiple (h1 z) (h.isOperatorClass z)
  have h2 : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z).exists_isInvertible
    obtain ⟨V, hV, h3⟩ := h'.exists_nhds z
    have h4 : Continuous fun z' => InstantonKnot.carried (a z') (b z') (moved D z z' S) :=
      (hb.prod_mapL ℝ continuous_const).clm_comp
        ((continuous_moved h.continuous z S).clm_comp (ha.prod_mapL ℝ continuous_const))
    have h5 := h4.tendsto z
    rw [moved_self] at h5
    obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1
      (isInvertible_carried (a := a z) (b := b z) i).eventually_nhds
    filter_upwards [(tendsto_moved h.continuous z S).eventually i.eventually_nhds,
      h.eventually_eq hS i, hV, h5 (Metric.ball_mem_nhds _ hr)] with z' j e hz' h7
    have h8 := hs' z' _ (h.corner_moved_mem hS z') j
    have h9 : σ' z' (InstantonKnot.carried (a z') (b z') (moved D z z' S)) =
        σ' z (InstantonKnot.carried (a z) (b z) S) := by
      refine h3 z' hz' z (mem_of_mem_nhds hV) ?_ ?_ fun R hR =>
        h6 R ((convex_ball _ r).segment_subset h7 (Metric.mem_ball_self hr) hR)
      · rw [corner_carried]
        exact h𝒟 z' _ (h.corner_moved_mem hS z')
      · rw [corner_carried]
        exact h𝒟 z _ hS
    have h10 := h8.symm.trans (h9.trans (hs' z S hS i))
    rw [e] at h10
    have h11 := (h.orients z).mul_self hS i
    linear_combination σ z S * h10 - (s z' - s z) * h11
  obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z₀).exists_isInvertible
  have h3 := (hs' z₀ S hS i).symm.trans (hc S hS i)
  have h4 := (h.orients z₀).mul_self hS i
  have h5 : s z₀ = c := by linear_combination σ z₀ S * h3 - (s z₀ - c) * h4
  rw [← h5, h2.apply_eq_of_preconnectedSpace z₀ z]
  exact hs' z

end FurtherProofs.InstantonKnot
