/-
Discs in a connected open set of the plane are moved onto each other.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.NestedIsotopy

/-!
# Moving a disc in a connected open set of the plane

Two embedded closed discs in a connected open set `U` of the plane are carried onto each other by a
homeomorphism of the plane that fixes all points off `U`.

## Main results

* `Jordan.exists_homeomorph_image_disc_eq`
-/

open Set Metric Topology

namespace Jordan

/-- A homeomorphism of the plane that fixes all points off `U` carries `S` to `T`. -/
def MovesIn (U S T : Set ℂ) : Prop :=
  ∃ k : ℂ ≃ₜ ℂ, (∀ z ∉ U, k z = z) ∧ k '' S = T

variable {U S T V : Set ℂ}

theorem MovesIn.symm (h : MovesIn U S T) : MovesIn U T S := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k.symm, fun z hz => ?_, ?_⟩
  · rw [k.symm_apply_eq, hk z hz]
  · rw [← image_comp, k.symm_comp_self, image_id]

theorem MovesIn.trans (h : MovesIn U S T) (h' : MovesIn U T V) : MovesIn U S V := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨l, hl, rfl⟩ := h'
  refine ⟨k.trans l, fun z hz => ?_, image_comp l k S⟩
  rw [Homeomorph.trans_apply, hk z hz, hl z hz]

variable {γ γ' : ℂ → ℂ}

/-- The rim of an embedded disc is a Jordan curve, whose cell is the disc. -/
theorem isJordanCurve_image_sphere (hc : ContinuousOn γ (closedBall 0 1))
    (hinj : InjOn γ (closedBall 0 1)) :
    IsJordanCurve (γ '' sphere 0 1) ∧ cell (γ '' sphere 0 1) = γ '' closedBall 0 1 := by
  refine ⟨⟨fun ζ : Circle => γ ζ, hc.comp_continuous continuous_subtype_val fun ζ => ?_,
    fun ζ ζ' h => ?_, ?_⟩, ?_⟩
  · exact mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  · exact Circle.coe_injective (hinj (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ').le) h)
  · rw [← range_coe_circle, ← range_comp]
    rfl
  · rw [cell, inside_image_sphere hc hinj, ← image_union, ball_union_sphere]

/-- An embedded disc moves onto each embedded disc in its inside. -/
theorem movesIn_of_subset (hU : IsOpen U) (hc : ContinuousOn γ (closedBall 0 1))
    (hinj : InjOn γ (closedBall 0 1)) (hγ : γ '' closedBall 0 1 ⊆ U)
    (hc' : ContinuousOn γ' (closedBall 0 1)) (hinj' : InjOn γ' (closedBall 0 1))
    (h : γ' '' closedBall 0 1 ⊆ γ '' ball 0 1) :
    MovesIn U (γ '' closedBall 0 1) (γ' '' closedBall 0 1) := by
  obtain ⟨hJ, hJc⟩ := isJordanCurve_image_sphere hc hinj
  obtain ⟨hJ', hJc'⟩ := isJordanCurve_image_sphere hc' hinj'
  obtain ⟨K, -, -, hK, A, -, hA, hfix⟩ := isotopicIn_of_subset_inside hJ' hJ (E := U)
    (by
      rw [inside_image_sphere hc hinj]
      exact (image_mono sphere_subset_closedBall).trans h) hU
    (sdiff_subset.trans (hJc.trans_subset hγ))
  refine ⟨K 1, fun z hz => hfix 1 z fun hzA => hz (hA hzA), ?_⟩
  rw [← hJc, ← hJc', ← cell_image, hK]

/-- A round disc moves onto each round disc in its inside. -/
theorem movesIn_closedBall (hU : IsOpen U) {a b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hb : closedBall b s ⊆ U) (h : closedBall a r ⊆ ball b s) :
    MovesIn U (closedBall b s) (closedBall a r) := by
  have hball : ∀ (a : ℂ) {r : ℝ}, 0 < r → (fun w : ℂ => a + r • w) '' ball 0 1 = ball a r :=
    fun a r hr => (image_image _ _ _).symm.trans (affinity_unitBall hr a)
  have hcball : ∀ (a : ℂ) {r : ℝ}, 0 < r →
      (fun w : ℂ => a + r • w) '' closedBall 0 1 = closedBall a r :=
    fun a r hr => (image_image _ _ _).symm.trans (affinity_unitClosedBall hr.le a)
  have hinj : ∀ (a : ℂ) {r : ℝ}, 0 < r → Function.Injective fun w : ℂ => a + r • w :=
    fun a r hr w w' h => by simpa [hr.ne'] using h
  have := movesIn_of_subset hU (by fun_prop) (hinj b hs).injOn (by rwa [hcball b hs])
    (by fun_prop) (hinj a hr).injOn (by rwa [hcball a hr, hball b hs])
  rwa [hcball b hs, hcball a hr] at this

/-- Two round discs in a connected open set of the plane are moved onto each other. -/
theorem movesIn_closedBall_of_isPreconnected (hU : IsOpen U) (hU' : IsPreconnected U) {a b : ℂ}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ha : closedBall a r ⊆ U) (hb : closedBall b s ⊆ U) :
    MovesIn U (closedBall a r) (closedBall b s) := by
  let P : ℂ → ℂ → Prop := fun x y => ∀ ε > 0, ∀ δ > 0, closedBall x ε ⊆ U → closedBall y δ ⊆ U →
    MovesIn U (closedBall x ε) (closedBall y δ)
  suffices h : P a b from h r hr s hs ha hb
  refine hU'.induction₂' P (fun x hx => ?_) (fun x y z hx hy hz hxy hyz ε hε δ hδ hεU hδU => ?_)
    (ha (mem_closedBall_self hr.le)) (hb (mem_closedBall_self hs.le))
  · obtain ⟨R, hR, hRU⟩ : ∃ R > 0, closedBall x (2 * R) ⊆ U := by
      obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
      exact ⟨R / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
    have key : ∀ y, dist y x < R → P x y := by
      intro y hy ε hε δ hδ hεU hδU
      obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η > 0, η < ε ∧ η < δ ∧ η < R := by
        refine ⟨min (min ε δ) R / 2, by positivity, ?_, ?_, ?_⟩
        · linarith [min_le_left (min ε δ) R, min_le_left ε δ]
        · linarith [min_le_left (min ε δ) R, min_le_right ε δ]
        · linarith [min_le_right (min ε δ) R]
      have h4 := movesIn_closedBall hU hη hε hεU (closedBall_subset_ball h1)
      have h5 := movesIn_closedBall hU hη hδ hδU (closedBall_subset_ball h2)
      have h6 := movesIn_closedBall hU hη (by positivity) hRU
        (closedBall_subset_ball (by linarith : η < 2 * R))
      have h7 := movesIn_closedBall hU hη (by positivity) hRU
        (closedBall_subset_ball' (by linarith) : closedBall y η ⊆ ball x (2 * R))
      exact h4.trans (h6.symm.trans (h7.trans h5.symm))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR)] with y hy
    exact ⟨key y hy, fun ε hε δ hδ hεU hδU => (key y hy δ hδ ε hε hδU hεU).symm⟩
  · obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
    exact (hxy ε hε R hR hεU hRU).trans (hyz R hR δ hδ hRU hδU)

/-- An embedded disc moves onto a round disc. -/
theorem exists_movesIn_closedBall (hU : IsOpen U) (hc : ContinuousOn γ (closedBall 0 1))
    (hinj : InjOn γ (closedBall 0 1)) (hγ : γ '' closedBall 0 1 ⊆ U) :
    ∃ a, ∃ r > 0, closedBall a r ⊆ U ∧ MovesIn U (γ '' closedBall 0 1) (closedBall a r) := by
  have h1 : IsOpen (γ '' ball 0 1) := by
    rw [← inside_image_sphere hc hinj]
    exact (isJordanCurve_image_sphere hc hinj).1.isOpen_inside
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1
    (h1.mem_nhds (mem_image_of_mem γ (mem_ball_self one_pos)))
  refine ⟨γ 0, r, hr, h.trans ((image_mono ball_subset_closedBall).trans hγ), ?_⟩
  have h2 : (fun w : ℂ => γ 0 + r • w) '' closedBall 0 1 = closedBall (γ 0) r :=
    (image_image _ _ _).symm.trans (affinity_unitClosedBall hr.le (γ 0))
  have := movesIn_of_subset hU hc hinj hγ (γ' := fun w => γ 0 + r • w) (by fun_prop)
    (fun w _ w' _ h => by simpa [hr.ne'] using h) (by rwa [h2])
  rwa [h2] at this

/-- Two embedded discs in a connected open set of the plane are carried onto each other by a
homeomorphism of the plane that fixes all points off this set. -/
theorem exists_homeomorph_image_disc_eq (hU : IsOpen U) (hU' : IsPreconnected U)
    (hc : ContinuousOn γ (closedBall 0 1)) (hinj : InjOn γ (closedBall 0 1))
    (hγ : γ '' closedBall 0 1 ⊆ U) (hc' : ContinuousOn γ' (closedBall 0 1))
    (hinj' : InjOn γ' (closedBall 0 1)) (hγ' : γ' '' closedBall 0 1 ⊆ U) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z ∉ U, k z = z) ∧ k '' (γ '' closedBall 0 1) = γ' '' closedBall 0 1 := by
  obtain ⟨a, r, hr, ha, h⟩ := exists_movesIn_closedBall hU hc hinj hγ
  obtain ⟨b, s, hs, hb, h'⟩ := exists_movesIn_closedBall hU hc' hinj' hγ'
  exact h.trans ((movesIn_closedBall_of_isPreconnected hU hU' hr hs ha hb).trans h'.symm)

end Jordan
