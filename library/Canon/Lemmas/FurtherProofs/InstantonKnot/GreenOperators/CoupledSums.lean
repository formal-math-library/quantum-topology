/-
The sign of a coupled operator over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoupledPairs

/-!
# Coupled operators over a line

An operator over a line has a further equation, and a second one has a further unknown.  If both
operators are coupled, then the further equation and the further unknown become superfluous.  The
sign does not change while the coupling is switched on.

## Main result

* `FurtherProofs.InstantonKnot.OrientsMoving.eq_greenTogether_of_coupled`: **the sign of a coupled
  operator.**
-/

open MeasureTheory Set
open AffineMap (lineMap lineMap_apply_module')

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Couplings of operators on a space of pairs. -/
private theorem isCoupling_lineMap {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E₁] [CompleteSpace E₂] {a : G ≃L[ℝ] E₁ × E₂}
    {S₁ : E₁ × (Fin 0 → ℝ) →L[ℝ] E₁ × (Fin 1 → ℝ)} {S₂ : E₂ × (Fin 1 → ℝ) →L[ℝ] E₂ × (Fin 0 → ℝ)}
    {A K : G →L[ℝ] G} {𝒟 : ℝ → Set (G →L[ℝ] G)} {p : ℝ → unitInterval} {e : E₁}
    {b : E₂ × (Fin 1 → ℝ)} (hD : ∃ D, IsMoving D fun z => carriedClass a a (𝒟 z))
    (hp : Continuous p) (hpz : ∀ z, (p z : ℝ) = max 0 (min 1 z))
    (hA : A = a.symm.toContinuousLinearMap ∘L (corner S₁).prodMap (corner S₂) ∘L
      a.toContinuousLinearMap) (h𝒟 : ∀ z, lineMap A K (p z : ℝ) ∈ 𝒟 z) (i₁ : S₁.IsInvertible)
    (i₂ : S₂.IsInvertible) (he : S₁ (e, 0) = (0, 1)) (hb : (S₂ b).1 = (a (K (a.symm (e, 0)))).2)
    (hb0 : b.2 0 < 0) (hK : ∀ z : unitInterval, z ≠ 0 → IsBelow (lineMap A K (z : ℝ))) :
    IsCoupling S₁ S₂ fun z => a.toContinuousLinearMap ∘L lineMap A K (p z : ℝ) ∘L
      a.symm.toContinuousLinearMap := by
  obtain ⟨D, hD⟩ := hD
  refine hD.isCoupling i₁ i₂ (continuous_const.clm_comp (((AffineMap.lineMap_continuous
    (R := ℝ)).comp (continuous_subtype_val.comp hp)).clm_comp continuous_const))
      (fun z => comp_comp_mem_carriedClass (h𝒟 z)) (fun {z} hz => ?_)
      (N := a.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap -
        (corner S₁).prodMap (corner S₂)) ?_ he (hb.trans ?_) hb0
  · refine (hK (p z) (Subtype.coe_ne_coe.1 ?_)).comp_comp a.symm a
    rw [hpz]
    exact (lt_max_of_lt_right (lt_min one_pos hz)).ne'
  · filter_upwards [Icc_mem_nhdsGE one_pos] with z hz
    ext x <;> simp [hpz, hz.1, hz.2, hA, lineMap_apply_module', add_comm]
  · exact (sub_zero _).symm.trans (congrArg (_ - ·) (map_zero (corner S₂)).symm)

/-- An operator is invertible if it is so in other coordinates. -/
private theorem isInvertible_of_comp_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (a : G ≃L[ℝ] E) {K : G →L[ℝ] G}
    (h : (a.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap).IsInvertible) :
    K.IsInvertible := by
  have h1 : K = a.symm.toContinuousLinearMap ∘L
      (a.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap) ∘L a.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f => by simp
  rw [h1]
  exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ (h.comp ⟨_, rfl⟩)

/-- The sign of an operator without further unknowns and equations in other coordinates. -/
private theorem carried_withoutBorder {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (a : G ≃L[ℝ] E) (σ : BorderFunction G G)
    (K : G →L[ℝ] G) : σ.carried a a
      (withoutBorder (a.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap)) =
        σ (withoutBorder K) := by
  rw [← σ.carried_apply a a]
  exact congrArg (fun S => σ.carried a a S) (eq_of_corner_eq (by rw [corner_carried]; rfl))

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {σ : ℝ} {β₁ β₁' : H₁ →L[ℝ] H₁} {β₂ β₂' : H₂ →L[ℝ] H₂}
  {κ κ' : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
  {D : unitInterval → PathOperator (WithLp 2 (H₁ × H₂))}
  {ς : unitInterval →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂))) (SquarePaths (WithLp 2 (H₁ × H₂)))}

/-- **The sign of a coupled operator** `K` is the sign of the direct sum of `S₁`, which has a
further equation, and `S₂`, which has a further unknown. -/
theorem OrientsMoving.eq_greenTogether_of_coupled
    (hς : OrientsMoving D (fun z => greenHull σ (greenSum R₁ R₂)
      (lineMap (termSum β₁ β₂) κ (z : ℝ)) (lineMap (termSum β₁' β₂') κ' (z : ℝ))) ς)
    {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin 1 → ℝ)}
    {S₂ : SquarePaths H₂ × (Fin 1 → ℝ) →L[ℝ] SquarePaths H₂ × (Fin 0 → ℝ)}
    {K : PathOperator (WithLp 2 (H₁ × H₂))} (m₁ : corner S₁ ∈ greenHull σ R₁ β₁ β₁')
    (m₂ : corner S₂ ∈ greenHull σ R₂ β₂ β₂') (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (hK : K ∈ greenHull σ (greenSum R₁ R₂) κ κ') {e : SquarePaths H₁} (he : S₁ (e, 0) = (0, 1))
    {b : SquarePaths H₂ × (Fin 1 → ℝ)}
    (hb : (S₂ b).1 = (lpProd H₁ H₂ volume (K ((lpProd H₁ H₂ volume).symm (e, 0)))).2)
    (hb0 : b.2 0 < 0) (hz : ∀ z : unitInterval, z ≠ 0 →
      IsBelow (lineMap (greenSum (corner S₁) (corner S₂)) K (z : ℝ))) :
    K.IsInvertible ∧ ς 1 (withoutBorder K) = ς 0 (greenTogether S₁ S₂) := by
  obtain ⟨p, hp, hpz⟩ : ∃ p : ℝ → unitInterval, Continuous p ∧ ∀ z, (p z : ℝ) = max 0 (min 1 z) :=
    ⟨projIcc 0 1 zero_le_one, continuous_projIcc, coe_projIcc _ _ _⟩
  have hp0 : p 0 = 0 := Subtype.ext (by simp [hpz])
  have hp1 : p 1 = 1 := Subtype.ext (by simp [hpz])
  have h1 := (hς.comap hp).carried (a := lpProd H₁ H₂ volume) (b := lpProd H₁ H₂ volume)
  have h2 (z : ℝ) := lineMap_mem_greenHull (mem_pairHull.1 (prodMap_mem_pairHull m₁ m₂)) hK (p z)
  have h3 := isCoupling_lineMap ⟨_, h1.toIsMoving⟩ hp hpz rfl h2 i₁ i₂ he hb hb0 hz
  have h4 := h3.isInvertible one_pos
  have h5 := h1.eq_together_of_isCoupling h3 (fun z => comp_comp_mem_carriedClass (h2 z)) one_pos
  rw [hp1, Icc.coe_one, AffineMap.lineMap_apply_one] at h4 h5
  refine ⟨isInvertible_of_comp_comp _ h4, (carried_withoutBorder _ _ _).symm.trans (h5.trans ?_)⟩
  rw [hp0]
  rfl

end FurtherProofs.InstantonKnot
