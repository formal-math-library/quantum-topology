/-
The ratio of coherent signs and complex ones between a limit and its image.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedParts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal

/-!
# The ratio of a limit and its image

A map of a part of the values carries the limits of operators over a line to other limits.  Let it
keep the signs of these operators.  If a limit moves to a complex linear one, then the coherent
signs from the limit to its image become the complex ones.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.eq_one_of_isPathRatio_turned`: **this ratio is one.**
-/

open ContinuousLinearMap MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R : PathOperator H}
  {R₂ : PathOperator H₂} {ι : H₂ →L[ℝ] H} {π : H →L[ℝ] H₂} {u v b b' : H₂ →L[ℝ] H₂} {σ : ℝ}
  {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {x x' y y' : 𝓛} {J C : H →L[ℝ] H}
  {I C₂ : H₂ →L[ℝ] H₂}

/-- **The ratio of the limits `x` and `u x`.** The limits `x` and `x'` move along the paths `p` and
`p'` to complex linear ones, and the map `u` carries `p` to `p'`. -/
theorem IsGreenLine.eq_one_of_isPathRatio_turned (h : IsGreenLine hσ R β τ) (hR₂ : IsGreen R₂)
    (hR : Function.Injective R) (hRd : DenseRange R) (hp : IsGreenPart R R₂ ι π)
    (hu : IsTurn R₂ (.const ℝ u) (.const ℝ v))
    (hJ : IsComplexFor R J C) (hI : IsComplexFor R₂ I C₂) (hIu : I ∘L u = u ∘L I)
    (hι : J ∘L ι ∘L (u - .id ℝ H₂) = ι ∘L I ∘L (u - .id ℝ H₂))
    (hπ : (u - .id ℝ H₂) ∘L π ∘L J = (u - .id ℝ H₂) ∘L I ∘L π)
    {p p' : unitInterval → H →L[ℝ] H} (hpc : Continuous p) (hpx : p 0 = β x) (hpx' : p' 0 = β x')
    (hpi : ∀ z, (greenOperator R (.const ℝ (p z))).IsInvertible)
    (hpJ : conjugateTerm J C (p 1) = p 1)
    (hpp' : ∀ z, partMap ι π u ∘L p z = ι ∘L v ∘L π + p' z ∘L partMap ι π u)
    (hy : partMap ι π u ∘L β y = ι ∘L v ∘L π + β y' ∘L partMap ι π u)
    (hyι : β y ∘L ι = ι ∘L b) (hyπ : π ∘L β y = b ∘L π) (hb : conjugateTerm I C₂ b = b)
    (hb' : u ∘L b = v + b' ∘L u)
    (hτ : ∀ {p q : ℕ} {T T' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
      corner T ∈ greenHull σ R (β x) (β y) → T.IsInvertible →
      ((partMap ι π u).compLpL 2 volume).prodMap (.id ℝ _) ∘L T = T' ∘L (turnUnknowns R
        (.const ℝ (partMap ι π u)) (.const ℝ (ι ∘L v ∘L π))).prodMap (.id ℝ _) →
      τ x' y' T' = τ x y T)
    {m n : ℕ} (hm : Even m) (hn : Even n)
    {P : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    (hP : corner P ∈ greenHull σ R₂ b b') (hPi : P.IsInvertible)
    (hPI : P ∘L (onUnknowns R₂ I C₂).prodMap (pairI m) =
      (I.compLpL 2 volume).prodMap (pairI n) ∘L P)
    (hP1 : τ y y' (insertPart ι π (greenOperator R (.const ℝ (β y)))
      (greenOperator R₂ (.const ℝ b)) P) = 1) {c : ℤ}
    (hc : IsPathRatio σ R J C p p' (τ x x') c) : c = 1 := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hU := hp.isTurn_partMap hu
  obtain ⟨a, ha⟩ := hU.isInvertible_turnUnknowns
  obtain ⟨k, hk⟩ := hU.isInvertible_fibreMul
  have hk' : k.toContinuousLinearMap = (partMap ι π u).compLpL 2 volume :=
    ContinuousLinearMap.ext fun f => (DFunLike.congr_fun hk f).trans (fibreMul_const _ f)
  have hpc' : Continuous p' := by
    obtain ⟨γ', -, h1, -⟩ := hU.exists_inverse
    have h2 : p' = fun z => (partMap ι π u ∘L p z - ι ∘L v ∘L π) ∘L γ' 0 := funext fun z => by
      rw [hpp', add_sub_cancel_left, ContinuousLinearMap.comp_assoc]
      exact ((congrArg (p' z ∘L ·) (h1 0)).trans (ContinuousLinearMap.comp_id _)).symm
    rw [h2]
    fun_prop
  have hpi' (z) : (greenOperator R (.const ℝ (p' z))).IsInvertible := by
    have h1 := hU.comp_greenOperator (b := .const ℝ (p' z)) (b' := .const ℝ (p z)) fun _ => hpp' z
    rw [← ha, ← hk] at h1
    have h2 : greenOperator R (.const ℝ (p' z)) = k.toContinuousLinearMap ∘L
        greenOperator R (.const ℝ (p z)) ∘L a.symm.toContinuousLinearMap := by
      rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc]
      exact ContinuousLinearMap.ext fun f => (congrArg _ (a.apply_symm_apply f)).symm
    exact h2 ▸ ContinuousLinearMap.IsInvertible.comp ⟨k, rfl⟩ ((hpi z).comp ⟨a.symm, rfl⟩)
  -- the limits `x` and `x'` move, and `y` and `y'` rest
  let q (z : unitInterval) (s : Bool × Bool) : H →L[ℝ] H :=
    cond s.1 (cond s.2 (β y') (β y)) (cond s.2 (p' z) (p z))
  have hq : (fun s : Bool × Bool => β (cond s.1 (cond s.2 y' y) (cond s.2 x' x))) = q 0 :=
    funext fun ⟨i, j⟩ => by cases i <;> cases j <;> simp [q, hpx, hpx']
  have h1 := h.comp fun s : Bool × Bool => cond s.1 (cond s.2 y' y) (cond s.2 x' x)
  rw [hq] at h1
  obtain ⟨ς, hς, h2, h3⟩ := IsGreenLine.exists_orientsMoving (hσ := hσ) (R := fun _ => R) (β := q)
    (z₀ := 0) continuous_const (fun _ => h.isGreen) h1
    (fun ⟨i, j⟩ => by
      cases i <;> cases j
      exacts [hpc, hpc', continuous_const, continuous_const])
    fun ⟨i, j⟩ z => by
      cases i <;> cases j
      exacts [hpi z, hpi' z, h.isInvertible y, h.isInvertible y']
  obtain ⟨D, hD⟩ := h3 (false, false) (false, true)
  refine hc.eq ⟨D, fun z => ς z (false, false) (false, true), hD, h2 (false, false) (false, true),
    (hς 1).isMultiple_complexSigns_of_turned (x := (false, false)) (x' := (false, true))
      (y := (true, false)) (y' := (true, true)) hR₂ hR hRd hp hu hJ hI hIu hι hπ (hpp' 1) hy hpJ hyι
        hyπ hb hb' (fun {r s T T'} hT i hTT' => ?_) hm hn hP hPi hPI ?_⟩
  · -- the map keeps the signs, while the limits move
    obtain ⟨D, hD⟩ := h3 (false, false) (true, false)
    obtain ⟨D', hD'⟩ := h3 (false, true) (true, true)
    have h4 (z : unitInterval) (S : PathOperator H) (hS : S ∈ greenHull σ R (p z) (β y)) :
        k.toContinuousLinearMap ∘L S ∘L a.symm.toContinuousLinearMap ∈
          greenHull σ R (p' z) (β y') := by
      refine hU.comp_mem_greenHull (hpp' z) hy hS ?_
      rw [← ha, ← hk']
      exact ContinuousLinearMap.ext fun f =>
        (congrArg (fun f => k (S f)) (a.symm_apply_apply f)).symm
    have h5 {r s : ℕ} (T : SquarePaths H × (Fin r → ℝ) →L[ℝ] SquarePaths H × (Fin s → ℝ)) :
        ((partMap ι π u).compLpL 2 volume).prodMap (.id ℝ _) ∘L T = carried a k T ∘L (turnUnknowns R
          (.const ℝ (partMap ι π u)) (.const ℝ (ι ∘L v ∘L π))).prodMap (.id ℝ _) := by
      rw [← ha, ← hk']
      exact ContinuousLinearMap.ext fun f => (congrArg (fun g => k.prodCongr
        (.refl ℝ (Fin s → ℝ)) (T (g, f.2))) (a.symm_apply_apply f.1)).symm
    have h6 : carried a k T = T' := ContinuousLinearMap.ext fun f => by
      have h6 := (h5 T).symm.trans hTT'
      rw [← ha] at h6
      have h7 : carried a k T (a (a.symm f.1), f.2) = T' (a (a.symm f.1), f.2) :=
        DFunLike.congr_fun h6 (a.symm f.1, f.2)
      rwa [a.apply_symm_apply] at h7
    rw [← h6]
    refine (hD.isMultiple (hD'.of_carried hD.toIsMoving h4) (z₀ := 0) (c := 1)
      (fun r s S hS i => ?_) 1 T hT i).trans (one_mul _)
    have h7 := h2 (false, true) (true, true) (carried a k S) (by
      rw [corner_carried]
      exact h4 0 _ hS) (isInvertible_carried i)
    exact h7.trans (congrArg (1 * ·) ((hτ (hpx ▸ hS) i (h5 S)).trans
      ((h2 (false, false) (true, false) S hS i).trans (one_mul _)).symm))
  · obtain ⟨D, hD⟩ := h3 (true, false) (true, true)
    have h4 := hp.corner_insertPart_mem hu hy hyι hyπ hb' hP
    have h5 := hp.isInvertible_insertPart hyι hyπ (h.isInvertible y) hPi
    exact (hD.eq_of_continuous continuous_const (fun _ => h4) (fun _ => h5) 1 0).trans
      ((h2 (true, false) (true, true) _ h4 h5).trans ((one_mul _).trans hP1))

end FurtherProofs.InstantonKnot
