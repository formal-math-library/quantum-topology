/-
Signs of operators on pairs of paths whose two components are exchanged.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ValueMaps

/-!
# Two copies which are exchanged

An operator over a line stands beside another one, its partner, and then they change places.  The
complex structure which exchanges the two copies becomes the opposite one.  So the ratio of coherent
signs and complex ones changes by a sign, which depends on the index.

## Main definition

* `FurtherProofs.InstantonKnot.swapCopies H H'`: the exchange of the two components.

## Main results

* `FurtherProofs.InstantonKnot.IsPathRatio.congr`: isomorphisms carry ratios along.
* `FurtherProofs.InstantonKnot.arrowCongr_swapCopies_exchange`: complex structures turn around.
* `FurtherProofs.InstantonKnot.IsPathRatio.eq_of_swap`: **two copies which change places.**
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory WithLp
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Carried

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {σ : ℝ} {R : PathOperator H}
  {J C : H →L[ℝ] H} {p q : unitInterval → H →L[ℝ] H}
  {τ τ' : BorderFunction (SquarePaths H) (SquarePaths H)} {c c' : ℤ}

/-- **Isomorphisms of the values** carry ratios along. -/
theorem IsPathRatio.congr (h : IsPathRatio σ R J C p q τ c) (A : H ≃L[ℝ] H')
    (hJ : IsComplexFor R J C) (hp : conjugateTerm J C (p 1) = p 1)
    (hq : conjugateTerm J C (q 1) = q 1) :
    IsPathRatio σ (operatorEquiv A R) (A.arrowCongr A J) (A.arrowCongr A C)
      (fun z => A.arrowCongr A (p z)) (fun z => A.arrowCongr A (q z))
      (τ.carried (pathEquiv A) (pathEquiv A)) c := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  have h2 := hς.carried (a := pathEquiv A) (b := pathEquiv A)
  have h3 := complexSigns_carried (J := onUnknowns R J C) (J' := J.compLpL 2 volume) (pathEquiv A)
    (pathEquiv A) (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
    (ContinuousLinearMap.ext hJ.apply_apply)
    (𝒟 := carriedClass (pathEquiv A) (pathEquiv A) (greenHull σ R (p 1) (q 1))) fun T hT =>
      hJ.isAlmostComplex (hς.isOperatorClass 1) hp hq hT
  have h4 (L : H →L[ℝ] H) : (pathEquiv A).toContinuousLinearMap ∘L L.compLpL 2 volume ∘L
      (pathEquiv A).symm.toContinuousLinearMap = (A.arrowCongr A L).compLpL 2 volume :=
    ContinuousLinearMap.ext fun f => (congrArg _ (compLpL_compLpL _ _ f)).trans
      (compLpL_compLpL _ _ f)
  have h5 : (pathEquiv A).toContinuousLinearMap ∘L onUnknowns R J C ∘L
      (pathEquiv A).symm.toContinuousLinearMap =
        onUnknowns (operatorEquiv A R) (A.arrowCongr A J) (A.arrowCongr A C) := by
    rw [onUnknowns, onUnknowns, ← h4, ← h4]
    refine ContinuousLinearMap.ext fun f => (map_add (pathEquiv A) _ _).trans ?_
    change _ = pathEquiv A (J.compLpL 2 volume ((pathEquiv A).symm f)) + pathEquiv A
      (C.compLpL 2 volume ((pathEquiv A).symm (pathEquiv A (R ((pathEquiv A).symm f)))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [h4, h5] at h3
  simp only [carriedClass_greenHull] at h2 h3
  refine ⟨_, _, h2, fun m n S hS i => ?_, fun m n S hS i => ?_⟩
  · rw [← carriedClass_greenHull] at hS
    exact h0 _ (corner_carried_symm_mem hS) (isInvertible_carried i)
  · rw [h3 S hS i, one_mul]
    rw [← carriedClass_greenHull] at hS
    exact h1 _ (corner_carried_symm_mem hS) (isInvertible_carried i)

/-- Signs which agree for one operator have the same ratio. -/
theorem IsPathRatio.eq_of_apply_eq (h : IsPathRatio σ R J C p q τ c)
    (h' : IsPathRatio σ R J C p q τ' c') {m n : ℕ}
    {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R (p 0) (q 0)) (hi : S.IsInvertible) (hτ : τ S = τ' S) :
    c = c' := by
  refine h.eq ?_
  obtain ⟨D, ς, hς, h0, -⟩ := h
  obtain ⟨D', ς', hς', h0', h1'⟩ := h'
  obtain ⟨k, -, hk⟩ := (hς.orients 0).exists_isMultiple (hς'.orients 0) (hς.isOperatorClass 0)
  obtain rfl : k = 1 := by
    have h1 := hk S hS hi
    have h2 := (hς.orients 0).mul_self hS hi
    rw [h0' S hS hi, ← hτ, ← h0 S hS hi] at h1
    linear_combination -ς 0 S * h1 - (k - 1) * h2
  exact ⟨D', ς', hς', fun m n S hS i => by rw [hk S hS i, h0 S hS i, one_mul], h1'⟩

end Carried

section Exchange

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

variable (H H') in
/-- The exchange of the two components. -/
def swapCopies : WithLp 2 (H × H') ≃L[ℝ] WithLp 2 (H' × H) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ H H').toContinuousLinearEquiv

private theorem lpProd_swapCopies (f : SquarePaths (WithLp 2 (H × H'))) :
    lpProd H' H volume (pathEquiv (swapCopies H H') f) = (lpProd H H' volume f).swap :=
  Prod.ext (compLpL_compLpL _ _ f) (compLpL_compLpL _ _ f)

/-- **Direct sums of operators** whose summands are exchanged. -/
theorem operatorEquiv_swapCopies (R : PathOperator H) (R' : PathOperator H') :
    operatorEquiv (swapCopies H H') (greenSum R R') = greenSum R' R := by
  refine ContinuousLinearMap.ext fun f => (lpProd H' H volume).injective ?_
  obtain ⟨f, rfl⟩ := (pathEquiv (swapCopies H H')).surjective f
  rw [operatorEquiv_apply_pathEquiv, lpProd_swapCopies, lpProd_greenSum, lpProd_greenSum,
    lpProd_swapCopies]
  rfl

/-- Operators on pairs whose components are exchanged. -/
theorem arrowCongr_swapCopies_blockTerm (A : H →L[ℝ] H) (B : H' →L[ℝ] H) (C : H →L[ℝ] H')
    (D : H' →L[ℝ] H') :
    (swapCopies H H').arrowCongr (swapCopies H H') (blockTerm A B C D) = blockTerm D C B A :=
  ContinuousLinearMap.ext fun p => ofLp_injective 2
    (Prod.ext (add_comm (C p.snd) (D p.fst)) (add_comm (A p.snd) (B p.fst)))

/-- **The complex structure which exchanges two copies** turns around if they change places. -/
theorem arrowCongr_swapCopies_exchange [CompleteSpace H] [CompleteSpace H'] (K : H →L[ℝ] H)
    (K' : H' →L[ℝ] H') (A : H →L[ℝ] H') : (swapCopies H H').arrowCongr (swapCopies H H')
      (exchange K K' A) = -exchange (-K') (-K) (adjoint A) := by
  rw [exchange, arrowCongr_swapCopies_blockTerm, exchange, ContinuousLinearMap.adjoint_adjoint]
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
  · change K' p.fst + A p.snd = -(-K' p.fst + -A p.snd)
    abel
  · change -adjoint A p.fst + K p.snd = -(adjoint A p.fst + -K p.snd)
    abel

private theorem arrowCongr_conjugateTerm (A : H ≃L[ℝ] H') (J C β : H →L[ℝ] H) :
    A.arrowCongr A (conjugateTerm J C β) =
      conjugateTerm (A.arrowCongr A J) (A.arrowCongr A C) (A.arrowCongr A β) :=
  ContinuousLinearMap.ext fun x => by simp [conjugateTerm]

variable {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {J' C' : WithLp 2 (H' × H) →L[ℝ] WithLp 2 (H' × H)}

private theorem arrowCongr_swapCopies_besidePath
    (hJ : (swapCopies H H').arrowCongr (swapCopies H H') J = -J')
    (hC : (swapCopies H H').arrowCongr (swapCopies H H') C = -C') (p : unitInterval → H →L[ℝ] H)
    (q : unitInterval → H' →L[ℝ] H') (z : unitInterval) :
    (swapCopies H H').arrowCongr (swapCopies H H') (besidePath J C p q z) =
      besidePath J' C' q p z := by
  have h1 (β : H →L[ℝ] H) (β' : H' →L[ℝ] H') :
      (swapCopies H H').arrowCongr (swapCopies H H') (termSum β β') = termSum β' β := rfl
  simp only [besidePath, linearTerm, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub,
    arrowCongr_conjugateTerm, hJ, hC, conjugateTerm_neg, h1]

section Borders

variable [CompleteSpace H] [CompleteSpace H'] {k l m n : ℕ}
  {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
  {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}

omit [CompleteSpace H] [CompleteSpace H'] in
private theorem carried_greenTogether : carried (pathEquiv (swapCopies H H')).symm
    (pathEquiv (swapCopies H H')).symm (greenTogether T S) =
      carried (lpProd H H' volume).symm (lpProd H H' volume).symm (swapped S T) := by
  have h1 (f : SquarePaths H' × SquarePaths H) : (pathEquiv (swapCopies H H')).symm
      ((lpProd H' H volume).symm f) = (lpProd H H' volume).symm f.swap := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ContinuousLinearEquiv.symm_apply_eq,
      lpProd_swapCopies, ContinuousLinearEquiv.apply_symm_apply, Prod.swap_swap]
  refine ContinuousLinearMap.ext fun f => Prod.ext ((h1 _).trans ?_) ?_
  · exact congrArg (fun u => (lpProd H H' volume).symm (together T S (u, f.2)).1.swap)
      (lpProd_swapCopies f.1)
  · exact congrArg (fun u => (together T S (u, f.2)).2) (lpProd_swapCopies f.1)

/-- The signs of direct sums whose summands change places. -/
private theorem carried_apply_greenTogether {𝒟 : Set (PathOperator (WithLp 2 (H × H')))}
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (h : Orients 𝒟 τ) (hS : corner (greenTogether S T) ∈ 𝒟) (iS : S.IsInvertible)
    (iT : T.IsInvertible) : τ.carried (pathEquiv (swapCopies H H')) (pathEquiv (swapCopies H H'))
      (greenTogether T S) = (-1) ^ (k * m + l * n) * τ (greenTogether S T) := by
  have i₁ := isInvertible_together iS iT
  have i₂ := isInvertible_swapped iS iT
  have h1 := (corner_swapped (S₁ := S) (S₂ := T)).trans corner_together.symm
  have h2 := sub_self (corner (E := SquarePaths H × SquarePaths H')
    (F := SquarePaths H × SquarePaths H') (together S T)) ▸ zero_mem (approximable _ _)
  have h3 := sign_comp_prodMap (E := SquarePaths H × SquarePaths H')
    (F := SquarePaths H × SquarePaths H') i₁ i₂ (h1 ▸ h2) ⟨lpProd H H' volume, rfl⟩
      ⟨(lpProd H H' volume).symm, rfl⟩
  refine (congrArg τ.toFun carried_greenTogether).trans ((h.eq_mul_sign hS
    (by rwa [corner_carried, h1, ← corner_carried]) (isInvertible_carried i₁)
      (isInvertible_carried i₂)).trans ((congrArg (τ (greenTogether S T) * ·) h3).trans ?_))
  rw [sign_comm i₁ i₂ (h1 ▸ h2), sign_swapped_together iS iT, mul_comm]

/-- **Two copies which change places.**  If the complex structure becomes the opposite one, the
ratio of coherent signs and complex ones changes by the sign `(-1) ^ d`, where `2 * d` is the index.
-/
theorem IsPathRatio.eq_of_swap {σ : ℝ} {R : PathOperator H} {R' : PathOperator H'}
    {p q : unitInterval → H →L[ℝ] H} {p' q' : unitInterval → H' →L[ℝ] H'}
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    {τ' : BorderFunction (SquarePaths (WithLp 2 (H' × H))) (SquarePaths (WithLp 2 (H' × H)))}
    {c c' : ℤ}
    (h : IsPathRatio σ (greenSum R R') J C (besidePath J C p p') (besidePath J C q q') τ c)
    (h' : IsPathRatio σ (greenSum R' R) J' C' (besidePath J' C' p' p) (besidePath J' C' q' q) τ' c')
    (hJ : IsComplexFor (greenSum R R') J C)
    (hJ' : (swapCopies H H').arrowCongr (swapCopies H H') J = -J')
    (hC' : (swapCopies H H').arrowCongr (swapCopies H H') C = -C')
    (hS : corner S ∈ greenHull σ R (p 0) (q 0)) (hT : corner T ∈ greenHull σ R' (p' 0) (q' 0))
    (iS : S.IsInvertible) (iT : T.IsInvertible) {d : ℤ} (hd : (l + n : ℤ) - (k + m) = 2 * d)
    (hτ : (-1) ^ (k * m + l * n) * τ (greenTogether S T) = τ' (greenTogether T S)) :
    d.negOnePow * c = c' := by
  have h1 (p : unitInterval → H →L[ℝ] H) (p' : unitInterval → H' →L[ℝ] H') :
      conjugateTerm J C (besidePath J C p p' 1) = besidePath J C p p' 1 := by
    rw [besidePath_one]
    exact hJ.conjugateTerm_linearTerm _
  have h2 : corner (greenTogether S T) ∈ greenHull σ (greenSum R R') (besidePath J C p p' 0)
      (besidePath J C q q' 0) := by
    rw [besidePath_zero, besidePath_zero]
    exact corner_greenTogether_mem hS hT
  obtain ⟨D, ς, hς, h0, -⟩ := id h
  have hτ₀ := (hς.orients 0).of_isMultiple (τ := τ)
    (fun _ _ S hS i => by rw [h0 S hS i, one_mul, one_mul]) (one_mul 1)
  have h3 := (hς.isOperatorClass 0).isFredholm_index h2
    (isInvertible_carried (isInvertible_together iS iT)) h2
  have h4 := (h.neg_of_index hJ (h1 p p') (h1 q q') h2 (h3.2.trans (by push_cast; exact hd))).congr
    (swapCopies H H') hJ.neg ((conjugateTerm_neg _ _ _).trans (h1 p p'))
      ((conjugateTerm_neg _ _ _).trans (h1 q q'))
  rw [operatorEquiv_swapCopies, map_neg, map_neg, hJ', hC', neg_neg, neg_neg] at h4
  simp only [arrowCongr_swapCopies_besidePath hJ' hC'] at h4
  refine h4.eq_of_apply_eq h' (S := greenTogether T S) ?_
    (isInvertible_carried (isInvertible_together iT iS))
    ((carried_apply_greenTogether hτ₀ h2 iS iT).trans hτ)
  rw [besidePath_zero, besidePath_zero]
  exact corner_greenTogether_mem hT hS

end Borders

end Exchange

end FurtherProofs.InstantonKnot
