/-
Turns of one summand of operators beside partners.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandParts
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedRatios

/-!
# Turned summands beside partners

The limits of the second summand are turned, as gauge transformations do it.  If the signs of this
summand are those of complex linear operators between some limits, then the numbers which belong to
the limits beside a partner do not change.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.exists_complexLinear`: complex linear operators
  among almost complex ones.
* `FurtherProofs.InstantonKnot.IsGreenLine.eq_of_turned_pairs`: **the numbers of limits beside
  partners do not change if one summand turns.**
-/

open ContinuousLinearMap MeasureTheory WithLp
open FurtherProofs.PropertyP
open private exists_padded_eq from Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTogether

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

/-- **Complex linear operators** among almost complex ones. -/
theorem IsOperatorClass.exists_complexLinear (h : IsOperatorClass 𝒟) (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (h𝒟 : ∀ T ∈ 𝒟, IsAlmostComplex J J' T) :
    ∃ (m n : ℕ) (P : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)), Even m ∧ Even n ∧
      corner P ∈ hull 𝒟 ∧ P.IsInvertible ∧
        P ∘L J.prodMap (pairI m) = J'.prodMap (pairI n) ∘L P := by
  obtain ⟨p, q, S, hS, hSi, hp⟩ : ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S ∈ 𝒟 ∧ S.IsInvertible ∧ Even p := by
    obtain ⟨p, q, S, hS, hSi⟩ := h.exists_isInvertible
    rcases Nat.even_or_odd p with hp | hp
    · exact ⟨p, q, S, hS, hSi, hp⟩
    · obtain ⟨S', hSi', -, hS'⟩ := exists_padded_eq hSi
      exact ⟨p + 1, q + 1, S', hS' ▸ hS, hSi', hp.add_one⟩
  have hq : Even q := by
    have h1 := hasParity_of_isAlmostComplex hJ hJ' h𝒟 hS hSi
    exact (Nat.even_add.1 (ZMod.natCast_eq_zero_iff_even.1 h1)).1 hp
  have h1 : IsAlmostComplex (J.prodMap (pairI p)) (J'.prodMap (pairI q)) S := by
    refine mem_approximable_prod (mem_approximable_coprod ?_
      (mem_approximable_of_finiteDimensional _ (.inl inferInstance)))
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
    have h1 : corner S ∘L J - J' ∘L corner S ∈ approximable E F := h𝒟 _ hS
    convert h1 using 1
    refine ContinuousLinearMap.ext fun x => ?_
    exact congrArg (fun a => (S (J x, a)).1 - J' (S (x, 0)).1) (map_zero (pairI p))
  have h2 : J.prodMap (pairI p) ∘L J.prodMap (pairI p) = -.id ℝ (E × (Fin p → ℝ)) :=
    ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun hJ x.1)
      (DFunLike.congr_fun (pairI_comp_pairI hp) x.2)
  have h3 : J'.prodMap (pairI q) ∘L J'.prodMap (pairI q) = -.id ℝ (F × (Fin q → ℝ)) :=
    ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun hJ' x.1)
      (DFunLike.congr_fun (pairI_comp_pairI hq) x.2)
  obtain ⟨P, hP, hSP⟩ := h1.exists_isComplexIso h2 h3 hSi
  refine ⟨p, q, P, hp, hq, ⟨corner S, hS, ?_⟩, hP.isInvertible, hP.comm⟩
  have h4 : corner P - corner S =
      -(.fst ℝ F (Fin q → ℝ) ∘L (S - P) ∘L .inl ℝ E (Fin p → ℝ)) :=
    ContinuousLinearMap.ext fun x => (neg_sub (S (x, 0)).1 (P (x, 0)).1).symm
  rw [h4]
  exact neg_mem (comp_mem_approximable _ (mem_approximable_comp hSP _))

end Complex

section Terms

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup K']
  [InnerProductSpace ℝ K']

private theorem id_comp_eq_zero_add (β : K →L[ℝ] K) : .id ℝ K ∘L β = 0 + β ∘L .id ℝ K :=
  (zero_add β).symm

private theorem lpInr_comp_comp (v : K' →L[ℝ] K') :
    lpInr K K' ∘L v ∘L sndL 2 ℝ K K' = termSum 0 v := rfl

/-- Static operators on direct sums. -/
private theorem greenOperator_greenSum (R : PathOperator K) (R' : PathOperator K') (β : K →L[ℝ] K)
    (β' : K' →L[ℝ] K') : greenOperator (greenSum R R') (.const ℝ (termSum β β')) =
      greenSum (greenOperator R (.const ℝ β)) (greenOperator R' (.const ℝ β')) :=
  ContinuousLinearMap.ext fun f => (lpProd K K' volume).injective
    ((lpProd_greenOperator (fun _ => rfl) f).trans (lpProd_greenSum f).symm)

/-- The identity keeps all signs. -/
private theorem keepsGreenSigns_id (σ : ℝ) (R : PathOperator K) (β₀ β₁ : K →L[ℝ] K)
    (τ : BorderFunction (SquarePaths K) (SquarePaths K)) :
    KeepsGreenSigns σ R (.id ℝ K) 0 β₀ β₁ τ τ := fun {p q S S'} _ _ h => by
  have h1 := (isTurn_id R).comp_eq_turnedOperator_comp S
  rw [turnedOperator_id, h] at h1
  refine congrArg (fun S => τ S) (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨f, hf⟩ := (isTurn_id R).isInvertible_turnUnknowns.surjective x.1
  exact (Prod.ext hf rfl : (_, x.2) = x) ▸ DFunLike.congr_fun h1 (f, x.2)

end Terms

section Beside

variable {H H' H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R : PathOperator H} {R' : PathOperator H'}
  {R₂ : PathOperator H₂} {ι : H₂ →L[ℝ] H} {π : H →L[ℝ] H₂} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*}
  {β : 𝓛 → H →L[ℝ] H} {q : 𝓜 → unitInterval → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {x x' y y' : 𝓛} {i : 𝓜} {g v I C₂ b b' : H₂ →L[ℝ] H₂} {p p' : unitInterval → H →L[ℝ] H}

/-- The ratio of a limit and its image if a part turns beside a partner. -/
private theorem IsPathRatio.eq_one_of_turned_beside (hτ₀ : IsGreenLine hσ R β τ₀)
    (hτ' : IsGreenLine hσ R' (fun i => q i 0) τ')
    (hτ : IsGreenLine hσ (greenSum R R') (fun s : 𝓛 × 𝓜 => termSum (β s.1) (q s.2 0)) τ)
    (hs : AreSumsOfSigns R R' σ (fun s : 𝓛 × 𝓜 => β s.1) (fun s => q s.2 0)
      (fun s t => τ₀ s.1 t.1) (fun s t => τ' s.2 t.2) τ) (hR₂ : IsGreen R₂)
    (hR : Function.Injective (greenSum R R')) (hRd : DenseRange (greenSum R R'))
    (hJ : IsComplexFor (greenSum R R') J C) (hp : IsGreenPart R R₂ ι π)
    (hg : IsTurn R₂ (.const ℝ g) (.const ℝ v)) (hI : IsComplexFor R₂ I C₂) (hIg : I ∘L g = g ∘L I)
    (hι : J ∘L (lpInl H H' ∘L ι) ∘L (g - .id ℝ H₂) = (lpInl H H' ∘L ι) ∘L I ∘L (g - .id ℝ H₂))
    (hπ : (g - .id ℝ H₂) ∘L (π ∘L fstL 2 ℝ H H') ∘L J =
      (g - .id ℝ H₂) ∘L I ∘L π ∘L fstL 2 ℝ H H')
    (hpq : ArePartnerPaths R R' J C p (q i)) (hpx : p 0 = β x) (hpx' : p' 0 = β x')
    (hpp' : ∀ z, partMap ι π g ∘L p z = ι ∘L v ∘L π + p' z ∘L partMap ι π g)
    (hy : partMap ι π g ∘L β y = ι ∘L v ∘L π + β y' ∘L partMap ι π g)
    (hyι : β y ∘L ι = ι ∘L b) (hyπ : π ∘L β y = b ∘L π) (hb : conjugateTerm I C₂ b = b)
    (hb' : g ∘L b = v + b' ∘L g)
    (hxy : KeepsGreenSigns σ R (partMap ι π g) (ι ∘L v ∘L π) (β x) (β y) (τ₀ x y) (τ₀ x' y'))
    {m n : ℕ} (hm : Even m) (hn : Even n)
    {P : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    (hP : corner P ∈ greenHull σ R₂ b b') (hPi : P.IsInvertible)
    (hPI : P ∘L (onUnknowns R₂ I C₂).prodMap (pairI m) =
      (I.compLpL 2 volume).prodMap (pairI n) ∘L P)
    (hP1 : τ₀ y y' (insertPart ι π (greenOperator R (.const ℝ (β y)))
      (greenOperator R₂ (.const ℝ b)) P) = 1) {c : ℤ}
    (hc : IsPathRatio σ (greenSum R R') J C (besidePath J C p (q i)) (besidePath J C p' (q i))
      (τ (x, i) (x', i)) c) : c = 1 := by
  have hp' : IsGreenPart (greenSum R R') R₂ (lpInl H H' ∘L ι) (π ∘L fstL 2 ℝ H H') :=
    isGreenPart_lpInl.trans hp
  have hm' : partMap (lpInl H H' ∘L ι) (π ∘L fstL 2 ℝ H H') g =
      termSum (partMap ι π g) (.id ℝ H') := by rw [partMap_comp, partMap_lpInl]
  have hv : (lpInl H H' ∘L ι) ∘L v ∘L (π ∘L fstL 2 ℝ H H') = termSum (ι ∘L v ∘L π) 0 := rfl
  have hgJ : J ∘L partMap (lpInl H H' ∘L ι) (π ∘L fstL 2 ℝ H H') g =
      partMap (lpInl H H' ∘L ι) (π ∘L fstL 2 ℝ H H') g ∘L J := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 := DFunLike.congr_fun hι (π (fstL 2 ℝ H H' x))
    have h2 := congrArg (lpInl H H' ∘L ι) (DFunLike.congr_fun hπ x)
    have h3 := DFunLike.congr_fun hIg (π (fstL 2 ℝ H H' x))
    change J (x + (lpInl H H' ∘L ι) ((g - .id ℝ H₂) (π (fstL 2 ℝ H H' x)))) =
      J x + (lpInl H H' ∘L ι) ((g - .id ℝ H₂) (π (fstL 2 ℝ H H' (J x))))
    rw [map_add]
    refine congrArg (J x + ·) (h1.trans (Eq.trans ?_ h2.symm))
    refine congrArg (lpInl H H' ∘L ι) ?_
    change I (g _ - _) = g (I _) - I _
    rw [map_sub]
    exact congrArg (· - _) h3
  have hc' := hJ.comp_add_eq hR hRd (hp'.isTurn_partMap hg) hgJ
  refine hτ.eq_one_of_isPathRatio_turned hR₂ hR hRd hp' hg hJ hI hIg hι hπ
    (p := besidePath J C p (q i)) (p' := besidePath J C p' (q i)) (x := (x, i)) (x' := (x', i))
    (y := (y, i)) (y' := (y', i)) (b := b) (b' := b')
    (continuous_besidePath hpq.continuous_fst hpq.continuous_snd) ?_ ?_ (hpq.isInvertible hJ) ?_
    (fun z => comp_linearTerm hJ.comp_self hgJ hc' ?_ _) ?_ ?_ ?_ hb hb' ?_ hm hn hP hPi hPI ?_ hc
  · rw [besidePath_zero, hpx]
  · rw [besidePath_zero, hpx']
  · rw [besidePath_one]
    exact hJ.conjugateTerm_linearTerm _
  · rw [hm', hv]
    exact termSum_comp_termSum (hpp' _) (id_comp_eq_zero_add _)
  · rw [hm', hv]
    exact termSum_comp_termSum hy (id_comp_eq_zero_add _)
  · exact ContinuousLinearMap.ext fun a => ofLp_injective 2
      (Prod.ext (DFunLike.congr_fun hyι a) (map_zero (q i 0)))
  · exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun hyπ (fstL 2 ℝ H H' a)
  · rw [hm', hv]
    intro _ _ _ _ hT hTi hTT'
    refine hs.eq_of_turned hτ (hτ₀.comp Prod.fst) (hτ'.comp Prod.snd) (hp.isTurn_partMap hg)
      (isTurn_id R') (x := (x, i)) (x' := (x', i)) (y := (y, i)) (y' := (y', i)) ?_ hy
      (id_comp_eq_zero_add _) (id_comp_eq_zero_add _) ?_ hxy (keepsGreenSigns_id _ _ _ _ _)
      hT hTi hTT'
    · have h1 := hpp' 0
      rwa [hpx, hpx'] at h1
    · obtain ⟨-, d, -, hd, -⟩ := hs
      have h1 := hd (x, i) (x, i)
      rwa [CharTwo.add_self_eq_zero] at h1
  · obtain ⟨e, d, he, -, h1⟩ := hs
    have h2 := hp.corner_insertPart_mem hg hy hyι hyπ hb' hP
    have h3 := hp.isInvertible_insertPart hyι hyπ (hτ₀.isInvertible y) hPi
    have h4 : e (y, i) (y', i) = 0 := by
      rw [← he (y, i) (y', i) h2 h3, ZMod.natCast_eq_zero_iff_even]
      exact hm.add hn
    rw [greenOperator_greenSum, insertPart_comp _ _ _ _ _ (greenOperator R (.const ℝ (β y))),
      ← greenTogether_withoutBorder_right]
    refine (h1 (s := (y, i)) (t := (y', i)) h2 ?_ h3 ?_).trans ?_
    · exact subset_hull _ (const_mem_greenOperators σ R' _)
    · exact isInvertible_withoutBorder (hτ'.isInvertible i)
    · rw [h4, mul_zero, ZMod.val_zero, pow_zero, one_mul, hP1, hτ'.apply_const i]
      simp

end Beside

section Second

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))} {x x' y y' : 𝓛} {g v I C₂ : H₂ →L[ℝ] H₂}

/-- **The index of operators from a limit to its image is even**, since this is so for complex
linear limits. -/
theorem IsGreenLine.hasParity_of_turned (h : IsGreenLine hσ R₂ β₂ υ)
    (hg : IsTurn R₂ (.const ℝ g) (.const ℝ v)) (hI : IsComplexFor R₂ I C₂)
    (hx : g ∘L β₂ x = v + β₂ x' ∘L g) (hy : g ∘L β₂ y = v + β₂ y' ∘L g)
    (hyI : conjugateTerm I C₂ (β₂ y) = β₂ y) (hyI' : conjugateTerm I C₂ (β₂ y') = β₂ y') :
    HasParity (greenHull σ R₂ (β₂ x) (β₂ x')) 0 := by
  have hp := hasParity_of_isAlmostComplex (ContinuousLinearMap.ext hI.onUnknowns_onUnknowns :
      onUnknowns R₂ I C₂ ∘L onUnknowns R₂ I C₂ = -.id ℝ (SquarePaths H₂))
    (ContinuousLinearMap.ext hI.apply_apply :
      I.compLpL 2 volume ∘L I.compLpL 2 volume = -.id ℝ (SquarePaths H₂))
    fun T hT => hI.isAlmostComplex (h.isSignedLine.isOperatorClass y y') hyI hyI' hT
  obtain ⟨d, hd⟩ := h.exists_degree
  obtain ⟨p, q, S, hS, hSi⟩ := (h.isSignedLine.isOperatorClass x y).exists_isInvertible
  have h1 := hd x y hS hSi
  have h2 := hd x' y' (hg.corner_turnedOperator_mem hx hy hS) (hg.isInvertible_turnedOperator hSi)
  have h3 : d y + d y' = 0 := (hd y y').unique hp (h.isSignedLine.isOperatorClass y y')
  have h4 : d x + d x' = 0 := by
    have h5 : d x + d y = d x' + d y' := h1.symm.trans h2
    have h6 : (2 : ZMod 2) = 0 := rfl
    linear_combination h5 + h3 + (d x' - d y) * h6
  rw [← h4]
  exact hd x x'

variable (h : AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ υ τ) (h₁ : IsGreenLine hσ R₁ β₁ σ₁)

include h h₁

/-- Turns of the second summand keep the signs of direct sums. -/
private theorem AreSumsOfSigns.keepsGreenSigns_second (h₂ : IsGreenLine hσ R₂ β₂ υ)
    (hτ : IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ)
    (hg : IsTurn R₂ (.const ℝ g) (.const ℝ v)) (hx₁ : β₁ x' = β₁ x)
    (hx : g ∘L β₂ x = v + β₂ x' ∘L g) (hy₁ : β₁ y' = β₁ y) (hy : g ∘L β₂ y = v + β₂ y' ∘L g)
    (hp : HasParity (greenHull σ R₂ (β₂ x) (β₂ x')) 0) (hσ₁ : σ₁ x' y' = σ₁ x y)
    (hxy : KeepsGreenSigns σ R₂ g v (β₂ x) (β₂ y) (υ x y) (υ x' y')) :
    KeepsGreenSigns σ (greenSum R₁ R₂) (partMap (lpInr H₁ H₂) (sndL 2 ℝ H₁ H₂) g)
      (lpInr H₁ H₂ ∘L v ∘L sndL 2 ℝ H₁ H₂) (termSum (β₁ x) (β₂ x)) (termSum (β₁ y) (β₂ y)) (τ x y)
      (τ x' y') := by
  rw [partMap_lpInr, lpInr_comp_comp]
  intro p q S S' hS hSi hSS'
  refine h.eq_of_turned hτ h₁ h₂ (isTurn_id R₁) hg ?_ ?_ hx hy hp ?_ hxy hS hSi hSS'
  · rw [hx₁]
    exact id_comp_eq_zero_add _
  · rw [hy₁]
    exact id_comp_eq_zero_add _
  · rw [hσ₁]
    exact keepsGreenSigns_id _ _ _ _ _

omit [CompleteSpace H₂] in
/-- The sign of an operator on the second summand. -/
private theorem AreSumsOfSigns.apply_insertPart (hy₁ : β₁ y' = β₁ y) (hσ₁ : σ₁ y y' = σ₁ y y)
    {m n : ℕ} {P : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    (hP : corner P ∈ greenHull σ R₂ (β₂ y) (β₂ y')) (hPi : P.IsInvertible) (hυ : υ y y' P = 1) :
    τ y y' (insertPart (lpInr H₁ H₂) (sndL 2 ℝ H₁ H₂)
      (greenOperator (greenSum R₁ R₂) (.const ℝ (termSum (β₁ y) (β₂ y))))
        (greenOperator R₂ (.const ℝ (β₂ y))) P) = 1 := by
  obtain ⟨e, d, he, -, h2⟩ := h
  have h3 : corner (withoutBorder (greenOperator R₁ (.const ℝ (β₁ y)))) ∈
      greenHull σ R₁ (β₁ y) (β₁ y') := by
    rw [hy₁]
    exact subset_hull _ (const_mem_greenOperators σ R₁ _)
  have h4 := isInvertible_withoutBorder (h₁.isInvertible y)
  have h5 : e y y' = 0 := (he y y' h3 h4).symm
  rw [greenOperator_greenSum, ← BorderFunction.greenTogether_withoutBorder_left, h2 h3 hP h4 hPi,
    h5, hσ₁, h₁.apply_const y, hυ]
  simp

end Second

section Pairs

variable {H₁ H₂ H' : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
  {R' : PathOperator H'} {σ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {p : 𝓛 → unitInterval → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)}
  {q : 𝓜 → unitInterval → H' →L[ℝ] H'}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))
    (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {x x' y y' : 𝓛} {i : 𝓜} {g v I C₂ : H₂ →L[ℝ] H₂}

/-- **The numbers of limits beside partners do not change if one summand turns**, provided that the
signs of this summand are complex for some limits `y` and `y'`. -/
theorem IsGreenLine.eq_of_turned_pairs (hυ : IsGreenLine hσ R₂ β₂ υ)
    (h₁ : IsGreenLine hσ R₁ β₁ σ₁)
    (hτ₀ : IsGreenLine hσ (greenSum R₁ R₂) (fun s => termSum (β₁ s) (β₂ s)) τ₀)
    (hτ' : IsGreenLine hσ R' (fun i => q i 0) τ')
    (hτ : IsGreenLine hσ (greenSum (greenSum R₁ R₂) R')
      (fun s : 𝓛 × 𝓜 => termSum (termSum (β₁ s.1) (β₂ s.1)) (q s.2 0)) τ)
    (h0 : AreSumsOfSigns R₁ R₂ σ β₁ β₂ σ₁ υ τ₀)
    (hs : AreSumsOfSigns (greenSum R₁ R₂) R' σ
      (fun s : 𝓛 × 𝓜 => termSum (β₁ s.1) (β₂ s.1)) (fun s => q s.2 0)
      (fun s t => τ₀ s.1 t.1) (fun s t => τ' s.2 t.2) τ)
    (hR : Function.Injective (greenSum (greenSum R₁ R₂) R'))
    (hRd : DenseRange (greenSum (greenSum R₁ R₂) R'))
    (hJ : IsComplexFor (greenSum (greenSum R₁ R₂) R') J C)
    (hg : IsTurn R₂ (.const ℝ g) (.const ℝ v)) (hI : IsComplexFor R₂ I C₂)
    (hIg : I ∘L g = g ∘L I)
    (hι : J ∘L (lpInl (WithLp 2 (H₁ × H₂)) H' ∘L lpInr H₁ H₂) ∘L (g - .id ℝ H₂) =
      (lpInl (WithLp 2 (H₁ × H₂)) H' ∘L lpInr H₁ H₂) ∘L I ∘L (g - .id ℝ H₂))
    (hπ : (g - .id ℝ H₂) ∘L (sndL 2 ℝ H₁ H₂ ∘L fstL 2 ℝ _ H') ∘L J =
      (g - .id ℝ H₂) ∘L I ∘L sndL 2 ℝ H₁ H₂ ∘L fstL 2 ℝ _ H')
    (hp : ∀ s, p s 0 = termSum (β₁ s) (β₂ s))
    (hx₁ : β₁ x' = β₁ x) (hx : g ∘L β₂ x = v + β₂ x' ∘L g)
    (hpx : ∀ z, termSum (.id ℝ H₁) g ∘L p x z = termSum 0 v + p x' z ∘L termSum (.id ℝ H₁) g)
    (hy₁ : β₁ y' = β₁ y) (hy : g ∘L β₂ y = v + β₂ y' ∘L g)
    (hyI : conjugateTerm I C₂ (β₂ y) = β₂ y) (hyI' : conjugateTerm I C₂ (β₂ y') = β₂ y')
    (hyυ : IsMultiple 1 (greenHull σ R₂ (β₂ y) (β₂ y'))
      (complexSigns (onUnknowns R₂ I C₂) (I.compLpL 2 volume)) (υ y y'))
    (hσxy : σ₁ x' y' = σ₁ x y) (hσy : σ₁ y y' = σ₁ y y)
    (hxy : KeepsGreenSigns σ R₂ g v (β₂ x) (β₂ y) (υ x y) (υ x' y'))
    (hxi : ArePartnerPaths (greenSum R₁ R₂) R' J C (p x) (q i))
    (hxi' : ArePartnerPaths (greenSum R₁ R₂) R' J C (p x') (q i)) {E : 𝓛 → 𝓜 → ℤ}
    (hE : ∀ s i, E s i * E s i = 1)
    (h : ∀ {s t i j}, ArePartnerPaths (greenSum R₁ R₂) R' J C (p s) (q i) →
      ArePartnerPaths (greenSum R₁ R₂) R' J C (p t) (q j) →
      IsPathRatio σ (greenSum (greenSum R₁ R₂) R') J C (besidePath J C (p s) (q i))
        (besidePath J C (p t) (q j)) (τ (s, i) (t, j)) (E s i * E t j)) : E x' i = E x i := by
  have hυc := hυ.isSignedLine.isOperatorClass y y'
  have hu : onUnknowns R₂ I C₂ ∘L onUnknowns R₂ I C₂ = -.id ℝ (SquarePaths H₂) :=
    ContinuousLinearMap.ext hI.onUnknowns_onUnknowns
  have hv : I.compLpL 2 volume ∘L I.compLpL 2 volume = -.id ℝ (SquarePaths H₂) :=
    ContinuousLinearMap.ext hI.apply_apply
  have ha (T) (hT : T ∈ greenHull σ R₂ (β₂ y) (β₂ y')) := hI.isAlmostComplex hυc hyI hyI' hT
  obtain ⟨k, l, P, hk, hl, hP, hPi, hPI⟩ := (hυ.isGreen.isOperatorClass hσ (hυ.isInvertible y)
    (hυ.isInvertible y')).exists_complexLinear hu hv fun T hT => ha T (subset_hull _ hT)
  have hp0 := hυ.hasParity_of_turned hg hI hx hy hyI hyI'
  have h1 := (h hxi hxi').eq_one_of_turned_beside hτ₀ hτ' hτ hs hυ.isGreen hR hRd hJ
    isGreenPart_lpInr hg hI hIg hι hπ hxi (hp x) (hp x') (fun z => ?_) ?_ (y := y) (y' := y')
    (b := β₂ y) (b' := β₂ y') ?_ rfl hyI hy
    (h0.keepsGreenSigns_second h₁ hυ hτ₀ hg hx₁ hx hy₁ hy hp0 hσxy hxy) hk hl hP hPi hPI
    (h0.apply_insertPart h₁ hy₁ hσy hP hPi ?_)
  · linear_combination E x i * h1 - E x' i * hE x i
  · rw [partMap_lpInr, lpInr_comp_comp]
    exact hpx z
  · rw [partMap_lpInr, lpInr_comp_comp]
    exact termSum_comp_termSum (by rw [hy₁]; exact id_comp_eq_zero_add _) hy
  · exact ContinuousLinearMap.ext fun a => ofLp_injective 2 (Prod.ext (map_zero (β₁ y)) rfl)
  · rw [hyυ P hP hPi, complexSigns_eq_one hu hv hk hl hPI hPi, one_mul]

end Pairs

end FurtherProofs.InstantonKnot
