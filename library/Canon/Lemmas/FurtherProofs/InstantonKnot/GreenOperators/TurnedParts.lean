/-
Signs of operators over a line between a limit and its image under a map of a part of the values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ComplexSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartRotations
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedLimits

/-!
# Signs of turned limits

Let an isomorphism of a part of the values carry a complex linear limit of operators over a line to
another one.  If it keeps the coherent signs between two limits, and if they are the complex ones
for one of these limits and its image, then this is so for the other limit, too.  For we may turn a
copy of the part in its place.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.isMultiple_complexSigns_of_turned`
-/

open ContinuousLinearMap MeasureTheory Set WithLp
open scoped BoundedContinuousFunction
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The opposite further unknowns and equations. -/
private theorem exists_opposite {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {m n : ℕ}
    {P : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hi : P.IsInvertible)
    (hP : P ∘L J.prodMap (pairI m) = J'.prodMap (pairI n) ∘L P) :
    ∃ P' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ), corner P' = corner P ∧ P'.IsInvertible ∧
      P' ∘L J.prodMap (pairI m) = J'.prodMap (pairI n) ∘L P' ∧
        ∀ x a, P' (x, a) = ((P (x, -a)).1, -(P (x, -a)).2) := by
  refine ⟨((ContinuousLinearEquiv.refl ℝ F).prodCongr (.neg ℝ)).toContinuousLinearMap ∘L P ∘L
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr (.neg ℝ)).toContinuousLinearMap, ?_,
      .comp ⟨_, rfl⟩ (hi.comp ⟨_, rfl⟩), ContinuousLinearMap.ext fun ⟨x, a⟩ => ?_, fun _ _ => rfl⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    change (P (x, -0)).1 = (P (x, 0)).1
    rw [neg_zero]
  · have h1 (x : E) (a : Fin m → ℝ) : P (J x, pairI m a) =
        (J' (P (x, a)).1, pairI n (P (x, a)).2) := DFunLike.congr_fun hP (x, a)
    change ((P (J x, -pairI m a)).1, -(P (J x, -pairI m a)).2) =
      (J' (P (x, -a)).1, pairI n (-(P (x, -a)).2))
    rw [← map_neg, h1, map_neg]

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R : PathOperator H} {R₂ : PathOperator H₂} {ι : H₂ →L[ℝ] H}
  {π : H →L[ℝ] H₂} {u v : H₂ →L[ℝ] H₂} {J C : H →L[ℝ] H} {I C₂ : H₂ →L[ℝ] H₂}

private theorem isInvertible_greenTogether {p q p' q' : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    {T : SquarePaths H₂ × (Fin p' → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q' → ℝ)}
    (hS : S.IsInvertible) (hT : T.IsInvertible) : (greenTogether S T).IsInvertible :=
  isInvertible_carried (isInvertible_together hS hT)

private theorem isTurn_id (R : PathOperator H) : IsTurn R (.const ℝ (.id ℝ H)) (.const ℝ 0) :=
  isTurn_const_iff.2 ⟨.id, .id ℝ H, 0, rfl, rfl, by simp, .id⟩

/-- Complex linear turns carry complex linear terms to complex linear terms. -/
private theorem conjugateTerm_of_comp_eq {G G' K L c : H →L[ℝ] H} (hJ : J ∘L J = -.id ℝ H)
    (hG : G ∘L G' = .id ℝ H) (hGJ : J ∘L G = G ∘L J) (hc : J ∘L c + C ∘L G = G ∘L C + c ∘L J)
    (h : G ∘L K = c + L ∘L G) (hK : conjugateTerm J C K = K) : conjugateTerm J C L = L := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun hJ x
  have h2 (x : H) : J (G x) = G (J x) := DFunLike.congr_fun hGJ x
  have h3 (x : H) : J (c x) + C (G x) = G (C x) + c (J x) := DFunLike.congr_fun hc x
  have h4 (x : H) : G (K x) = c x + L (G x) := DFunLike.congr_fun h x
  have h5 (x : H) : -(J (K (J x)) + J (C x)) = K x := DFunLike.congr_fun hK x
  refine ContinuousLinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, G x = y := ⟨G' y, DFunLike.congr_fun hG y⟩
  change -(J (L (J (G x))) + J (C (G x))) = L (G x)
  have h6 : C (G x) = G (C x) + c (J x) - J (c x) := eq_sub_of_add_eq' (h3 x)
  have h7 : L (G (J x)) = G (K (J x)) - c (J x) := eq_sub_of_add_eq' (h4 (J x)).symm
  have h8 : L (G x) = G (K x) - c x := eq_sub_of_add_eq' (h4 x).symm
  rw [h2, h7, h6, h8, ← h5 x]
  simp only [map_sub, map_add, map_neg, h1, h2]
  abel

/-- The Green operator of a part of the values beside the whole one is injective and has dense
range. -/
private theorem IsGreenPart.injective_and_denseRange (hp : IsGreenPart R R₂ ι π)
    (hR : Function.Injective R) (hRd : DenseRange R) :
    Function.Injective (greenSum R R₂) ∧ DenseRange (greenSum R R₂) := by
  have h1 : Function.Injective R₂ := fun f f' h => by
    have h2 := congrArg (ι.compLpL 2 volume) h
    rw [← hp.comp_inclusion, ← hp.comp_inclusion] at h2
    rw [← hp.compLpL_compLpL f, hR h2, hp.compLpL_compLpL]
  have h2 : DenseRange R₂ := by
    have h3 : Function.Surjective (π.compLpL 2 (volume : Measure ℝ)) :=
      fun f => ⟨_, hp.compLpL_compLpL f⟩
    refine (h3.denseRange.comp hRd (π.compLpL 2 volume).continuous).mono ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (hp.comp_projection f).symm⟩
  constructor
  · intro f f' h
    have h3 := congrArg (lpProd H H₂ volume) h
    rw [lpProd_greenSum, lpProd_greenSum] at h3
    exact (lpProd H H₂ volume).injective
      (Prod.ext (hR (Prod.ext_iff.1 h3).1) (h1 (Prod.ext_iff.1 h3).2))
  · have h3 := (lpProd H H₂ volume).symm.surjective.denseRange.comp (hRd.prodMap h2)
      (lpProd H H₂ volume).symm.continuous
    refine h3.mono ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨(lpProd H H₂ volume).symm f, (lpProd H H₂ volume).injective ?_⟩
    rw [lpProd_greenSum, ContinuousLinearEquiv.apply_symm_apply]
    exact ((lpProd H H₂ volume).apply_symm_apply _).symm

variable [CompleteSpace H] [CompleteSpace H₂] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
  {β : 𝓛 → H →L[ℝ] H} {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {x x' y y' : 𝓛} {b b' : H₂ →L[ℝ] H₂}

/-- The signs of operators beside a static one. -/
private theorem IsGreenLine.exists_beside (h : IsGreenLine hσ R β τ) (hR₂ : IsGreen R₂)
    (hb : (greenOperator R₂ (.const ℝ b)).IsInvertible) :
    ∃ τ', IsGreenLine hσ (greenSum R R₂) (fun s => termSum (β s) b) τ' ∧
      ∀ {s t : 𝓛} {p q : ℕ}
        {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
        corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
          τ' s t (greenTogether S (withoutBorder (greenOperator R₂ (.const ℝ b)))) = τ s t S := by
  obtain ⟨υ, l⟩ := hR₂.exists_isGreenLine_of_isInvertible (β := fun _ : Unit => b) hσ fun _ => hb
  obtain ⟨d, hd⟩ := l.exists_degree
  have h1 : d () + d () = 0 + 0 := (CharTwo.add_self_eq_zero (d ())).trans (add_zero 0).symm
  have h2 (_ _ : 𝓛) : HasParity (greenHull σ R₂ b b) ((0 : ZMod 2) + 0) := by
    rw [← h1]
    exact hd () ()
  obtain ⟨τ', h', h3, -⟩ := h.exists_sum (l.comp fun _ : 𝓛 => ()) h2
  refine ⟨τ', h', fun {s t p q S} hS hi => ?_⟩
  have hbm : corner (withoutBorder (greenOperator R₂ (.const ℝ b))) ∈ greenHull σ R₂ b b :=
    subset_hull _ (const_mem_greenOperators σ R₂ b)
  have h5 : υ () () (withoutBorder (greenOperator R₂ (.const ℝ b))) = 1 := by
    simp only [l.apply_const]
  refine (h3 hS hbm hi (isInvertible_withoutBorder hb)).trans ?_
  simp only [h5, add_zero, mul_zero, zero_mul, ZMod.val_zero, pow_zero, one_mul, mul_one]

/-- **The signs from a complex linear limit to its image** under a map `u` of a part of the values
are the complex ones, if this is so for one limit which is complex linear on the part, and if the
map keeps the signs of the operators between the two limits. -/
theorem IsGreenLine.isMultiple_complexSigns_of_turned (h : IsGreenLine hσ R β τ) (hR₂ : IsGreen R₂)
    (hR : Function.Injective R) (hRd : DenseRange R) (hp : IsGreenPart R R₂ ι π)
    (hu : IsTurn R₂ (.const ℝ u) (.const ℝ v))
    (hJ : IsComplexFor R J C) (hI : IsComplexFor R₂ I C₂) (hIu : I ∘L u = u ∘L I)
    (hι : J ∘L ι ∘L (u - .id ℝ H₂) = ι ∘L I ∘L (u - .id ℝ H₂))
    (hπ : (u - .id ℝ H₂) ∘L π ∘L J = (u - .id ℝ H₂) ∘L I ∘L π)
    (hx : partMap ι π u ∘L β x = ι ∘L v ∘L π + β x' ∘L partMap ι π u)
    (hy : partMap ι π u ∘L β y = ι ∘L v ∘L π + β y' ∘L partMap ι π u)
    (hxJ : conjugateTerm J C (β x) = β x)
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
      (greenOperator R₂ (.const ℝ b)) P) = 1) :
    IsMultiple 1 (greenHull σ R (β x) (β x')) (complexSigns (onUnknowns R J C) (J.compLpL 2 volume))
      (τ x x') := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨g, c, ρ, hg, hc, hρ, hgc, hρc, ⟨hg0, hc0, hρ0⟩, ⟨hg1, hc1, hρ1⟩, hgJ, hgρ⟩ :=
    hp.exists_turns hu hIu hι hπ
  -- the labels
  have hbi := hp.isInvertible_greenOperator hyι hyπ (h.isInvertible y)
  obtain ⟨τ', h', hτ'⟩ := h.exists_beside hR₂ hbi
  obtain ⟨p, ς, h1, h2, h3, h4⟩ := (h.isGreen.sum hR₂).exists_turnedLine hσ
    (β := fun i => termSum (β (cond i y x)) b) (fun i => h'.isInvertible (cond i y x)) hg hc hgc
  have h5 (i : Bool) : p 0 (i, true) = termSum (β (cond i y x)) b' := by
    refine (hgc 0).eq_of_comp_eq (h4 0 i) ?_
    rw [hg0, hc0]
    exact ContinuousLinearMap.ext fun f => (WithLp.equiv 2 (H × H₂)).injective
      (Prod.ext (zero_add _).symm (DFunLike.congr_fun hb' f.snd))
  have h6 (i : Bool) : p 1 (i, true) = termSum (β (cond i y' x')) b := by
    refine (hgc 1).eq_of_comp_eq (h4 1 i) ?_
    rw [hg1, hc1]
    exact ContinuousLinearMap.ext fun f => (WithLp.equiv 2 (H × H₂)).injective (Prod.ext
      (match i with
        | true => DFunLike.congr_fun hy f.fst
        | false => DFunLike.congr_fun hx f.fst) (zero_add _).symm)
  obtain ⟨P', hP'c, hP'i, hP'I, hP'⟩ := exists_opposite hPi hPI
  obtain ⟨k, l, T, hT, hTi⟩ := (h.isSignedLine.isOperatorClass x y).exists_isInvertible
  have h7 := (h1 0).mul_eq_mul_of_termSum (a := β x) (a' := β y) h.isGreen hR₂ (h3 0 false)
    (h5 false) (h3 0 true) (h5 true) hT hTi (hP'c ▸ hP) hP'i hm hn
  have hbm : corner (withoutBorder (greenOperator R₂ (.const ℝ b))) ∈ greenHull σ R₂ b b :=
    subset_hull _ (const_mem_greenOperators σ R₂ b)
  have hbw := isInvertible_withoutBorder hbi
  -- the fixed labels
  have h8 : ς 0 (false, false) (true, false)
      (greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ b)))) =
        ς 1 (false, false) (true, false)
          (greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ b)))) := by
    obtain ⟨D, hD⟩ := h2 (false, false) (true, false)
    refine hD.eq_of_continuous
      (S := fun _ => greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ b))))
        continuous_const (fun z => ?_) (fun _ => isInvertible_greenTogether hTi hbw) 0 1
    rw [h3, h3]
    exact corner_greenTogether_mem hT hbm
  -- the moving labels
  have h4x (z) : g z ∘L termSum (β x) b = c z + p z (false, true) ∘L g z := h4 z false
  have h4y (z) : g z ∘L termSum (β y) b = c z + p z (true, true) ∘L g z := h4 z true
  have h9 : ς 0 (false, true) (true, true)
      (greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ b')))) =
        ς 1 (false, true) (true, true)
          (greenTogether (turnedOperator R (partMap ι π u) (ι ∘L v ∘L π) T)
            (withoutBorder (greenOperator R₂ (.const ℝ b)))) := by
    obtain ⟨D, hD⟩ := h2 (false, true) (true, true)
    have h10 := hD.apply_turnedOperator (R := greenSum R R₂) (σ := σ) (g := g) (c := c)
      (p₀ := fun z => p z (false, true)) (p₁ := fun z => p z (true, true))
      (ς := fun z => ς z (false, true) (true, true)) (β₀ := termSum (β x) b)
      (β₁ := termSum (β y) b) hg hc hgc h4x h4y
      (T := greenTogether T (withoutBorder (greenOperator R₂ (.const ℝ b)))) (by
        exact corner_greenTogether_mem hT hbm) (by exact isInvertible_greenTogether hTi hbw) 0 1
    rwa [hg0, hc0, hg1, hc1, turnedOperator_greenTogether (isTurn_id R) hu,
      turnedOperator_greenTogether (hp.isTurn_partMap hu) (isTurn_id R₂), turnedOperator_id,
      turnedOperator_id, hu.turnedOperator_greenOperator hb'] at h10
  -- the label which is moved by the rotation
  have hm' (s) : corner (withoutBorder (greenOperator R (.const ℝ (β s)))) ∈
      greenHull σ R (β s) (β s) := subset_hull _ (const_mem_greenOperators σ R (β s))
  have hi' (s) := isInvertible_withoutBorder (h.isInvertible s)
  have h11 : ς 0 (true, false) (true, true)
      (greenTogether (withoutBorder (greenOperator R (.const ℝ (β y)))) P') =
        ς 1 (true, false) (true, true) (greenTogether (insertPart ι π
          (greenOperator R (.const ℝ (β y))) (greenOperator R₂ (.const ℝ b)) P)
            (withoutBorder (greenOperator R₂ (.const ℝ b)))) := by
    obtain ⟨D, hD⟩ := h2 (true, false) (true, true)
    have h10 := hD.apply_turnedOperator (R := greenSum R R₂) (σ := σ) (g := ρ) (c := fun _ => 0)
      (p₀ := fun z => p z (true, false)) (p₁ := fun z => p z (true, true))
      (ς := fun z => ς z (true, false) (true, true)) (β₀ := termSum (β y) b)
      (β₁ := termSum (β y) b') hρ continuous_const hρc (fun z => by
        rw [h3, zero_add]
        exact (hgρ hyι hyπ hb' z _ (h4y z)).1) (fun z => by
        rw [zero_add]
        exact (hgρ hyι hyπ hb' z _ (h4y z)).2)
      (T := greenTogether (withoutBorder (greenOperator R (.const ℝ (β y)))) P') (by
        exact corner_greenTogether_mem (hm' y) (hP'c ▸ hP)) (by
        exact isInvertible_greenTogether (hi' y) hP'i) 0 1
    rw [hρ0, hρ1, turnedOperator_id] at h10
    exact h10.trans (hp.apply_turnedOperator hyι hyπ hP' _)
  -- the complex linear labels
  have hK := hJ.sum hI
  obtain ⟨hN, hNd⟩ := hp.injective_and_denseRange hR hRd
  have hc0 (z : unitInterval) : conjugateTerm (termSum J I) (termSum C C₂) (p z (false, false)) =
      p z (false, false) := by
    rw [h3]
    exact (conjugateTerm_termSum ..).trans (congrArg₂ termSum hxJ hb)
  have hc1 (z : unitInterval) : conjugateTerm (termSum J I) (termSum C C₂) (p z (false, true)) =
      p z (false, true) :=
    conjugateTerm_of_comp_eq hK.comp_self (hgc z).isInvertible.self_comp_inverse (hgJ z)
      (hK.comp_add_eq hN hNd (hgc z) (hgJ z)) (h4x z)
        ((conjugateTerm_termSum ..).trans (congrArg₂ termSum hxJ hb))
  have h12 : IsMultiple (ς 0 (false, false) (false, true)
      (greenTogether (withoutBorder (greenOperator R (.const ℝ (β x)))) P'))
        (greenHull σ (greenSum R R₂) (p 1 (false, false)) (p 1 (false, true)))
          (complexSigns (onUnknowns (greenSum R R₂) (termSum J I) (termSum C C₂))
            ((termSum J I).compLpL 2 volume)) (ς 1 (false, false) (false, true)) := by
    obtain ⟨D, hD⟩ := h2 (false, false) (false, true)
    have h13 := hD.toIsMoving.orientsMoving_complexSigns
      (J := onUnknowns (greenSum R R₂) (termSum J I) (termSum C C₂))
      (J' := (termSum J I).compLpL 2 volume) (ContinuousLinearMap.ext hK.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hK.apply_apply)
      fun z T hT => hK.isAlmostComplex (hD.isOperatorClass z) (hc0 z) (hc1 z) hT
    refine h13.isMultiple hD (z₀ := 0) ?_ 1
    obtain ⟨e, -, h14⟩ := (h13.orients 0).exists_isMultiple (hD.orients 0) (hD.isOperatorClass 0)
    have h15 := h14 (greenTogether (withoutBorder (greenOperator R (.const ℝ (β x)))) P') (by
      rw [h3, h5]
      exact corner_greenTogether_mem (hm' x) (hP'c ▸ hP)) (isInvertible_greenTogether (hi' x) hP'i)
    rw [complexSigns_greenTogether_eq_one hJ hI (hi' x) hP'i .zero .zero hm hn
      (hJ.withoutBorder_comp hxJ) hP'I, mul_one] at h15
    rwa [h15]
  -- the end of the path
  have hp1 : p 1 = fun s => termSum (β (cond s.1 (cond s.2 y' y) (cond s.2 x' x))) b :=
    funext fun ⟨i, j⟩ => by
      cases j <;> cases i
      exacts [h3 1 false, h3 1 true, h6 false, h6 true]
  have h16 := h1 1
  rw [hp1] at h12 h16
  obtain ⟨r, hr, h17⟩ := (h'.comp fun s : Bool × Bool => cond s.1 (cond s.2 y' y)
    (cond s.2 x' x)).isSignedLine.exists_isMultiple h16.isSignedLine
  have h18 {s t : Bool × Bool} {k l : ℕ}
      {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
      (hS : corner S ∈ greenHull σ R (β (cond s.1 (cond s.2 y' y) (cond s.2 x' x)))
        (β (cond t.1 (cond t.2 y' y) (cond t.2 x' x)))) (hi : S.IsInvertible) :
      ς 1 s t (greenTogether S (withoutBorder (greenOperator R₂ (.const ℝ b)))) = r s * r t *
        τ (cond s.1 (cond s.2 y' y) (cond s.2 x' x)) (cond t.1 (cond t.2 y' y) (cond t.2 x' x)) S :=
    (h17 s t _ (by exact corner_greenTogether_mem hS hbm) (isInvertible_greenTogether hi hbw)).trans
      (congrArg (r s * r t * ·) (hτ' hS hi))
  have h19 := h18 (s := (false, false)) (t := (true, false)) hT hTi
  have h20 := h18 (s := (false, true)) (t := (true, true))
    ((hp.isTurn_partMap hu).corner_turnedOperator_mem hx hy hT)
      ((hp.isTurn_partMap hu).isInvertible_turnedOperator hTi)
  have h21 := h18 (s := (true, false)) (t := (true, true)) (S := insertPart ι π
    (greenOperator R (.const ℝ (β y))) (greenOperator R₂ (.const ℝ b)) P)
    (hp.corner_insertPart_mem hu hy hyι hyπ hb' hP)
      (hp.isInvertible_insertPart hyι hyπ (h.isInvertible y) hPi)
  have h22 := hτ hT hTi ((hp.isTurn_partMap hu).comp_eq_turnedOperator_comp T)
  have h23 := (h.isSignedLine.orients x y).mul_self hT hTi
  change _ = _ * τ x y T at h19
  change _ = _ * τ x' y' _ at h20
  change _ = _ * τ y y' _ at h21
  rw [h8, h9, h11, h19, h20, h21, h22, hP1] at h7
  intro k l S hS hi
  have h24 := h18 (s := (false, false)) (t := (false, true)) hS hi
  have h25 := h12 _ (corner_greenTogether_mem hS hbm) (isInvertible_greenTogether hi hbw)
  have h26 : conjugateTerm J C (β x') = β x' := by
    have h27 := hc1 1
    rw [h6] at h27
    exact ContinuousLinearMap.ext fun f =>
      congrArg (fun w : WithLp 2 (H × H₂) => w.fst) (DFunLike.congr_fun h27 (toLp 2 (f, 0)))
  change _ = _ * τ x x' S at h24
  rw [h24, complexSigns_greenTogether hJ hI hi hbw
    (hJ.isAlmostComplex (h.isSignedLine.isOperatorClass x x') hxJ h26 hS)
      (isAlmostComplex_corner (hI.withoutBorder_comp hb)),
    complexSigns_eq_one (ContinuousLinearMap.ext hI.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hI.apply_apply) .zero .zero (hI.withoutBorder_comp hb) hbw,
    mul_one] at h25
  have a := hr (false, false)
  have a' := hr (false, true)
  have e := hr (true, false)
  have e' := hr (true, true)
  generalize r (false, false) = r₀, r (false, true) = r₁, r (true, false) = r₂,
    r (true, true) = r₃, τ x y T = t at a a' e e' h7 h23 h25
  generalize ς 0 (false, false) (false, true)
    (greenTogether (withoutBorder (greenOperator R (.const ℝ (β x)))) P') = c at h7 h25
  have h28 : c = r₀ * r₁ := by
    linear_combination r₂ * r₃ * h7 - c * (r₃ ^ 2 * e + e') +
      r₀ * r₁ * (r₃ ^ 2 * t ^ 2 * e + t ^ 2 * e' + h23)
  generalize complexSigns (onUnknowns R J C) (J.compLpL 2 volume) S = X at h25 ⊢
  linear_combination r₀ * r₁ * h25 + r₀ * r₁ * X * h28 - (r₁ ^ 2 * a + a') * (τ x x' S - X)

end FurtherProofs.InstantonKnot
