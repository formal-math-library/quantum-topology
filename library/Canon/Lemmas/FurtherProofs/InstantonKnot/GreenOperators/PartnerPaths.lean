/-
Coherent signs of operators over a line beside partners, and complex ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PathRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges

/-!
# Operators over a line beside partners

A static operator, the partner, stands beside an operator over a line.  Their limits move side by
side, and then they become complex linear.  The ratio of coherent signs and complex ones along this
path is the sign of each operator with the last limits which becomes complex linear beside the
partner.

## Main definitions

* `FurtherProofs.InstantonKnot.besidePath`: the path of limits.
* `FurtherProofs.InstantonKnot.ArePartnerPaths`: paths of operators which become complex linear
  beside each other.
* `FurtherProofs.InstantonKnot.IsRatioBeside`: the sign of operators which become complex linear
  beside a partner.

## Main results

* `FurtherProofs.InstantonKnot.IsRatioBeside.exists_trans`: paths of limits in two pieces.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_prod`: the signs of direct sums of operators of
  even index.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_isRatioBeside`: **signs are products of
  numbers** which belong to the limits and their partners.
-/

open MeasureTheory Set
open FurtherProofs.PropertyP
open AffineMap (lineMap)
open private isBelow_corner from Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}

/-- The first half of the unit interval. -/
private def firstHalf (z : unitInterval) : unitInterval := ⟨z / 2, by
  have := z.2.1
  positivity, by linarith [z.2.2]⟩

/-- The last half of the unit interval. -/
private def lastHalf (z : unitInterval) : unitInterval := ⟨(1 + z) / 2, by
  have := z.2.1
  positivity, by linarith [z.2.2]⟩

private theorem continuous_firstHalf : Continuous firstHalf :=
  (continuous_subtype_val.div_const 2).subtype_mk _

private theorem continuous_lastHalf : Continuous lastHalf :=
  ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _

/-- The signs `τ` of the operators with the limits `p₀ 0` and `p₁ 0` are continued along the paths.
In the end `c` is the sign of each operator which becomes complex linear beside the static operator
`1 + β' R'`. -/
def IsRatioBeside (σ : ℝ) (R : PathOperator H) (R' : PathOperator H')
    (J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) (p₀ p₁ : unitInterval → H →L[ℝ] H)
    (β' : H' →L[ℝ] H') (τ : BorderFunction (SquarePaths H) (SquarePaths H)) (c : ℤ) : Prop :=
  ∃ (D : unitInterval → PathOperator H)
    (ς : unitInterval → BorderFunction (SquarePaths H) (SquarePaths H)),
    OrientsMoving D (fun z => greenHull σ R (p₀ z) (p₁ z)) ς ∧
      IsMultiple 1 (greenHull σ R (p₀ 0) (p₁ 0)) τ (ς 0) ∧
      ∀ {m n} {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}, Even m → Even n →
        corner S ∈ greenHull σ R (p₀ 1) (p₁ 1) → S.IsInvertible →
          IsLinearBeside R R' J C β' S → ς 1 S = c

private theorem firstHalf_zero : firstHalf 0 = 0 := Subtype.ext (zero_div 2)

private theorem lastHalf_one : lastHalf 1 = 1 := Subtype.ext (by norm_num [lastHalf])

private theorem lastHalf_zero : lastHalf 0 = firstHalf 1 :=
  Subtype.ext (congrArg (· / 2) (add_zero (1 : ℝ)))

section Trans

variable {E : Type*} [TopologicalSpace E] {x y z : E} (γ : Path x y) (δ : Path y z)

private theorem trans_firstHalf (s : unitInterval) : γ.trans δ (firstHalf s) = γ s := by
  have h1 : ((firstHalf s : ℝ)) ≤ 1 / 2 := div_le_div_of_nonneg_right s.2.2 zero_le_two
  rw [Path.trans_apply, dif_pos h1]
  exact congrArg γ (Subtype.ext (mul_div_cancel₀ _ two_ne_zero))

private theorem trans_lastHalf (s : unitInterval) : γ.trans δ (lastHalf s) = δ s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [lastHalf_zero, trans_firstHalf, γ.target, δ.source]
  · have h1 : ¬ ((lastHalf s : ℝ)) ≤ 1 / 2 := not_le.2 (div_lt_div_of_pos_right
      (lt_add_of_pos_right 1 (unitInterval.pos_iff_ne_zero.2 hs)) two_pos)
    rw [Path.trans_apply, dif_neg h1]
    refine congrArg δ (Subtype.ext ?_)
    change 2 * ((1 + (s : ℝ)) / 2) - 1 = s
    ring

end Trans

/-- **Paths of limits in two pieces.**  The signs move along the first piece. -/
theorem IsRatioBeside.exists_trans {R : PathOperator H} {R' : PathOperator H'} {σ : ℝ}
    {β₀ β₀' β₀'' β₁ β₁' β₁'' : H →L[ℝ] H} {β' : H' →L[ℝ] H'} {γ₀ : Path β₀ β₀'}
    {δ₀ : Path β₀' β₀''} {γ₁ : Path β₁ β₁'} {δ₁ : Path β₁' β₁''}
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsRatioBeside σ R R' J C (γ₀.trans δ₀) (γ₁.trans δ₁) β' τ c) :
    ∃ (D : unitInterval → PathOperator H)
      (ς : unitInterval → BorderFunction (SquarePaths H) (SquarePaths H)),
      OrientsMoving D (fun z => greenHull σ R (γ₀ z) (γ₁ z)) ς ∧
        IsMultiple 1 (greenHull σ R β₀ β₁) τ (ς 0) ∧
          IsRatioBeside σ R R' J C δ₀ δ₁ β' (ς 1) c := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  have h2 := hς.comap continuous_firstHalf
  have h3 := hς.comap continuous_lastHalf
  simp only [trans_firstHalf, trans_lastHalf] at h2 h3
  rw [Path.source, Path.source] at h0
  rw [Path.target, Path.target] at h1
  refine ⟨_, _, h2, ?_, _, _, h3, fun p q S _ _ => ?_, ?_⟩
  · rwa [firstHalf_zero]
  · rw [lastHalf_zero, one_mul]
  · rwa [lastHalf_one, Path.target, Path.target]

variable (J C) in
/-- The limits `p z` and `q z` move side by side, and then they become complex linear. -/
def besidePath (p : unitInterval → H →L[ℝ] H) (q : unitInterval → H' →L[ℝ] H') (z : unitInterval) :
    WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H') :=
  linearTerm J C (projIcc 0 1 zero_le_one (2 * z - 1 : ℝ))
    (termSum (p (projIcc 0 1 zero_le_one (2 * z : ℝ))) (q (projIcc 0 1 zero_le_one (2 * z : ℝ))))

/-- The static operators with the limits `p z` and `q z` are invertible.  In the end they become
complex linear beside each other. -/
structure ArePartnerPaths (R : PathOperator H) (R' : PathOperator H')
    (J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) (p : unitInterval → H →L[ℝ] H)
    (q : unitInterval → H' →L[ℝ] H') : Prop where
  continuous_fst : Continuous p
  continuous_snd : Continuous q
  isInvertible_fst (z : unitInterval) : (greenOperator R (.const ℝ (p z))).IsInvertible
  isInvertible_snd (z : unitInterval) : (greenOperator R' (.const ℝ (q z))).IsInvertible
  isLinearBeside :
    IsLinearBeside R R' J C (q 1) (withoutBorder (greenOperator R (.const ℝ (p 1))))

section Values

variable (p : unitInterval → H →L[ℝ] H) (q : unitInterval → H' →L[ℝ] H')

private theorem besidePath_firstHalf (z : unitInterval) :
    besidePath J C p q (firstHalf z) = termSum (p z) (q z) := by
  have h1 : (2 * (firstHalf z : ℝ)) = z := mul_div_cancel₀ _ two_ne_zero
  rw [besidePath, h1, projIcc_of_le_left zero_le_one (by linarith [z.2.2]), projIcc_val]
  exact linearTerm_zero _ _ _

private theorem besidePath_lastHalf (z : unitInterval) :
    besidePath J C p q (lastHalf z) = linearTerm J C z (termSum (p 1) (q 1)) := by
  have h1 : (2 * (lastHalf z : ℝ)) = 1 + z := mul_div_cancel₀ _ two_ne_zero
  rw [besidePath, h1, add_sub_cancel_left, projIcc_val,
    projIcc_of_right_le zero_le_one (by linarith [z.2.1])]
  rfl

theorem besidePath_zero : besidePath J C p q 0 = termSum (p 0) (q 0) := by
  rw [← besidePath_firstHalf (J := J) (C := C) p q 0, firstHalf_zero]

theorem besidePath_one : besidePath J C p q 1 = linearTerm J C 1 (termSum (p 1) (q 1)) := by
  rw [← besidePath_lastHalf (J := J) (C := C) p q 1, lastHalf_one]

variable {p q} in
theorem continuous_besidePath (hp : Continuous p) (hq : Continuous q) :
    Continuous (besidePath J C p q) := by
  have h1 (a : unitInterval → ℝ) (ha : Continuous a) :
      Continuous fun z => projIcc 0 1 zero_le_one (a z) := continuous_projIcc.comp ha
  have h2 := h1 (fun z => 2 * z) (by fun_prop)
  have h3 := (continuous_termSum (hp.comp h2) (hq.comp h2))
  exact h3.lineMap ((continuous_conjugateTerm J C).comp h3)
    ((continuous_subtype_val.comp (h1 (fun z => 2 * z - 1) (by fun_prop))).div_const 2)

end Values

section Moving

variable {Z E F G : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}

/-- Classes which move, do so along with operators which belong to them. -/
private theorem IsMoving.exists_mem (h : IsMoving D 𝒟) (z₀ : Z) :
    ∃ D', IsMoving D' 𝒟 ∧ ∀ z, D' z ∈ 𝒟 z := by
  obtain ⟨p, q, S, hS, -⟩ := (h.isOperatorClass z₀).exists_isInvertible
  refine ⟨fun z => corner S + (D z - D z₀), ⟨continuous_const.add (h.continuous.sub
    continuous_const), h.isOperatorClass, fun {z T} hT z' => ?_⟩, fun z => h.add_mem hS z⟩
  rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
  exact h.add_mem hT z'

/-- The operators along which comparable operators move. -/
private theorem isMoving_carried_hull [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Z → G →L[ℝ] G} {𝒟 : Z → Set (G →L[ℝ] G)} {a : G ≃L[ℝ] E}
    (h : IsMoving D fun z => hull (𝒟 z)) {D' : Z → E →L[ℝ] E} (hc : Continuous D')
    (hm : ∀ z, D' z ∈ carriedClass a a (hull (𝒟 z))) :
    IsMoving D' fun z => carriedClass a a (hull (𝒟 z)) where
  continuous := hc
  isOperatorClass z := (h.isOperatorClass z).carried
  add_mem {z T} hT z' := by
    obtain ⟨T₀, hT₀, hK⟩ := hm z'
    refine ⟨T₀, hT₀, ?_⟩
    have h1 := comp_mem_approximable a.symm.toContinuousLinearMap
      (mem_approximable_comp ((h.isOperatorClass z).carried.sub_mem (hm z) hT)
        a.toContinuousLinearMap)
    convert add_mem h1 hK using 1
    ext x
    simp
    abel

end Moving

section Linear

variable {R : PathOperator H} {J C β : H →L[ℝ] H}

/-- Static operators which become complex linear stay invertible. -/
private theorem isInvertible_linearTerm [CompleteSpace H] (hJ : IsComplexFor R J C)
    (hi : (greenOperator R (.const ℝ β)).IsInvertible)
    (hb : ∀ z, IsBelow (linearised R J C z (withoutBorder (greenOperator R (.const ℝ β)))))
    (z : unitInterval) : (greenOperator R (.const ℝ (linearTerm J C z β))).IsInvertible := by
  refine isInvertible_of_isBelow (T := fun z => greenOperator R (.const ℝ (linearTerm J C z β)))
    (continuous_greenOperator_const continuous_const (continuous_linearTerm J C β)) (fun z => ?_)
      (z₀ := 0) (by rwa [linearTerm_zero]) z
  have h1 := isBelow_corner (hb z)
  have h2 := hJ.comp_greenOperator_comp (b := .const ℝ β)
    (b' := .const ℝ (conjugateTerm J C β)) fun _ => rfl
  rw [corner_linearised] at h1
  change IsBelow (lineMap (greenOperator R (.const ℝ β))
    (-(J.compLpL 2 volume ∘L greenOperator R (.const ℝ β) ∘L onUnknowns R J C)) (z / 2 : ℝ)) at h1
  rw [h2, neg_neg, ← greenOperator_lineMap] at h1
  exact h1

end Linear

variable [CompleteSpace H] [CompleteSpace H'] {R : PathOperator H} {R' : PathOperator H'} {σ : ℝ}
  {p₀ p₁ : unitInterval → H →L[ℝ] H} {q : unitInterval → H' →L[ℝ] H'}
  {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
  {τ' : BorderFunction (SquarePaths H') (SquarePaths H')} {c : ℤ}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The limits of operators beside each other. -/
theorem corner_greenTogether_mem {β₀ β₁ : H →L[ℝ] H} {β₀' β₁' : H' →L[ℝ] H'} {k l m n : ℕ}
    {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
    {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R β₀ β₁) (hT : corner T ∈ greenHull σ R' β₀' β₁') :
    corner (greenTogether S T) ∈
      greenHull σ (greenSum R R') (termSum β₀ β₀') (termSum β₁ β₁') := by
  refine corner_carried_symm_mem ?_
  rw [corner_together]
  exact prodMap_mem_pairHull hS hT

/-- The static operators along the path are invertible. -/
theorem ArePartnerPaths.isInvertible {p : unitInterval → H →L[ℝ] H}
    (h : ArePartnerPaths R R' J C p q) (hJ : IsComplexFor (greenSum R R') J C) (z : unitInterval) :
    (greenOperator (greenSum R R') (.const ℝ (besidePath J C p q z))).IsInvertible := by
  have h1 (w) := isInvertible_greenOperator_termSum (h.isInvertible_fst w) (h.isInvertible_snd w)
  rcases le_total (z : ℝ) (1 / 2) with hz | hz
  · have h2 : z = firstHalf ⟨2 * z, by linarith [z.2.1], by linarith⟩ :=
      Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero).symm
    rw [h2, besidePath_firstHalf]
    exact h1 _
  · have h2 : z = lastHalf ⟨2 * z - 1, by linarith, by linarith [z.2.2]⟩ :=
      Subtype.ext (by simp [lastHalf])
    rw [h2, besidePath_lastHalf]
    refine isInvertible_linearTerm hJ (h1 1) (fun w => ?_) _
    have h3 := h.isLinearBeside w
    rwa [greenTogether_withoutBorder] at h3

/-- **The signs of operators which become complex linear** beside a static one. -/
theorem IsPathRatio.eq_of_isLinearBeside
    (h : IsPathRatio σ (greenSum R R') J C (besidePath J C p₀ q) (besidePath J C p₁ q) τ c)
    (hσ : σ * σ = 1) (hJ : IsComplexFor (greenSum R R') J C) {D : unitInterval → PathOperator H}
    {ς : unitInterval → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hς : OrientsMoving D (fun z => greenHull σ R (p₀ z) (p₁ z)) ς) (hR' : IsGreen R')
    (hq : Continuous q) (hi : ∀ z, (greenOperator R' (.const ℝ (q z))).IsInvertible)
    (hτ' : Orients (greenHull σ R' (q 0) (q 0)) τ')
    (h1 : τ' (withoutBorder (greenOperator R' (.const ℝ (q 0)))) = 1)
    (hτ : ∀ {k l m n} {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
      {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}, Even (k + l) →
        Even (m + n) → corner S ∈ greenHull σ R (p₀ 0) (p₁ 0) →
          corner T ∈ greenHull σ R' (q 0) (q 0) → S.IsInvertible → T.IsInvertible →
            τ (greenTogether S T) = ς 0 S * τ' T)
    {m n : ℕ} {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)} (hm : Even m)
    (hn : Even n) (hS : corner S ∈ greenHull σ R (p₀ 1) (p₁ 1)) (hSi : S.IsInvertible)
    (hSJ : IsLinearBeside R R' J C (q 1) S) : ς 1 S = c := by
  obtain ⟨D₀, υ, hυ, h0, hc⟩ := h
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  -- the static operators move
  obtain ⟨D', hD'⟩ := exists_isMoving_greenHull hσ continuous_const (fun _ => hR') hq hq hi hi
  obtain ⟨υ', hυ', h2⟩ := hD'.exists_orientsMoving hτ'
  have h3 (z) : greenOperator R' (.const ℝ (q z)) ∈ greenHull σ R' (q z) (q z) :=
    subset_hull _ (const_mem_greenOperators σ R' (q z))
  have h4 : υ' 1 (withoutBorder (greenOperator R' (.const ℝ (q 1)))) = 1 := by
    have h5 : Continuous fun z => withoutBorder (greenOperator R' (.const ℝ (q z))) :=
      Continuous.prod_mapL ℝ (continuous_greenOperator_const continuous_const hq) continuous_const
    have h6 := hυ'.eq_of_continuous h5 (fun z => h3 z) (fun z => isInvertible_withoutBorder (hi z))
      1 0
    have h7 := h2 (withoutBorder (greenOperator R' (.const ℝ (q 0)))) (h3 0)
      (isInvertible_withoutBorder (hi 0))
    exact h6.trans (h7.trans ((one_mul _).trans h1))
  -- the parity
  have h5 (z) : HasParity (greenHull σ R (p₀ z) (p₁ z)) 0 := by
    obtain ⟨e, he⟩ := (hς.isOperatorClass 1).exists_hasParity
    have h6 := he hS hSi
    rw [(ZMod.natCast_eq_zero_iff_even).2 (hm.add hn)] at h6
    exact h6 ▸ hς.toIsMoving.hasParity (z₀ := 1) he z
  have h6 (z) : HasParity (greenHull σ R' (q z) (q z)) 0 :=
    (hD'.isOperatorClass z).hasParity_zero (h3 z) (hi z)
  -- the first half of the path
  have h7 : IsSum (greenHull σ R (p₀ 1) (p₁ 1)) (ς 1) (greenHull σ R' (q 1) (q 1)) (υ' 1)
      (pairHull σ R R' (termSum (p₀ 1) (q 1)) (termSum (p₁ 1) (q 1)))
      ((υ (firstHalf 1)).carried (lpProd H H' volume) (lpProd H H' volume)) := by
    obtain ⟨A, hA, hA'⟩ := hς.toIsMoving.exists_mem 0
    obtain ⟨B, hB, hB'⟩ := hD'.exists_mem 0
    have h8 := (hυ.comap continuous_firstHalf).carried (a := lpProd H H' volume)
      (b := lpProd H H' volume)
    simp only [besidePath_firstHalf] at h8
    refine (hς.of_isMoving hA).isSum (hυ'.of_isMoving hB) (h8.of_isMoving ?_)
      (fun z => prodMap_mem_pairHull) h6 (z₀ := 0) ?_ 1
    · have h9 := (hυ.comap continuous_firstHalf).toIsMoving
      simp only [besidePath_firstHalf] at h9
      exact isMoving_carried_hull h9 (.prod_mapL ℝ hA.continuous hB.continuous) fun z =>
        prodMap_mem_pairHull (hA' z) (hB' z)
    · refine ⟨h8.orients 0, prodMap_mem_pairHull, fun {k l m n S T} hS hT hSi hTi => ?_⟩
      have e1 := h0 (greenTogether S T) ?_ (isInvertible_carried (isInvertible_together hSi hTi))
      · have e2 := hτ (ZMod.natCast_eq_zero_iff_even.1 (h5 0 hS hSi))
          (ZMod.natCast_eq_zero_iff_even.1 (h6 0 hT hTi)) hS hT hSi hTi
        have e3 := h2 T hT hTi
        rw [one_mul] at e1 e3
        rw [e3, ← e2, ← e1]
        exact congrArg (fun z => υ z (greenTogether S T)) firstHalf_zero
      · rw [besidePath_zero, besidePath_zero]
        exact corner_greenTogether_mem hS hT
  -- the second half
  have h8 := hυ.comap continuous_lastHalf
  simp only [besidePath_lastHalf] at h8
  obtain ⟨X, hX⟩ : ∃ X, X = greenTogether S (withoutBorder (greenOperator R' (.const ℝ (q 1)))) :=
    ⟨_, rfl⟩
  have hXi : X.IsInvertible := hX ▸ isInvertible_carried
    (isInvertible_together hSi (isInvertible_withoutBorder (hi 1)))
  have h9 : corner X ∈ greenHull σ (greenSum R R') (termSum (p₀ 1) (q 1))
      (termSum (p₁ 1) (q 1)) := by
    rw [hX]
    exact corner_greenTogether_mem hS (h3 1)
  have h10 (z) : corner (linearised (greenSum R R') J C z X) ∈ greenHull σ (greenSum R R')
      (linearTerm J C z (termSum (p₀ 1) (q 1))) (linearTerm J C z (termSum (p₁ 1) (q 1))) := by
    rw [corner_linearised]
    exact lineMap_mem_greenHull h9 (hJ.neg_comp_comp_mem_greenHull h9) _
  have h11 := isInvertible_of_isBelow (continuous_linearised X) (fun z => hX ▸ hSJ z) (z₀ := 0)
    (by rwa [linearised_zero])
  have h12 := h8.eq_of_continuous (continuous_linearised X) h10 h11 0 1
  have h13 := hc (linearised (greenSum R R') J C 1 X) ?_ (h11 1)
  · have h14 := complexSigns_eq_one (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply) (by simpa using hm) (by simpa using hn)
        (linearised_one_comp X hJ (by simpa using hm) (by simpa using hn)) (h11 1)
    have h15 := h7.together_eq (S₂ := withoutBorder (greenOperator R' (.const ℝ (q 1)))) hS (h3 1)
      hSi (isInvertible_withoutBorder (hi 1))
    have h16 := (h12.trans (congrArg (fun z => υ z (linearised (greenSum R R') J C 1 X))
      lastHalf_one)).trans (h13.trans ((congrArg (c * ·) h14).trans (mul_one c)))
    have h17 := (congrArg (fun z => υ z X) lastHalf_zero).symm.trans
      ((congrArg (fun X => υ (lastHalf 0) X) (linearised_zero X)).symm.trans h16)
    exact ((h15.trans (congrArg (ς 1 S * ·) h4)).trans (mul_one _)).symm.trans
      ((congrArg (fun X => υ (firstHalf 1) X) hX).symm.trans h17)
  · rw [besidePath_one, besidePath_one]
    exact h10 1

section Line

variable {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {p : 𝓛 → unitInterval → H →L[ℝ] H}
  {q : 𝓜 → unitInterval → H' →L[ℝ] H'} {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 →
    BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}

/-- **The signs of direct sums of operators of even index.** -/
theorem IsGreenLine.exists_prod {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
    (h₁ : IsGreenLine hσ R β τ₀) (h₂ : IsGreenLine hσ R' β' τ') :
    ∃ τ, IsGreenLine hσ (greenSum R R') (fun s : 𝓛 × 𝓜 => termSum (β s.1) (β' s.2)) τ ∧
      ∀ {s t k l m n} {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
        {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}, Even (k + l) →
        Even (m + n) → corner S ∈ greenHull σ R (β s.1) (β t.1) →
        corner T ∈ greenHull σ R' (β' s.2) (β' t.2) → S.IsInvertible → T.IsInvertible →
          τ s t (greenTogether S T) = τ₀ s.1 t.1 S * τ' s.2 t.2 T := by
  obtain ⟨d₂, hd₂⟩ := h₂.isSignedLine.exists_hasParity
  obtain ⟨τ, hτ, h, -⟩ := (h₁.comp (Prod.fst : 𝓛 × 𝓜 → 𝓛)).exists_sum (h₂.comp Prod.snd)
    fun s t => hd₂ s.2 t.2
  refine ⟨τ, hτ, fun {s t k l m n S T} e₁ e₂ m₁ m₂ i₁ i₂ => ?_⟩
  rw [h m₁ m₂ i₁ i₂, ZMod.natCast_eq_zero_iff_even.2 e₁, mul_zero,
    ZMod.val_zero, pow_zero, one_mul, (e₂.mul_left _).neg_one_pow, one_mul]

/-- **Ratios are signs of operators which become complex linear** beside a partner. -/
theorem IsPathRatio.isRatioBeside {s t : 𝓛} {i : 𝓜}
    (h : IsPathRatio σ (greenSum R R') J C (besidePath J C (p s) (q i)) (besidePath J C (p t) (q i))
      (τ (s, i) (t, i)) c) (hJ : IsComplexFor (greenSum R R') J C)
    (hτ₀ : IsGreenLine hσ R (fun s => p s 0) τ₀) (hτ' : IsGreenLine hσ R' (fun i => q i 0) τ')
    (hτ : ∀ {k l m n} {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
      {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}, Even (k + l) →
        Even (m + n) → corner S ∈ greenHull σ R (p s 0) (p t 0) →
          corner T ∈ greenHull σ R' (q i 0) (q i 0) → S.IsInvertible → T.IsInvertible →
            τ (s, i) (t, i) (greenTogether S T) = τ₀ s t S * τ' i i T)
    (hs : ArePartnerPaths R R' J C (p s) (q i)) (ht : ArePartnerPaths R R' J C (p t) (q i)) :
    IsRatioBeside σ R R' J C (p s) (p t) (q i 1) (τ₀ s t) c := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull hσ continuous_const (fun _ => hτ₀.isGreen)
    hs.continuous_fst ht.continuous_fst hs.isInvertible_fst ht.isInvertible_fst
  obtain ⟨ς, hς, h1⟩ := hD.exists_orientsMoving (hτ₀.isSignedLine.orients s t)
  refine ⟨D, ς, hς, h1, fun hm hn hS hSi hSJ => ?_⟩
  refine h.eq_of_isLinearBeside hσ hJ hς hτ'.isGreen hs.continuous_snd hs.isInvertible_snd
    (hτ'.isSignedLine.orients i i) (hτ'.apply_const i)
      (fun {k l m n S T} e e' hS hT i₁ i₂ => ?_) hm hn hS hSi hSJ
  rw [hτ e e' hS hT i₁ i₂, h1 S hS i₁, one_mul]

/-- **Signs are products of numbers** which belong to the limits and their partners. -/
theorem IsGreenLine.exists_isRatioBeside (hτ₀ : IsGreenLine hσ R (fun s => p s 0) τ₀)
    (hτ' : IsGreenLine hσ R' (fun i => q i 0) τ')
    (hτ : IsGreenLine hσ (greenSum R R') (fun s : 𝓛 × 𝓜 => termSum (p s.1 0) (q s.2 0)) τ)
    (h : ∀ {s t k l m n} {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
      {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}, Even (k + l) →
        Even (m + n) → corner S ∈ greenHull σ R (p s.1 0) (p t.1 0) →
          corner T ∈ greenHull σ R' (q s.2 0) (q t.2 0) → S.IsInvertible → T.IsInvertible →
            τ s t (greenTogether S T) = τ₀ s.1 t.1 S * τ' s.2 t.2 T)
    (hJ : IsComplexFor (greenSum R R') J C) :
    ∃ E : 𝓛 → 𝓜 → ℤ, (∀ s i, E s i * E s i = 1) ∧
      (∀ {s t i j}, ArePartnerPaths R R' J C (p s) (q i) → ArePartnerPaths R R' J C (p t) (q j) →
        IsPathRatio σ (greenSum R R') J C (besidePath J C (p s) (q i)) (besidePath J C (p t) (q j))
          (τ (s, i) (t, j)) (E s i * E t j)) ∧
      ∀ {s t i}, ArePartnerPaths R R' J C (p s) (q i) → ArePartnerPaths R R' J C (p t) (q i) →
        IsRatioBeside σ R R' J C (p s) (p t) (q i 1) (τ₀ s t) (E s i * E t i) := by
  classical
  let G := {s : 𝓛 × 𝓜 // ArePartnerPaths R R' J C (p s.1) (q s.2)}
  have h0 : (fun s : G => besidePath J C (p s.1.1) (q s.1.2) 0) =
      fun s => termSum (p s.1.1 0) (q s.1.2 0) := funext fun s => besidePath_zero _ _
  obtain ⟨ρ, hρ, h1⟩ := IsGreenLine.exists_isPathRatio (hσ := hσ)
    (p := fun s : G => besidePath J C (p s.1.1) (q s.1.2)) (h0.symm ▸ hτ.comp Subtype.val) hJ
    (fun s => continuous_besidePath s.2.continuous_fst s.2.continuous_snd)
    (fun s => s.2.isInvertible hJ) fun s => by
      rw [besidePath_one]
      exact hJ.conjugateTerm_linearTerm _
  let E (s : 𝓛) (i : 𝓜) : ℤ :=
    if hs : ArePartnerPaths R R' J C (p s) (q i) then ρ ⟨(s, i), hs⟩ else 1
  have h2 {s t i j} (hs : ArePartnerPaths R R' J C (p s) (q i))
      (ht : ArePartnerPaths R R' J C (p t) (q j)) : IsPathRatio σ (greenSum R R') J C
        (besidePath J C (p s) (q i)) (besidePath J C (p t) (q j)) (τ (s, i) (t, j))
          (E s i * E t j) := by
    simp only [E, dif_pos hs, dif_pos ht]
    exact h1 ⟨(s, i), hs⟩ ⟨(t, j), ht⟩
  refine ⟨E, fun s i => ?_, h2, fun {s t i} hs ht =>
    (h2 hs ht).isRatioBeside hJ hτ₀ hτ' (h (s := (s, i)) (t := (t, i))) hs ht⟩
  dsimp only [E]
  split_ifs with hs
  exacts [hρ _, one_mul 1]

end Line

end FurtherProofs.InstantonKnot
