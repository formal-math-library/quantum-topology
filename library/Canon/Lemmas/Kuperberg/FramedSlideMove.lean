/-
Kuperberg's handle slide for the contraction of a framed code.
-/
import Canon.Lemmas.Kuperberg.SlideMove
import Canon.Lemmas.Kuperberg.BasePointMove

/-!
# The handle slide for the contraction of a framed code

In Kuperberg's framed rule the map `S ^ n ∘ T ^ t` of a crossing respects coproducts for even `n`
and reverses them for odd `n`, and the twisted integral of index `m` satisfies
`μ_m(x₁) x₂ = μ_m(x) a ^ (-m)`. So an upper circle of index `j` which slides over an upper
circle of index `m` gets the index `j + m` when the copies of the crossings stand at its base
point, and keeps its index at any place when `m = 0`.

## Main results

* `Kuperberg.comul_crossingMap`: the map of a crossing on coproducts.
* `Kuperberg.lid_rTensor_twistedIntegral_comul`: the law of a twisted integral.
* `Kuperberg.framedContraction_slide`: the contraction is unchanged by the slide.
-/

open WithConv Coalgebra TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The map `S ^ n ∘ T ^ t` of a crossing respects coproducts for even `n` and reverses them for
odd `n`. -/
theorem comul_crossingMap (P : IntegralPair k H) (n t : ℤ) (y : H) :
    comul (crossingMap P n t y) = TensorProduct.map (crossingMap P n t) (crossingMap P n t)
      (if Even n then comul y else TensorProduct.comm k H H (comul y)) := by
  apply tensor_ext_of_forall_map
  intro φ ψ
  have h0 : (toConv φ * toConv ψ).ofConv (crossingMap P n t y) =
      LinearMap.mul' k k (TensorProduct.map φ ψ (comul (crossingMap P n t y))) := rfl
  rw [TensorProduct.map_map, ← h0]
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [if_pos ⟨j, by ring⟩, crossingMap, LinearMap.comp_apply, ← LinearMap.comp_apply,
      convMul_comp_antipodeEquiv_zpow_two_mul, ← LinearMap.comp_apply, convMul_comp_tiltPow]
    rfl
  · rw [if_neg (Int.not_even_iff_odd.2 ⟨j, rfl⟩), crossingMap, LinearMap.comp_apply,
      ← LinearMap.comp_apply, convMul_comp_antipodeEquiv_zpow_odd, ← LinearMap.comp_apply,
      convMul_comp_tiltPow]
    simp only [LinearMap.convMul_apply, LinearMap.comp_assoc]
    generalize comul (R := k) y = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_comm]
    | add p q hp hq => simp [hp, hq]

/-- The integer powers of the phase element are group-like. -/
theorem isGroupLikeElem_phaseElementPow (P : IntegralPair k H) (m : ℤ) :
    IsGroupLikeElem k (phaseElementPow P m) := by
  rw [phaseElementPow_eq_zpow]
  induction m using Int.induction_on with
  | zero => simpa using IsGroupLikeElem.one (R := k) (A := H)
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul]
    exact ih.mul (isGroupLikeElem_phaseElement P)
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul]
    exact ih.mul (isGroupLikeElem_phaseElement P).antipode

/-- The twisted integral of index `m` satisfies `μ_m(x₁) x₂ = μ_m(x) a ^ (-m)`. -/
theorem lid_rTensor_twistedIntegral_comul (P : IntegralPair k H) (m : ℤ) (x : H) :
    TensorProduct.lid k H ((twistedIntegral P m).rTensor H (comul x)) =
      twistedIntegral P m x • phaseElementPow P (-m) := by
  obtain ⟨u, hu, hu'⟩ : ∃ u : Hˣ, (u : H) = phaseElementPow P m ∧
      ((u⁻¹ : Hˣ) : H) = phaseElementPow P (-m) :=
    ⟨phaseUnit P ^ m, (phaseElementPow_eq_zpow P m).symm,
      by rw [← zpow_neg, phaseElementPow_eq_zpow]⟩
  have hg := isGroupLikeElem_phaseElementPow P m
  have h : TensorProduct.lid k H ((twistedIntegral P m).rTensor H (comul x)) * u =
      TensorProduct.lid k H (P.integral.rTensor H (comul (x * u))) := by
    rw [Bialgebra.comul_mul, hu, hg.comul_eq_tmul_self]
    generalize comul (R := k) x = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [twistedIntegral_apply]
    | add p q hp hq => simp [add_mul, hp, hq]
  rw [P.isRightIntegralOn, hu, ← twistedIntegral_apply, ← hu] at h
  rw [← hu', ← mul_one (TensorProduct.lid k H _), ← u.mul_inv, ← mul_assoc, h, smul_mul_assoc,
    one_mul]

section Slide

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] {l : ℕ}

/-- **Kuperberg's handle slide.** An upper circle `(j, d₁ ++ d₂)` slides over the upper circle
`(m, c)`, the copies of the crossings of `c` standing between `d₁` and `d₂`; a copy has the
numbers of its crossing and stands next to it on the lower circle, after it for even `n` and
before it for odd `n`. The slid circle has the index `j + m`, and the contraction is unchanged,
if `m = 0` or the copies stand at the base point. -/
theorem framedContraction_slide (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower u : List (ℤ × List X)) (m j : ℤ) (c : Fin l → X) (d₁ d₂ : List X) (n t : X → ℤ)
    (pos : X → Option (Fin l)) (hpos : ∀ x i, pos x = some i ↔ c i = x)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (((m, List.ofFn c) :: (j, d₁ ++ d₂) :: u).map Prod.snd).flatten.count x = 1)
    (hd : m = 0 ∨ d₂ = []) :
    framedContraction b P
        (lower.map fun d => (d.1, d.2.flatMap (slideCopy pos fun x => !decide (Even (n x)))))
        ((m, (List.ofFn c).map Sum.inl) ::
          (j + m, d₁.map Sum.inl ++ (List.finRange l).map Sum.inr ++ d₂.map Sum.inl) ::
          u.map fun d => (d.1, d.2.map Sum.inl))
        (Sum.elim n fun i => n (c i)) (Sum.elim t fun i => t (c i)) =
      framedContraction b P lower ((m, List.ofFn c) :: (j, d₁ ++ d₂) :: u) n t := by
  unfold framedContraction
  have h := contraction_slide b (lower.map fun d => (twistedCointegral P d.1, d.2))
    (u.map fun d => (twistedIntegral P d.1, d.2)) (twistedIntegral P m) (twistedIntegral P j)
    (twistedIntegral P (j + m)) c d₁ d₂ (fun x => crossingMap P (n x) (t x)) pos
    (fun x => !decide (Even (n x))) (phaseElementPow P (-m))
    (fun x => by
      rw [count_flatten_map_snd_map]
      exact hl x)
    (fun x => by simpa [List.map_map, Function.comp_def] using hu x) hpos
    (fun i y => by
      rw [comul_crossingMap, slideComul]
      by_cases h : Even (n (c i)) <;> simp [h])
    (lid_rTensor_twistedIntegral_comul P m)
    (fun p q => by
      rcases hd with rfl | rfl
      · simp [phaseElementPow_zero]
      · simp only [List.map_nil, List.prod_nil, mul_one, twistedIntegral_apply, mul_assoc]
        rw [phaseElementPow_eq_zpow, phaseElementPow_eq_zpow, ← Units.val_mul, ← zpow_add,
          phaseElementPow_eq_zpow, show -m + (j + m) = j by ring])
  simp only [List.map_map, List.map_cons, Function.comp_def] at h ⊢
  rw [← h]
  congr 1
  funext z
  cases z <;> rfl

end Slide

end Kuperberg
