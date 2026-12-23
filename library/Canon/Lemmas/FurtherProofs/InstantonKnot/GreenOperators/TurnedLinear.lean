/-
Signs of operators over a line which become linear for a moving complex structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting

/-!
# Moving complex structures

Let a path of complex structures of the values be turned to a constant one, which commutes with the
inverse of a Green operator `R` up to a constant term.  If an operator `1 + b R` is joined to its
complex linear part, then its coherent sign is the product of two numbers, which belong to the
limits.  Turns which keep the signs and commute with the complex structures change all these numbers
in the same way.

## Main definitions

* `FurtherProofs.InstantonKnot.StaysBelow R J T`: the operator `T` stays bounded below while it
  becomes linear for the complex structures `J`.
* `FurtherProofs.InstantonKnot.BecomesLinear R J S`: the same for operators with further unknowns
  and equations.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_linear_of_turn`: **the signs of operators which
  become complex linear.**
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R T : PathOperator H}
  {J₀ C : H →L[ℝ] H} {J B : ℝ →ᵇ H →L[ℝ] H} {U : (ℝ →ᵇ H →L[ℝ] H)ˣ}

/-- The operator `T` stays bounded below while it becomes linear for the complex structures `J` of
the values and `R⁻¹ J R` of the unknowns. -/
def StaysBelow (R : PathOperator H) (J : ℝ →ᵇ H →L[ℝ] H) (T : PathOperator H) : Prop :=
  ∀ z : unitInterval, ∃ c > 0, ∀ f f', R f' = fibreMul volume 2 J (R f) →
    c * ‖f‖ ≤ ‖T f - (z / 2 : ℝ) • (T f + fibreMul volume 2 J (T f'))‖

section Bordered

variable {p q : ℕ} {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}

/-- The operator `S` with further unknowns and equations stays bounded below while it becomes linear
for the complex structures `J` of the values and `R⁻¹ J R` of the unknowns. -/
def BecomesLinear (R : PathOperator H) (J : ℝ →ᵇ H →L[ℝ] H)
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) : Prop :=
  ∀ z : unitInterval, ∃ c > 0, ∀ f f' y, R f' = fibreMul volume 2 J (R f) → c * ‖(f, y)‖ ≤
    ‖S (f, y) - (z / 2 : ℝ) • (S (f, y) + (fibreMul volume 2 J).prodMap (pairI q)
      (S (f', pairI p y)))‖

theorem StaysBelow.becomesLinear (h : StaysBelow R J T) : BecomesLinear R J (withoutBorder T) := by
  intro z
  obtain ⟨c, hc, h1⟩ := h z
  refine ⟨c, hc, fun f f' y hf => ?_⟩
  obtain rfl : y = 0 := Subsingleton.elim _ _
  have h2 (g : SquarePaths H) (y) : withoutBorder T (g, y) = (T g, 0) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have h3 (g : SquarePaths H) : (fibreMul volume 2 J).prodMap (pairI 0) (g, 0) =
      (fibreMul volume 2 J g, 0) := Prod.ext rfl (Subsingleton.elim _ _)
  rw [h2, h2, h3, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_sub_mk, Prod.norm_mk, Prod.norm_mk,
    add_zero, smul_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _),
    max_eq_left (norm_nonneg _)]
  exact h1 f f' hf

/-- **Complex linear operators** which are invertible. -/
theorem becomesLinear_of_comp (hS : S.IsInvertible)
    (h : ∀ f f' y, R f' = fibreMul volume 2 J (R f) → S (f', pairI p y) =
      (fibreMul volume 2 J).prodMap (pairI q) (S (f, y)))
    (hJ : ∀ w, (fibreMul volume 2 J).prodMap (pairI q)
      ((fibreMul volume 2 J).prodMap (pairI q) w) = -w) : BecomesLinear R J S := by
  intro z
  obtain ⟨c, hc, h1⟩ := isBelow_of_isInvertible hS
  refine ⟨c, hc, fun f f' y hf => ?_⟩
  rw [h f f' y hf, hJ, add_neg_cancel, smul_zero, sub_zero]
  exact h1 _

/-- Turned operators stay bounded below. -/
private theorem BecomesLinear.isBelow (hS : BecomesLinear R J S) (hJ : IsComplexFor R J₀ C)
    (hU : IsTurn R U B) (hUJ : U.1 * J = .const ℝ J₀ * U.1) (z : unitInterval) :
    IsBelow (linearised R J₀ C z (turned R U B S)) := by
  obtain ⟨c, hc, h1⟩ := hS z
  have h2 (g : SquarePaths H) : fibreMul volume 2 U.1 (fibreMul volume 2 J g) =
      J₀.compLpL 2 volume (fibreMul volume 2 U.1 g) := by
    rw [← fibreMul_mul, hUJ, fibreMul_mul, fibreMul_const]
  let J' : PathOperator H := hU.unknowns.symm.toContinuousLinearMap ∘L onUnknowns R J₀ C ∘L
    hU.unknowns.toContinuousLinearMap
  have h3 (f : SquarePaths H) : R (J' f) = fibreMul volume 2 J (R f) := by
    refine (turnValues U).injective ?_
    have h3 : R (J' f) = fibreMul volume 2 U⁻¹.1 (R (onUnknowns R J₀ C (hU.unknowns f))) :=
      hU.comm_inv _
    have h4 : R (hU.unknowns f) = fibreMul volume 2 U.1 (R f) := (hU.comm f).symm
    rw [h3, hJ.apply_onUnknowns, h4, ← h2]
    exact (turnValues U).apply_symm_apply _
  have h4 : IsBelow (S - (z / 2 : ℝ) • (S + (fibreMul volume 2 J).prodMap (pairI q) ∘L S ∘L
      J'.prodMap (pairI p))) := ⟨c, hc, fun x => h1 x.1 (J' x.1) x.2 (h3 x.1)⟩
  have h5 := h4.comp_comp (hU.unknowns.symm.prodCongr (.refl ℝ (Fin p → ℝ)))
    ((turnValues U).prodCongr (.refl ℝ (Fin q → ℝ)))
  convert h5 using 1
  refine ContinuousLinearMap.ext fun x => ?_
  have h6 (w : SquarePaths H × (Fin q → ℝ)) : (J₀.compLpL 2 volume).prodMap (pairI q)
      ((turnValues U).prodCongr (.refl ℝ (Fin q → ℝ)) w) =
        (turnValues U).prodCongr (.refl ℝ (Fin q → ℝ))
          ((fibreMul volume 2 J).prodMap (pairI q) w) := Prod.ext (h2 w.1).symm rfl
  have h7 : J' (hU.unknowns.symm x.1) = hU.unknowns.symm (onUnknowns R J₀ C x.1) :=
    congrArg (fun f => hU.unknowns.symm (onUnknowns R J₀ C f)) (hU.unknowns.apply_symm_apply x.1)
  change (turnValues U).prodCongr (.refl ℝ (Fin q → ℝ)) (S (hU.unknowns.symm x.1, x.2)) -
    (z / 2 : ℝ) • ((turnValues U).prodCongr (.refl ℝ (Fin q → ℝ)) (S (hU.unknowns.symm x.1, x.2)) +
      (J₀.compLpL 2 volume).prodMap (pairI q) ((turnValues U).prodCongr (.refl ℝ (Fin q → ℝ))
        (S (hU.unknowns.symm (onUnknowns R J₀ C x.1), pairI p x.2)))) =
    (turnValues U).prodCongr (.refl ℝ (Fin q → ℝ)) (S (hU.unknowns.symm x.1, x.2) -
      (z / 2 : ℝ) • (S (hU.unknowns.symm x.1, x.2) + (fibreMul volume 2 J).prodMap (pairI q)
        (S (J' (hU.unknowns.symm x.1), pairI p x.2))))
  rw [h6, h7, map_sub, map_smul, map_add]

end Bordered

/-- The terms of operators which commute. -/
private theorem mul_add_mul_comm {u c v w : H →L[ℝ] H}
    (h : CommutesUpTo R (.const ℝ u) (.const ℝ c)) (h' : CommutesUpTo R (.const ℝ v) (.const ℝ w))
    (hR : IsInverse R) (huv : u * v = v * u) : u * w + c * v = v * c + w * u := by
  have h1 : BoundedContinuousFunction.const ℝ u * .const ℝ v = .const ℝ v * .const ℝ u :=
    BoundedContinuousFunction.ext fun _ => huv
  have h2 := h.mul h'
  rw [h1] at h2
  exact DFunLike.congr_fun (h2.term_unique (h'.mul h) hR) (0 : ℝ)

private theorem sub_mul_inv_comm {A : Type*} [Ring A] {u v : Aˣ} {c w : A} (h : u * v = v * u)
    (h' : u * w + c * v = v * c + w * u) (β : A) :
    (v * ((u * β - c) * u⁻¹.1) - w) * v⁻¹.1 = (u * ((v * β - w) * v⁻¹.1) - c) * u⁻¹.1 := by
  have h1 (a b : Aˣ) (x y : A) : (a * ((b * β - x) * b⁻¹.1) - y) * a⁻¹.1 =
      (a * b * β - (a * x + y * b)) * (a * b)⁻¹.1 := by
    have h2 : y * a⁻¹.1 = y * b * (a * b)⁻¹.1 := by simp [mul_assoc]
    rw [sub_mul, h2]
    simp only [mul_inv_rev, Units.val_mul]
    noncomm_ring
  rw [h1, h1, ← h', ← Units.val_mul, ← Units.val_mul, h]

/-- Limits which are turned twice. -/
private theorem turnedLimit_comm {u v : (H →L[ℝ] H)ˣ} {c w : H →L[ℝ] H}
    (h : IsTurn R (constTurn u) (.const ℝ c)) (h' : IsTurn R (constTurn v) (.const ℝ w))
    (hR : IsInverse R) (huv : u * v = v * u) (β : H →L[ℝ] H) :
    turnedLimit v w (turnedLimit u c β) = turnedLimit u c (turnedLimit v w β) :=
  have h1 : CommutesUpTo R (.const ℝ u.1) (.const ℝ c) := fun f => (h.comm f).symm
  have h2 : CommutesUpTo R (.const ℝ v.1) (.const ℝ w) := fun f => (h'.comm f).symm
  sub_mul_inv_comm huv (mul_add_mul_comm h1 h2 hR (congrArg Units.val huv)) β

/-- Turns which commute with the complex structure of the values respect that of the unknowns. -/
private theorem unknowns_onUnknowns {v : (H →L[ℝ] H)ˣ} {w : H →L[ℝ] H} (hJ : IsComplexFor R J₀ C)
    (hv : IsTurn R (constTurn v) (.const ℝ w)) (hR : IsInverse R) (h : J₀ * v.1 = v.1 * J₀)
    (f : SquarePaths H) :
    hv.unknowns (onUnknowns R J₀ C f) = onUnknowns R J₀ C (hv.unknowns f) := by
  refine hR.injective ?_
  have h1 (f) : R (hv.unknowns f) = v.1.compLpL 2 volume (R f) :=
    (hv.comm f).symm.trans (fibreMul_const _ _)
  have h2 : J₀ ∘L v.1 = v.1 ∘L J₀ := h
  rw [h1, hJ.apply_onUnknowns, hJ.apply_onUnknowns, h1, compLpL_compLpL, compLpL_compLpL, h2]

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **The signs of operators which become complex linear** for a path `J` of complex structures that
is turned to the constant one `J₀`.  Turns which keep the signs and commute with the complex
structures change the signs of all limits in the same way. -/
theorem IsGreenLine.exists_linear_of_turn (h : IsGreenLine hσ R β τ)
    (hJ : IsComplexFor R J₀ C) {u : 𝓛 → unitInterval → (H →L[ℝ] H)ˣ}
    {c : 𝓛 → unitInterval → H →L[ℝ] H} {j : 𝓛 → H →L[ℝ] H}
    (huc : ∀ s, IsTurnPath σ R (g₀ := fun z => ((u s z).1, c s z))
      (g₁ := fun z => ((u s z).1, c s z)) (γ := fun z => constTurn (u s z))
      (c := fun z => .const ℝ (c s z)))
    (hj : ∀ s, (u s 1).1 * j s = J₀ * (u s 1).1)
    (hb : ∀ s, StaysBelow R (.const ℝ (j s)) (greenOperator R (.const ℝ (β s)))) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧
      (∀ {s t} {U : unitInterval → (ℝ →ᵇ H →L[ℝ] H)ˣ} {B J},
      IsTurnPath σ R (g₀ := fun z => ((u s z).1, c s z)) (g₁ := fun z => ((u t z).1, c t z))
        (γ := fun z => U z) (c := B) →
        (U 1).1 * J = .const ℝ J₀ * (U 1).1 → ∀ {p q}
        {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
          corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible → BecomesLinear R J S →
            τ s t S = ρ s * ρ t) ∧
      (IsInverse R → ∀ {φ} {v : (H →L[ℝ] H)ˣ} {w} (hv : IsTurn R (constTurn v) (.const ℝ w)),
        KeepsLine φ hv.unknowns (turnValues (constTurn v))
          (fun s t => greenHull σ R (β s) (β t)) τ → (∀ s, β (φ s) = turnedLimit v w (β s)) →
        (∀ s, u (φ s) = u s ∧ c (φ s) = c s ∧ ∀ z, u s z * v = v * u s z) → J₀ * v.1 = v.1 * J₀ →
          ∀ s t, ρ (φ s) * ρ (φ t) = ρ s * ρ t) := by
  obtain ⟨τ', h1, h2, h2'⟩ := h.exists_turned_kept huc
  have h3 (s z) : IsBelow (linearised R J₀ C z
      (withoutBorder (greenOperator R (.const ℝ (turnedLimit (u s 1) (c s 1) (β s)))))) := by
    have h3 := (hb s).becomesLinear.isBelow hJ ((huc s).isTurn 1) (by
      ext1 t
      exact hj s) z
    have h4 : turned R (constTurn (u s 1)) (.const ℝ (c s 1))
        (withoutBorder (greenOperator R (.const ℝ (β s)))) =
          withoutBorder (greenOperator R (.const ℝ (turnedLimit (u s 1) (c s 1) (β s)))) := by
      refine (eq_withoutBorder _).trans (congrArg withoutBorder ?_)
      rw [corner_turned, ← turnedTerm_constTurn]
      exact ((huc s).isTurn 1).greenOperator_turnedTerm _
    rwa [h4] at h3
  obtain ⟨ρ, hρ, h4, h5⟩ := h1.exists_linear hJ h3
  refine ⟨ρ, hρ, fun {s t U B J} hU hJ' {p q S} hp hq hS hi hb => ?_,
    fun hR {φ v w} hv hk hβ hφ hJv s t => ?_⟩
  · rw [← h2 hU hS hi]
    exact h4 hp hq (hU.corner_turned_mem 1 hS) ((hU.isTurn 1).isInvertible_turned hi)
      (hb.isBelow hJ (hU.isTurn 1) hJ')
  · refine h5 (h2' hk fun {z s t T} hT => ?_) (unknowns_onUnknowns hJ hv hR hJv) (fun f => ?_) s t
    · have h6 := hv.comp_comp_mem_of_const hT
      rw [turnedLimit_comm ((huc s).isTurn z) hv hR ((hφ s).2.2 z),
        turnedLimit_comm ((huc t).isTurn z) hv hR ((hφ t).2.2 z), ← hβ, ← hβ] at h6
      rwa [(hφ s).1, (hφ t).1, (hφ s).2.1, (hφ t).2.1]
    · have h6 (f) : turnValues (constTurn v) f = v.1.compLpL 2 volume f := fibreMul_const _ _
      have h7 : v.1 ∘L J₀ = J₀ ∘L v.1 := hJv.symm
      rw [h6, h6, compLpL_compLpL, compLpL_compLpL, h7]

end FurtherProofs.InstantonKnot
