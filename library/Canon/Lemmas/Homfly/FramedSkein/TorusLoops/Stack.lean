/-
Stacks of loops on the torus.
-/
import Canon.Lemmas.Goldman.Turaev.MulAbove
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Element
import Mathlib.Algebra.Group.End

/-!
# Products of elements of loops

Two loops, one of which lies above the other, form one loop on the union of their slots.  Its
element is the product of their elements, the upper one first.

## Main results

* `Homfly.TorusLoop.isLoop_append`, `Homfly.TorusLoop.element_mul`,
  `Homfly.TorusLoop.element_mul'`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n₁ n₂ : ℕ} {π₁ : Equiv.Perm (Fin n₁)} {π₂ : Equiv.Perm (Fin n₂)}
  {y₁ h₁ : Fin n₁ → ℝ → ℝ} {y₂ h₂ : Fin n₂ → ℝ → ℝ}

/-- The monodromy of the union of two loops. -/
def stackPerm (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂)) :
    Equiv.Perm (Fin (n₁ + n₂)) :=
  finSumFinEquiv.permCongrHom (Equiv.Perm.sumCongrHom _ _ (π₁, π₂))

/-- The powers of the monodromy of a union on the slots of the first loop. -/
theorem stackPerm_zpow_castAdd (k : ℤ) (a : Fin n₁) :
    (stackPerm π₁ π₂ ^ k) (Fin.castAdd n₂ a) = Fin.castAdd n₂ ((π₁ ^ k) a) := by
  rw [stackPerm, ← map_zpow, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  simp

/-- The powers of the monodromy of a union on the slots of the second loop. -/
theorem stackPerm_zpow_natAdd (k : ℤ) (b : Fin n₂) :
    (stackPerm π₁ π₂ ^ k) (Fin.natAdd n₁ b) = Fin.natAdd n₁ ((π₂ ^ k) b) := by
  rw [stackPerm, ← map_zpow, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  simp

/-- The monodromy of a union on the slots of the first loop. -/
theorem stackPerm_castAdd (a : Fin n₁) :
    stackPerm π₁ π₂ (Fin.castAdd n₂ a) = Fin.castAdd n₂ (π₁ a) := by
  simpa using stackPerm_zpow_castAdd (π₁ := π₁) (π₂ := π₂) 1 a

/-- The monodromy of a union on the slots of the second loop. -/
theorem stackPerm_natAdd (b : Fin n₂) :
    stackPerm π₁ π₂ (Fin.natAdd n₁ b) = Fin.natAdd n₁ (π₂ b) := by
  simpa using stackPerm_zpow_natAdd (π₁ := π₁) (π₂ := π₂) 1 b

/-- Two loops without common points form a loop. -/
theorem isLoop_append (H₁ : IsLoop π₁ y₁ h₁) (H₂ : IsLoop π₂ y₂ h₂)
    (hne : ∀ θ a b, Circle.exp (y₁ a θ) = Circle.exp (y₂ b θ) → h₁ a θ ≠ h₂ b θ) :
    IsLoop (stackPerm π₁ π₂) (Fin.append y₁ y₂) (Fin.append h₁ h₂) where
  contDiff_y c := by
    induction c using Fin.addCases <;> simp [H₁.contDiff_y, H₂.contDiff_y]
  contDiff_h c := by
    induction c using Fin.addCases <;> simp [H₁.contDiff_h, H₂.contDiff_h]
  inj θ c c' he hz := by
    induction c using Fin.addCases <;> induction c' using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at he hz
    · rw [H₁.inj θ _ _ he hz]
    · exact absurd hz (hne θ _ _ he)
    · exact absurd hz.symm (hne θ _ _ he.symm)
    · rw [H₂.inj θ _ _ he hz]
  shift_y c θ := by
    induction c using Fin.addCases <;>
      simp [stackPerm_castAdd, stackPerm_natAdd, H₁.shift_y, H₂.shift_y]
  shift_h c θ := by
    induction c using Fin.addCases <;>
      simp [stackPerm_castAdd, stackPerm_natAdd, H₁.shift_h, H₂.shift_h]

/-- Bases of two loops give a base of their union. -/
theorem isBase_append {m₁ m₂ : ℕ} {f₁ : Fin m₁ → Fin n₁} {f₂ : Fin m₂ → Fin n₂}
    (hf₁ : IsBase π₁ f₁) (hf₂ : IsBase π₂ f₂) :
    IsBase (stackPerm π₁ π₂) (Fin.append (fun c => Fin.castAdd n₂ (f₁ c))
      fun c => Fin.natAdd n₁ (f₂ c)) := by
  intro k
  induction k using Fin.addCases with
  | left k =>
    obtain ⟨c, ⟨q, hq⟩, hu⟩ := hf₁ k
    refine ⟨Fin.castAdd m₂ c, ⟨q, by simp [stackPerm_zpow_castAdd, hq]⟩, fun c' hc' => ?_⟩
    induction c' using Fin.addCases with
    | left c' =>
      obtain ⟨r, hr⟩ := hc'
      simp only [Fin.append_left, stackPerm_zpow_castAdd] at hr
      rw [hu c' ⟨r, Fin.castAdd_injective _ _ hr⟩]
    | right c' =>
      obtain ⟨r, hr⟩ := hc'
      simp only [Fin.append_right, stackPerm_zpow_natAdd] at hr
      exact absurd hr.symm (by simp [Fin.ext_iff]; omega)
  | right k =>
    obtain ⟨c, ⟨q, hq⟩, hu⟩ := hf₂ k
    refine ⟨Fin.natAdd m₁ c, ⟨q, by simp [stackPerm_zpow_natAdd, hq]⟩, fun c' hc' => ?_⟩
    induction c' using Fin.addCases with
    | left c' =>
      obtain ⟨r, hr⟩ := hc'
      simp only [Fin.append_left, stackPerm_zpow_castAdd] at hr
      exact absurd hr (by simp [Fin.ext_iff]; omega)
    | right c' =>
      obtain ⟨r, hr⟩ := hc'
      simp only [Fin.append_right, stackPerm_zpow_natAdd] at hr
      rw [hu c' ⟨r, Fin.natAdd_injective _ _ hr⟩]

/-- The period of a slot of the first loop in the union. -/
theorem period_castAdd (a : Fin n₁) :
    Function.minimalPeriod (stackPerm π₁ π₂) (Fin.castAdd n₂ a) = Function.minimalPeriod π₁ a := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  show (⇑(stackPerm π₁ π₂))^[k] _ = _ ↔ (⇑π₁)^[k] a = a
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← zpow_natCast, stackPerm_zpow_castAdd,
    (Fin.castAdd_injective _ _).eq_iff, zpow_natCast]

/-- The period of a slot of the second loop in the union. -/
theorem period_natAdd (b : Fin n₂) :
    Function.minimalPeriod (stackPerm π₁ π₂) (Fin.natAdd n₁ b) = Function.minimalPeriod π₂ b := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  show (⇑(stackPerm π₁ π₂))^[k] _ = _ ↔ (⇑π₂)^[k] b = b
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← zpow_natCast, stackPerm_zpow_natAdd,
    (Fin.natAdd_injective _ _).eq_iff, zpow_natCast]

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **The product of two loops**, the first above the second. -/
theorem element_mul (H₁ : IsLoop π₁ y₁ h₁) (H₂ : IsLoop π₂ y₂ h₂)
    (h : ∀ θ i j, h₂ j θ < h₁ i θ) :
    (element a z δ H₁ * element a z δ H₂ : FramedSkeinAlgebra Surface.torusOrientation a z δ) =
      element a z δ (isLoop_append H₁ H₂ fun θ i j _ => (h θ i j).ne') := by
  set H := isLoop_append H₁ H₂ fun θ i j _ => (h θ i j).ne'
  obtain ⟨ε, hε⟩ := exists_width H
  have hε₁ : IsWidth y₁ h₁ ε := ⟨hε.1, hε.2.1, fun θ i j τ hz hτ he =>
    Fin.castAdd_injective _ n₂ (hε.2.2 θ _ _ τ (by simpa using hz) hτ (by simpa using he))⟩
  have hε₂ : IsWidth y₂ h₂ ε := ⟨hε.1, hε.2.1, fun θ i j τ hz hτ he =>
    Fin.natAdd_injective _ n₁ (hε.2.2 θ _ _ τ (by simpa using hz) hτ (by simpa using he))⟩
  have hf₁ := existsUnique_sameCycle_cycleMin π₁
  have hf₂ := existsUnique_sameCycle_cycleMin π₂
  have hf := isBase_append (π₁ := π₁) (π₂ := π₂) hf₁ hf₂
  have e : (fun c => band (stackPerm π₁ π₂) (Fin.append y₁ y₂) (Fin.append h₁ h₂) ε
      (Fin.append (fun c => Fin.castAdd n₂ (cycleMin π₁ c))
        (fun c => Fin.natAdd n₁ (cycleMin π₂ c)) c)) =
      Fin.append (fun c => band π₁ y₁ h₁ ε (cycleMin π₁ c))
        fun c => band π₂ y₂ h₂ ε (cycleMin π₂ c) := by
    funext c p
    induction c using Fin.addCases <;> simp [band, angle, period_castAdd, period_natAdd]
  have hu := e ▸ isBandFamily H hε hf
  rw [← mk_eq_element H₁ (mk_eq_loopClass H₁ hε₁ hf₁),
    ← mk_eq_element H₂ (mk_eq_loopClass H₂ hε₂ hf₂), ← mk_eq_element H (mk_eq_loopClass H hε hf)]
  refine (Goldman.mul_mk_of_above _ _ ?_ hu).trans (FramedSkein.mk_congr _ a z δ ?_)
  · rintro p ⟨i, s, t, -, rfl⟩ q ⟨j, s', t', -, rfl⟩ he
    simp only [band, Prod.mk.injEq] at he
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 he.1
    show h₂ _ _ < h₁ _ _
    rw [hl, (add_turns H₁ _ _ l).2]
    exact h _ _ _
  · congr 1
    exact e.symm

/-- The product of two loops, the second above the first. -/
theorem element_mul' (H₁ : IsLoop π₁ y₁ h₁) (H₂ : IsLoop π₂ y₂ h₂)
    (h : ∀ θ i j, h₁ i θ < h₂ j θ) :
    (element a z δ H₂ * element a z δ H₁ : FramedSkeinAlgebra Surface.torusOrientation a z δ) =
      element a z δ (isLoop_append H₁ H₂ fun θ i j _ => (h θ i j).ne) := by
  rw [element_mul H₂ H₁ fun θ j i => h θ i j]
  refine element_congr (loopClass_relabel _ finAddFlip _ (fun c θ => ?_) fun c θ => ?_).symm
  all_goals induction c using Fin.addCases <;> simp

end Homfly.TorusLoop
