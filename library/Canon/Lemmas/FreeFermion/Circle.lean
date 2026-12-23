import Canon.Lemmas.FreeFermion.Excision
import Canon.Lemmas.FreeFermion.Descent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A circle of momenta over a space

The point `-1` of the circle is fixed by inversion, so the phases on `X × S¹` split off those on
`X`, and the rest are phases on the suspension of `X`.

## Main results

* `FreeFermion.circleSplit`: phases on a product with a circle of momenta.
-/

namespace FreeFermion

open Relative

variable {G : Symm} {X : Type} [TopologicalSpace X]

/-- The inversion of the circle. -/
noncomputable def circInv : C(Circle, Circle) := ⟨Inv.inv, continuous_inv⟩

/-- The point `-1` of the circle. -/
noncomputable def antipode : Circle := Circle.exp Real.pi

/-- The point `-1` is fixed by inversion. -/
theorem antipode_inv : antipode⁻¹ = antipode :=
  (Circle.exp_neg _).symm.trans (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)

/-- The interval wound once round the circle. -/
noncomputable def wind : C(SI, Circle) :=
  ⟨fun t => Circle.exp (Real.pi * t), by fun_prop⟩

/-- Winding turns the sign into inversion. -/
theorem wind_neg (t : SI) : wind (siAct (-1) t) = (wind t)⁻¹ := by
  show Circle.exp _ = (Circle.exp _)⁻¹
  rw [← Circle.exp_neg]
  simp [siAct]

/-- Exactly the ends go to `-1`. -/
theorem wind_eq_antipode (t : SI) : wind t = antipode ↔ |(t : ℝ)| = 1 := by
  refine Circle.exp_eq_exp.trans ⟨fun ⟨m, hm⟩ => ?_, fun h => ?_⟩
  · have e : (t : ℝ) = ((1 + 2 * m : ℤ) : ℝ) :=
      mul_left_cancel₀ Real.pi_ne_zero (hm.trans (by push_cast; ring))
    have lo : (-1 : ℤ) ≤ 1 + 2 * m := by exact_mod_cast e ▸ t.2.1
    have hi : 1 + 2 * m ≤ (1 : ℤ) := by exact_mod_cast e ▸ t.2.2
    rcases (by omega : m = 0 ∨ m = -1) with rfl | rfl <;> simp [e]
  · rcases abs_eq zero_le_one |>.1 h with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨-1, by rw [h]; push_cast; ring⟩

/-- Winding is injective inside the interval. -/
theorem wind_injOn : Set.InjOn wind {t : SI | |(t : ℝ)| ≠ 1} := fun s hs t ht h => by
  have mem : ∀ r : SI, |(r : ℝ)| ≠ 1 → Real.pi * (r : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := fun r hr =>
    have h' : -1 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun e => hr (by rw [← e]; simp)
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, r.2.2]⟩
  exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero
    (Circle.exp_injOn_Ioc (by linarith) (mem s hs) (mem t ht) h))

/-- Winding is onto. -/
theorem wind_surjective : Function.Surjective wind := fun z => by
  have h := Complex.arg_mem_Ioc (z : ℂ)
  refine ⟨⟨Complex.arg (z : ℂ) / Real.pi, ?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ Real.pi_pos]; linarith [h.1]
  · rw [div_le_one Real.pi_pos]; exact h.2
  · show Circle.exp (Real.pi * (Complex.arg (z : ℂ) / Real.pi)) = z
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]

/-- The space as the slice over `-1`. -/
theorem isRetract_slice (G : Symm) (τ : C(X, X)) :
    IsRetract (momAct G (τ.prodMap circInv)) (momAct G τ)
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X antipode))
      ⟨Prod.fst, continuous_fst⟩ {p : X × Circle | p.2 = antipode} := by
  refine ⟨fun i x => ?_, fun i p => ?_, fun x => rfl, fun p hp => Prod.ext rfl hp.symm,
    fun _ => rfl⟩
  · cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
    exact Prod.ext rfl antipode_inv.symm
  · cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
    rfl

/-- Phases relative to the slice are phases of the suspension. -/
noncomputable def windEquiv [CompactSpace X] [T2Space X] (G : Symm) (τ : C(X, X)) :
    Phases G (momAct G (τ.prodMap circInv)) {p : X × Circle | p.2 = antipode} ≃+
      Phases G (momAct G (τ.prodMap (siAct (-1)))) (suspSet ∅) :=
  excise (Y := suspSet (∅ : Set X))
    (by
      simp only [suspSet, Set.mem_empty_iff_false, false_or]
      exact isClosed_eq (continuous_subtype_val.comp continuous_snd).abs continuous_const)
    (isClosed_eq continuous_snd continuous_const)
    (fun i p hp => by
      cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
      · exact hp
      · exact Or.inr (by simpa [siAct] using hp.resolve_left id))
    (fun i p hp => by
      cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
      · exact hp
      · exact (congrArg Inv.inv hp).trans antipode_inv)
    ((ContinuousMap.id X).prodMap wind)
    ⟨fun i p => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
        exact Prod.ext rfl (wind_neg p.2),
      fun p hp => (wind_eq_antipode p.2).2 (hp.resolve_left id)⟩
    (fun p hp => Or.inr ((wind_eq_antipode p.2).1 hp))
    (fun p hp q hq h => Prod.ext (congrArg Prod.fst h :)
      (wind_injOn (fun e => hp (Or.inr e)) (fun e => hq (Or.inr e)) (congrArg Prod.snd h :)))
    fun p _ => ⟨(p.1, (wind_surjective p.2).choose),
      Prod.ext rfl (wind_surjective p.2).choose_spec⟩

/-- **Phases on a product with a circle of momenta.** -/
noncomputable def circleSplit [CompactSpace X] [T2Space X] (G : Symm) (τ : C(X, X)) :
    Phases G (momAct G (τ.prodMap circInv)) ∅ ≃+
      Phases G (momAct G τ) ∅ × Phases G (momAct G (τ.prodMap (siAct (-1)))) (suspSet ∅) :=
  (retractSplit (isRetract_slice G τ)).trans
    ((AddEquiv.refl _).prodCongr (windEquiv G τ))

end FreeFermion
