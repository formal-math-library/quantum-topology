/-
Jordan type (m, m) and conjugacy to the standard shift.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.LinearAlgebra.TwoBlockJordanType

/-!
# Jordan type `(m, m)` and the standard shift

Over `ℂ` an endomorphism has Jordan type `(m, m)` exactly when it is conjugate to the shift with
two blocks of size `m`.

## Main results

* `Module.End.hasTwoBlockJordanType_iff_exists_shift`
-/

namespace Module.End

open CautisKamnitzer

/-- The shift sends the first coordinate vector of a block to zero. -/
theorem shift_single_zero {m : ℕ} (i : Fin 2) (j : Fin m) (h : (j : ℕ) = 0) :
    shift ℂ m (Pi.single (i, j) (1 : ℂ)) = 0 := by
  funext p
  show dite _ _ _ = _
  split
  · refine Pi.single_eq_of_ne (fun he => ?_) _
    have := congrArg (fun q : Fin 2 × Fin m => (q.2 : ℕ)) he
    simp at this
    omega
  · rfl

/-- The shift sends a later coordinate vector of a block to the one before it. -/
theorem shift_single_succ {m : ℕ} (i : Fin 2) (j j' : Fin m) (h : (j' : ℕ) = (j : ℕ) + 1) :
    shift ℂ m (Pi.single (i, j') (1 : ℂ)) = Pi.single (i, j) 1 := by
  funext p
  obtain ⟨a, c⟩ := p
  show dite _ _ _ = _
  split
  · next hc =>
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, h, add_left_inj]
  · next hc =>
    refine (Pi.single_eq_of_ne (M := fun _ : Fin 2 × Fin m => ℂ) (fun he => ?_) _).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hc (h ▸ j'.isLt)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An endomorphism of Jordan type `(m, m)` is the standard shift, transported by an equivalence,
and conversely. -/
theorem hasTwoBlockJordanType_iff_exists_shift {f : Module.End ℂ V} {m : ℕ} :
    f.HasTwoBlockJordanType m ↔
      ∃ e : (Fin 2 × Fin m → ℂ) ≃ₗ[ℂ] V, ∀ v, e (shift ℂ m v) = f (e v) := by
  constructor
  · rintro ⟨b, h0, h1⟩
    refine ⟨b.equivFun.symm, fun v => ?_⟩
    suffices b.equivFun.symm.toLinearMap ∘ₗ shift ℂ m = f ∘ₗ b.equivFun.symm.toLinearMap from
      LinearMap.congr_fun this v
    refine (Pi.basisFun ℂ (Fin 2 × Fin m)).ext fun ⟨i, j⟩ => ?_
    have hb : ∀ p, b.equivFun.symm (Pi.single p 1) = b p := fun p =>
      b.equivFun.injective (by simp [Pi.single_apply, eq_comm])
    simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, LinearEquiv.coe_coe, hb]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [shift_single_zero i j hj, map_zero, h0 i j hj]
    · have hj' : (j : ℕ) = ((⟨(j : ℕ) - 1, by omega⟩ : Fin m) : ℕ) + 1 := by simp; omega
      rw [shift_single_succ i _ j hj', hb, h1 i _ j hj']
  · rintro ⟨e, he⟩
    refine ⟨(Pi.basisFun ℂ _).map e, fun i j hj => ?_, fun i j j' hj => ?_⟩
    · rw [Module.Basis.map_apply, Pi.basisFun_apply, ← he, shift_single_zero i j hj, map_zero]
    · rw [Module.Basis.map_apply, Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply,
        ← he, shift_single_succ i j j' hj]

end Module.End
