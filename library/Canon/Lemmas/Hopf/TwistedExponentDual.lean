import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.TwistedExponent

/-!
# The exponent of Etingof and Gelaki of the dual Hopf algebra

The twisted Sweedler powers of the dual of a finite free Hopf algebra are the transposes of those of
the Hopf algebra. So the two exponents agree.

## Main results

* `Hopf.Dual.twistedSweedlerPower_apply`.
* `Hopf.Dual.twistedExponent_eq`.
-/

open TensorProduct WithConv

namespace Hopf.Dual

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Module.Free R H]
  [Module.Finite R H] (hH : Function.Bijective (HopfAlgebra.antipode R : H → H))
  (hD : Function.Bijective (HopfAlgebra.antipode R : Dual R H → Dual R H))

/-- The convolution product of transposes is the transpose of the convolution product. -/
theorem convMul_apply_of_transpose {F G : Dual R H →ₗ[R] Dual R H} {F' G' : H →ₗ[R] H}
    (hF : ∀ f x, F f x = f (F' x)) (hG : ∀ f x, G f x = f (G' x)) (f : Dual R H) (x : H) :
    (toConv F * toConv G).ofConv f x = f ((toConv F' * toConv G').ofConv x) := by
  refine Eq.trans ?_ (dualDistrib_comul R H f (TensorProduct.map F' G' (Coalgebra.comul x)))
  change LinearMap.mul' R (Dual R H) (TensorProduct.map F G (comul R H f)) x = _
  induction comul R H f with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_apply, hs, ht]
  | tmul a b =>
    refine (mul_apply_eq_dualDistrib (F a) (G b) x).trans ?_
    induction Coalgebra.comul (R := R) x with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul y z => simp [hF, hG]

/-- The twisted powers of the dual are transposes. -/
theorem twistedSweedlerPower_apply (n : ℕ) (f : Dual R H) (x : H) :
    twistedSweedlerPower R (Dual R H) hD n f x = f (twistedSweedlerPower R H hH n x) := by
  have h1 (f : Dual R H) (x : H) : (LinearEquiv.ofBijective (HopfAlgebra.antipode R) hD).symm f x =
      f ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hH).symm x) := by
    have h : (LinearEquiv.ofBijective (HopfAlgebra.antipode R) hD).symm f = (linearEquiv R H).symm
        (linearEquiv R H f ∘ₗ
          (LinearEquiv.ofBijective (HopfAlgebra.antipode R) hH).symm.toLinearMap) :=
      (LinearEquiv.symm_apply_eq _).2 (ext fun y =>
        congrArg f ((LinearEquiv.ofBijective _ hH).symm_apply_apply y).symm)
    rw [h]
    rfl
  have hpow (m : ℕ) (f : Dual R H) (x : H) :
      (((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hD).symm.toLinearMap :
        Module.End R (Dual R H)) ^ m) f x =
      f ((((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hH).symm.toLinearMap :
        Module.End R H) ^ m) x) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ]
      exact (h1 _ _).trans (ih _)
  induction n generalizing f x with
  | zero =>
    change algebraMap R (Dual R H) (f 1) x = f (algebraMap R H (Coalgebra.counit (R := R) x))
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  | succ n ih => exact convMul_apply_of_transpose ih (hpow _) f x

/-- **The exponent of the dual Hopf algebra** is the exponent. -/
theorem twistedExponent_eq : twistedExponent R (Dual R H) hD = twistedExponent R H hH := by
  have key (n : ℕ) : twistedExponent R (Dual R H) hD ∣ n ↔ twistedExponent R H hH ∣ n := by
    rw [twistedExponent_dvd_iff, twistedExponent_dvd_iff]
    refine ⟨fun h x => (Module.Free.chooseBasis R H).ext_elem fun i => ?_,
      fun h f => ext fun x => ?_⟩
    · let c : Dual R H := (linearEquiv R H).symm ((Module.Free.chooseBasis R H).coord i)
      have hc : c (twistedSweedlerPower R H hH n x) = (c 1 • (1 : Dual R H)) x :=
        (twistedSweedlerPower_apply hH hD n c x).symm.trans
          (congrArg (fun d : Dual R H => d x) (h c))
      refine hc.trans ?_
      simp [c, mul_comm]
    · rw [twistedSweedlerPower_apply hH, h]
      change _ = (f 1 • (1 : Dual R H)) x
      simp [mul_comm]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

end Hopf.Dual
