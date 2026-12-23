/-
The functions on `ℤ/2 × ℤ/2` over a power series ring do not reduce to an enveloping algebra.
-/
import Canon.Lemmas.Hadic.EnvelopingLimit
import Canon.Lemmas.Hadic.QuadRibbon

/-!
# The reduction modulo `h` of the functions on `ℤ/2 × ℤ/2`

The algebra `Hadic.QuadFun k` of functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧` is a
topological Hopf algebra that is topologically free of rank `4`
(`Hadic.QuadFun.isTopologicallyFree`).  Over a field `k` in which `2 ≠ 0` its reduction modulo
`h`, the algebra of functions with values in `k`, has no primitive element but zero, since the
group has no additive character but zero; so it is not the enveloping algebra of a Lie algebra
with the elements of the Lie algebra primitive (`Hadic.QuadFun.not_primitive_lifts`).
-/

open PowerSeries

namespace Hadic.QuadFun

/-- The algebra of functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧` is topologically free. -/
theorem isTopologicallyFree (k : Type*) [CommRing k] [Nontrivial k] :
    IsTopologicallyFree k (QuadFun k) :=
  isTopologicallyFree_of_linearEquiv_pi k (LinearEquiv.refl k⟦X⟧ (Quad → k⟦X⟧))

variable {k : Type*} [Field k]

/-- A function on `ℤ/2 × ℤ/2` whose coproduct is `a ⊗̂ 1 + 1 ⊗̂ a` modulo `h` is a multiple of
`h`, when `2 ≠ 0` in `k`: its values modulo `h` are additive on a group of exponent `2`. -/
theorem exists_eq_X_smul_of_comul (h2 : (2 : k) ≠ 0) {a : QuadFun k}
    (ha : ∃ c : completedTensor k (QuadFun k) (QuadFun k),
      comul k a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c) :
    ∃ b : QuadFun k, a = (X : k⟦X⟧) • b := by
  obtain ⟨c, hc⟩ := ha
  have hadd : ∀ p q : Quad, constantCoeff (a (p + q)) =
      constantCoeff (a p) + constantCoeff (a q) := fun p q => by
    have h := congrArg (completedTensorForm k (LinearMap.proj p) (LinearMap.proj q)) hc
    rw [completedTensorForm_proj_comul, map_add, map_add, completedTensorForm_tmul,
      completedTensorForm_tmul, map_smul, smul_eq_mul] at h
    have h' := congrArg constantCoeff h
    simpa using h'
  have h0 : constantCoeff (a 0) = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hpp : ∀ p : Quad, p + p = 0 := by decide
  have hval : ∀ p : Quad, constantCoeff (a p) = 0 := fun p => by
    have h := hadd p p
    rw [hpp, h0, ← two_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h2
  choose b hb using fun p => X_dvd_iff.mpr (hval p)
  exact ⟨b, funext fun p => hb p⟩

/-- The reduction modulo `h` of the functions on `ℤ/2 × ℤ/2` is not an enveloping algebra with
its elements of the Lie algebra primitive, when `2 ≠ 0` in `k`: there is no surjective ring
homomorphism onto the enveloping algebra of a Lie algebra, compatible with the scalars of `k`
and with kernel the multiples of `h`, under which the coproduct of every element over an element
of the Lie algebra is `a ⊗̂ 1 + 1 ⊗̂ a` modulo `h`. -/
theorem not_primitive_lifts (h2 : (2 : k) ≠ 0) {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤]
    (π : QuadFun k →+* UniversalEnvelopingAlgebra k 𝔤)
    (hlin : ∀ (c : k) (a : QuadFun k), π ((C c : k⟦X⟧) • a) = c • π a)
    (hsurj : Function.Surjective π)
    (hker : ∀ a : QuadFun k, π a = 0 ↔ ∃ b : QuadFun k, a = (X : k⟦X⟧) • b) :
    ¬ ∀ (x : 𝔤) (a : QuadFun k), π a = UniversalEnvelopingAlgebra.ι k x →
      ∃ c : completedTensor k (QuadFun k) (QuadFun k),
        comul k a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c := by
  intro hprim
  obtain ⟨c, v, hcv⟩ := exists_eq_C_smul_one_add_X_smul π hlin hsurj hker
    (fun x a ha => exists_eq_X_smul_of_comul h2 (hprim x a ha)) (dirac k 0)
  have h0 := congrArg (fun f : QuadFun k => constantCoeff (f 0)) hcv
  have h1 := congrArg (fun f : QuadFun k => constantCoeff (f (1, 0))) hcv
  simp only [dirac_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    map_add, constantCoeff_C, map_mul, constantCoeff_X, zero_mul, add_zero, if_true, map_one]
    at h0 h1
  rw [if_neg (by decide), map_zero] at h1
  rw [← h1] at h0
  exact one_ne_zero h0

end Hadic.QuadFun
