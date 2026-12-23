import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanPart
import Canon.RootSystem.Alcove

/-!
# The shifted reflections

The proofs write the dot action of a simple reflection `s_i` in the numbers `(λ | α_j)` of a weight
`λ`, and allow these numbers to lie in any commutative ring. On integral weights this is the
official dot action of `s_i`, and over a field of characteristic zero it is the only affine map with
this property.

## Main statements

* `Published2.Links.RootSystem.dotReflection_eq_dotAction`
* `Published2.Links.RootSystem.eq_dotReflection_of_dotAction`
-/

namespace Published2.Links.RootSystem

open Published2.Links.QuantumGroup (cartanDatum)
open Canon.FormalQuantumGroup (dotReflection)

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The numbers `(x | α_j) = d_j ⟨x, α_j^∨⟩` of an integral weight `x`, in a commutative ring. -/
def rootNumbers (k : Type*) [CommRing k] (x : I → ℤ) : I → k := fun j => ((D.d j * x j : ℤ) : k)

/-- **The shifted reflections agree on integral weights.** The shifted reflection of the proofs
sends the numbers `(x | α_j)` of an integral weight `x` to those of the official `s_i · x`, in any
commutative ring. -/
theorem dotReflection_eq_dotAction (k : Type*) [CommRing k] (i : I) (x : I → ℤ) :
    dotReflection D i (rootNumbers D k x) =
      rootNumbers D k ((cartanDatum D).dotAction ((cartanDatum D).simpleReflection i) x) := by
  refine (Canon.FormalQuantumGroup.dotReflection_intCast D i x).trans (funext fun j => ?_)
  simp only [rootNumbers, QuantumGroup.CartanDatum.dotAction,
    QuantumGroup.CartanDatum.simpleReflection, QuantumGroup.CartanDatum.rho,
    QuantumGroup.CartanDatum.simpleRoot, Canon.CartanDatum.weightLattice, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Published2.Links.QuantumGroup.cartan_cartanDatum]
  congr 2
  ring

/-- **The shifted reflection of the proofs is determined by the official dot action.** Over a field
of characteristic zero it is the only affine map that sends the numbers `(x | α_j)` of each integral
weight `x` to those of the official `s_i · x`. -/
theorem eq_dotReflection_of_dotAction [Finite I] {k : Type*} [Field k] [CharZero k] (i : I)
    (f : (I → k) →ᵃ[k] (I → k))
    (hf : ∀ x, f (rootNumbers D k x) =
      rootNumbers D k ((cartanDatum D).dotAction ((cartanDatum D).simpleReflection i) x)) :
    ⇑f = dotReflection D i := by
  classical
  have hd (j : I) : (D.d j : k) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos j).ne'
  have hf' (x : I → ℤ) : f (rootNumbers D k x) = dotReflection D i (rootNumbers D k x) :=
    (hf x).trans (dotReflection_eq_dotAction D k i x).symm
  have h0 : rootNumbers D k 0 = 0 := by ext; simp [rootNumbers]
  have hlin : f.linear = LinearMap.pi fun j =>
      (LinearMap.proj j : (I → k) →ₗ[k] k) - (D.a i j : k) • LinearMap.proj i := by
    refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
    have hl : rootNumbers D k (Pi.single l 1) = (D.d l : k) • Pi.single l 1 := by
      ext j
      by_cases hj : j = l
      · subst hj; simp [rootNumbers]
      · simp [rootNumbers, hj]
    have h1 := f.linearMap_vsub (rootNumbers D k (Pi.single l 1)) (rootNumbers D k 0)
    rw [hf', hf', h0, vsub_eq_sub, vsub_eq_sub, sub_zero, hl, map_smul] at h1
    refine smul_right_injective _ (hd l) ?_
    refine h1.trans ?_
    ext j
    simp [dotReflection]
    ring
  ext μ j
  have h1 := f.linearMap_vsub μ 0
  have h2 := hf' 0
  rw [h0] at h2
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero, h2, hlin] at h1
  have h3 := congrFun h1 j
  simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.smul_apply,
    smul_eq_mul, Pi.sub_apply, dotReflection, Pi.zero_apply] at h3 ⊢
  linear_combination -h3

end Published2.Links.RootSystem
