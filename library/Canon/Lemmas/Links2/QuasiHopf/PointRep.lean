/-
Representations of an algebra of functions by the values at a point.
-/
import Canon.Lemmas.Hopf.FunAlg
import Canon.Lemmas.Links2.QuasiHopf.OuterRep

/-!
# Representations by points

The algebra of functions on a set `M` acts on its ground ring by the values at a point of `M`. On
tensor products of such representations the tensor powers of the algebra act by the values at pairs
and triples of points.
-/

namespace Published2.QuasiHopf

open TensorProduct

variable {M : Type*}

/-- The representation of the algebra of functions on `M` on the ground ring `k` in which a function
acts by its value at `a`. -/
def pointRep (k : Type*) [CommRing k] (a : M) : (M → k) →ₐ[k] Module.End k k :=
  (Algebra.lmul k k).comp (Pi.evalAlgHom k (fun _ : M => k) a)

variable {k : Type*} [CommRing k]

/-- An element of the tensor square acts on a tensor product of two representations by points as its
value at the two points. -/
theorem outerRep_pointRep (a b : M) (x : (M → k) ⊗[k] (M → k)) (t : k ⊗[k] k) :
    outerRep (pointRep k a) (pointRep k b) x t = Hopf.FunAlg.evalTwo k a b x • t := by
  induction x with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | tmul f g =>
    induction t with
    | zero => simp only [map_zero, smul_zero]
    | tmul r s =>
      show (f a * r) ⊗ₜ (g b * s) = (g b * f a) • (r ⊗ₜ[k] s)
      rw [mul_smul, smul_tmul', ← tmul_smul]
      rfl
    | add t t' h h' => simp only [map_add, smul_add, h, h']
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_smul, hx, hy]

/-- An element of the third tensor power acts on a tensor product of three representations by points
as its value at the three points. -/
theorem outerRep_outerRep_pointRep (a b c : M) (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))
    (t : (k ⊗[k] k) ⊗[k] k) :
    outerRep (outerRep (pointRep k a) (pointRep k b)) (pointRep k c) x t =
      Hopf.FunAlg.evalThree k a b c x • t := by
  induction x with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | tmul y f =>
    induction t with
    | zero => simp only [map_zero, smul_zero]
    | tmul t r =>
      rw [outerRep_tmul, outerRep_pointRep]
      show (Hopf.FunAlg.evalTwo k a b y • t) ⊗ₜ[k] (f c • r) =
        Hopf.FunAlg.evalTwo k a b (f c • y) • (t ⊗ₜ[k] r)
      rw [map_smul, smul_assoc, ← smul_tmul', tmul_smul, smul_comm]
    | add t t' h h' => simp only [map_add, smul_add, h, h']
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_smul, hx, hy]

end Published2.QuasiHopf
