import Canon.Lemmas.Links3.Khovanov.SummandSign
import Canon.Published3.ArcAlgebra.CompatibleFamilies

/-!
# The change of sign of `X` on compatible families

The automorphisms `X ↦ -X` of the rings `_b(Hⁿ)_a` commute with the homomorphisms between these
rings, so they give an automorphism of the ring of compatible families.
-/

open KhovanovArc EdgeProduct Published3.ArcMerge

noncomputable section

namespace Published3.ArcAlgebra

variable {n : ℕ}

/-- The change of sign commutes with `γ_{a;a,b}`. -/
theorem restrictLeft_signEquiv (a b : Matching n) (x : summand a a) :
    restrictLeft a b (signEquiv a a x) = signEquiv a b (restrictLeft a b x) := by
  have h : ∀ y, tensorEquiv a b (restrictLeft a b y) = _ := fun y => tensorEquiv_mul_of_left y 1
  refine (tensorEquiv a b).injective ?_
  rw [tensorEquiv_signEquiv, h, h, tensorEquiv_one, mul_one, mul_one, tensorEquiv_signEquiv,
    push_signMap]

/-- The change of sign commutes with `γ_{b;a,b}`. -/
theorem restrictRight_signEquiv (a b : Matching n) (x : summand b b) :
    restrictRight a b (signEquiv b b x) = signEquiv a b (restrictRight a b x) := by
  have h : ∀ y, tensorEquiv a b (restrictRight a b y) = _ := fun y => tensorEquiv_mul_of_right 1 y
  refine (tensorEquiv a b).injective ?_
  rw [tensorEquiv_signEquiv, h, h, tensorEquiv_one, one_mul, one_mul, tensorEquiv_signEquiv,
    push_signMap]

/-- The change of sign carries compatible families to compatible families. -/
theorem signEquiv_mem {z : ∀ a : Matching n, summand a a} (hz : z ∈ compatibleFamilies n) :
    (fun a => signEquiv a a (z a)) ∈ compatibleFamilies n := fun a b h => by
  rw [restrictLeft_signEquiv, restrictRight_signEquiv, hz a b h]

/-- The change of sign on compatible families. -/
def signFamilies (n : ℕ) : compatibleFamilies n ≃+* compatibleFamilies n where
  toFun z := ⟨fun a => signEquiv a a (z.1 a), signEquiv_mem z.2⟩
  invFun z := ⟨fun a => signEquiv a a (z.1 a), signEquiv_mem z.2⟩
  left_inv z := Subtype.ext (funext fun a => signEquiv_signEquiv a a (z.1 a))
  right_inv z := Subtype.ext (funext fun a => signEquiv_signEquiv a a (z.1 a))
  map_mul' x y := Subtype.ext (funext fun a => map_mul (signEquiv a a) (x.1 a) (y.1 a))
  map_add' x y := Subtype.ext (funext fun a => map_add (signEquiv a a) (x.1 a) (y.1 a))

end Published3.ArcAlgebra
