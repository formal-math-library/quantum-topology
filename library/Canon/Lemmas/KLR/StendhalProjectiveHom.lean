import Canon.Lemmas.KLR.StendhalProjective

/-!
# Homomorphisms between the projective modules `P̃^i_κ`

* `StendhalAlgebra.mulLeftHom`: left multiplication by an element of `e(s) T̃^λ`, as a
  homomorphism of right modules `P̃(t) → P̃(s)`.
* `StendhalAlgebra.projTilde_hom_idem`: a homomorphism `P̃(t) → P̃(s)` sends `e(t)` into
  `e(s) T̃^λ e(t)`.
-/

universe u v

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- Left multiplication by an element `c` of `e(s) T̃^λ`, as a homomorphism of right modules
`P̃(t) → P̃(s)`. -/
def mulLeftHom (s t : StendhalTriple lam ν) (c : StendhalAlgebra Q lam ν)
    (hc : idem Q lam s * c = c) :
    projTilde Q lam t →ₗ[(StendhalAlgebra Q lam ν)ᵐᵒᵖ] projTilde Q lam s where
  toFun y := ⟨c * (y : StendhalAlgebra Q lam ν),
    (mem_projTilde_iff_idem_mul Q lam s _).2 (by rw [← mul_assoc, hc])⟩
  map_add' y y' := Subtype.ext (mul_add _ _ _)
  map_smul' a y := Subtype.ext (mul_assoc _ _ _).symm

/-- The value of the left multiplication by `c` at `y` is `c y`. -/
@[simp]
theorem coe_mulLeftHom (s t : StendhalTriple lam ν) (c : StendhalAlgebra Q lam ν)
    (hc : idem Q lam s * c = c) (y : projTilde Q lam t) :
    (mulLeftHom Q s t c hc y : StendhalAlgebra Q lam ν) = c * y :=
  rfl

/-- The image of `e(t)` under a homomorphism `P̃(t) → P̃(s)` lies in `e(s) T̃^λ e(t)`. -/
theorem projTilde_hom_idem (s t : StendhalTriple lam ν)
    (f : projTilde Q lam t →ₗ[(StendhalAlgebra Q lam ν)ᵐᵒᵖ] projTilde Q lam s) :
    (f ⟨idem Q lam t, idem_mem_projTilde Q lam t⟩ : StendhalAlgebra Q lam ν) =
      idem Q lam s * (f ⟨idem Q lam t, idem_mem_projTilde Q lam t⟩ : StendhalAlgebra Q lam ν) *
        idem Q lam t := by
  rw [(mem_projTilde_iff_idem_mul Q lam s _).1 (f _).2]
  exact projTilde_hom_apply Q lam t s f ⟨idem Q lam t, idem_mem_projTilde Q lam t⟩

end StendhalAlgebra

end KLR
