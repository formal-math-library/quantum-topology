import Canon.KLR.StandardProjective

/-!
# The graded modules `R(ν) e` and `e R(ν)` of an idempotent

For an idempotent `e` of degree `0` of a Khovanov–Lauda–Rouquier algebra, the graded left
module `R(ν) e` and the graded right module `e R(ν)` are finitely generated and projective:
they are direct summands of the ring.
-/

universe u v

open MulOpposite GradedModuleCatB

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] {ν : Multiset I}

/-- The left module `R(ν) e` of an idempotent `e` of degree `0` is finitely generated and
projective. -/
theorem isFGProjective_leftIdealModule (e : KLRAlgebra Q ν) (he : e ∈ grading c Q ν 0)
    (hee : e * e = e) : isFGProjective (grading c Q ν) (leftIdealModule c Q e he) := by
  let incl : leftIdealModule c Q e he →ₗ[KLRAlgebra Q ν] KLRAlgebra Q ν :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : KLRAlgebra Q ν →ₗ[KLRAlgebra Q ν] leftIdealModule c Q e he :=
    { toFun := fun y => ⟨y * e, by
        show y * e * e = y * e
        rw [mul_assoc, hee]⟩
      map_add' := fun y y' => Subtype.ext (add_mul y y' e)
      map_smul' := fun a y => Subtype.ext (mul_assoc a y e) }
  have h : ∀ x : leftIdealModule c Q e he, proj (incl x) = x := fun x => Subtype.ext x.2
  exact ⟨Module.Finite.of_surjective proj fun x => ⟨incl x, h x⟩,
    Module.Projective.of_split incl proj (LinearMap.ext h)⟩

/-- The right module `e R(ν)` of an idempotent `e` of degree `0` is finitely generated and
projective. -/
theorem isFGProjective_rightIdealModule (e : KLRAlgebra Q ν) (he : e ∈ grading c Q ν 0)
    (hee : e * e = e) :
    isFGProjective (opGrading (grading c Q ν)) (rightIdealModule c Q e he) := by
  let incl : rightIdealModule c Q e he →ₗ[(KLRAlgebra Q ν)ᵐᵒᵖ] (KLRAlgebra Q ν)ᵐᵒᵖ :=
    { toFun := fun x => op x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : (KLRAlgebra Q ν)ᵐᵒᵖ →ₗ[(KLRAlgebra Q ν)ᵐᵒᵖ] rightIdealModule c Q e he :=
    { toFun := fun b => ⟨e * unop b, by
        show e * (e * unop b) = e * unop b
        rw [← mul_assoc, hee]⟩
      map_add' := fun b b' => Subtype.ext (mul_add e (unop b) (unop b'))
      map_smul' := fun a b => Subtype.ext (mul_assoc e (unop b) (unop a)).symm }
  have h : ∀ x : rightIdealModule c Q e he, proj (incl x) = x := fun x => Subtype.ext x.2
  exact ⟨Module.Finite.of_surjective proj fun x => ⟨incl x, h x⟩,
    Module.Projective.of_split incl proj (LinearMap.ext h)⟩

end KLRAlgebra
