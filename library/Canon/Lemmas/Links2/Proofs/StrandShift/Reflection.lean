import Canon.Lemmas.Links2.Proofs.StrandShift.Projection
import Canon.Published2.TemperleyLieb.Reflection

/-!
# The two sides of an algebra with a strand shift

Read from top to bottom, an algebra with a strand shift gives one on the opposite algebra
(`Canon.StrandShift.op`). On the Temperley–Lieb algebras, which map to both, this is the official
reflection of diagrams in a horizontal line.

## Main statements

* `Published2.Links.StrandShift.tlHom_op`
-/

noncomputable section

namespace Published2.Links.StrandShift

open TemperleyLiebB

universe u v

variable {K : Type u} [Field K] {δ : K} {A : Type v} [Ring A] [Algebra K A]

/-- The official reflection of diagrams, as a homomorphism to the opposite algebra. -/
private def reflectHom (n : ℕ) : TL K δ n →ₐ[K] (TL K δ n)ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv K).toLinearMap ∘ₗ
      (TemperleyLieb.reflect δ n n : TL K δ n →ₗ[K] TL K δ n))
    (congrArg MulOpposite.op ((flipLin_single (Diagram.id n) 1).trans
      (congrArg (Finsupp.single · 1) (Diagram.flip_id n))))
    fun x y => congrArg MulOpposite.op (flipLin_compose δ y x)

/-- **The opposite structure is the official reflection**: for every number `n` of strands the
Temperley–Lieb algebra acts through the opposite of a strand-shift structure `S` by first reflecting
the diagrams and then acting through `S`. -/
theorem tlHom_op (S : Canon.StrandShift δ A) (n : ℕ) (x : TL K δ n) :
    tlHom S.op n x = .op (tlHom S n (TemperleyLieb.reflect δ n n x)) := by
  have h : tlHom S.op n = (AlgHom.op (tlHom S n)).comp (reflectHom n) := by
    refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [tlHom_gen]
    refine (S.op_sh i (S.cup * S.cap)).trans (congrArg MulOpposite.op (Eq.symm ?_))
    exact (congrArg (tlHom S n) (TL.flip_gen i hi)).trans (tlHom_gen S hi)
  exact DFunLike.congr_fun h x

end Published2.Links.StrandShift
