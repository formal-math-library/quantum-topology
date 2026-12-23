/-
The braiding and the duals of `H^{N,K}` are those of tangles.
-/
import Canon.Homfly.SUNSkein

/-!
# Braiding and duals of Blanchet's category `H^{N,K}`

An object of `H^{N,K}` is given by an object `X` of the skein category of tangles with coupons and
an idempotent of `X`, a morphism by the class of a morphism of that category.  The braiding, the
evaluation and the coevaluation are the classes of those of tangles, cut down by the idempotents.

## Main results

* `Homfly.SUNSkeinCategory.exists_braiding_eq`: the braiding.
* `Homfly.SUNSkeinCategory.exists_rightDual_eq`: the dual object, its evaluation and its
  coevaluation.
-/

open CategoryTheory MonoidalCategory Idempotents

noncomputable section

universe w

namespace Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} {x s : kˣ}

/-- **The braiding of `H^{N,K}` is the class of the braiding of tangles, cut down by the
idempotents**: on the images of `p` and `q` it is the class of `p ⊗ q` followed by the braiding of
the skein category. -/
theorem exists_braiding_eq (A B : SUNSkeinCategory k N x s) :
    let P : Karoubi (CouponSkeinCategory k N x s) := A.obj.as
    let Q : Karoubi (CouponSkeinCategory k N x s) := B.obj.as
    ∃ b : A.obj.as ⊗ B.obj.as ⟶ B.obj.as ⊗ A.obj.as,
      (β_ A B).hom.hom = (sunNegligibleIdeal k N x s).quotientFunctor.map b ∧
        Karoubi.Hom.f b = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom :=
  ⟨(β_ A.obj.as B.obj.as).hom, rfl, rfl⟩

/-- **The duals of `H^{N,K}` are those of tangles, cut down by the idempotents**: the dual of the
image of `p` is the image of the mate of `p`, and its evaluation and coevaluation are the classes of
those of the skein category, composed with the two idempotents. -/
theorem exists_rightDual_eq (A : SUNSkeinCategory k N x s) :
    let P : Karoubi (CouponSkeinCategory k N x s) := A.obj.as
    let D : Karoubi (CouponSkeinCategory k N x s) := (Aᘁ).obj.as
    D = Karoubi.rightDualObj P ∧
      ∃ (e : A.obj.asᘁ ⊗ A.obj.as ⟶ 𝟙_ (completedCouponSkein k N x s))
        (c : 𝟙_ (completedCouponSkein k N x s) ⟶ A.obj.as ⊗ A.obj.asᘁ),
        (ε_ A Aᘁ).hom = (sunNegligibleIdeal k N x s).quotientFunctor.map e ∧
        (η_ A Aᘁ).hom = (sunNegligibleIdeal k N x s).quotientFunctor.map c ∧
        Karoubi.Hom.f e = (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ ∧
        Karoubi.Hom.f c = η_ P.X P.Xᘁ ≫ (P.p ⊗ₘ P.pᘁ) :=
  ⟨rfl, ε_ A.obj.as A.obj.asᘁ, η_ A.obj.as A.obj.asᘁ, rfl, rfl, rfl, rfl⟩

end Homfly.SUNSkeinCategory

end
