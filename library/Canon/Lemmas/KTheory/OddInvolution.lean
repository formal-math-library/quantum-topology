import Canon.KTheory.TwistedBundle

/-!
# Graded bundles with an odd involution

Graded twisted bundles, with an action of a bundle of graded algebras, on which one more Clifford
generator acts, and the classes of graded bundles modulo these.  An odd automorphism of any square
is `KTheory.GradedTwistedBundle.HasOddLinearAutomorphism`.

## Main definitions

* `KTheory.GradedTwistedBundle.HasOddInvolution`: an odd automorphism of square one.
* `KTheory.ModuleClasses`: the classes of graded bundles modulo those with an odd involution.
-/

noncomputable section

open Bundle

namespace KTheory

variable {τ : EquivariantTwist}

/-- The graded bundle admits an odd involution: a fibrewise linear automorphism, continuous with its
inverse, that applied twice gives every vector back, anticommutes with the gradation and commutes in
the graded sense with the actions of the group and of the algebras, so that it meets an element over
`g` with the sign `c g` and an odd element of the algebras with the sign `-1`.  So one more Clifford
generator acts on the bundle. -/
def GradedTwistedBundle.HasOddInvolution {A : AlgebraTwist τ} (P : GradedTwistedBundle τ A) :
    Prop :=
  ∃ q : ∀ x, P.bundle.E x ≃ₗ[ℂ] P.bundle.E x,
    Continuous (fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ P.bundle.E)) ∧
    Continuous (fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, (q p.proj).symm p.snd⟩ : TotalSpace ℂ P.bundle.E)) ∧
    (∀ x v, q x (q x v) = v) ∧
    (∀ x v, q x (P.grading.toFun x v) = -P.grading.toFun x (q x v)) ∧
    (∀ (e : τ.extension.carrier) {x y : τ.space}
      (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.bundle.E x),
      P.op e h (q x v) =
        ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • q y (P.op e h v)) ∧
    ∀ x (i : ZMod 2), ∀ a ∈ (A.fiber x).grading i, ∀ v : P.bundle.E x,
      q x (P.moduleStructure.smul x a v) =
        (-1 : ℂ) ^ i.val • P.moduleStructure.smul x a (q x v)

/-- The relations between the classes of graded bundles: direct sums are sums, and a bundle with an
odd involution is zero. -/
def moduleRelations (τ : EquivariantTwist) (A : AlgebraTwist τ) :
    AddSubgroup (FreeAbelianGroup (GradedTwistedBundle τ A)) :=
  AddSubgroup.closure
    ({a | ∃ P Q R : GradedTwistedBundle τ A, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : GradedTwistedBundle τ A, P.HasOddInvolution ∧ a = .of P})

/-- The classes of graded twisted bundles of finite rank modulo the bundles on which one more
Clifford generator acts: the Grothendieck group, under direct sum, of those with an action of a
bundle of graded algebras, of the trivial one if none is named, modulo those with an odd
involution. -/
def ModuleClasses (τ : EquivariantTwist) (A : AlgebraTwist τ := .trivial τ) : Type 1 :=
  FreeAbelianGroup (GradedTwistedBundle τ A) ⧸ moduleRelations τ A

instance (τ : EquivariantTwist) (A : AlgebraTwist τ) : AddCommGroup (ModuleClasses τ A) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (GradedTwistedBundle τ A) ⧸ moduleRelations τ A))

/-- The class of a graded twisted bundle. -/
def ModuleClasses.mk {A : AlgebraTwist τ} (P : GradedTwistedBundle τ A) : ModuleClasses τ A :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

end KTheory

end
