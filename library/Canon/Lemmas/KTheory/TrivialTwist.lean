import Canon.KTheory.TwistedBundle

/-!
# The trivial bundle of algebras

Every bundle of graded algebras with an action of the group contains the trivial one, as its
scalars.  So the trivial bundle has no other action, and a graded module over it is nothing but a
twisted bundle with a gradation.

## Main results

* `KTheory.AlgebraTwist.act_algebraMap`: the action on the scalars.
* `KTheory.GradedTwistedBundle.bijective_gradation`: the modules over the trivial bundle.
-/

noncomputable section

namespace KTheory

variable {τ : EquivariantTwist}

/-- **The scalars form the trivial bundle of algebras**: the group acts on the scalars of every
bundle of algebras as it does on the trivial one. -/
theorem AlgebraTwist.act_algebraMap (A : AlgebraTwist τ) (g : τ.sym) {x y : τ.space}
    (h : y = τ.act g x) (z : ℂ) :
    A.act g h (algebraMap ℂ (A.fiber x).carrier z) =
      algebraMap ℂ (A.fiber y).carrier ((AlgebraTwist.trivial τ).act g h z) := by
  rw [Algebra.algebraMap_eq_smul_one, A.act_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
  rfl

/-- **The modules over the trivial bundle of algebras** are the twisted bundles with a gradation. -/
theorem GradedTwistedBundle.bijective_gradation :
    Function.Bijective fun P : GradedTwistedBundle τ (.trivial τ) =>
      (⟨P.toTwistedBundle, P.grading⟩ : Σ E : TwistedBundle τ, E.Gradation) := by
  refine ⟨?_, fun ⟨E, γ⟩ => ⟨.ofGradation γ, rfl⟩⟩
  rintro ⟨E, γ, ⟨m, _, _⟩, _⟩ ⟨E', γ', ⟨m', _, _⟩, _⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  obtain rfl : m = m' := funext fun x =>
    (inferInstance : Subsingleton (ℂ →ₐ[ℂ] Module.End ℂ (E.bundle.E x))).elim _ _
  rfl

end KTheory

end
