/-
Derived tensoring with a line between blocks of scalars.
-/
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingTensor

/-!
# A line between blocks of scalars gives an equivalence

Between two blocks whose algebras are the ground field, a bimodule that is a line is tilting on
both sides, in whatever degree it lies, so derived tensoring with it is an equivalence. For the
crossing of two red strands this is the block without black strands.

## Main results

* `KhovanovStudies.WebsterCrossingAdjoint.isTiltingBimodule_line`: a line is tilting.
* `KhovanovStudies.WebsterCrossingAdjoint.isEquivalence_of_line`: the equivalence.
-/

universe u v

open CategoryTheory MulOpposite

noncomputable section

namespace KhovanovStudies.WebsterCrossingAdjoint

open FloerLinks.Webster

section Ring

variable {k : Type v} [Field k] {A B X : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X] [SMulCommClass Bᵐᵒᵖ A X]

/-- Over a semisimple ring every module has projective dimension at most zero and no higher
self-extensions. -/
theorem projective_of_semisimple (R : Type u) [Ring R] [IsSemisimpleRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : Projective (ModuleCat.of R M) :=
  (IsProjective.iff_projective (R := R) M).1 (Module.projective_of_isSemisimpleRing R M)

/-- A line on which the ground field acts alike from both sides is tilting over two algebras of
scalars. -/
theorem isTiltingBimodule_line (hA : Function.Bijective (algebraMap k A))
    (hB : Function.Bijective (algebraMap k B))
    (hc : ∀ (r : k) (p : X), algebraMap k A r • p = op (algebraMap k B r) • p) (x₀ : X)
    (hx : Function.Bijective fun r : k => algebraMap k A r • x₀) : IsTiltingBimodule A B X := by
  have : IsSemisimpleRing A := (RingEquiv.ofBijective (algebraMap k A) hA).isSemisimpleRing
  have : IsSemisimpleRing B := (RingEquiv.ofBijective (algebraMap k B) hB).isSemisimpleRing
  have := projective_of_semisimple A X
  have : IsSemisimpleRing Bᵐᵒᵖ :=
    ((RingEquiv.toOpposite k).trans (RingEquiv.op (RingEquiv.ofBijective (algebraMap k B) hB))
      ).isSemisimpleRing
  have := projective_of_semisimple Bᵐᵒᵖ X
  refine ⟨⟨1, inferInstance⟩, ⟨1, inferInstance⟩, fun n => ?_, fun n => ?_, ⟨fun a a' h => ?_,
    fun f => ?_⟩, fun b b' h => ?_, fun f => ?_⟩
  · exact HasProjectiveDimensionLT.subsingleton _ 1 (n + 1) (by omega) _
  · exact HasProjectiveDimensionLT.subsingleton _ 1 (n + 1) (by omega) _
  · obtain ⟨r, rfl⟩ := hA.2 a
    obtain ⟨r', rfl⟩ := hA.2 a'
    exact congrArg _ (hx.1 (LinearMap.congr_fun h x₀))
  · obtain ⟨r, hr⟩ := hx.2 (f x₀)
    refine ⟨algebraMap k A r, LinearMap.ext fun p => ?_⟩
    obtain ⟨t, rfl⟩ := hx.2 p
    change algebraMap k A r • algebraMap k A t • x₀ = f (algebraMap k A t • x₀)
    have e : f (algebraMap k A t • x₀) = algebraMap k A t • algebraMap k A r • x₀ := by
      rw [hc t x₀, map_smul, hc t]
      exact congrArg _ hr.symm
    rw [e, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]
  · refine unop_injective ?_
    obtain ⟨r, hr⟩ := hB.2 b.unop
    obtain ⟨r', hr'⟩ := hB.2 b'.unop
    have e : b • x₀ = b' • x₀ := LinearMap.congr_fun h x₀
    rw [← op_unop b, ← op_unop b', ← hr, ← hr', ← hc, ← hc] at e
    rw [← hr, ← hr', hx.1 e]
  · obtain ⟨r, hr⟩ := hx.2 (f x₀)
    refine ⟨op (algebraMap k B r), LinearMap.ext fun p => ?_⟩
    obtain ⟨t, rfl⟩ := hx.2 p
    change op (algebraMap k B r) • algebraMap k A t • x₀ = f (algebraMap k A t • x₀)
    have e : f (algebraMap k A t • x₀) = algebraMap k A t • algebraMap k A r • x₀ :=
      (map_smul f _ _).trans (congrArg _ hr.symm)
    rw [e, ← hc, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]

end Ring

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- **Between blocks of scalars derived tensoring with a line is an equivalence.** -/
theorem isEquivalence_of_line (hA : Function.Bijective (algebraMap k (TensorProductAlgebra Q ls ν)))
    (hB : Function.Bijective (algebraMap k (TensorProductAlgebra Q ls' ν'))) (x₀ : P.carrier)
    (hx : Function.Bijective fun r : k => algebraMap k (TensorProductAlgebra Q ls ν) r • x₀)
    (hK : IsDerivedTensor P K) : K.IsEquivalence := by
  have : IsSemisimpleRing (TensorProductAlgebra Q ls ν) :=
    (RingEquiv.ofBijective (algebraMap k _) hA).isSemisimpleRing
  exact isEquivalence_of_isTiltingBimodule
    (hasUpperResolutions_of_hasFiniteGlobalDimension (hasFiniteGlobalDimension_of_isSemisimpleRing _))
    (isTiltingBimodule_line hA hB P.central x₀ hx) hK

end KhovanovStudies.WebsterCrossingAdjoint

end
