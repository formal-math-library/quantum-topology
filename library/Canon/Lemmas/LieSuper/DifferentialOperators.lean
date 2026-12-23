/-
The symmetric algebra of the dual of a Lie algebra acts by differential operators.
-/
import Canon.Lemmas.LieSuper.Duflo

/-!
# Differential operators with constant coefficients

The elements of the symmetric algebra of the dual of a Lie algebra are differential operators on its
symmetric algebra: linear forms are derivations, and products are composites.  They are the
operators of functionals.

## Main results

* `LieSuper.existsUnique_action`: the action of the symmetric algebra of the dual.
* `LieSuper.diffOp_counit_comp`: its elements act as the operators of their constant terms.
-/

noncomputable section

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- A derivation of the symmetric algebra of a Lie algebra is determined by its values on the Lie
algebra. -/
theorem eq_of_leibniz {D D' : Module.End R (SuperSymmetricAlgebra g)}
    (h : ∀ a b, D (a * b) = D a * b + a * D b) (h' : ∀ a b, D' (a * b) = D' a * b + a * D' b)
    (hι : ∀ x, D (SuperSymmetricAlgebra.ι g x) = D' (SuperSymmetricAlgebra.ι g x)) : D = D' := by
  have one {D : Module.End R (SuperSymmetricAlgebra g)}
      (h : ∀ a b, D (a * b) = D a * b + a * D b) : D 1 = 0 := by
    simpa using h 1 1
  ext u
  induction u using UniversalEnveloping.induction_left with
  | one => rw [one h, one h']
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | smul r u hu => rw [map_smul, map_smul, hu]
  | ι_mul y u hu =>
    exact (h _ _).trans ((congrArg₂ (fun a b => a * u + SuperSymmetricAlgebra.ι g y * b) (hι y)
      hu).trans (h' _ _).symm)

/-- The constant term of the operator of a functional is the functional. -/
theorem counit_diffOp (F : SuperSymmetricAlgebra g →ₗ[R] R) (u : SuperSymmetricAlgebra g) :
    counit (LieSuperalgebraB.abelian g.part g.isCompl) (diffOp g F u) = F u := by
  let ε := counit (LieSuperalgebraB.abelian g.part g.isCompl)
  have key : ∀ t, ε (LinearMap.mul' R (SuperSymmetricAlgebra g) (TensorProduct.map
      (Algebra.linearMap R (SuperSymmetricAlgebra g) ∘ₗ F) LinearMap.id t)) =
      F (LinearMap.mul' R (SuperSymmetricAlgebra g) (TensorProduct.map LinearMap.id
        (Algebra.linearMap R (SuperSymmetricAlgebra g) ∘ₗ ε.toLinearMap) t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        Algebra.linearMap_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]
      rw [← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  exact (key _).trans (congrArg F (id_convolve_counit u))

/-- The operator of a linear form has its values on the Lie algebra. -/
theorem diffOp_linearForm_ι (ξ : Module.Dual R L) (x : L) :
    diffOp g (ξ ∘ₗ linearPart g) (SuperSymmetricAlgebra.ι g x) = algebraMap R _ (ξ x) := by
  rw [diffOp_ι, LinearMap.comp_apply, LinearMap.comp_apply, linearPart_ι, linearPart_one, map_zero,
    zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]

/-- **Differential operators with constant coefficients** are the elements of the symmetric algebra
of the dual: if these act on the symmetric algebra of a Lie algebra so that linear forms are
derivations with their values, then every element acts as the operator of the functional that takes
the constant term of its values. -/
theorem diffOp_counit_comp (h : ∀ y : L, y ∈ g.part 0)
    (D : SymmetricAlgebra R (Module.Dual R L) →ₐ[R] Module.End R (SuperSymmetricAlgebra g))
    (hD : ∀ ξ x, D (SymmetricAlgebra.ι R _ ξ) (SuperSymmetricAlgebra.ι g x) = algebraMap R _ (ξ x))
    (hD' : ∀ ξ a b, D (SymmetricAlgebra.ι R _ ξ) (a * b) =
      D (SymmetricAlgebra.ι R _ ξ) a * b + a * D (SymmetricAlgebra.ι R _ ξ) b)
    (p : SymmetricAlgebra R (Module.Dual R L)) :
    diffOp g ((counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ∘ₗ D p) = D p := by
  suffices key : ∃ F, D p = diffOp g F by
    obtain ⟨F, hF⟩ := key
    rw [hF]
    exact congrArg _ (LinearMap.ext (counit_diffOp F))
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    exact ⟨r • (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap, by
      rw [diffOp_smul, diffOp_counit, AlgHom.commutes]; rfl⟩
  | ι ξ =>
    exact ⟨ξ ∘ₗ linearPart g, eq_of_leibniz (hD' ξ) (diffOp_linearForm_mul_of_even h ξ) fun x => by
      rw [hD, diffOp_linearForm_ι]⟩
  | mul a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    exact ⟨_, by rw [map_mul, hF, hG]; exact diffOp_comp_of_even h F G⟩
  | add a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    exact ⟨F + G, by rw [map_add, hF, hG, diffOp_add]⟩

open scoped IsMulCommutative in
/-- The symmetric algebra of the dual acts in exactly one way on the symmetric algebra of a Lie
algebra so that linear forms are derivations with their values. -/
theorem existsUnique_action (h : ∀ y : L, y ∈ g.part 0) :
    ∃! D : SymmetricAlgebra R (Module.Dual R L) →ₐ[R] Module.End R (SuperSymmetricAlgebra g),
      (∀ ξ x, D (SymmetricAlgebra.ι R _ ξ) (SuperSymmetricAlgebra.ι g x) = algebraMap R _ (ξ x)) ∧
      ∀ ξ a b, D (SymmetricAlgebra.ι R _ ξ) (a * b) =
        D (SymmetricAlgebra.ι R _ ξ) a * b + a * D (SymmetricAlgebra.ι R _ ξ) b := by
  let d : Module.Dual R L →ₗ[R] Module.End R (SuperSymmetricAlgebra g) :=
    { toFun ξ := diffOp g (ξ ∘ₗ linearPart g)
      map_add' ξ η := by rw [LinearMap.add_comp, diffOp_add]
      map_smul' r ξ := by rw [LinearMap.smul_comp, diffOp_smul, RingHom.id_apply] }
  have hd (ξ a b) : d ξ (a * b) = d ξ a * b + a * d ξ b := diffOp_linearForm_mul_of_even h ξ a b
  have hι (ξ x) : d ξ (SuperSymmetricAlgebra.ι g x) = algebraMap R _ (ξ x) :=
    diffOp_linearForm_ι ξ x
  have h0 (ξ) (r : R) : d ξ (algebraMap R _ r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show d ξ 1 = 0 by simpa using hd ξ 1 1, smul_zero]
  have hc : ∀ a ∈ Set.range d, ∀ b ∈ Set.range d, a * b = b * a := by
    rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩
    refine sub_eq_zero.1 (eq_of_leibniz (D' := 0) (fun a b => ?_) (by simp) fun x => ?_)
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, hd, map_add, sub_mul, mul_sub]
      abel
    · simp only [LinearMap.sub_apply, Module.End.mul_apply, hι, h0, sub_zero, LinearMap.zero_apply]
  have := Algebra.isMulCommutative_adjoin R hc
  let D : SymmetricAlgebra R (Module.Dual R L) →ₐ[R] Algebra.adjoin R (Set.range d) :=
    SymmetricAlgebra.lift (d.codRestrict (Subalgebra.toSubmodule (Algebra.adjoin R (Set.range d)))
      fun ξ => Algebra.subset_adjoin ⟨ξ, rfl⟩)
  have hD (ξ) : (Subalgebra.val _).comp D (SymmetricAlgebra.ι R _ ξ) = d ξ :=
    congrArg Subtype.val (SymmetricAlgebra.lift_ι_apply _ ξ)
  refine ⟨(Subalgebra.val _).comp D, ⟨fun ξ x => ?_, fun ξ a b => ?_⟩, fun D' hD' => ?_⟩
  · rw [hD, hι]
  · rw [hD, hd]
  · refine AlgHom.ext fun p => ?_
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | ι ξ => rw [hD]; exact eq_of_leibniz (hD'.2 ξ) (hd ξ) fun x => (hD'.1 ξ x).trans (hι ξ x).symm
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

end LieSuper

end
