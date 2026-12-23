import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.GradedModule.BoundedBelow

/-!
# Periodic complexes and projective dimension

Let `p` and `q` be elements of an algebra with `p q = q p = 0`, each of which kills only multiples
of the other. The same is then true on every module with a finite projective resolution.

## Main definitions

* `FurtherNotions.WebsterTwoTwo.LiftsKernel`: what `p` kills in a module is a multiple of `q`.

## Main results

* `FurtherNotions.WebsterTwoTwo.liftsKernel_of_hasProjectiveDimensionLT`: the property passes from
  Webster's algebras to their modules of finite projective dimension.
-/

open CategoryTheory Limits

universe u v

namespace FurtherNotions.WebsterTwoTwo

section Module

variable {A : Type*} [Ring A] (e p q : A)

/-- What `p` kills in a module is, up to the idempotent `e`, a multiple of `q`. -/
def LiftsKernel (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ z : M, p • z = 0 → ∃ z' : M, e • z = q • z'

variable {e p q} {K P M : Type*} [AddCommGroup K] [Module A K] [AddCommGroup P] [Module A P]
  [AddCommGroup M] [Module A M]

/-- The property of the algebra passes to projective modules. -/
theorem LiftsKernel.of_projective (h : ∀ z, p * z = 0 → ∃ z', e * z = q * z')
    [Module.Projective A P] : LiftsKernel e p q P := by
  classical
  intro z hz
  obtain ⟨s, hs⟩ := Module.Projective.out (R := A) (P := P)
  have hz' : ∀ b, p * s z b = 0 := fun b => by
    have h := DFunLike.congr_fun (map_smul s p z) b
    rw [hz, map_zero] at h
    exact h.symm
  choose y hy using fun b => h (s z b) (hz' b)
  refine ⟨Finsupp.linearCombination A id ((s z).sum fun b _ => Finsupp.single b (y b)), ?_⟩
  have key : e • s z = q • (s z).sum fun b _ => Finsupp.single b (y b) := by
    conv_lhs => rw [← Finsupp.sum_single (s z)]
    rw [Finsupp.smul_sum, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, hy, smul_eq_mul]
  rw [← map_smul, ← key, map_smul, hs]

/-- The property passes to quotients. -/
theorem LiftsKernel.of_exact {f : K →ₗ[A] P} {g : P →ₗ[A] M} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (hqp : q * p = 0) (hep : e * p = p)
    (hK : LiftsKernel e q p K) (hP : LiftsKernel e p q P) : LiftsKernel e p q M := by
  intro z hz
  obtain ⟨z, rfl⟩ := hg z
  rw [← map_smul] at hz
  obtain ⟨c, hc⟩ := (hfg _).1 hz
  obtain ⟨c', hc'⟩ := hK c (hf (by rw [map_smul, hc, smul_smul, hqp, zero_smul, map_zero]))
  obtain ⟨y, hy⟩ := hP (z - f c') (by
    rw [smul_sub, ← map_smul, ← hc', map_smul, hc, smul_smul, hep, sub_self])
  refine ⟨g y, ?_⟩
  rw [← map_smul, ← map_smul, ← hy, smul_sub, map_sub, ← map_smul f, hfg.apply_apply_eq_zero,
    sub_zero]

end Module

section Category

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {e p q : TensorProductAlgebra Q ls ν}

/-- The property of the algebra, both ways, passes to the modules of finite projective dimension. -/
theorem liftsKernel_of_hasProjectiveDimensionLT (hpq : p * q = 0) (hqp : q * p = 0)
    (hep : e * p = p) (heq : e * q = q) (h : ∀ z, p * z = 0 → ∃ z', e * z = q * z')
    (h' : ∀ z, q * z = 0 → ∃ z', e * z = p * z') (n : ℕ) (X : Mod C Q D ls ν)
    [HasProjectiveDimensionLT X n] : LiftsKernel e p q X.obj ∧ LiftsKernel e q p X.obj := by
  induction n generalizing X with
  | zero =>
    have : HasProjectiveDimensionLT X 1 := hasProjectiveDimensionLT_of_ge X 0 1 (by omega)
    have := (projective_mod_iff C Q D ls ν X).1 (projective_iff_hasProjectiveDimensionLT_one.2 this)
    exact ⟨.of_projective h, .of_projective h'⟩
  | succ n ih =>
    rcases n with _ | n
    · have := (projective_mod_iff C Q D ls ν X).1
        (projective_iff_hasProjectiveDimensionLT_one.2 inferInstance)
      exact ⟨.of_projective h, .of_projective h'⟩
    obtain ⟨b, hb⟩ := exists_grading_lower_bound C Q D ls ν
    have hfin := (finiteModules_iff_finite C Q D ls ν _).1 X.2
    obtain ⟨d, hd⟩ := GradedModuleCatB.exists_deg_eq_bot_of_finite ⟨_, hb⟩ X.obj
    obtain ⟨P, π, hP, -, hπ⟩ := exists_cover_isLow C Q D ls ν hb (m := d - 1) X
      fun j hj => hd j (by omega)
    let S : ShortComplex (Mod C Q D ls ν) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have hK : HasProjectiveDimensionLT (kernel π) (n + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hP).1 inferInstance
    have := (projective_mod_iff C Q D ls ν P).1 hP
    have h1 : LiftsKernel e p q P.obj := .of_projective h
    have h2 : LiftsKernel e q p P.obj := .of_projective h'
    have hexact := preservesHomology_forget C Q D ls ν
    obtain ⟨_, _⟩ := ((Functor.exact_tfae
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)).out 2 3).1 hexact
    have hS' := hS.map_of_exact
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν)
    have hf := hS'.moduleCat_injective_f
    have hg := hS'.moduleCat_surjective_g
    have hfg := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS'.exact
    exact ⟨.of_exact hf hg hfg hqp hep (ih (kernel π)).2 h1,
      .of_exact hf hg hfg hpq heq (ih (kernel π)).1 h2⟩

end Category

end FurtherNotions.WebsterTwoTwo
