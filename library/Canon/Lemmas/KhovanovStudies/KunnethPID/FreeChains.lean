/-
The special chains of a drawn diagram are free.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.SpecialProduct
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The special chains are free

A state space of a web with an integral splitting is a direct summand of a free module over the
symmetric polynomials, with finitely many generators.  So the chains at `x₁ = … = x_N = 0` are
free abelian groups of finite rank, and free over any ring of coefficients.

## Main results

* `KhovanovStudies.KunnethPID.projective_stateSpace`, `finite_stateSpace`: the state spaces.
* `KhovanovStudies.KunnethPID.free_quotient`: a finite projective module reduced along a map to the
  integers.
* `KhovanovStudies.KunnethPID.free_specialChain`: **the special chains are free.**
-/

noncomputable section

namespace KhovanovStudies.KunnethPID

open GlFoam FoamCat FurtherProofs.SplitProduct
open scoped TensorProduct

set_option maxSynthPendingDepth 3

/-- A state space with an integral splitting is a summand of a finite free module. -/
theorem exists_splitting_stateSpace {N : ℕ} {Γ : PlaneWeb} (h : HasIntegralSplitting N Γ) :
    ∃ (ι : Type) (_ : Fintype ι) (π : (ι → SymPoly N ℤ) →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ)
      (σ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] ι → SymPoly N ℤ), π ∘ₗ σ = LinearMap.id := by
  obtain ⟨ι, ο, hι, hο, F, G, T, hT⟩ := exists_isFull h
  let π : (ι → SymPoly N ℤ) →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ :=
    ∑ i, (LinearMap.proj i).smulRight (StateSpace.foamClass N ℤ (F i))
  let σ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] ι → SymPoly N ℤ :=
    LinearMap.pi fun i => ∑ o, T o i • StateSpace.pairingWith N ℤ (G o)
  refine ⟨ι, hι, π, σ, StateSpace.linearMap_ext fun F₀ => ?_⟩
  simp only [π, σ, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply]
  refine Eq.trans ?_ (hT.foamClass_eq_sum F₀).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [StateSpace.pairingWith_foamClass, smul_eq_mul, mul_comm]

/-- A state space with an integral splitting is projective. -/
theorem projective_stateSpace {N : ℕ} {Γ : PlaneWeb} (h : HasIntegralSplitting N Γ) :
    Module.Projective (SymPoly N ℤ) (StateSpace N ℤ Γ) := by
  obtain ⟨ι, _, π, σ, e⟩ := exists_splitting_stateSpace h
  exact Module.Projective.of_split σ π e

/-- A state space with an integral splitting is finitely generated. -/
theorem finite_stateSpace {N : ℕ} {Γ : PlaneWeb} (h : HasIntegralSplitting N Γ) :
    Module.Finite (SymPoly N ℤ) (StateSpace N ℤ Γ) := by
  obtain ⟨ι, _, π, σ, e⟩ := exists_splitting_stateSpace h
  exact Module.Finite.of_surjective π fun x => ⟨σ x, LinearMap.congr_fun e x⟩

/-- A finite projective module, reduced along a map of its ring to the integers, is a free
abelian group. -/
theorem free_quotient {S P : Type} [CommRing S] [AddCommGroup P] [Module S P]
    [Module.Finite S P] [Module.Projective S P] (ev : S →+* ℤ) :
    Module.Free ℤ (P ⧸ RingHom.ker ev • (⊤ : Submodule S P)) := by
  classical
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' S P
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let K : Submodule S P := RingHom.ker ev • ⊤
  let e : P →+ (Fin m → ℤ) := AddMonoidHom.mk' (fun x i => ev (σ x i))
    fun x y => funext fun i => by simp
  have he : ∀ x ∈ K, e x = 0 := fun x hx => by
    refine Submodule.smul_induction_on hx (fun p hp y _ => ?_) fun y z hy hz => by
      rw [map_add, hy, hz, add_zero]
    funext i
    simp [e, RingHom.mem_ker.1 hp]
  let E : (P ⧸ K) →ₗ[ℤ] (Fin m → ℤ) :=
    (QuotientAddGroup.lift K.toAddSubgroup e he).toIntLinearMap
  let Ψ : (Fin m → ℤ) →ₗ[ℤ] (P ⧸ K) :=
    (AddMonoidHom.mk' (fun v => Submodule.Quotient.mk (p := K) (π fun i => (v i : S)))
      fun v w => by
        rw [← Submodule.Quotient.mk_add, ← map_add]
        congr 2
        funext i
        simp).toIntLinearMap
  have hΨE : ∀ z, Ψ (E z) = z := fun z => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K z
    show Submodule.Quotient.mk (π fun i => ((ev (σ x i) : ℤ) : S)) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    nth_rw 2 [← LinearMap.id_apply (R := S) x]
    rw [← hσ, LinearMap.comp_apply, ← map_sub, pi_eq_sum_univ
      ((fun i => ((ev (σ x i) : ℤ) : S)) - σ x), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    simp [RingHom.mem_ker]
  have : Module.Projective ℤ (P ⧸ K) := Module.Projective.of_split E Ψ (LinearMap.ext hΨE)
  have : Module.Finite ℤ (P ⧸ K) := Module.Finite.of_surjective Ψ fun z => ⟨E z, hΨE z⟩
  exact Module.free_of_finite_type_torsion_free'

/-- **The special chains are free.** -/
theorem free_specialChain (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    Module.Free k (D.SpecialChain N ℤ k i) := by
  classical
  have := fun r : {r : D.State // D.stateDegree r = i} =>
    projective_stateSpace (D.hasIntegralSplitting_resolution N r.1)
  have := fun r : {r : D.State // D.stateDegree r = i} =>
    finite_stateSpace (D.hasIntegralSplitting_resolution N r.1)
  have : Module.Projective (SymPoly N ℤ) (D.Chain N ℤ i) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := SymPoly N ℤ)
      (M := fun r : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution r.1)))
  have : Module.Free ℤ (D.ReducedChain N ℤ i) :=
    free_quotient (P := D.Chain N ℤ i)
      ((MvPolynomial.constantCoeff (R := ℤ) (σ := Fin N)).comp
        (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom)
  infer_instance

end KhovanovStudies.KunnethPID
