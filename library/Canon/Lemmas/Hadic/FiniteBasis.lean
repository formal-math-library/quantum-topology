/-
Topological bases of finite free modules over a power series ring.
-/
import Canon.Hadic.Basic
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.Sum

/-!
# Topological bases of finite free modules

A module over the power series ring `k⟦X⟧` that is linearly equivalent to a finite power of
`k⟦X⟧` is separated and complete for the `h`-adic topology, `h = X`, and the images of the
standard basis vectors are a topological basis of it
(`Hadic.isTopologicalBasis_of_linearEquiv_pi`); in particular it is topologically free
(`Hadic.isTopologicallyFree_of_linearEquiv_pi`).
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]

/-- The images of the standard basis vectors under a linear equivalence from a finite power of
`k⟦X⟧` are a topological basis. -/
theorem isTopologicalBasis_of_linearEquiv_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → k⟦X⟧) ≃ₗ[k⟦X⟧] V) :
    IsTopologicalBasis k fun i => f (Pi.single i 1) := by
  have hc : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ι → k⟦X⟧) := isAdicComplete_pi X ι
  have hV : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V :=
    isAdicComplete_of_linearEquiv (X : k⟦X⟧) f
  have key : ∀ a : ι → k⟦X⟧, ∑ i, a i • f (Pi.single i 1) = f a := fun a => by
    have h : ∑ i, a i • (Pi.single i 1 : ι → k⟦X⟧) = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← congrArg f h, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul f _ _).symm
  refine ⟨hV, fun x => ⟨f.symm x, ⟨isZeroConvergent_of_finite k _, ?_⟩, ?_⟩⟩
  · have h := hasSum_sum k fun i => f.symm x i • f (Pi.single i 1)
    rwa [key, f.apply_symm_apply] at h
  · rintro b ⟨-, hb⟩
    have h := hb.unique k (hasSum_sum k fun i => b i • f (Pi.single i 1))
    rw [key] at h
    rw [h, f.symm_apply_apply]

/-- The image of `1` under a linear equivalence from `k⟦X⟧` is a topological basis, indexed by
a one-element type. -/
theorem isTopologicalBasis_of_linearEquiv (g : k⟦X⟧ ≃ₗ[k⟦X⟧] V) :
    IsTopologicalBasis k fun _ : Unit => g 1 := by
  have h := isTopologicalBasis_of_linearEquiv_pi k
    ((LinearEquiv.funUnique Unit k⟦X⟧ k⟦X⟧).trans g)
  have e : (fun i : Unit => ((LinearEquiv.funUnique Unit k⟦X⟧ k⟦X⟧).trans g) (Pi.single i 1)) =
      fun _ => g 1 := by
    funext i
    simp
  rwa [e] at h

/-- A module that is linearly equivalent to a finite power of `k⟦X⟧` is topologically free. -/
theorem isTopologicallyFree_of_linearEquiv_pi [Nontrivial k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → k⟦X⟧) ≃ₗ[k⟦X⟧] V) : IsTopologicallyFree k V := by
  classical
  have hinj : Function.Injective fun i => f (Pi.single i (1 : k⟦X⟧)) := fun i j hij => by
    have h1 := congrFun (f.injective hij) i
    by_contra hne
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  let σ : ι ≃ Set.range fun i => f (Pi.single i (1 : k⟦X⟧)) := Equiv.ofInjective _ hinj
  have : Fintype (Set.range fun i => f (Pi.single i (1 : k⟦X⟧))) := Fintype.ofEquiv ι σ
  have h := isTopologicalBasis_of_linearEquiv_pi k
    ((LinearEquiv.funCongrLeft k⟦X⟧ k⟦X⟧ σ).trans f)
  refine ⟨Set.range fun i => f (Pi.single i (1 : k⟦X⟧)), ?_⟩
  have e : (fun y : Set.range fun i => f (Pi.single i (1 : k⟦X⟧)) =>
      ((LinearEquiv.funCongrLeft k⟦X⟧ k⟦X⟧ σ).trans f) (Pi.single y 1)) =
      fun y : Set.range fun i => f (Pi.single i (1 : k⟦X⟧)) => (y : V) := by
    funext y
    obtain ⟨i, rfl⟩ := σ.surjective y
    have h1 : (LinearEquiv.funCongrLeft k⟦X⟧ k⟦X⟧ σ) (Pi.single (σ i) 1) = Pi.single i 1 := by
      funext j
      rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.single_apply,
        Pi.single_apply]
      simp [σ.injective.eq_iff]
    rw [LinearEquiv.trans_apply, h1]
    rfl
  rwa [e] at h

end Hadic
