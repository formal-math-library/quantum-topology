/-
The normalised domains of the classes from a generator to itself form a lattice.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.ClassShift
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# The lattice of periodic domains

The domains of the classes of discs from a generator to itself, normalised to vanish at the
basepoint, are a free abelian group of finite rank: a domain is determined by its values at finitely
many points.

## Main results

* `HeegaardFloer.exists_lattice`: a basis of this group.
-/

open Set FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {z : S}

/-- The normalised domains of the classes from a generator to itself are a lattice. -/
theorem exists_lattice (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) (x : Gen α β)
    (hx : Nonempty (Cls α β x x)) :
    ∃ (b : ℕ) (L : (Fin b → ℤ) →+ (S → ℤ)), Function.Injective L ∧
      ∀ P, (∃ g, L g = P) ↔ ∃ ψ : Cls α β x x, (classShift z ψ).2 = P := by
  have hneg (ψ : Cls α β x x) : ∃ ψ' : Cls α β x x, (classShift z ψ').2 = -(classShift z ψ).2 :=
    (exists_classShift_eq_neg hα hβ hαβ hz ψ).imp fun _ h => congrArg Prod.snd h
  have hadd (ψ ψ' : Cls α β x x) : (classShift z (juxtapose ψ ψ' : Cls α β x x)).2 =
      (classShift z ψ).2 + (classShift z ψ').2 := by rw [classShift_juxtapose hz, Prod.snd_add]
  let N : Submodule ℤ (S → ℤ) := AddSubgroup.toIntSubmodule
    { carrier := {P | ∃ ψ : Cls α β x x, (classShift z ψ).2 = P}
      add_mem' := by
        rintro _ _ ⟨ψ, rfl⟩ ⟨ψ', rfl⟩
        exact ⟨_, hadd ψ ψ'⟩
      zero_mem' := by
        obtain ⟨ψ⟩ := hx
        obtain ⟨ψ', h⟩ := hneg ψ
        exact ⟨juxtapose ψ ψ', by rw [hadd, h, add_neg_cancel]⟩
      neg_mem' := by
        rintro _ ⟨ψ, rfl⟩
        exact hneg ψ }
  obtain ⟨Z, hZ, -, hZoff, hmeet⟩ := Diag.exists_finite_meetsEveryRegion hα hβ hαβ finite_empty
    (empty_disjoint _)
  have := hZ.to_subtype
  let ρ : N →ₗ[ℤ] (Z → ℤ) := LinearMap.funLeft ℤ ℤ Subtype.val ∘ₗ N.subtype
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero ρ).2 ?_
    rintro ⟨_, ψ, rfl⟩ h
    have e : (⋃ k, (range ∘ α) k ∪ (range ∘ β) k)ᶜ = offCurves (range ∘ α) (range ∘ β) := by
      rw [iUnion_union_distrib]
      rfl
    refine Subtype.ext (funext fun p => ?_)
    by_cases hp : p ∈ offCurves (range ∘ α) (range ∘ β)
    · obtain ⟨q, hq, hqp⟩ := hmeet p (by simpa [← e] using hp)
      rw [e] at hqp
      have h1 : (classShift z ψ).2 q = 0 := congrFun h ⟨q, hq⟩
      have h2 : classMultiplicity ψ q = classMultiplicity ψ p :=
        (isDomain_classMultiplicity ψ).eq_of_mem_connectedComponentIn
          (fun k => (isCompact_range (hα.continuous k)).isClosed)
          (fun k => (isCompact_range (hβ.continuous k)).isClosed) hp hqp
      simp only [classShift, if_pos (connectedComponentIn_subset _ _ hqp), h2] at h1
      simp only [classShift, if_pos hp]
      exact h1
    · simp only [classShift, if_neg hp]
      rfl
  obtain ⟨b, ⟨B⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ Z) (LinearMap.range ρ)
  let E : (Fin b → ℤ) ≃ₗ[ℤ] N := B.equivFun.symm ≪≫ₗ (LinearEquiv.ofInjective ρ hρ).symm
  refine ⟨b, (N.subtype ∘ₗ E.toLinearMap).toAddMonoidHom, ?_, fun P => ⟨?_, ?_⟩⟩
  · exact Subtype.val_injective.comp E.injective
  · rintro ⟨g, rfl⟩
    exact (E g).2
  · exact fun h => ⟨E.symm ⟨P, h⟩, congrArg Subtype.val (E.apply_symm_apply ⟨P, h⟩)⟩

end HeegaardFloer

end
