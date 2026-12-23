/-
A generator of highest degree that is a cycle represents the top class.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# The top class from one generator

Let two families of circles have a top generator for a path, all generators in one torsion
structure.  A generator from which classes off the basepoint with index at least zero lead to all
others, and from which the path has no discs, represents the top class for this path.

## Main results

* `FurtherProofs.ContactClass.isTopGenerator_single`: the generator.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A generator to which no discs lead has no coefficient in a boundary. -/
private theorem nonPositiveDifferential_apply_eq_zero {p : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ))}
    (h : ∀ q : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)),
      levelCount SymmetricProductSpace.mk a b z J q.1.1 p.1.1 ((q.2 : ℤ) - p.2) = 0)
    (v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    nonPositiveDifferential a b z J v p = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply]
  | add u w hu hw => rw [map_add, Finsupp.add_apply, hu, hw, add_zero]
  | single q r => exact levelDifferential_single_apply_eq_zero _ q.1 p.1 q.2 p.2 r (h q)

/-- **The top class from one generator** of highest degree that has no discs. -/
theorem isTopGenerator_single {x : ↥(torus a ∩ torus b)} (ht : ∀ y, IsTorsionGenerator a b z y)
    (htop : ∀ y : ↥(torus a ∩ torus b), ∃ (φ : WhitneyClass (torus a) (torus b) x.1 y.1) (μ : ℤ),
      IsMaslovIndex a b φ μ ∧ HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 ∧ 0 ≤ μ)
    (hcyc : ∀ (y : ↥(torus a ∩ torus b)) n,
      levelCount SymmetricProductSpace.mk a b z J x.1 y.1 n = 0)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (h : IsTopGenerator a b z J θ) :
    IsTopGenerator a b z J (Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1) := by
  obtain ⟨h₁, M, e, hM, hθ, -, hθb, hu, hhigh⟩ := h
  have hmax : ∀ y, M y ≤ M x := fun y => by
    obtain ⟨φ, μ, hμ, hn, h0⟩ := htop y
    have := hM x y (ht x) (ht y) φ μ 0 hμ hn
    omega
  have hv0 : nonPositiveDifferential a b z J
      (Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1) = 0 :=
    levelDifferential_single_of_forall_eq_zero _ _ _ _ fun p => hcyc p.1 _
  have hvb : Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1 ∉
      LinearMap.range (nonPositiveDifferential a b z J) := by
    rintro ⟨w, hw⟩
    have h0 := nonPositiveDifferential_apply_eq_zero (z := z) (J := J)
      (p := (x, ⟨0, mem_Iic.2 le_rfl⟩)) (fun q => by
        by_contra hne
        rw [levelCount] at hne
        split_ifs at hne with hn
        · exact hne rfl
        obtain ⟨φ, hμ, h2, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
        have h3 := hM q.1 x (ht _) (ht _) φ 1 _ hμ ((h2.2 _).2 rfl)
        have h4 := hmax q.1
        have h5 : (q.2 : ℤ) ≤ 0 := q.2.2
        simp only [sub_zero] at h3
        omega) w
    rw [hw, Finsupp.single_eq_same] at h0
    exact one_ne_zero h0
  have hhom : IsHomogeneousTorsion a b z M (M x) (Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1) :=
    fun p hp => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
      exact ⟨ht x, by simp⟩
  have he : e = M x := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => hvb (hhigh _ _ hlt hhom hv0))
    obtain ⟨p, hp⟩ : θ.support.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.2 fun h0 => hθb ?_
      rw [Finsupp.support_eq_empty.1 h0]
      exact zero_mem _
    have h3 := (hθ p hp).2
    have h4 := hmax p.1
    have h5 : (p.2 : ℤ) ≤ 0 := p.2.2
    omega
  subst he
  have hθv := (hu _ hhom hv0).resolve_left hvb
  refine ⟨h₁, M, M x, hM, hhom, hv0, hvb, fun θ' hθ' h0 => (hu θ' hθ' h0).imp_right fun h3 => ?_,
    hhigh⟩
  simpa using Submodule.sub_mem _ h3 hθv

end FurtherProofs.ContactClass

end
