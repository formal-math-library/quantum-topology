import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass

/-!
# The map `η` on conjugate diagrams

The identification of the surfaces of conjugate diagrams matches the generators, those of class
`s` with those of the conjugate class.  So `η` is a bijection that commutes with `U`, inverse to
the map `η` back.
-/

open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

/-- What a homeomorphism carries, its inverse carries back. -/
theorem Carries.symm {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    {h : S ≃ₜ S'} {x : SymmetricProductSpace S n} {y : SymmetricProductSpace S' n'}
    (hy : Carries h x y) : Carries h.symm y x := by
  obtain ⟨p, σ, rfl, rfl⟩ := hy
  refine ⟨h ∘ p ∘ σ, σ.symm, rfl, congrArg SymmetricProductSpace.mk ?_⟩
  funext i
  simp

end FurtherProofs.DInvariant.FloerAnalysis

namespace FurtherProofs.DInvariant.HeegaardFloer.IsConjugateDiagram

open FurtherProofs.DInvariant

open _root_.FloerAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Two families of disjoint non-empty sets with the same members differ by a bijection of their
indices. -/
theorem exists_equiv_of_range_eq {n n' : ℕ} {A : Fin n → Set M} {B : Fin n' → Set M}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hA' : ∀ i, (A i).Nonempty) (hB' : ∀ i, (B i).Nonempty) (h : Set.range B = Set.range A) :
    ∃ τ : Fin n' ≃ Fin n, ∀ i, B i = A (τ i) := by
  choose τ hτ using fun i => h.le ⟨i, rfl⟩
  have inj : ∀ {m : ℕ} {C : Fin m → Set M}, (Pairwise fun i j => Disjoint (C i) (C j)) →
      (∀ i, (C i).Nonempty) → Function.Injective C := fun {m C} hC hC' i j e => by
    by_contra hij
    exact (hC' i).not_subset_empty fun p hp => (hC hij).le_bot ⟨hp, e ▸ hp⟩
  refine ⟨Equiv.ofBijective τ ⟨fun i j e => inj hB hB' ((hτ i).symm.trans ((congrArg A e).trans (hτ j))),
    fun k => ?_⟩, fun i => (hτ i).symm⟩
  obtain ⟨i, hi⟩ := h.ge ⟨k, rfl⟩
  exact ⟨i, inj hA hA' ((hτ i).trans hi)⟩

/-- Lower circles of the conjugate are the upper circles, renumbered. -/
theorem exists_lower_equiv (hh : IsConjugateDiagram D D' h) :
    ∃ τ : Fin (D'.genus + 1 - 1) ≃ Fin (D.genus + 1 - 1),
      ∀ i, Set.range (D'.inclusion ∘ D'.lower i) = Set.range (D.inclusion ∘ D.upper (τ i)) :=
  exists_equiv_of_range_eq D.isDiagram.isPointed.upper_disjoint
    D'.isDiagram.isPointed.lower_disjoint (fun _ => Set.range_nonempty _)
    (fun _ => Set.range_nonempty _) hh.2.2.2.2.2.1

/-- Upper circles of the conjugate are the lower circles, renumbered. -/
theorem exists_upper_equiv (hh : IsConjugateDiagram D D' h) :
    ∃ σ : Fin (D'.genus + 1 - 1) ≃ Fin (D.genus + 1 - 1),
      ∀ i, Set.range (D'.inclusion ∘ D'.upper i) = Set.range (D.inclusion ∘ D.lower (σ i)) :=
  exists_equiv_of_range_eq D.isDiagram.isPointed.lower_disjoint
    D'.isDiagram.isPointed.upper_disjoint (fun _ => Set.range_nonempty _)
    (fun _ => Set.range_nonempty _) hh.2.2.2.2.2.2.1

/-- A generator of class `s` goes to a generator of the conjugate class. -/
theorem mem_spinGenerators [TopologicalSpace.MetrizableSpace M] (hh : IsConjugateDiagram D D' h)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {x : D.Generator} {y : D'.Generator}
    (hxy : Carries h x.1 y.1) (hx : x ∈ D.spinGenerators s) :
    y ∈ D'.spinGenerators (SmoothEulerStructure.conj s) := by
  obtain ⟨p, hpx, hs⟩ := hx
  obtain ⟨p', π, hp'x, hy⟩ := hxy
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 (hpx.trans hp'x.symm)
  refine ⟨h ∘ p' ∘ π, hy, ?_⟩
  rw [hh.2.1, hh.2.2.1, show D'.inclusion D'.basepoint = D.inclusion D.basepoint by
    rw [← hh.2.2.2.2.2.2.2]; exact congrFun hh.2.2.2.1 _]
  refine hs.conjugate τ σ (π.trans ρ) hτ hσ fun k => ?_
  subst hρ
  exact congrFun hh.2.2.2.1 _

end FurtherProofs.DInvariant.HeegaardFloer.IsConjugateDiagram
