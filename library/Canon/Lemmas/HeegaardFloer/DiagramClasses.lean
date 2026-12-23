/-
The Maslov index and the multiplicities of the classes of Whitney disks of a Heegaard diagram.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.ClassMaslov
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# The classes of Whitney disks of a Heegaard diagram

In the symmetric product of the surface of a Heegaard diagram with a complex structure every
class of Whitney disks between the two tori has exactly one Maslov index, and at a point off the
curves, such as a basepoint, at most one multiplicity.

## Main results

* `HeegaardFloer.DiagramClasses.existsUnique_hasClassMaslovIndex`: the index of a class, for two
  crossing families of closed curves on any Riemann surface.
* `HeegaardFloer.DiagramClasses.hasClassMultiplicity_unique`: the multiplicity of a class at a
  point off the curves.
* `HeegaardFloer.DiagramClasses.isCurveFamily_and_crosses`: the curves of a Heegaard diagram with
  a complex structure are two crossing families.
-/

namespace HeegaardFloer

namespace DiagramClasses

open Set CurveFamily
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- In the symmetric product of a Riemann surface, every class of Whitney disks between the tori
of two crossing families of closed curves has exactly one Maslov index. -/
theorem existsUnique_hasClassMaslovIndex {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y) :
    ∃! μ, HasClassMaslovIndex SymmetricProductSpace.mk (fun k => range (a k))
      (fun k => range (b k)) φ μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  exact ClassMaslov.existsUnique_hasClassMaslovIndex SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    ha hb hab φ

omit [Nonempty S] in
/-- In the symmetric product of a Riemann surface, a class of Whitney disks has at most one
multiplicity at a point off the two families of subsets. -/
theorem hasClassMultiplicity_unique {a b : Fin d → Set S} {p : S} (hpa : ∀ k, p ∉ a k)
    (hpb : ∀ k, p ∉ b k) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y} {n n' : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    (hn' : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n') : n = n' :=
  ClassMultiplicity.hasClassMultiplicity_unique SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hpa hpb hn hn'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ}
  {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S}

omit [Nonempty S] in
/-- The curves over the circles of a Heegaard diagram with a complex structure are two families of
embedded, pairwise disjoint closed curves that cross wherever they meet. -/
theorem isCurveFamily_and_crosses (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) :
    IsCurveFamily a ∧ IsCurveFamily b ∧ Crosses a b := by
  have := SmoothEmbedding.isManifold_real S
  have hle : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have family : ∀ (c : Fin (g + k - 1) → Circle → S) (γ : Fin (g + k - 1) → Circle → M),
      (∀ i u, ι (c i u) = γ i u) → (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (γ i)) →
        Pairwise (Function.onFun Disjoint (range ∘ γ)) → IsCurveFamily c := by
    intro c γ hc hγ hd
    have hs := fun i => SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      h.complexStructure.isEmbedding h.complexStructure.contMDiff
      h.complexStructure.injective_mfderiv (hc i) (hγ i)
    refine ⟨fun i => Function.Injective.of_comp (f := ι) ?_, fun i j hij => ?_,
      fun i => (hs i).1.of_le hle, fun i => (hs i).2⟩
    · rw [show ι ∘ c i = γ i from funext (hc i)]
      exact (hγ i).isEmbedding.injective
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      refine Set.disjoint_left.1 (hd hij) ⟨s, rfl⟩ ⟨t, ?_⟩
      rw [← hc j t, ht, hc i s]
  have ha := family a α (fun i u => (hab i u).1) h.lower_isSmoothEmbedding
    h.isPointed.lower_disjoint
  have hb := family b β (fun i u => (hab i u).2) h.upper_isSmoothEmbedding
    h.isPointed.upper_disjoint
  refine ⟨ha, hb, fun i j s t hst h0 => ?_⟩
  obtain ⟨ε, hc⟩ := h.exists_crossing i j s t
    (by rw [← (hab i s).1, ← (hab j t).2, hst])
  rw [← show ι ∘ a i = α i from funext fun u => (hab i u).1,
    ← show ι ∘ b j = β j from funext fun u => (hab j u).2] at hc
  have h1 := h.complexStructure.frame (a i) (b j) s t ε (ha.velocity_ne_zero i s)
    (hb.velocity_ne_zero j t) hc
  rw [h0, mul_zero] at h1
  exact lt_irrefl 0 h1

omit [Nonempty S] [FiniteDimensional ℝ E] in
/-- The basepoints of a Heegaard diagram with a complex structure lie off its curves. -/
theorem basepoint_notMem (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    {w' : Fin k → S} (hw : ∀ i, ι (w' i) = w i) (i : Fin k) (j : Fin (g + k - 1)) :
    w' i ∉ range (a j) ∧ w' i ∉ range (b j) := by
  have hoff := (h.isPointed.basepoint_mem i).2
  rw [mem_union, not_or] at hoff
  constructor
  · rintro ⟨s, hs⟩
    exact hoff.1 (mem_iUnion.2 ⟨j, s, by rw [← (hab j s).1, hs, hw i]⟩)
  · rintro ⟨s, hs⟩
    exact hoff.2 (mem_iUnion.2 ⟨j, s, by rw [← (hab j s).2, hs, hw i]⟩)

end DiagramClasses

end HeegaardFloer
