/-
Equivalences of filtered complexes from matched generators, and of their shifts.
-/
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Mirror.WPower

/-!
# Generators, shifts and equivalence

## Main results

* `GridConcordance.equivalent_of_entries`: a bijection of generators matching gradings, levels
  and coefficients of the differentials gives an equivalence.
* `GridConcordance.equivalent_shiftComplex`: shifts of equivalent complexes are equivalent.
-/

namespace GridConcordance

open FilteredComplex

/-- A bijection of generators matching gradings, levels and coefficients of the differentials
gives an equivalence. -/
theorem equivalent_of_entries {C C' : FilteredComplex} (σ : C.Generator ≃ C'.Generator)
    (hM : ∀ x, C'.maslov (σ x) = C.maslov x) (hA : ∀ x, C'.level (σ x) = C.level x)
    (hd : ∀ x y, C'.d (Finsupp.single (σ x) 1) (σ y) = C.d (Finsupp.single x 1) y) :
    C.Equivalent C' :=
  Equivalent.of_generatorEquiv σ hM hA fun x => Finsupp.ext fun z => by
    obtain ⟨y, rfl⟩ := σ.surjective z
    rw [Finsupp.mapDomain_apply σ.injective, hd]

/-- Shifts of equivalent complexes are equivalent. -/
theorem equivalent_shiftComplex {C C' : FilteredComplex} (e : C.Equivalent C') (s t : ℤ) :
    (shiftComplex C s t).Equivalent (shiftComplex C' s t) := by
  obtain ⟨-, -, f, g, h, h', f1, g1, h1, h1', f2, g2, h2, h2', fd, gd, r, r'⟩ := e
  have hG : ∀ (D : FilteredComplex) (e : ℤ) (v : D.Generator →₀ ZMod 2),
      v ∈ (shiftComplex D s t).grading e ↔ v ∈ D.grading (e - s) := fun D e v => by
    simp only [FilteredComplex.grading, Finsupp.mem_supported]
    refine forall₂_congr fun x _ => ?_
    change D.maslov x + s = e ↔ D.maslov x = e - s
    omega
  have hF : ∀ (D : FilteredComplex) (m : ℤ) (v : D.Generator →₀ ZMod 2),
      v ∈ (shiftComplex D s t).filtration m ↔ v ∈ D.filtration (m - t) := fun D m v => by
    simp only [FilteredComplex.filtration, Finsupp.mem_supported]
    refine forall₂_congr fun x _ => ?_
    change D.level x + t ≤ m ↔ D.level x ≤ m - t
    omega
  refine ⟨(shiftComplex C s t).isComplex, (shiftComplex C' s t).isComplex, f, g, h, h',
    fun e v hv => (hG C' e _).2 (f1 _ v ((hG C e v).1 hv)),
    fun e v hv => (hG C e _).2 (g1 _ v ((hG C' e v).1 hv)), fun e v hv => (hG C _ _).2 ?_,
    fun e v hv => (hG C' _ _).2 ?_, fun m v hv => (hF C' m _).2 (f2 _ v ((hF C m v).1 hv)),
    fun m v hv => (hF C m _).2 (g2 _ v ((hF C' m v).1 hv)),
    fun m v hv => (hF C m _).2 (h2 _ v ((hF C m v).1 hv)),
    fun m v hv => (hF C' m _).2 (h2' _ v ((hF C' m v).1 hv)), fd, gd, r, r'⟩
  · exact (show e + 1 - s = e - s + 1 by ring) ▸ h1 _ v ((hG C e v).1 hv)
  · exact (show e + 1 - s = e - s + 1 by ring) ▸ h1' _ v ((hG C' e v).1 hv)

end GridConcordance
