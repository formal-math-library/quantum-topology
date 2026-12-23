import Canon.Lemmas.EulerStructure.TorsionSubdivision
import Canon.Published2.EulerStructure.FamilyTorsion

/-!
# The torsion of a fundamental family of cells

`Topology.CWComplex.IsEulerTorsion.OfFamily` is the torsion of a fundamental family of cells in a
covering with the first homology as its group. For the maximal abelian covering of a finite CW
complex it is the official notion.
-/

universe u v

open AlgebraicTopology Topology Topology.CWComplex

namespace Published2.Links.EulerStructure

/-- **The torsion of a fundamental family** of cells in the maximal abelian covering is the official
one. -/
theorem ofFamily_iff_isFamilyTorsion {X E : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [Topology.CWComplex.Finite (Set.univ : Set X)]
    [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)} {F : Type v} [Field F]
    (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (f : FundamentalFamily p) (ω : HomologyOrientation X) (t : F) :
    IsEulerTorsion.OfFamily p hp.1 φ f ω t ↔
      Published2.EulerStructure.IsFamilyTorsion hp φ f ω t := by
  have hd {N : ℕ → ℕ} (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n) (d : ℕ) :
      (∀ n, N n ≠ 0 → n ∈ Finset.Iic d) ↔ ∀ n, d < n → IsEmpty (cell (Set.univ : Set X) n) := by
    refine forall_congr' fun n => ?_
    rw [← (ord n).isEmpty_congr, ← Fintype.card_eq_zero_iff, Fintype.card_fin, Finset.mem_Iic,
      ← not_lt, not_imp_not]
  constructor
  · rintro ⟨N, ord, ε, c, k, h, h', d, t₀, h1, h2, h3, h4, h5, h6⟩
    exact ⟨N, ord, ε, t₀, c, k, h, h', d, h1, h2, h3, h4, (hd ord d).1 h5, h6⟩
  · rintro ⟨N, ord, ε, t₀, c, k, h, h', d, h1, h2, h3, h4, h5, h6⟩
    exact ⟨N, ord, ε, c, k, h, h', d, t₀, h1, h2, h3, h4, (hd ord d).2 h5, h6⟩

end Published2.Links.EulerStructure
