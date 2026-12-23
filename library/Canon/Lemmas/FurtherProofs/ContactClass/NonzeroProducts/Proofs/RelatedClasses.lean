/-
Classes that are not zero, carried to related circles by triangles that go up only.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.RelatedFamilies

/-!
# Classes that are not zero on related circles

The products with the unit of two related families are bijective on the hat homology.  So when the
triangles that avoid the basepoint lead from the generators of a cycle to few generators, these have
a cycle that is no boundary if the first one is none.

## Main result

* `FurtherProofs.ContactClass.exists_cycle_of_related`: a cycle on these generators.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

/-- A cycle that is no boundary and has one generator only. -/
theorem single_notMem_range_of_support_subset {G : Type*}
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {c : G} (p : G → Prop)
    (h : ∃ b : G →₀ ZMod 2, (b.support : Set G) ⊆ {v | v = c ∧ p v} ∧ d b = 0 ∧
      b ∉ LinearMap.range d) :
    d (Finsupp.single c 1) = 0 ∧ Finsupp.single c 1 ∉ LinearMap.range d ∧ p c := by
  obtain ⟨b, hbc, hb, hb'⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r, b = Finsupp.single c r := Finsupp.support_subset_singleton'.1 fun v hv =>
    Finset.mem_singleton.2 (hbc hv).1
  obtain rfl | rfl := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
  · exact absurd ⟨0, by simp⟩ hb'
  · exact ⟨hb, hb', (hbc (by simp : c ∈ _)).2⟩

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {hil : i ≠ l} (hk : D.k = 1) (hD : D.IsAdmissible)
  {hij : i ≠ j} (hjl : j ≠ l) (h : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve l))
  {P R : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
include hk hD hjl h hP hR

/-- **Cycles on related circles.**  If the non-negative triangles of index zero that avoid the
basepoint lead from the generators of a cycle that is no boundary to the set `S`, some cycle of
generators in `S` is no boundary. -/
theorem exists_cycle_of_related {a : D.Generator i j →₀ ZMod 2}
    (ha : (D.pair i j hij).hatDifferential P a = 0)
    (ha' : a ∉ LinearMap.range ((D.pair i j hij).hatDifferential P)) {S : Set (D.Generator i l)}
    (hS : ∀ x ∈ a.support, ∀ y ∈ torsionGenerators D m j l, ∀ (v : D.Generator i l)
      (ψ : D.TriClass x y v),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity (D.w m) ψ 0 →
      (∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k) → v ∈ S) :
    ∃ b : D.Generator i l →₀ ZMod 2, (b.support : Set _) ⊆ S ∧
      (D.pair i l hil).hatDifferential R b = 0 ∧
      b ∉ LinearMap.range ((D.pair i l hil).hatDifferential R) := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ hij hjl hil hP hQ hR
  obtain ⟨u, hu⟩ := exists_isUnitCycle hk hD h hQ
  obtain ⟨-, τ, -, hfam⟩ := id hK
  refine ⟨triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (a ⊗ₜ u),
    support_triangleMap_subset_of_rigid hil K (A := a.support)
      (fun x hx y hy v ⟨t, ψ, hw, hμ, ht⟩ => hS x hx y hy v ψ ((hμ 0).2 rfl) ((hw m 0).2 rfl)
        fun q hq k hk => (Δ.multiplicity_nonneg_of_triangle hfam ht hq hk).1)
      Subset.rfl hu.mem_torsion, ?_, fun hb => ha' ((hu.right hij hil hP hR hK).mem_range a ha hb)⟩
  rw [hatDifferential_product hD hP hQ hR hK, ha, hu.map_eq_zero]
  simp

end FurtherProofs.ContactClass

end
