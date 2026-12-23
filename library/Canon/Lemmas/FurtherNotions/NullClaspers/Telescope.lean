/-
Alternating sums of the results of surgery on groups of null Y-graphs.
-/
import Canon.Lemmas.FurtherNotions.NullClaspers.BaseChange
import Canon.Lemmas.FurtherNotions.NullClaspers.SubsetSums

/-!
# Surgery on several null Y-graphs at a time

Let `f` be a function of the knots in integral homology spheres which vanishes on the alternating
sums of the results of surgery on `n` disjoint null Y-graphs.  Then `f` also vanishes on the
alternating sums of the results of surgery on `n` groups of null Y-graphs, each group being taken as
a whole.

## Main definitions and results

* `FurtherNotions.NullClaspers.VanishesOnYGraphs`: the hypothesis.
* `FurtherNotions.NullClaspers.VanishesOnYGraphs.sum_biUnion_eq_zero`: the statement.
-/

open Clasper FurtherTheory.NullMove
open scoped Manifold

namespace FurtherNotions.NullClaspers

/-- The knots in integral homology 3-spheres. -/
abbrev SpherePair : Type 1 :=
  Σ M : {M : BordismB.ClosedOrientedManifold 3 //
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}, Knot.Link (𝓡 3) M.1.carrier 1

variable {V : Type*} [AddCommGroup V] {n : ℕ} {f : SpherePair → V}

/-- The function `f` of the knots in integral homology spheres vanishes on the alternating sums of
the results of surgery on `n` disjoint null Y-graphs. -/
def VanishesOnYGraphs (n : ℕ) (f : SpherePair → V) : Prop :=
  ∀ (x : SpherePair) (G : Fin n → GraphClasper x.1.1.orientation x.2.carrier)
    (y : Finset (Fin n) → SpherePair),
    (∀ i, (G i).IsYGraph ∧ (G i).IsNullClasper x.2) →
    Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) →
    (∀ I, IsNullSurgeryResult x.2 G I (y I).1.1.orientation (y I).2) →
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • f (y I) = 0

/-- **Groups of null Y-graphs.**  A function which vanishes on the alternating sums of `n` null
Y-graphs vanishes on those of `n` disjoint groups of them. -/
theorem VanishesOnYGraphs.sum_biUnion_eq_zero (hf : VanishesOnYGraphs n f)
    {Y : BordismB.ClosedOrientedManifold 3}
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier) {K : Knot.Link (𝓡 3) Y.carrier 1}
    {m : ℕ} {S : Fin m → GraphClasper Y.orientation K.carrier}
    (hS : ∀ v, (S v).IsYGraph ∧ (S v).IsNullClasper K)
    (hd : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier)
    {A : Fin n → Finset (Fin m)} (hA : ∀ i, (A i).Nonempty)
    (hdA : Pairwise fun i j => Disjoint (A i) (A j))
    {P : Finset (Fin n) → {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}}
    {L : ∀ I, Knot.Link (𝓡 3) (P I).1.carrier 1}
    (hL : ∀ I, IsNullSurgeryResult K S (I.biUnion A) (P I).1.orientation (L I)) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • f ⟨P I, L I⟩ = 0 := by
  classical
  have hmem : ∀ (I : Finset (Fin n)) i, ∀ a ∈ A i, a ∈ I.biUnion A ↔ i ∈ I :=
    fun I i a ha => by
      refine ⟨fun h => ?_, fun h => Finset.mem_biUnion.2 ⟨i, h, ha⟩⟩
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.1 h
      by_contra hi
      exact Finset.disjoint_left.1 (hdA (ne_of_mem_of_not_mem hj hi)) haj ha
  have hK : ∀ i, Disjoint (S i).carrier K.carrier := fun i => disjoint_carrier (hS i).1.2.2.1
  -- the value of the invariant after surgery on any of the claspers
  have hex : ∀ J : Finset (Fin m), ∃ (M : {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}) (K' : Knot.Link (𝓡 3) M.1.carrier 1),
      IsNullSurgeryResult K S J M.1.orientation K' ∧
        ∀ I : Finset (Fin n), I.biUnion A = J → f ⟨M, K'⟩ = f ⟨P I, L I⟩ := fun J => by
    by_cases h : ∃ I : Finset (Fin n), I.biUnion A = J
    · obtain ⟨I, rfl⟩ := h
      refine ⟨P I, L I, hL I, fun I' hI => ?_⟩
      rw [show I' = I from Finset.ext fun i => by
        obtain ⟨a, ha⟩ := hA i
        rw [← hmem I i a ha, ← hmem I' i a ha, hI]]
    · obtain ⟨M, K', h'⟩ := exists_isNullSurgeryResult Y S J (fun i _ j _ hij => hd hij)
        fun i _ => hK i
      exact ⟨⟨M, (isIntegralHomologySphere_iff (fun i _ => ⟨(hS i).1.2.2.2, (hS i).2.1⟩)
        (fun i _ j _ hij => hd hij) (fun i _ => hK i) h').1 hY⟩, K', h',
        fun I hI => absurd ⟨I, hI⟩ h⟩
  choose M K' hz hzf using hex
  have key := NullClaspers.sum_biUnion_eq_zero (g := fun J => f ⟨M J, K' J⟩)
    (fun J a ha haJ => ?_) hA hdA fun i => Finset.disjoint_empty_left _
  · simpa only [hzf _ _ (Finset.empty_union _).symm] using key
  · obtain ⟨Q, K₁, C, hQ, hC, hdC, h⟩ := exists_baseChange hY hS hd (a := ⟨a, ha⟩) haJ
    refine hf ⟨⟨Q, hQ⟩, K₁⟩ C (fun I => ⟨M (J ∪ I.image a), K' _⟩) hC hdC fun I => (h I _ _).2 ?_
    rw [Finset.map_eq_image]
    exact hz _

end FurtherNotions.NullClaspers
