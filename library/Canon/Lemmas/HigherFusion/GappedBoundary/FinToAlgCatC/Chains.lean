/-
Chains of adjoints of semisimple finite bimodule categories in `Alg₁(Cat_k)`.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Composite
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableAdjoints
import Canon.Lemmas.TensorCat.Dual.Assembly
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint

/-!
# Adjoints in `Alg₁(Cat_k)` of semisimple finite bimodule categories

Let `M` be a semisimple finite bimodule category between semisimple finite tensor categories `A`
and `B` such that composites of semisimple bimodule categories over `A` and over `B` are
semisimple. Then `M` is 2-dualizable in `Alg₁(Cat_k)` and lies in an infinite chain of
adjunctions whose units and counits lie in infinite chains again.

* `HigherFusion.IsSemisimpleMiddle`: composites over `B` of semisimple bimodule categories are
  semisimple.
* `HigherFusion.exists_adjunctions_finBimodToCatC`.
* `HigherFusion.exists_adjunctionChain_finBimodToCatC`.
* `HigherFusion.isTwoDualizable_finBimodToCatC`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k]

/-- Composites over `B` of semisimple finite bimodule categories are semisimple. -/
def IsSemisimpleMiddle (B : FinTensorCat.{w, w, w + 1} k) : Prop :=
  ∀ (A C : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k A B) (N : FinBimodCat k B C)
    (P : FinBimodCat k A C), IsSemisimple M.carrier → IsSemisimple N.carrier →
      Nonempty (FinBimodCat.Composite M N P) → IsSemisimple P.carrier

variable {A B : FinTensorCat.{w, w, w + 1} k}

/-- An adjunction `F ⊣ G` of semisimple bimodule categories over semisimple middles gives
`G ⊣ F` in `Alg₁(Cat_k)`, with a unit and a counit in infinite chains of adjunctions. -/
theorem exists_adjunction_of_finAdjunction (hA : IsSemisimpleMiddle A)
    (hB : IsSemisimpleMiddle B) [IsSemisimple A.carrier] [IsSemisimple B.carrier]
    {F : FinBimodCat k A B} {G : FinBimodCat k B A} [IsSemisimple F.carrier]
    [IsSemisimple G.carrier] (a : FinBimodCat.Adjunction F G) :
    ∃ b : BimodCatC.Adjunction (finBimodToCatC G) (finBimodToCatC F),
      BimodCatC.HasAdjointChain b.unit ∧ BimodCatC.HasAdjointChain b.counit := by
  have : IsSemisimple a.GF.carrier := hB A A F G _ ‹_› ‹_› ⟨a.compGF⟩
  have : IsSemisimple a.FG.carrier := hA B B G F _ ‹_› ‹_› ⟨a.compFG⟩
  exact ⟨finAdjunctionToCatC a, hasAdjointChain_finHomToCatC a.hasAdjointChain_unit,
    hasAdjointChain_finHomToCatC a.hasAdjointChain_counit⟩

/-- A semisimple bimodule category over semisimple middles has one semisimple adjoint on both
sides in `Alg₁(Cat_k)`. -/
theorem exists_adjunctions_finBimodToCatC (hA : IsSemisimpleMiddle A)
    (hB : IsSemisimpleMiddle B) [IsSemisimple A.carrier] [IsSemisimple B.carrier]
    (M : FinBimodCat k A B) [IsSemisimple M.carrier] :
    ∃ (G : BimodCatC k (finToCatC A) (finToCatC B))
      (a : BimodCatC.Adjunction (finBimodToCatC M) G)
      (b : BimodCatC.Adjunction G (finBimodToCatC M)),
        (BimodCatC.HasAdjointChain a.unit ∧ BimodCatC.HasAdjointChain a.counit) ∧
          BimodCatC.HasAdjointChain b.unit ∧ BimodCatC.HasAdjointChain b.counit := by
  obtain ⟨G, adj, hG⟩ := FinBimodCat.exists_adjunction_of_isSemisimple M
    (fun N GF hN h => hA B B N M GF hN ‹_› h)
    (fun N GF X hN h h' => hB B A GF N X (hA B B N M GF hN ‹_› h) hN h')
    (fun N GF X hN h h' => hB A B M GF X ‹_› (hA B B N M GF hN ‹_› h) h')
  have : IsSemisimple adj.GF.carrier := hB A A M G _ ‹_› hG ⟨adj.compGF⟩
  have : IsSemisimple adj.FG.carrier := hA B B G M _ hG ‹_› ⟨adj.compFG⟩
  obtain ⟨adj', -, -⟩ := adj.exists_swap (fun X h => hA A B adj.GF M X ‹_› ‹_› h)
    (fun X h => hA B A G adj.GF X hG ‹_› h)
  obtain ⟨a, ha⟩ := exists_adjunction_of_finAdjunction hB hA adj'
  obtain ⟨b, hb⟩ := exists_adjunction_of_finAdjunction hA hB adj
  exact ⟨finBimodToCatC G, a, b, ha, hb⟩

/-- A semisimple bimodule category over semisimple middles lies in an infinite chain of
adjunctions in `Alg₁(Cat_k)`, with units and counits in infinite chains again. -/
theorem exists_adjunctionChain_finBimodToCatC (hA : IsSemisimpleMiddle A)
    (hB : IsSemisimpleMiddle B) [IsSemisimple A.carrier] [IsSemisimple B.carrier]
    (M : FinBimodCat k A B) [IsSemisimple M.carrier] :
    ∃ c : BimodCatC.AdjunctionChain (finBimodToCatC M), c.HasAdjointChains := by
  obtain ⟨G, a, b, ha, hb⟩ := exists_adjunctions_finBimodToCatC hA hB M
  exact ⟨⟨fun _ => finBimodToCatC M, fun _ => G, rfl, fun _ => a, fun _ => b⟩,
    fun _ => ⟨ha.1, ha.2, hb.1, hb.2⟩⟩

/-- A semisimple bimodule category over semisimple middles is 2-dualizable in
`Alg₁(Cat_k)`. -/
theorem isTwoDualizable_finBimodToCatC (hA : IsSemisimpleMiddle A)
    (hB : IsSemisimpleMiddle B) [IsSemisimple A.carrier] [IsSemisimple B.carrier]
    (M : FinBimodCat k A B) [IsSemisimple M.carrier] :
    (finBimodToCatC M).IsTwoDualizable :=
  have ⟨c, hc⟩ := exists_adjunctionChain_finBimodToCatC hA hB M
  c.isTwoDualizable hc

end HigherFusion
