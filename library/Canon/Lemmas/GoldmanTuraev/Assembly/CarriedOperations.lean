/-
An expansion carries the operations of loops exactly if it is homomorphic.
-/
import Canon.GoldmanTuraev.Expansion
import Canon.GoldmanTuraev.Homomorphic
import Canon.Lemmas.GoldmanTuraev.Assembly.ExpansionOperations

/-!
# Homomorphic expansions carry the operations

A special expansion always carries the bracket of loops to that of Kirillov, Kostant and Souriau.
So it carries both operations as soon as it carries the framed cobracket to `δ^alg`, that is, if it
is homomorphic.

## Main result

* `GoldmanTuraev.isHomomorphicExpansion_tfae`
-/

noncomputable section

namespace GoldmanTuraev

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* KV.Ass K (Fin n)}
  {f : Goldman.FreeLoopClass P.carrier → KV.CyclicSeries K (Fin n)}

/-- **Homomorphic expansions.**  Let `f` be the map of free loop classes that `θ` induces.  Then `θ`
is homomorphic exactly if it carries the operations of loops to some operations of cyclic words, and
these are then the necklace bracket and `δ^alg`. -/
theorem isHomomorphicExpansion_tfae (hf : IsInducedMap θ f) :
    List.TFAE [IsHomomorphicExpansion γ θ,
      CarriesOperations γ θ f necklaceBracket divCobracket,
      ∃ B D, CarriesOperations γ θ f B D] := by
  tfae_have 1 → 2 := fun ⟨hθ, f', hf', hD⟩ => by
    obtain rfl : f' = f := funext fun p => by
      obtain ⟨α, rfl⟩ := P.classOf_surjective p
      exact (hf' α).trans (hf α).symm
    exact ⟨hθ, hθ.carriesBracket_necklace hf, hD, rfl⟩
  tfae_have 2 → 3 := fun h => ⟨_, _, h⟩
  tfae_have 3 → 1 := fun ⟨_, _, h⟩ =>
    ⟨h.isSpecialExpansion, f, hf, h.eq_divCobracket ▸ h.carriesFramedCobracket⟩
  tfae_finish

end GoldmanTuraev
