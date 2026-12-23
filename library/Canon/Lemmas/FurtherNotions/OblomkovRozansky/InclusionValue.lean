import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Induction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.EmptyMatrix

/-!
# Values of the inclusion functor

The inclusion functor takes a Koszul matrix for some consecutive strands to one for all strands,
with the rows `[g_lk | β]` of the straight strands for the new pairs.

## Main results

* `FurtherTheory.exists_inclusion_value`: the value of the inclusion functor.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {a r n : ℕ} (h : a + r ≤ n)

variable {α β : Root r 1 → (reducedSpace r).Point → ℂ} {w : Root r 1 → StrongGroup Unit r 2 → ℂˣ}
  {M : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z}

/-- The inclusion functor takes a Koszul matrix to one with the rows `[g_lk | β]` for the new pairs.
The columns for the old pairs are any independent functions of some weight that restrict to those of
the block. -/
theorem exists_inclusion_value (P : KoszulPresentation α β (weightAction w) M) {κ : Type}
    (f : κ → (reducedSpace n).ring) (hf : ∀ j, ∃ θ, (reducedSpace n).HasWeight θ (f j).1)
    (hind : LinearIndependent ℂ fun j (z : (blockSpace a r n).Point) => (f j).1 z.1) :
    ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (A B : Root n 1 → ReducedPoint n → ℂ) (w' : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
      Nonempty ((inclusionFunctor h).obj ((CategoryTheory.Quotient.functor _).obj M) ≅
        (CategoryTheory.Quotient.functor _).obj K) ∧
      Nonempty (KoszulPresentation A B (weightAction w') K) ∧
      (∀ l ∉ Set.range (blockRoot h), A l = lowerG l) ∧
      (∀ j k, (∀ z, α k (blockPoint h z) = (f j).1 z.1) → A (blockRoot h k) = (f j).1) ∧
      ∀ j k, (∀ z, β k (blockPoint h z) = (f j).1 z.1) → B (blockRoot h k) = (f j).1 := by
  obtain ⟨K, A, B, w', hK, hP, h₁, h₂, h₃⟩ := exists_leftAdjoint_value h (P.block h) f hf hind
    (pushForwardAdjunction neg_reducedPotential_mem_span (monotone_blockLabel a r))
  exact ⟨K, A, B, w', (nonempty_inclusionFunctor_iso h).elim fun e => hK.map (e.app _ ≪≫ ·), hP, h₁,
    fun j k e => h₂ j k (funext e), fun j k e => h₃ j k (funext e)⟩

end FurtherTheory
