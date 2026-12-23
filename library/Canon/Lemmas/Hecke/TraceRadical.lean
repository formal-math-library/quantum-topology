import Canon.Hecke.TraceRadical
import Canon.Lemmas.Hecke.MarkovExistence

/-!
# Membership in the radical of `tr_{N,K}`

## Main result

* `HeckeAlgebraB.mem_traceRadical_iff`: membership is tested on any Markov trace of weight
  `η_{N,K}`.
-/

namespace HeckeAlgebraB

variable {q : ℂ} {N n : ℕ}

/-- For `q ≠ -1` the radical is that of any given Markov trace of weight `η_{N,K}`. -/
theorem mem_traceRadical_iff (hq : 1 + q ≠ 0) {tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsMarkovTrace q tr)
    (hw : tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ N) / ((1 + q) * (1 - q ^ N)))
    {x : HeckeAlgebraB ℂ (q - 1) q n} :
    x ∈ traceRadical q N n ↔ ∀ y, tr (toLimit (q - 1) q n (x * y)) = 0 := by
  refine ⟨fun hx => hx tr h hw, fun hx tr' h' hw' => ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isMarkovTrace_weight hq
    ((q - q ^ N) / ((1 + q) * (1 - q ^ N)))
  rw [(huniq tr' ⟨h', hw'⟩).trans (huniq tr ⟨h, hw⟩).symm]
  exact hx

end HeckeAlgebraB
