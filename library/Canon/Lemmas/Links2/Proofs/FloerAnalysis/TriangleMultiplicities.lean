/-
The functions of the multiplicities of a class of triangles are its domains.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Published2.TriangleDomain

/-!
# The multiplicities of a class of triangles

The proofs give the multiplicities of a class of Whitney triangles by a function on the surface
whose value at each point off the three families of curves is a multiplicity of the class there.  A
class has only one multiplicity at such a point, so these functions are its domains.

## Main results

* `Published2.Links.TriangleDomain.isTriangleMultiplicities_iff`: the two notions agree.
-/

open FloerAnalysis HeegaardFloer Set

namespace Published2.Links.TriangleDomain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- **The multiplicities of a class of triangles** of the proofs are the official domain of the
class, for all families of closed curves, classes and functions. -/
theorem isTriangleMultiplicities_iff
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : S → ℤ} :
    HS.IsTriangleMultiplicities a b c ψ f ↔
      Published2.TriangleDomain.IsTriangleDomain (range ∘ a) (range ∘ b) (range ∘ c) ψ f := by
  have hoff : ∀ p, (p ∉ ⋃ k, (range ∘ a) k ∪ (range ∘ b) k ∪ (range ∘ c) k) ↔
      (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k) := fun p => by
    simp only [mem_iUnion, mem_union, Function.comp_apply, not_exists, not_or, forall_and,
      and_assoc]
  constructor
  · intro h p hp n
    obtain ⟨ha, hb, hc⟩ := (hoff p).1 hp
    exact ⟨fun hn => (existsUnique_isTriangleMultiplicity ha hb hc ψ).unique hn (h p ha hb hc),
      fun hn => hn ▸ h p ha hb hc⟩
  · exact fun h p ha hb hc => (h p ((hoff p).2 ⟨ha, hb, hc⟩) _).2 rfl

end Published2.Links.TriangleDomain
