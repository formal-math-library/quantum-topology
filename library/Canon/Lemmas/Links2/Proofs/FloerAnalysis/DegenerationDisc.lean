/-
The discs of index one of the degeneration parity and the official rigid disks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.IndexOneDisks

/-!
# The discs of the degeneration parity

The proof of the degeneration parity counts discs of index one, up to translation, between two
common points of the tori of two families of circles.  They are the unparametrised holomorphic disks
of Maslov index one when the circles of the two families cross each other.

## Main results

* `Published2.Links.IndexOneDisks.exists_equiv_degenerationDisc`: the discs agree.
-/

open scoped Manifold
open FloerAnalysis.Degeneration HeegaardFloer HeegaardFloer.CurveFamily Set

namespace Published2.Links.IndexOneDisks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}

/-- **The discs of the degeneration parity** between two generators are the unparametrised disks of
Maslov index one, with the same homotopy classes and the same orbits of holomorphic maps, for two
families of closed curves that cross and every path of almost complex structures. -/
theorem exists_equiv_degenerationDisc (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (x y : Gen α β) :
    ∃ e : Disc α β J x y ≃
        Published2.IndexOneDisks.Disks (range ∘ α) (range ∘ β) J (x : SymmetricProductSpace S d) y,
      ∀ p, (e p).1.1 = p.1.1 ∧ Subtype.val (e p).2 = p.2.1 :=
  exists_equiv_disks J x.1 y.1 hα hβ hαβ

end Published2.Links.IndexOneDisks
