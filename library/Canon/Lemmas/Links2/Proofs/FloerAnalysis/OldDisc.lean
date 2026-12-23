/-
The old discs of a free stabilisation and the moduli spaces of the classes of Maslov index one.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.LINK.FreeModelDiscs

/-!
# Old discs and moduli spaces

The proof of invariance under free stabilisation compares the holomorphic discs of the new diagram
with the *old discs*, those of index one with a given domain in the old diagram:
`FloerAnalysis.Link.IsOldDisc`.  They are the elements of the moduli spaces
`HeegaardFloer.moduliSpace` of the classes that have one as a Maslov index and the given domain.
There is at most one such class, unless the surface has genus two and there is only one basepoint,
and then the old discs are the whole moduli space of the class.

## Main results

* `Published2.Links.FloerAnalysis.setOf_isOldDisc_eq_iUnion`: old discs of any diagram.
* `Published2.Links.FloerAnalysis.setOf_isOldDisc_eq_moduliSpace`: old discs for the domain of a
  class of index one.
-/

open scoped Manifold
open Set HeegaardFloer _root_.FloerAnalysis _root_.FloerAnalysis.Link

namespace Published2.Links.FloerAnalysis

variable {k : ℕ} {P : LinkPointed k} (J : P.Path) {x y : P.D.Generator} {g : P.D.Surface → ℤ}

variable (x y g) in
/-- The old discs with the domain `g` are the elements of the moduli spaces of the classes that
have one as a Maslov index and the domain `g`. -/
theorem setOf_isOldDisc_eq_iUnion :
    {w | IsOldDisc J x y g w} =
      ⋃ φ ∈ {φ | IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 ∧
        IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g},
      moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
        x.1 y.1 φ := by
  ext w
  simp only [IsOldDisc, mem_iUnion₂, mem_ofPred_eq, exists_prop, and_assoc]

/-- **The old discs form a moduli space.**  If the class `φ` has one as a Maslov index and the
domain `g`, then the old discs with the domain `g` are the holomorphic discs in the class `φ`,
unless the surface has genus two and there is only one basepoint. -/
theorem setOf_isOldDisc_eq_moduliSpace (hgk : ¬ (P.D.genus = 2 ∧ P.D.k = 1))
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    (hφ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1)
    (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g) :
    {w | IsOldDisc J x y g w} =
      moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper))
        x.1 y.1 φ :=
  ext fun _ => ⟨fun ⟨_, _, hψ, hw⟩ => P.D.eq_of_isDomain hgk hψ hg ▸ hw, fun hw => ⟨φ, hφ, hg, hw⟩⟩

end Published2.Links.FloerAnalysis
