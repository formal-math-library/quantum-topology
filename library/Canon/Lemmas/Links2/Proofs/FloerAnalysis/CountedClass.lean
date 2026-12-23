/-
The classes of discs counted by the hat differential.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Published2.IndexOneDisks

/-!
# The classes counted by the hat differential

`FloerAnalysis.Stab.IsCounted a b w φ` says that one is a Maslov index of the class `φ` of Whitney
disks, and the only one, and that its multiplicity at every basepoint is zero.  This is the official
condition `Published2.IndexOneDisks.IsIndexOneOver` with all multiplicities equal to zero.
-/

namespace Published2.Links.FloerAnalysis

/-- A class is counted by the hat differential, in the sense of the stabilisation proofs, exactly
when it has Maslov index one and multiplicity zero at every basepoint. -/
theorem isCounted_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S) {x y : SymmetricProductSpace S d}
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus a) (HeegaardFloer.torus b) x y) :
    _root_.FloerAnalysis.Stab.IsCounted a b w φ ↔ IndexOneDisks.IsIndexOneOver a b w 0 φ := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    exact ⟨fun μ => ⟨h₂ μ, fun e => e ▸ h₁⟩, h⟩
  · rintro ⟨h₁, h⟩
    exact ⟨(h₁ 1).2 rfl, fun μ => (h₁ μ).1, h⟩

end Published2.Links.FloerAnalysis
