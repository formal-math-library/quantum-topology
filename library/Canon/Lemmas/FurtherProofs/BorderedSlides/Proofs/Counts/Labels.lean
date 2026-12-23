/-
Numbers of domains and labels of generators.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Domains

/-!
# Numbers of domains and labels of generators

## Main definitions

* `FurtherProofs.BorderedSlides.Curves.labels`: the curves on which a generator has points.
* `FurtherProofs.BorderedSlides.domainCount`: the number of rigid domains modulo two.
-/

open Canon.Floer.Heegaard

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {ι κ σ : Type}

/-- The curves on which a generator has points. -/
def Curves.labels (C : Curves M ι κ) (X : Set M.Dart) : Set ι × Set κ := (C.alpha '' X, C.beta '' X)

/-- The number of rigid domains, modulo two. -/
def domainCount (F : Set M.Dart) (z : σ → M.Dart) (f : σ → ℤ) (c : ℤ) (X Y : Set M.Dart) : ZMod 2 :=
  (rigid F z f c X Y).ncard

end FurtherProofs.BorderedSlides
