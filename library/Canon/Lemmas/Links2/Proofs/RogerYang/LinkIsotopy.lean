/-
Isotopies of generalized framed links in the proofs.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Chain
import Canon.Published2.RogerYang.LinkIsotopy

/-!
# Isotopies of generalized framed links in the proofs

The smooth families of parametrised generalized framed links of the proofs are the official
isotopies.

## Main result

* `Published2.Links.RogerYang.isLinkFamily_iff`
-/

open Skein.RogerYang

namespace Published2.Links.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- **Isotopies of generalized framed links.**  A family of framed knots and framed arcs is a smooth
family of parametrised links in the proofs exactly when it is an official isotopy of generalized
framed links, for every punctured surface. -/
theorem isLinkFamily_iff {V : Set Sbar} {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ} :
    IsLinkFamily V c a ↔ Published2.RogerYang.IsLinkIsotopy V c a :=
  Iff.rfl

end Published2.Links.RogerYang
