import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert
import Canon.Published3.InfinityCat.ActiveInert

/-!
# The active–inert factorisation of the proofs

The proofs factorise a map of multi-simplices through the interval that its values span: the
inclusion of the interval is given by a formula, and the map onto it is chosen. Both are the parts
of the official factorisation.

## Main results

* `Published3.Links.ActiveInert.span_eq`: the object between the two maps.
* `Published3.Links.ActiveInert.spanIncl_eq`, `toSpan_eq`: the inert and the active part.
-/

open CategoryTheory

namespace Published3.Links.ActiveInert

variable {n : ℕ} {m k : Canon.MultiSimplex n} (g : m ⟶ k)

/-- The span of the values of a map is the object between the two parts. -/
theorem span_eq : Canon.MultiSimplex.span g = MultiSimplex.spannedInterval g :=
  rfl

/-- The inclusion of the span is the inert part. -/
theorem spanIncl_eq : Canon.MultiSimplex.spanIncl g = MultiSimplex.inertPart g :=
  funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Fin.ext (Nat.add_comm _ _)))

/-- The map onto the span is the active part. -/
theorem toSpan_eq : Canon.MultiSimplex.toSpan g = MultiSimplex.activePart g := by
  refine Canon.MultiSimplex.comp_spanIncl_cancel ((Canon.MultiSimplex.toSpan_comp g).trans ?_)
  refine funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext ?_))
  exact (Nat.add_sub_cancel' (Fin.le_def.1 ((g i).toOrderHom.monotone (Fin.zero_le t)))).symm

end Published3.Links.ActiveInert
