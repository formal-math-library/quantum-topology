/-
The monodromy of a principal bundle in the proofs and the official holonomy.
-/
import Canon.FiniteGauge.Holonomy
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.Lemmas.FiniteGauge.Monodromy

/-!
# The holonomy of a principal bundle

A point of a fibre of a principal bundle with discrete structure group gives a homomorphism from
the fundamental group of the base to the structure group, by lifting loops. The proofs' monodromy
homomorphism is the official holonomy, for every group, every base space and every point.
-/

universe u v

namespace Published2.Links.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- The monodromy homomorphism of the proofs at a point `e` of a fibre of the bundle `P` is the
official holonomy, at the same point, of the official bundle that corresponds to `P`. -/
theorem holonomy_principalBundle (P : Canon.FiniteGauge.PrincipalBundle G X) {x : X}
    (e : P.proj ⁻¹' {x}) : (principalBundle P).holonomy e = P.monodromyHom e :=
  rfl

/-- The official holonomy of an official bundle `P` at a point `e` of a fibre is the monodromy
homomorphism of the corresponding bundle of the proofs at the same point. -/
theorem monodromyHom_principalBundle_symm (P : FiniteGauge.PrincipalBundleB G X) {x : X}
    (e : P.proj ⁻¹' {x}) : (principalBundle.symm P).monodromyHom e = P.holonomy e :=
  rfl

end Published2.Links.FiniteGauge
