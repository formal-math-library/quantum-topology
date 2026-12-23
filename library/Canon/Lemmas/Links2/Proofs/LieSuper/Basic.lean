/-
The two notions of a Lie superalgebra agree.
-/
import Canon.Lemmas.LieSuper.Enveloping
import Canon.LieSuper.Enveloping
import Canon.LieSuper.Metrized
import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.EnvelopingParity

/-!
# Lie superalgebras in the two parts of the library

A Lie superalgebra structure `Canon.FiniteType.LieSuperalgebra K L` on a vector space `L` is the
same thing as the official `LieSuperalgebraB K L`: both consist of the even and the odd part and of
the bracket.  Under this identification metrics are metrics, and the two universal enveloping
superalgebras are isomorphic over `L`, with the same even and odd parts.

## Main definitions and results

* `Published2.Links.SuperLie.equiv K L`: the bijection of the Lie superalgebra structures on `L`.
* `Published2.Links.SuperLie.isMetric_iff`: the metrics of the two structures.
* `Published2.Links.SuperLie.envelopingEquiv g`: the isomorphism of the universal enveloping
  superalgebras.
* `Published2.Links.SuperLie.map_envelopingPart`: it carries the even part to the even part and the
  odd part to the odd part.
-/

noncomputable section

namespace Published2.Links.SuperLie

open Canon.FiniteType (koszulSign)

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- A Lie superalgebra of the proofs, as an official Lie superalgebra: the same parts and the same
bracket. -/
def toOfficial (g : Canon.FiniteType.LieSuperalgebra K L) : LieSuperalgebraB K L where
  part := g.part
  isCompl := g.isCompl
  bracket := g.bracket
  bracket_mem _ _ x y hx hy := g.bracket_mem x hx y hy
  bracket_skew _ _ x y hx hy := g.skew x hx y hy
  jacobi _ _ _ x y z hx hy hz := g.jacobi x hx y hy z hz

@[simp]
theorem toOfficial_part (g : Canon.FiniteType.LieSuperalgebra K L) :
    (toOfficial g).part = g.part :=
  rfl

@[simp]
theorem toOfficial_bracket (g : Canon.FiniteType.LieSuperalgebra K L) :
    (toOfficial g).bracket = g.bracket :=
  rfl

variable (K L) in
/-- **Lie superalgebras agree**: the Lie superalgebra structures `Canon.FiniteType.LieSuperalgebra`
on a vector space are the official ones, with the same even part, odd part and bracket. -/
@[simps apply]
def equiv : Canon.FiniteType.LieSuperalgebra K L ≃ LieSuperalgebraB K L where
  toFun := toOfficial
  invFun g :=
    { part := g.part
      isCompl := g.isCompl
      bracket := g.bracket
      bracket_mem := fun i j x hx y hy => g.bracket_mem i j x y hx hy
      skew := fun i j x hx y hy => g.bracket_skew i j x y hx hy
      jacobi := fun i j k x hx y hy z hz => g.jacobi i j k x y z hx hy hz }
  left_inv _ := rfl
  right_inv _ := rfl

variable {g : Canon.FiniteType.LieSuperalgebra K L} {B : LinearMap.BilinForm K L}

/-- **Metrised Lie superalgebras agree**: a bilinear form is a metric for
`Canon.FiniteType.LieSuperalgebra.IsMetric` exactly when it makes the official Lie superalgebra a
metrized one. -/
theorem isMetric_iff : g.IsMetric B ↔ (toOfficial g).IsMetrized B := by
  constructor
  · intro h
    exact
      { nondegenerate := h.nondegenerate
        even := fun x hx y hy => ⟨h.even zero_ne_one x hx y hy, h.even one_ne_zero y hy x hx⟩
        supersymmetric := fun i j x y hx hy => h.supersymm x hx y hy
        invariant := fun x y z => h.invariant x z y }
  · intro h
    refine
      { nondegenerate := h.nondegenerate
        even := fun i j hij x hx y hy => ?_
        supersymm := fun i j x hx y hy => h.supersymmetric i j x y hx hy
        invariant := fun x y z => h.invariant x z y }
    rcases Canon.FiniteType.zmod_two_eq i with rfl | rfl <;>
      rcases Canon.FiniteType.zmod_two_eq j with rfl | rfl
    · exact absurd rfl hij
    · exact (h.even x hx y hy).1
    · exact (h.even y hy x hx).2
    · exact absurd rfl hij

variable (g)

/-- **Universal enveloping superalgebras agree**: the algebra
`Canon.FiniteType.LieSuperalgebra.EnvelopingAlgebra` is isomorphic to the official universal
enveloping superalgebra, by an isomorphism of algebras that is the identity on the generators. -/
def envelopingEquiv : g.EnvelopingAlgebra ≃ₐ[K] LieSuper.UniversalEnveloping (toOfficial g) :=
  AlgEquiv.ofAlgHom
    (g.envelopingLift (LieSuper.UniversalEnveloping.ι (toOfficial g)) fun i j x hx y hy => by
      have h := LieSuper.UniversalEnveloping.ι_mul_ι (g := toOfficial g) hx hy
      rw [h]
      exact (add_sub_cancel_left _ _).symm)
    (LieSuper.UniversalEnveloping.lift g.toEnvelopingAlgebra fun i j x y hx hy => by
      rw [toOfficial_bracket, g.toEnvelopingAlgebra_bracket hx hy]
      exact (add_sub_cancel _ _).symm)
    (LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => by simp))
    (g.envelopingAlgebra_hom_ext fun x => by simp)

@[simp]
theorem envelopingEquiv_toEnvelopingAlgebra (x : L) :
    envelopingEquiv g (g.toEnvelopingAlgebra x) =
      LieSuper.UniversalEnveloping.ι (toOfficial g) x :=
  g.envelopingLift_apply _ _ x

@[simp]
theorem envelopingEquiv_symm_ι (x : L) :
    (envelopingEquiv g).symm (LieSuper.UniversalEnveloping.ι (toOfficial g) x) =
      g.toEnvelopingAlgebra x :=
  (AlgEquiv.symm_apply_eq _).2 (envelopingEquiv_toEnvelopingAlgebra g x).symm

/-- **The parities of the universal enveloping superalgebras agree**: the isomorphism carries the
even and the odd part of one to the even and the odd part of the other. -/
theorem map_envelopingPart (i : ZMod 2) :
    (g.envelopingPart i).map (envelopingEquiv g).toLinearMap =
      LieSuper.UniversalEnveloping.part (toOfficial g) i := by
  rw [Canon.FiniteType.LieSuperalgebra.envelopingPart, Submodule.map_span,
    LieSuper.UniversalEnveloping.part]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨w, hw, hi, rfl⟩, rfl⟩
    refine ⟨w, hw, hi, ?_⟩
    simp [map_list_prod, Function.comp_def]
  · rintro ⟨w, hw, hi, rfl⟩
    refine ⟨_, ⟨w, hw, hi, rfl⟩, ?_⟩
    simp [map_list_prod, Function.comp_def]

end Published2.Links.SuperLie

end
