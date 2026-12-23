/-
Unoriented bordisms: equivalence and mapping cylinders, the proofs' version and the official one.
-/
import Canon.Bordism.Unoriented.CollarDiffeo
import Canon.Bordism.Unoriented.Companion
import Canon.Bridge.Proofs.Bordism.Unoriented.Cylinder

/-!
# Unoriented bordisms

A bordism `W` of the proofs is read as the official bordism `Unoriented.BordismB.ofOther W`, on the
same points; an official one `V` as the bordism `V.toOther` of the proofs.

## Main results

* `Published3.Links.UnorientedBordism.isEquivalent_iff_nonempty_collarDiffeo`: two bordisms of the
  proofs are equivalent exactly when there is an official isomorphism between them.
* `Published3.Links.UnorientedBordism.nonempty_collarDiffeo_iff_isEquivalent`: the same, from the
  official side.
* `Published3.Links.UnorientedBordism.nonempty_collarDiffeo_cylinder_companion`: the mapping
  cylinder of a diffeomorphism is isomorphic to its official companion.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.UnorientedBordism

open Unoriented.BordismB (ClosedManifold CollarDiffeo ofOther isEquivalent_toOther_iff
  isEquivalent_toOther_ofOther isEquivalent_toOther_ofDiffeo)
open Unoriented (CobBicat)

variable {d : ℕ}

section Official

variable {M N : ClosedManifold d}

/-- Official bordisms are equivalent exactly when there is an isomorphism between them. -/
theorem equiv_iff_nonempty_collarDiffeo (V V' : Unoriented.BordismB M N) :
    V.Equiv V' ↔ Nonempty (CollarDiffeo V V') :=
  ⟨fun ⟨ψ, hin, hout⟩ => ⟨ψ, hin, hout⟩, fun ⟨ψ⟩ => ⟨ψ.toDiffeomorph, ψ.inCollar, ψ.outCollar⟩⟩

/-- **Isomorphisms of official bordisms** exist exactly between those which are equivalent as
bordisms of the proofs. -/
theorem nonempty_collarDiffeo_iff_isEquivalent (V V' : Unoriented.BordismB M N) :
    Nonempty (CollarDiffeo V V') ↔ V.toOther.IsEquivalent V'.toOther := by
  rw [isEquivalent_toOther_iff, equiv_iff_nonempty_collarDiffeo]

end Official

variable {X Y : Canon.ClosedManifold d}

/-- A bordism of the proofs as an official bordism, on the same points. -/
abbrev official (W : Canon.UnorientedBordism X Y) :
    Unoriented.BordismB (ClosedManifold.ofOther X) (ClosedManifold.ofOther Y) :=
  ofOther W

/-- **Equivalence of unoriented bordisms.**  Two bordisms of the proofs are equivalent exactly when
there is an isomorphism between the official bordisms on the same points. -/
theorem isEquivalent_iff_nonempty_collarDiffeo (W W' : Canon.UnorientedBordism X Y) :
    W.IsEquivalent W' ↔ Nonempty (CollarDiffeo (official W) (official W')) := by
  have h := isEquivalent_toOther_ofOther (M := ClosedManifold.ofOther X)
    (N := ClosedManifold.ofOther Y) W
  have h' := isEquivalent_toOther_ofOther (M := ClosedManifold.ofOther X)
    (N := ClosedManifold.ofOther Y) W'
  rw [nonempty_collarDiffeo_iff_isEquivalent]
  exact ⟨fun e => (h.symm.trans e).trans h', fun e => (h.trans e).trans h'.symm⟩

/-- **Mapping cylinders.**  The mapping cylinder of a diffeomorphism `φ` in the proofs is isomorphic
to the official bordism of `φ`. -/
theorem nonempty_collarDiffeo_cylinder_companion
    (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier) :
    Nonempty (CollarDiffeo (official (Canon.UnorientedBordism.cylinder φ))
      (CobBicat.companion (X := ClosedManifold.ofOther X) (Y := ClosedManifold.ofOther Y) φ)) := by
  rw [nonempty_collarDiffeo_iff_isEquivalent]
  exact (isEquivalent_toOther_ofOther (M := ClosedManifold.ofOther X)
    (N := ClosedManifold.ofOther Y) (Canon.UnorientedBordism.cylinder φ)).symm.trans
    (isEquivalent_toOther_ofDiffeo (M := ClosedManifold.ofOther X)
      (N := ClosedManifold.ofOther Y) φ).symm

/-- The same from the official side: the official bordism of a diffeomorphism `φ` is equivalent to
the mapping cylinder of `φ` in the proofs. -/
theorem isEquivalent_companion_cylinder {M N : CobBicat d} (φ : CobBicat.Tight M N) :
    (Unoriented.BordismB.toOther (CobBicat.companion φ)).IsEquivalent
      (Canon.UnorientedBordism.cylinder (X := ClosedManifold.toOther M)
        (Y := ClosedManifold.toOther N) φ) :=
  isEquivalent_toOther_ofDiffeo φ

end Published3.Links.UnorientedBordism
