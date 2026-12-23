/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TensorAssoc
import Canon.Lemmas.KTheory.FHT.Product

/-!
# Associativity of the product by Kronecker matrices

Three equivariant algebras map to a fourth with commuting images, the first two through one
algebra and the last two through another: the two iterated products of three classes agree.

## Main results

* `FurtherNotions.TwistedPairing.cross_assoc`: associativity of `KTheory.equivariantK0.cross`.
-/

open KTheory

namespace FurtherNotions.TwistedPairing

variable {G : Type*} [Group G] [TopologicalSpace G] {A B C S T R : Type*} [Semiring A]
  [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [Semiring C] [Algebra ℂ C] [Semiring S] [Algebra ℂ S]
  [Semiring T] [Algebra ℂ T] [Semiring R] [Algebra ℂ R]
  {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)} {σC : G →* (C →ₐ[ℂ] C)}
  {σS : G →* (S →ₐ[ℂ] S)} {σT : G →* (T →ₐ[ℂ] T)} {σR : G →* (R →ₐ[ℂ] R)}

/-- **The product by Kronecker matrices is associative**: if the maps of the three factors to the
last algebra, through either intermediate one, agree, then so do the iterated products. -/
theorem cross_assoc (i : CommutingMaps σA σB σS) (j : CommutingMaps σS σC σR)
    (k : CommutingMaps σB σC σT) (l : CommutingMaps σA σT σR)
    (ha : ∀ a, j.left (i.left a) = l.left a) (hb : ∀ b, j.left (i.right b) = l.right (k.left b))
    (hc : ∀ c, l.right (k.right c) = j.right c) (x : equivariantK0 σA) (y : equivariantK0 σB)
    (z : equivariantK0 σC) :
    equivariantK0.cross j (equivariantK0.cross i x y) z =
      equivariantK0.cross l x (equivariantK0.cross k y z) := by
  simp only [CommutingMaps.cross_eq_k0Product]
  exact k0Product_assoc _ _ _ _ ha hb hc x y z

end FurtherNotions.TwistedPairing
