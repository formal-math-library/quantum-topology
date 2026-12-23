/-
The cores and meridians of solid tori that the proofs use are the official ones.
-/
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresComplement
import Canon.Published2.SolidTori.Meridian

/-!
# Cores and meridians of solid tori

The proofs about surgery have their own core of the solid torus, their own complement of the cores
of a family of solid tori and their own meridian of one of them.  They are the official ones, for
every family.

## Main results

* `Published2.Links.SolidTori.core_eq_range_comp`, `Published2.Links.SolidTori.range_portCore`: the
  core circles are equal.
* `Published2.Links.SolidTori.coresCompl_eq`: the complements of the cores are equal.
* `Published2.Links.SolidTori.isDisjointFamily_iff`: in a Hausdorff space the hypotheses of the
  two versions on a family of solid tori are equivalent.
* `Published2.Links.SolidTori.coresMeridian_eq`: the meridian of the proofs is the official one
  over the point one of the circle.
-/

open Set Topology

namespace Published2.Links.SolidTori

variable {X ι : Type*} {h : ι → Canon.SolidTorus → X}

/-- The official core circle of a parametrised solid torus is the image of the core circle
`z ↦ (z, 0)` of the standard solid torus in the sense of the proofs. -/
theorem core_eq_range_comp (f : Port.SolidTorus → X) :
    Published2.SolidTori.core f = range (f ∘ Port.SolidTorus.core) :=
  rfl

/-- The core circle of the standard solid torus in the sense of the proofs runs through the
official one. -/
theorem range_portCore :
    range Port.SolidTorus.core = Published2.SolidTori.core (id : Port.SolidTorus → _) :=
  rfl

/-- The complement of the cores of a family of solid tori in the sense of the proofs is the official
one, for every family of maps. -/
theorem coresCompl_eq (h : ι → Canon.SolidTorus → X) :
    Canon.SolidTorusCore.coresCompl h = Published2.SolidTori.coresComplement h :=
  rfl

variable [TopologicalSpace X]

/-- A family of closed embeddings of the solid torus that meet only when they are equal, as the
proofs assume, is a disjoint family of solid tori in the official sense. -/
theorem isDisjointFamily (hh : ∀ i, IsClosedEmbedding (h i))
    (hdisj : ∀ i j p q, h i p = h j q → i = j) : Published2.SolidTori.IsDisjointFamily h where
  isEmbedding i := (hh i).isEmbedding
  disjoint i j hij := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    hij (hdisj i j p q (hp.trans hq.symm))

/-- In a Hausdorff space the hypotheses of the proofs on a family of solid tori say that it is a
disjoint family in the official sense. -/
theorem isDisjointFamily_iff [T2Space X] :
    Published2.SolidTori.IsDisjointFamily h ↔
      (∀ i, IsClosedEmbedding (h i)) ∧ ∀ i j p q, h i p = h j q → i = j :=
  ⟨fun H => ⟨fun i => (H.isEmbedding i).continuous.isClosedEmbedding (H.isEmbedding i).injective,
    fun _ _ p q e => by_contra fun hij => disjoint_left.1 (H.disjoint hij) ⟨p, rfl⟩ ⟨q, e.symm⟩⟩,
    fun H => isDisjointFamily H.1 H.2⟩

/-- The meridian of the `i`-th solid torus of a family in the sense of the proofs is the official
meridian of this solid torus over the point one of the circle, for every family to which the
version of the proofs applies. -/
theorem coresMeridian_eq (hh : ∀ i, IsClosedEmbedding (h i))
    (hdisj : ∀ i j p q, h i p = h j q → i = j) (i : ι) :
    Canon.SolidTorusCore.coresMeridian hh hdisj i =
      Published2.SolidTori.meridian (isDisjointFamily hh hdisj) i 1 :=
  rfl

end Published2.Links.SolidTori
