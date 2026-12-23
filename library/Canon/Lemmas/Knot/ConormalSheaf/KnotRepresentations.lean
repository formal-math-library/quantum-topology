/-
Lemmas only: sheaves on a knot are representations of the integers.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.ConormalSheaf.Core
import Canon.Lemmas.Knot.ConormalSheaf.LinkComplement
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.MicrolocalSheaf.Strata.Representations

/-!
# Sheaves on a knot and on its complement

The sheaves that are locally constant on a knot and zero outside of it are representations of `ℤ`:
the generator acts by the transport around the knot. Those that are locally constant on the
complement of a knot of `ℝ³` and zero on the knot are representations of the group of the knot.

## Main definition

* `Knot.IsTube.coreMonodromy k h z`

## Main results

* `Knot.IsTube.isEquivalence_coreMonodromy`
* `KnotContact.isEquivalence_stratumMonodromy`
-/

universe u

open CategoryTheory MicrolocalSheaf

noncomputable section

namespace Knot.IsTube

variable (k : Type u) [Field k] {M : Type u} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

/-- A set with a tube around it is locally path-connected. -/
theorem locallyPathConnectedSpace (h : IsTube K ν) : LocallyPathConnectedSpace K :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  h.core.symm.isOpenEmbedding.locallyPathConnectedSpace

/-- A set with a tube around it is path-connected. -/
theorem pathConnectedSpace (h : IsTube K ν) : PathConnectedSpace K :=
  h.core.surjective.pathConnectedSpace h.core.continuous

/-- A set with a tube around it is semilocally simply connected. -/
theorem semilocallySimplyConnected (h : IsTube K ν) : SemilocallySimplyConnected K :=
  (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle).of_retraction
    h.core.symm h.core h.core.apply_symm_apply

/-- **The monodromy of a knot**: the generator of `ℤ` acts by the transport around the knot on the
stalks of the sheaves that are locally constant on the knot and zero outside of it. -/
def coreMonodromy (h : IsTube K ν) (z : Circle) :
    (stratumSheaves k (X := TopCat.of M) K).FullSubcategory ⥤ Rep.{u} k (Multiplicative ℤ) :=
  stratumMonodromy k (h.core z) ⋙
    Rep.resFunctor (zpowersHom _ (FundamentalGroup.fromPath (.mk (h.coreLoop z))))

/-- **Sheaves on a knot are representations of `ℤ`.** -/
theorem isEquivalence_coreMonodromy [T2Space M] (h : IsTube K ν) (z : Circle) :
    (h.coreMonodromy k z).IsEquivalence :=
  have := h.pathConnectedSpace
  have := h.locallyPathConnectedSpace
  have hK : IsClosed K := (isCompact_iff_compactSpace.2 h.core.compactSpace).isClosed
  have := isEquivalence_stratumMonodromy_of_isClosed k (X := TopCat.of M) hK
    h.semilocallySimplyConnected (h.core z)
  have := Rep.isEquivalence_resFunctor (k := k) (h.bijective_zpowersHom_coreLoop z)
  Functor.isEquivalence_trans _ _

end Knot.IsTube

namespace KnotContact

/-- **Sheaves on the complement of a knot are representations of its group.** -/
instance isEquivalence_stratumMonodromy (k : Type) [Field k] (K : SpaceKnot) (x : ↥K.carrierᶜ) :
    (stratumMonodromy k (X := TopCat.of Space) (S := K.carrierᶜ) x).IsEquivalence :=
  isEquivalence_stratumMonodromy_of_isOpen k (X := TopCat.of Space) K.isOpen_compl_carrier
    K.semilocallySimplyConnected_compl_carrier x

end KnotContact
