import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicClosed
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry

/-!
# The dimension of the closed spinors of a bordism

## Main results

* `FurtherTheory.Bordism.isCompact_core`: the core of a bordism over the point is compact.
* `FurtherTheory.Bordism.finiteDimensional_closedSpinors`: its harmonic spinors that vanish outside
  the core are a vector space of finite dimension.
-/

open TopologicalSpace Set

namespace FurtherTheory.Bordism

open CSManifold

/-- The core of a bordism over a compact parameter space is compact. -/
theorem isCompact_core {S : CSManifold} [CompactSpace S.space] {Y₀ Y₁ : Collar S}
    (B : Bordism Y₀ Y₁) : IsCompact B.core := by
  have h := B.isProperMap_core.isCompact_preimage isCompact_univ
  rw [preimage_univ] at h
  exact isCompact_iff_compactSpace.2 (isCompact_univ_iff.1 h)

/-- The closed spinors of a bordism over the point are a vector space of finite dimension. -/
theorem finiteDimensional_closedSpinors {S : CSManifold.{0}} (hS : S.IsPoint) {Y₀ Y₁ : Collar S}
    (B : Bordism Y₀ Y₁) : FiniteDimensional ℂ B.closedSpinors := by
  obtain ⟨_⟩ := hS.2.2
  exact finiteDimensional_of_isCompact hS.1 hS.2.1 B.isCompact_core fun a ha =>
    ⟨ha.1, fun y hy => ⟨⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩, hy, ha.2 _ disjoint_compl_left⟩⟩

end FurtherTheory.Bordism
