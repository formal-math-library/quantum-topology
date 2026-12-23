import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationSign
import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.OrientationPullback
import Canon.Published3.Manifold.OrientationSign

/-!
# The sign of a map between oriented manifolds

In the proofs an orientation is a relation between chains and points, and a map has a sign if it
carries the chains that represent the first orientation to this multiple of chains that represent
the second one.  Officially the map carries the generators of the local homology to their multiples.

## Main results

* `Published3.Links.OrientationSign.hasOrientationSign_iff`: the signs agree.
-/

open AlgebraicTopology Set TopManifold
open Published3.Links.ChainOrientation (Represents exists_relChainClass)

namespace Published3.Links.OrientationSign

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- **The signs of a map agree.**  An injective map has a sign for the relations that belong to two
orientations exactly when it has this sign for the orientations. -/
theorem hasOrientationSign_iff (μ : ROrientation ℤ n X) (ν : ROrientation ℤ n Y) (f : C(X, Y))
    (hf : Function.Injective f) (u : ℤˣ) :
    LowDimensionalTopology.HasOrientationSign f (Represents μ) (Represents ν) u ↔
      HasOrientationSign μ ν f f.continuous hf u := by
  have key (x : X) (z : singularChain X n) (hz : Represents μ z x) :
      Represents ν (u • singularChainPush n f z) (f x) ↔
        (homologyAlong.map ℤ f f.continuous hf x n).hom (μ.toFun x).val =
          (u : ℤ) • (ν.toFun (f x)).val := by
    have hc : MapsTo f {x}ᶜ {f x}ᶜ := fun _ hy h => hy (hf h)
    have hb : singularChainBoundary Y n (singularChainPush n f z) ∈
        singularChainsIn Y {f x}ᶜ (n - 1) := by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ f hc hz.1
    have h1 : (homologyAlong.map ℤ f f.continuous hf x n).hom (μ.toFun x).val =
        relChainClass {f x}ᶜ n (singularChainPush n f z) :=
      (congrArg _ hz.2.symm).trans (map_relChainClass f hc hz.1)
    rw [h1, Units.smul_def]
    have h2 : relChainClass {f x}ᶜ n ((u : ℤ) • singularChainPush n f z) =
        (u : ℤ) • relChainClass {f x}ᶜ n (singularChainPush n f z) := relChainClass_zsmul hb u
    have h3 : Represents ν ((u : ℤ) • singularChainPush n f z) (f x) ↔
        (u : ℤ) • relChainClass {f x}ᶜ n (singularChainPush n f z) = (ν.toFun (f x)).val := by
      refine ⟨fun h => h2.symm.trans h.2, fun h => ⟨?_, h2.trans h⟩⟩
      rw [map_zsmul]
      exact zsmul_mem hb _
    rw [h3]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [neg_eq_iff_eq_neg]
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := exists_relChainClass {x}ᶜ (μ.toFun x).val
    exact (key x z hz).1 (h z x hz)
  · exact fun h z x hz => (key x z hz).2 (h x)

end Published3.Links.OrientationSign
