/-
Two exact submanifolds whose holomorphic strips stay in one compact set.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Confined pairs

The setting of Floer theory for two exact submanifolds of a manifold that need not be compact: a
path of almost complex structures tamed by an exact form where holomorphic discs can go.

## Main definitions

* `SeidelSmith.IsConfinedPair Tα Tβ J e θ gα gβ K`: the setting.
-/

open Set Metric HeegaardFloer
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The setting of exact Floer theory: `Tα` and `Tβ` are closed submanifolds of half the dimension
that meet transversely in finitely many points; the closed embedding `e` leads to a normed space,
where the one-form `θ` restricts to them as the differentials of `gα` and `gβ`; the path `J` is
tamed, by the exterior derivative of `θ` on the compact set `K`; and `K` contains the holomorphic
discs between common points. -/
structure IsConfinedPair (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W)
    (θ : W → W →L[ℝ] ℝ) (gα gβ : W → ℝ) (K : Set X) : Prop where
  straight : IsStraightPair (d := d) Tα Tβ
  tamedPath : IsTamedPath Tα Tβ J
  isClosed_fst : IsClosed Tα
  isClosed_snd : IsClosed Tβ
  finite_inter : (Tα ∩ Tβ).Finite
  contMDiff : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e
  isClosedEmbedding : Topology.IsClosedEmbedding e
  injective_mfderiv : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)
  contDiff_form : ContDiff ℝ ∞ θ
  contDiff_fst : ContDiff ℝ ∞ gα
  contDiff_snd : ContDiff ℝ ∞ gβ
  isPrimitiveOn_fst : IsPrimitiveOn θ gα (e '' Tα)
  isPrimitiveOn_snd : IsPrimitiveOn θ gβ (e '' Tβ)
  isCompact : IsCompact K
  taming_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x, a ≠ 0 →
    0 < taming e θ (J s x) a
  mem_of_disc : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ u : C(closedBall (0 : ℂ) 1, X),
    IsWhitneyDisk Tα Tβ x y u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → ∀ z, u z ∈ K

end SeidelSmith
