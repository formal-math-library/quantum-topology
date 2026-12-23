/-
Tubes as parts of nets of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.MirrorTube

/-!
# Plain tubes in nets

The halves of a net are joined by tubes.  The solutions of the smallest index on a tube are the
constant paths of critical points, one for each of them.

## Main result

* `FurtherProofs.PropertyP.NetPiece.exists_isTube`: tubes as pieces of nets.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M κ ϑ : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} [Fintype κ] [Nonempty κ] [Fintype ϑ]
  {T : NeckTerm f.isFrame κ} {V : Set M} {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

/-- **Plain tubes as pieces of nets**, with one solution for each critical point. -/
theorem NetPiece.exists_isTube (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (hT : T.term.IsFlatSystem T.point T.level) (hTr : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hV' : V.Nonempty) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (r : ℝ≥0) :
    ∃ (q : NetPiece ϑ M ℤˣ κ) (e : κ ≃ q.solutions), q.IsTube f.toFun A c [] ∧
      q.IsRegular r (fun s => -s) (fun _ => T) V
        (-∑ s, SliceTerm.signFlow ht K₀ δ s - q.half.degree (-δ)) ∧
      ∀ k, q.point (e k) = fun _ => k := by
  obtain ⟨q, e, hq, he, -⟩ := NetPiece.exists_forall_isTube (D := Unit) (T := fun _ => T) (ϑ := ϑ)
    hA hA' hAg hc hc' hcg (fun _ => hT) (fun _ => hTr) hK₀ hδ hV hV' hVG
  exact ⟨q (), e (), (hq ()).1, ((hq ()).2 r).1, he ()⟩

end FurtherProofs.PropertyP
