import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Links2.Proofs.HandleCalculus.OpenTube
import Canon.Lemmas.Links2.Proofs.HandleCalculus.UnitCircle
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold.FramedSphere

/-!
# Circle tubes and framed circles

In the proof of Wall's theorem a tube about a circle in a closed oriented four-manifold is an
orientation-preserving embedding of `ℝ³ × S¹`.  A framed circle is an orientation-reversing
embedding of `S¹ × D³`.  Exchanging the factors reverses the orientation, so that the part of a
tube over the closed unit ball is a framed circle; and every framed circle arises in this way.

## Main definitions

* `Published2.Links.HandleCalculus.framedCircle`: the framed circle of a circle tube.

## Main results

* `Published2.Links.HandleCalculus.exists_framedCircle_eq`: every framed circle is that of a circle
  tube.
-/

open Set Metric Function Filter
open Manifold (FramedSphere)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HandleCalculus

variable {W : ClosedFour}

/-- The exchange of the factors of a tube about a circle, the circle being read in the plane. -/
def tubeSwap : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 3))
    ≃ₘ^∞⟮(𝓡 1).prod (𝓡 3), (𝓡 3).prod (𝓡 1)⟯ CircleModel :=
  (Diffeomorph.prodComm (𝓡 1) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (EuclideanSpace ℝ (Fin 3)) ∞).trans
    ((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).prodCongr circleEquiv)

/-- The exchange reverses the orientation, as `1 * 3` is odd. -/
theorem reverses_tubeSwap :
    ((Manifold.sphereOrientation 1).prod (Manifold.Orientation.euclidean 3)).Preserves
      (-((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)) tubeSwap := fun p => by
  have h₁ : ((Manifold.sphereOrientation 1).prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (-((Manifold.Orientation.euclidean 3).prod (Manifold.sphereOrientation 1))) Prod.swap p :=
    Manifold.Orientation.reverses_prod_swap_of_odd (Manifold.sphereOrientation 1)
      (Manifold.Orientation.euclidean 3) (by simp; decide) p
  have h₂ : ((Manifold.Orientation.euclidean 3).prod (Manifold.sphereOrientation 1)).PreservesAt
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      (Prod.map id circleEquiv) p.swap :=
    Manifold.Orientation.PreservesAt.prodMap
      ((Manifold.Orientation.euclidean 3).preservesAt_id _) (preserves_circleEquiv _)
      mdifferentiableAt_id (circleEquiv.contMDiff.mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.comp (f := Prod.swap) (g := Prod.map id circleEquiv)
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 h₂) h₁
    (((Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).prodCongr
      circleEquiv).contMDiff.mdifferentiableAt (by simp))
    ((Diffeomorph.prodComm (𝓡 1) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (EuclideanSpace ℝ (Fin 3)) ∞).contMDiff.mdifferentiableAt (by simp))

/-- **A circle tube restricts to a framed circle.** -/
def framedCircle {T : CircleModel → W.carrier} (hT : IsCircleTube W T) :
    FramedSphere.Embedding W.orientation 1 3 where
  toFun p := T (p.2, circleEquiv p.1)
  injective' p q h := by
    have h' := Prod.ext_iff.1 (hT.injective h)
    exact Prod.ext (circleEquiv.injective h'.2) (Subtype.ext h'.1)
  exists_extension' := ⟨T ∘ tubeSwap,
    hT.isLocalDiffeomorph.contMDiff.comp tubeSwap.contMDiff, fun _ => rfl,
    fun p => Manifold.Orientation.PreservesAt.comp (hT.preserves _).neg (reverses_tubeSwap _)
      (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (tubeSwap.contMDiff.mdifferentiableAt (by simp))⟩

/-- **Every framed circle is the restriction of a circle tube.** -/
theorem exists_framedCircle_eq (S : FramedSphere.Embedding W.orientation 1 3) :
    ∃ (T : CircleModel → W.carrier) (hT : IsCircleTube W T), framedCircle hT = S := by
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  obtain ⟨G, hG, hGi, hGF⟩ := exists_openTube (J := 𝓡 1) (I := 𝓡∂ 4) (F := F)
    (fun p hp => (hFo (p.1, ⟨p.2, hp.2⟩)).isLocalDiffeomorphAt
      (BoundarylessManifold.isInteriorPoint' _) (Eventually.of_forall fun q => hF q))
    (fun p hp q hq h => by
      have h' := Prod.ext_iff.1 (S.injective' ((hFS (p.1, ⟨p.2, hp.2⟩)).symm.trans
        (h.trans (hFS (q.1, ⟨q.2, hq.2⟩)))))
      exact Prod.ext h'.1 (congrArg Subtype.val h'.2))
  obtain ⟨T, rfl, hl, hi⟩ : ∃ T : CircleModel → W.carrier, T ∘ tubeSwap = G ∧
      IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T ∧ Injective T :=
    ⟨G ∘ tubeSwap.symm, funext fun p => congrArg G (tubeSwap.symm_apply_apply p), fun p =>
      IsLocalDiffeomorphAt.comp (𝓡∂ 4) W.carrier (tubeSwap.symm.isLocalDiffeomorph p) (hG _),
      hGi.comp tubeSwap.symm.injective⟩
  have h₀ : ((Manifold.sphereOrientation 1).prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (-W.orientation) (T ∘ tubeSwap) (circleEquiv.symm 1, 0) :=
    Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (hFo (circleEquiv.symm 1, ⟨0, mem_closedBall_self zero_le_one⟩))
      (hGF.symm.eventuallyEq_of_mem (prod_mem_nhds univ_mem (closedBall_mem_nhds 0 one_pos)))
  have hT : IsCircleTube W T := ⟨hl, hi, Manifold.Orientation.preserves_of_connected hl
    (Manifold.Orientation.preservesAt_neg_neg_iff.1 (Manifold.Orientation.PreservesAt.of_comp_right
      (reverses_tubeSwap _) h₀ (hl.contMDiff.mdifferentiableAt (by simp))
      (tubeSwap.contMDiff.mdifferentiableAt (by simp))))⟩
  refine ⟨T, hT, ?_⟩
  have h : (framedCircle hT).toFun = S.toFun := funext fun p =>
    (hGF (x := (p.1, p.2)) ⟨mem_univ _, p.2.2⟩).trans (hFS p)
  cases S
  cases h
  rfl

end Published2.Links.HandleCalculus
