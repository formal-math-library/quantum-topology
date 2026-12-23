/-
A knot with Alexander polynomial one reduced to discs in the exterior of the thin tori.
-/
import Canon.Lemmas.Knot.AlexanderOne.OpenBall
import Canon.Lemmas.Knot.AlexanderOne.Proofs.CurveRim
import Canon.Lemmas.Knot.AlexanderOne.RimTube

/-!
# Discs in the exterior give the slice disc

For compression data of a knot with Alexander polynomial one and its rims, the exterior of the
thin tori in the open ball without the pushed surface is path connected with infinite cyclic
fundamental group.  Disjoint discs with trivialised normal planes in it that end on the faces of
the thin tori, with meridians null-homotopic off the cores, give a slice disc of the knot whose
complement has infinite cyclic fundamental group.

## Main results

* `Knot.AlexanderOne.CutData.nonempty_homotopyEquiv_exterior`: the homotopy type of the exterior.
* `Knot.AlexanderOne.CutData.exists_sliceDisc_of_discs`: discs give the slice disc.
-/

open scoped Manifold ContinuousMap Topology
open Set Metric TopManifold
open TopManifold.Compression (Coords)

noncomputable section

namespace Knot.AlexanderOne.CutData

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- A point of the closed ball in its interior lies in the open ball without the pushed surface
exactly when it is off the pushed surface. -/
theorem coe_mem_ballCompl_iff {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1) :
    (p : EuclideanSpace ℝ (Fin 4)) ∈ D.ballCompl ↔ p ∉ D.pushed := by
  simp [ballCompl, hp, Subtype.val_injective.mem_set_image]

/-- The open ball without the pushed surface, as a set of the closed ball. -/
def ballComplHomeomorph :
    openBallCompl (stereoInv '' D.surface) D.depth ≃ₜ D.ballCompl where
  toFun p := ⟨p.1, (D.coe_mem_ballCompl_iff p.2.2).2 p.2.1⟩
  invFun y := ⟨⟨y, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 y.2.1).le⟩,
    (D.coe_mem_ballCompl_iff (p := ⟨y, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 y.2.1).le⟩)
      (mem_ball_zero_iff.1 y.2.1)).1 y.2, mem_ball_zero_iff.1 y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The homotopy type of the exterior**: that of the complement of the pushed surface. -/
theorem nonempty_homotopyEquiv_exterior (hρ : ∀ i, Rim.IsRim (ρ i) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) :
    Nonempty (↥(Rim.exterior D.ballCompl ρ) ≃ₕ ↥(D.pushedᶜ)) := by
  obtain ⟨e, -⟩ := Rim.nonempty_homotopyEquiv_exterior hρ hd
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_openBall D.isPushDepth
    (isCompact_stereoInv_image D.isSeifert) D.knot.toSphere.isClosed_carrier
    ⟨_, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  exact ⟨e.trans (D.ballComplHomeomorph.symm.toHomotopyEquiv.trans e')⟩

/-- **Discs give the slice disc.**  Disjoint discs with trivialised normal planes in the exterior
of the thin tori of rims around the pushed ovals, which over the circle are the faces up to
squeezes of the fibres keeping the axis, and have meridians null-homotopic in the exterior off
the cores, give a slice disc of the knot with infinite cyclic complement. -/
theorem exists_sliceDisc_of_discs (hρ : ∀ i, Rim.IsRim (ρ i) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)
    (hball : ∀ i, ∀ p ∈ Rim.rimDomain, ‖ρ i p‖ < 1)
    (hcore : ∀ i, ρ i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) =
      Subtype.val '' pushedSurface (stereoInv '' range (D.curve (.inr i))) D.depth)
    (e : Fin D.genus → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) →
      Rim.exterior D.ballCompl ρ)
    (r : Fin D.genus → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hr : ∀ i v, ‖r i v‖ < 1)
    (hec : ∀ i, Continuous (e i)) (hei : ∀ i, Function.Injective (e i))
    (hed : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hrc : ∀ i, Continuous (r i)) (hri : ∀ i, Function.Injective (r i))
    (hr0 : ∀ i, r i 0 = 0) (hraxis : ∀ i v, r i v 1 = 0 ↔ v 1 = 0)
    (hface : ∀ i p, ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 → (e i p : EuclideanSpace ℝ (Fin 4)) =
      ρ i ((3 / 4 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 2)), r i p.2 0, r i p.2 1))
    (hm : ∀ i, ∃ m : C(Circle, ↥(Rim.exterior D.ballCompl ρ \
        ⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          (e j (x, 0) : EuclideanSpace ℝ (Fin 4)))),
      (∀ z : Circle, (m z : EuclideanSpace ℝ (Fin 4)) =
        e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧ m.Nullhomotopic) :
    ∃ Δ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc Δ {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Δᶜ ∧
        ∀ x : ↥Δᶜ, Nonempty (FundamentalGroup ↥Δᶜ x ≃* Multiplicative ℤ) := by
  obtain ⟨e', he', hd', hcore', hm'⟩ := Rim.exists_tubes hρ hd hr
    (F := D.pushed) (fun i y hy => by
      rw [mem_ball_zero_iff, ← (ρ i).right_inv hy]
      exact hball i _ ((hρ i).source_eq ▸ (ρ i).map_target hy))
    sdiff_subset (fun p hp => D.coe_mem_ballCompl_iff hp)
    hec hei hed hrc hri hr0 hraxis hface hm
  exact D.exists_sliceDisc_of_tubes e' he' hd'
    (fun i => image_injective.2 Subtype.val_injective ((hcore' i).trans (hcore i))) hm'

end Knot.AlexanderOne.CutData
