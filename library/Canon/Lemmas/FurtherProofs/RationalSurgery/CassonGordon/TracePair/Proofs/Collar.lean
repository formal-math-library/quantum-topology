/-
The cyclic cover of an open 4-manifold with an end over a belt.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EndGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.BeltCover

/-!
# The cover of a collar

An open 4-manifold with an end over a belted 3-manifold, carrying the map to the circle, has a
root cover with the cover of the 3-manifold as end; the cover of the belt gives a plane times
circle times line in it.

## Main definitions and results

* `Knot.CassonGordon.Collar`, `Knot.CassonGordon.Collar.lift`,
  `Knot.CassonGordon.Collar.isCylinderEnd_lift`, `Knot.CassonGordon.Collar.beltLift`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery

/-- An end over a belted manifold, with the map to the circle. -/
structure Collar {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (β : Belt N) (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] where
  /-- The map to the circle. -/
  angle : C(W, Circle)
  /-- The cylinder. -/
  map : N × ℝ → W
  /-- It is an end. -/
  isCylinderEnd : CassonGordon.IsCylinderEnd map
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ map
  /-- The map is constant along it. -/
  angle_map : ∀ x, angle (map x) = β.angle x.1

namespace Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  (p : ℕ) {β : Belt N} (col : Collar β W)

/-- The end of the cover. -/
def lift (x : RootSpace p β.angle × ℝ) : RootSpace p col.angle :=
  RootSpace.mk (col.map (x.1.proj, x.2)) x.1.root
    (x.1.root_pow.trans (col.angle_map (x.1.proj, x.2)).symm)

/-- The projection of a point of the end. -/
@[simp]
theorem proj_lift (x : RootSpace p β.angle × ℝ) :
    (col.lift p x).proj = col.map (x.1.proj, x.2) := rfl

/-- The root of a point of the end. -/
@[simp]
theorem root_lift (x : RootSpace p β.angle × ℝ) : (col.lift p x).root = x.1.root := rfl

/-- The end is injective. -/
theorem lift_injective : Injective (col.lift p) := fun x y h => by
  have h1 : (x.1.proj, x.2) = (y.1.proj, y.2) :=
    col.isCylinderEnd.isOpenEmbedding.injective (congrArg RootSpace.proj h)
  have h2 : x.1.root = y.1.root := (congrArg RootSpace.root h :)
  exact Prod.ext (RootSpace.ext (Prod.ext_iff.1 h1).1 h2) (Prod.ext_iff.1 h1).2

/-- The preimage of a part of the end. -/
theorem preimage_proj_image (S : Set (N × ℝ)) :
    RootSpace.proj ⁻¹' (col.map '' S) =
      col.lift p '' ((fun x => (RootSpace.proj x.1, x.2)) ⁻¹' S) := by
  ext y
  constructor
  · rintro ⟨⟨a, t⟩, hS, h⟩
    have hr : y.root ^ p = β.angle a := by rw [RootSpace.root_pow, ← h, col.angle_map]
    exact ⟨(RootSpace.mk a y.root hr, t), hS, RootSpace.ext h rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩

/-- The action on the end. -/
theorem smul_lift [NeZero p] (g : Multiplicative (ZMod p)) (x : RootSpace p β.angle × ℝ) :
    g • col.lift p x = col.lift p (g • x.1, x.2) :=
  RootSpace.ext rfl rfl

variable [NeZero p] [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 4) ∞ W]

/-- The end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_lift :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (col.lift p) := by
  refine RootSpace.isLocalDiffeomorph_of_proj_comp ?_ fun x => ?_
  · exact RootSpace.continuous_mk (col.isCylinderEnd.isOpenEmbedding.continuous.comp
      ((RootSpace.continuous_proj.comp continuous_fst).prodMk continuous_snd))
      (RootSpace.continuous_root.comp continuous_fst)
      fun x => x.1.root_pow.trans (col.angle_map (x.1.proj, x.2)).symm
  · exact IsLocalDiffeomorphAt.comp (𝓡 4) W (g := col.map)
      ((RootSpace.isLocalDiffeomorph_proj x.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x.2)) (col.isLocalDiffeomorph _)

/-- **The cover has the cover as end.** -/
theorem isCylinderEnd_lift [T2Space W] :
    CassonGordon.IsCylinderEnd (col.lift p) := by
  have hpre : ∀ S : Set ℝ, RootSpace.proj ⁻¹' (col.map '' (univ ×ˢ S)) =
      col.lift p '' (univ ×ˢ S) := fun S => by
    rw [preimage_proj_image]
    congr 1
  refine ⟨(col.isLocalDiffeomorph_lift p).isLocalHomeomorph.isOpenEmbedding_of_injective
    (col.lift_injective p), fun t => ?_, fun t => ?_⟩
  · rw [← hpre]
    exact (col.isCylinderEnd.isClosed_tail t).preimage RootSpace.continuous_proj
  · rw [← hpre, ← preimage_compl]
    exact RootSpace.isCompact_preimage col.angle.continuous (col.isCylinderEnd.isCompact_core t)

/-- The plane times circle times line in the cover. -/
def beltLift (x : (ℂ × Circle) × ℝ) : RootSpace p col.angle := col.lift p (β.lift p x.1, x.2)

/-- It is a local diffeomorphism. -/
theorem isLocalDiffeomorph_beltLift :
    IsLocalDiffeomorph ((𝓘(ℝ, ℂ).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (col.beltLift p) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := col.lift p)
    ((β.isLocalDiffeomorph_lift p x.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x.2)) (col.isLocalDiffeomorph_lift p _)

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 4) ∞ W] [NeZero p] in
/-- It is injective. -/
theorem beltLift_injective : Injective (col.beltLift p) := fun x y h => by
  have h1 := col.lift_injective p h
  exact Prod.ext (β.lift_injective p (Prod.ext_iff.1 h1).1)
    (Prod.ext_iff.1 h1).2

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 4) ∞ W] in
/-- The action on it. -/
theorem smul_beltLift (g : Multiplicative (ZMod p)) (x : (ℂ × Circle) × ℝ) :
    g • col.beltLift p x = col.beltLift p ((x.1.1, ZMod.toCircle g.toAdd * x.1.2), x.2) := by
  rw [beltLift, smul_lift, Belt.smul_lift]
  rfl

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon
