/-
Images of classes of Whitney disks, and systems of orientations twisted by signs of the images.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.ConstantBoundary
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Images of classes of Whitney disks

A continuous map of spaces that carries one pair of subsets into another carries Whitney disks and
their classes, and respects juxtaposition.  A sign of the classes on the target that multiplies
under juxtaposition, and is one on disks with constant boundary, is so pulled back to a sign that
twists every coherent system of orientations on the source.

## Main definitions

* `FurtherNotions.InducedSystem.imageClass`: the image of a class.

## Main results

* `FurtherNotions.InducedSystem.imageClass_juxtapose`: images of juxtaposed classes.
* `FurtherNotions.InducedSystem.exists_twist_image`: the twisted system.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FurtherNotions.InducedSystem

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Tα Tβ : Set X} {Sα Sβ : Set Y}
  {x y z : X} {x₁ y₁ z₁ : Y} {F : C(X, Y)}

/-- A map that carries the subsets carries Whitney disks. -/
theorem isWhitneyDisk_comp (hα : MapsTo F Tα Sα) (hβ : MapsTo F Tβ Sβ) (hx : F x = x₁)
    (hy : F y = y₁) {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    IsWhitneyDisk Sα Sβ x₁ y₁ (F.comp u) :=
  ⟨fun w hw => (congrArg F (hu.1 w hw)).trans hx, fun w hw => (congrArg F (hu.2.1 w hw)).trans hy,
    fun w hw h => hα (hu.2.2.1 w hw h), fun w hw h => hβ (hu.2.2.2 w hw h)⟩

/-- The image of a class of Whitney disks under a map that carries the subsets. -/
def imageClass (hα : MapsTo F Tα Sα) (hβ : MapsTo F Tβ Sβ) (hx : F x = x₁) (hy : F y = y₁) :
    WhitneyClass Tα Tβ x y → WhitneyClass Sα Sβ x₁ y₁ :=
  Quot.map (fun u => ⟨F.comp u.1, isWhitneyDisk_comp hα hβ hx hy u.2⟩) fun _ _ ⟨H⟩ =>
    ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl F).comp H.toHomotopy
       prop' := fun t => isWhitneyDisk_comp hα hβ hx hy (H.prop t) }⟩

/-- The image of juxtaposed classes is the juxtaposition of the images. -/
theorem imageClass_juxtapose (hα : MapsTo F Tα Sα) (hβ : MapsTo F Tβ Sβ) (hx : F x = x₁)
    (hy : F y = y₁) (hz : F z = z₁) (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z) :
    imageClass hα hβ hx hz (juxtapose φ ψ) =
      juxtapose (imageClass hα hβ hx hy φ) (imageClass hα hβ hy hz ψ) := by
  induction φ using Quot.ind with
  | mk u =>
    induction ψ using Quot.ind with
    | mk v =>
      exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun p => apply_ite F _ _ _))

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **The twisted system.**  A sign of the classes on the target that multiplies, and is one on
disks with constant boundary, gives a system on the source whose ratio to a given one is the sign
of the image. -/
theorem exists_twist_image [T2Space X] (hα : MapsTo F Tα Sα) (hβ : MapsTo F Tβ Sβ)
    (o : CoherentOrientation 𝒥 Tα Tβ)
    {χ : ∀ ⦃x y : ↥(Sα ∩ Sβ)⦄, WhitneyClass Sα Sβ (x : Y) y → ℤˣ}
    (hmul : ∀ ⦃x y z : ↥(Sα ∩ Sβ)⦄ (φ : WhitneyClass Sα Sβ (x : Y) y)
      (ψ : WhitneyClass Sα Sβ (y : Y) z), χ (x := x) (y := z) (juxtapose φ ψ) = χ φ * χ ψ)
    (hone : ∀ (x : ↥(Sα ∩ Sβ)) (w : C(closedBall (0 : ℂ) 1, Y))
      (hw : IsWhitneyDisk Sα Sβ (x : Y) x w),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
        χ (x := x) (y := x) (Quot.mk _ ⟨w, hw⟩) = 1) :
    ∃ o' : CoherentOrientation 𝒥 Tα Tβ, ∀ (x y : ↥(Tα ∩ Tβ)) (x₁ y₁ : ↥(Sα ∩ Sβ))
      (hx : F x = x₁) (hy : F y = y₁) (φ : WhitneyClass Tα Tβ (x : X) y),
      HasSignRatio o o' φ (χ (x := x₁) (y := y₁) (imageClass hα hβ hx hy φ)) := by
  let im : ↥(Tα ∩ Tβ) → ↥(Sα ∩ Sβ) := fun x => ⟨F x, hα x.2.1, hβ x.2.2⟩
  refine ⟨twist o (fun x y φ => χ (x := im x) (y := im y) (imageClass hα hβ rfl rfl φ))
    (fun x y z φ φ' ψ r r' R S hr hr' hst hst' _ hS hψ => ?_)
    (fun x y φ φ' J r r' n N p v hr hr' hs => ?_), ?_⟩
  · rw [eq_juxtapose_of_isOver_glue x.2 y.2 z.2 hr hr' hst hst' hS hψ]
    exact (congrArg (χ (x := im x) (y := im z)) (imageClass_juxtapose hα hβ rfl rfl rfl φ φ')).trans
      (hmul (x := im x) (y := im y) (z := im z) _ _)
  · obtain ⟨w, hw, hconst, rfl⟩ := FarFloer.Signs.exists_juxtapose_of_isSphereSum x.2 y.2 hr hr' hs
    refine (congrArg (χ (x := im x) (y := im y)) (imageClass_juxtapose hα hβ rfl rfl rfl _ φ)).trans
      ((hmul (x := im x) (y := im x) (z := im y) _ _).trans ?_)
    rw [show χ (x := im x) (y := im x) (imageClass hα hβ rfl rfl (Quot.mk _ ⟨w, hw⟩)) = 1 from
      hone (im x) (F.comp w) _ fun z hz => congrArg F (hconst z hz), one_mul]
  · rintro x y ⟨x₁, h₁⟩ ⟨y₁, h₂⟩ hx hy φ
    obtain rfl : F x = x₁ := hx
    obtain rfl : F y = y₁ := hy
    exact fun _ _ _ _ _ _ => rfl

end FurtherNotions.InducedSystem

end
