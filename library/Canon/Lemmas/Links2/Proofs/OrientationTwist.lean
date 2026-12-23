/-
The proofs and the official notion twist coherent systems of orientations in the same way.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Twist
import Canon.Published2.OrientationSystem.Twist

/-!
# Twists of coherent systems of orientations

The proofs change a coherent system of orientations by signs of the classes of Whitney disks in
`FloerAnalysis.Orientation.twist`, the official notion is `Published2.OrientationSystem.twist`. Both
multiply the system by the signs. They differ in what they ask of the signs: the proofs ask that the
signs multiply when representatives are glued and do not change when spheres are spliced into
representatives, the official notion asks the same of the classes themselves.

Signs with the official properties always have those of the proofs, and for the tori of a Heegaard
diagram the converse holds as well, so there the two notions agree.
-/

open FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Set
open scoped ContDiff Manifold

namespace Published2.Links.OrientationTwist

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- **Official twists are twists of the proofs.** Signs that may officially change a coherent system
of orientations may change it in the proofs, and give the same system. -/
theorem exists_twist_eq (o : CoherentOrientation 𝒥 Tα Tβ)
    {ε : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄, WhitneyClass Tα Tβ (x : X) y → ℤˣ}
    (hglue : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα Tβ (y : X) z), ε (juxtapose φ φ') = ε φ * ε φ')
    (hsphere : ∀ (x : ↥(Tα ∩ Tβ)) (w : C(Metric.closedBall (0 : ℂ) 1, X))
      (hw : IsWhitneyDisk Tα Tβ (x : X) x w),
        (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
          ε (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ (x : X) x) = 1) :
    ∃ hglue' hsphere', Orientation.twist o ε hglue' hsphere' =
      OrientationSystem.twist ε hglue hsphere o := by
  refine ⟨fun x y z φ φ' ψ r r' R T hr hr' hs hs' _ hT hψ => ?_,
    fun x y φ φ' J r r' n M p v hr hr' hs => ?_, rfl⟩
  · exact (congrArg (@ε x z) (eq_juxtapose_of_isOver_glue x.2 y.2 z.2 hr hr' hs hs' hT hψ)).trans
      (hglue φ φ')
  · obtain ⟨w, hw, hc, h⟩ := FarFloer.Signs.exists_juxtapose_of_isSphereSum x.2 y.2 hr hr' hs
    exact (congrArg (@ε x y) h.symm).trans ((hglue (x := x) (y := x) (z := y) _ φ).trans
      ((congrArg (· * ε φ) (hsphere x w hw hc)).trans (one_mul _)))

end General

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram m}

/-- **Twists of the proofs are official twists.** For the tori of a Heegaard diagram of positive
genus, signs by which the proofs change a coherent system of orientations have the official
properties. -/
theorem exists_official_twist_eq (hD : 0 < D.genus) (o : D.Orientations)
    {ε : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y → ℤˣ} (hglue hsphere) :
    ∃ hglue' hsphere', OrientationSystem.twist ε hglue' hsphere' o =
      Orientation.twist o ε hglue hsphere := by
  have hε {x y : D.Generator} (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) : HasSignRatio o (Orientation.twist o ε hglue hsphere) φ (ε φ) :=
    fun _ _ _ _ _ _ => rfl
  have hu {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y} {δ : ℤˣ}
      (h : HasSignRatio o (Orientation.twist o ε hglue hsphere) φ δ) : ε φ = δ := by
    obtain ⟨J, r, b, hJ, hr, hb⟩ := exists_framed_operator D hD φ
    exact (hε φ J r hJ hr).unique (h J r hJ hr) hJ hr hb
  exact ⟨fun x y z φ φ' => hu (hasSignRatio_juxtapose_of_analyticDiagram D hD o _ (hε φ) (hε φ')),
    fun x w hw hc => hu (hasSignRatio_one_of_analyticDiagram D hD o _ ⟨w, hw, rfl, hc⟩), rfl⟩

end Published2.Links.OrientationTwist
