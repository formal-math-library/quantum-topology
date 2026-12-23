import Canon.Lemmas.Links3.Proofs.Knot.TopologicalTube
import Canon.Published3.Knot.PeripheralCurve

/-!
# Curves on the boundary torus of a topological tube

An orientation-preserving topological embedding of the solid torus in the 3-sphere is a tube of its
core in the official sense, and the curves on its boundary torus have the official classes in the
knot group.
-/

noncomputable section

namespace Published3.Links.PeripheralClass

open Canon

variable {τ : SolidTorus → SphereThree}

/-- A topological tube is a tube of its core. -/
theorem isTube (hτ : IsTopologicalTube τ) : Knot.IsTube (tubeCore τ) τ :=
  (TopologicalTube.isPositiveTube_iff.2 ⟨hτ, rfl⟩).1

/-- **Peripheral classes.** The class of the curve on the boundary torus that winds `a` times round
the meridian and `b` times along the core is the official one. -/
theorem peripheralClass_agreement (hτ : IsTopologicalTube τ) (p : Torus) (a b : ℤ) :
    hτ.peripheralClass p a b = peripheralElement (isTube hτ) p a b := by
  have hzpow : ∀ (n : ℤ) (t : ℝ), Circle.exp t ^ n = Circle.exp (n * t) := fun n t => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  unfold IsTopologicalTube.peripheralClass
  rw [FundamentalGroup.mapOfEq_apply]
  refine congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (Path.ext (funext fun t => congrArg hτ.torusToCompl ?_))
  change p * (circlePath t ^ b, circlePath t ^ a) = _
  rw [show circlePath t = Circle.exp (2 * Real.pi * t) from rfl, hzpow, hzpow]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_mul, Prod.snd_mul] <;> congr 2 <;> ring

end Published3.Links.PeripheralClass
