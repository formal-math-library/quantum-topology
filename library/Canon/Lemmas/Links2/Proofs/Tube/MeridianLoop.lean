/-
The meridian loops of tube maps are the powers of the official meridian.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Lemmas.FundamentalGroup.SolidTorusFilling
import Canon.Lemmas.Links2.Proofs.SolidTori.Meridians

/-!
# Meridian loops of tube maps

The proofs about fundamental groups describe an open solid torus by a tube map `ν : ℝ × ℂ → M`, of
period `2π` in the first variable, and take the loop `s ↦ ν (0, exp (2πiqs))` as its `q`-fold
meridian.  The closed solid torus inside the tube map is an official tube `Knot.IsTube` of the core,
and the class of the loop in the knot group is the `q`-th power of the official meridian.

## Main results

* `Published2.Links.Tube.isTube_of_isTubeMap`: the official tube inside a tube map.
* `Published2.Links.Tube.fromPath_meridianLoop`: the comparison of the meridians.
-/

open Set Metric Topology
open FundamentalGroup (IsTubeMap)

namespace Published2.Links.Tube

variable {M : Type*} [TopologicalSpace M] {ν : ℝ × ℂ → M}

/-- The closed solid torus inside a tube map is an official tube of the core of the tube map. -/
theorem isTube_of_isTubeMap (h : IsTubeMap ν) :
    Knot.IsTube (range fun s : ℝ => ν (s, 0)) fun p : Circle × closedBall (0 : ℂ) 1 =>
      SolidTori.circleTube ν (p.1, (p.2 : ℂ)) := by
  have hcore : (range fun s : ℝ => ν (s, 0)) =
      Canon.tubeCore fun p : Canon.SolidTorus => SolidTori.circleTube ν (p.1, (p.2 : ℂ)) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨Circle.exp s, SolidTori.circleTube_exp h s 0⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨Complex.arg z, rfl⟩
  rw [hcore]
  exact Knot.isTube_of_isTube ⟨_, SolidTori.isOpenEmbedding_circleTube h, fun _ => rfl⟩

/-- The base point of the meridian loops of a tube map is the point `(1, 1)` of the official
boundary torus. -/
theorem boundaryTorus_eq (h : IsTubeMap ν) {b : ↥(range fun s : ℝ => ν (s, 0))ᶜ}
    (hb : (b : M) = ν (0, 1)) :
    ContinuousMap.id _ ((isTube_of_isTubeMap h).boundaryTorus (1, 1)) = b := by
  refine Subtype.ext (Eq.trans ?_ hb.symm)
  show ν (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = ν (0, 1)
  simp

/-- The class of the `q`-fold meridian loop of a tube map in the knot group is the `q`-th power of
the official meridian of the closed tube inside, for all tube maps, base points and integers `q`. -/
theorem fromPath_meridianLoop (h : IsTubeMap ν) {b : ↥(range fun s : ℝ => ν (s, 0))ᶜ}
    (hb : (b : M) = ν (0, 1)) (q : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (h.meridianLoop hb q)) =
      FundamentalGroup.mapOfEq (ContinuousMap.id _) (boundaryTorus_eq h hb)
        ((isTube_of_isTubeMap h).meridian (1, 1)) ^ q := by
  have hb' := boundaryTorus_eq h hb
  subst hb'
  have hμ (s : unitInterval) : ((((Knot.torusMeridianLoop (1, 1)).map
      (isTube_of_isTubeMap h).boundaryTorus.continuous) s : ↥(range fun s : ℝ => ν (s, 0))ᶜ) : M) =
        ν (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    show ν (Complex.arg ((1 : Circle) : ℂ), ((1 * Circle.exp (2 * Real.pi * s) : Circle) : ℂ)) = _
    simp
  refine (h.fromPath_meridianLoop hb _ hμ q).trans (congrArg (· ^ q) ?_)
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

end Published2.Links.Tube
