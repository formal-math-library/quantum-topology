/-
The diagrams of the fingers with a twisted complex structure on the torus.
-/
import Canon.Lemmas.FloerTheory.MovingStructure.Torus
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves

/-!
# The fingers with another complex structure

The diagrams of the three-sphere with the finger of the longitude, respectively of the meridian, get
another complex structure on the same embedded torus: the torus of two angles is included after a
twist.  Then the map of the surfaces over the identity of the sphere is a twist, which is a
diffeomorphism and not holomorphic.  Nothing here mentions steps, so that counter-proofs for planted
errors in steps can share it.

## Main definitions and results

* `FloerAnalysis.FingerSteps.upperTwisted`, `lowerTwisted`: the diagrams.
* `FloerAnalysis.FingerSteps.eq_twist_of_inclusion`: the map of the surfaces.
* `FloerAnalysis.FingerSteps.intertwines_twist`: it carries the complex structure to a path.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace FingerSteps

open CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves FloerTheory.TorusTwist
open StabilisationExample (baseSphere)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The twist undoes its inverse. -/
theorem twist_one_comp (c : Circle → AngleTorus) : twist 1 ∘ twist (-1) ∘ c = c :=
  funext fun u => by
    show twist 1 (twist (-1) (c u)) = c u
    simpa using twist_neg_apply (-1) (c u)

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} {y : AngleTorus}

/-- A diagram on the torus keeps its circles and its basepoint in the sphere when the torus is
included after a twist. -/
theorem isDiagram_twisted (hy : 0 ≤ (y.1 : ℂ).re)
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ γ i) (fun i => ι ∘ δ i) (fun _ => ι y) ι) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => (ι ∘ twist 1) ∘ twist (-1) ∘ γ i) (fun i => (ι ∘ twist 1) ∘ twist (-1) ∘ δ i)
      (fun _ => (ι ∘ twist 1) y) (ι ∘ twist 1) := by
  have e : ∀ c : Circle → AngleTorus, (ι ∘ twist 1) ∘ twist (-1) ∘ c = ι ∘ c := fun c =>
    congrArg (fun k => ι ∘ k) (twist_one_comp c)
  have ey : (ι ∘ twist 1) y = ι y := congrArg ι (twist_eq_self_of_nonneg 1 hy)
  simp only [e, ey]
  exact { h with complexStructure := isSurfaceComplexStructure_twist h.complexStructure 1 }

/-- The diagram with the finger of the upper circle and another complex structure. -/
abbrev upperTwisted : AnalyticDiagram baseSphere.orientation :=
  diagramOn (isDiagram_twisted (γ := upperImage.lower) (δ := upperImage.upper) (y := point)
    (by show 0 ≤ ((1 : Circle) : ℂ).re; norm_num) upperImage.isDiagram)

/-- The diagram with the finger of the lower circle and another complex structure. -/
abbrev lowerTwisted : AnalyticDiagram baseSphere.orientation :=
  diagramOn (isDiagram_twisted (γ := lowerImage.lower) (δ := lowerImage.upper) (y := swap point)
    (by show 0 ≤ (Circle.exp (-(π / 2)) : ℂ).re; simp [Circle.coe_exp]) lowerImage.isDiagram)

/-- An identification of the surfaces that commutes with the inclusions is the inverse twist. -/
theorem eq_twist_of_inclusion (hι : Function.Injective ι) {e : AngleTorus → AngleTorus}
    (h : (ι ∘ twist 1) ∘ e = ι) : e = twist (-1) := funext fun p => by
  have h1 : twist 1 (e p) = p := hι (congrFun h p)
  rw [← twist_neg_apply 1 (e p), h1]

/-- The inverse twist carries the complex structure of the first symmetric product to a path. -/
theorem intertwines_twist : IntertwinesPaths (twist (-1))
    (complexStructurePath (SymmetricProductSpace AngleTorus (1 + 1 - 1))) (movedI 1) :=
  ⟨symTwist 1, carries_symTwist 1, fun r _ x v => NearlySymmetricTransport.intertwines_transport
    (symTwist 1) (complexStructurePath (SymmetricProductSpace AngleTorus 1)) r x v⟩

/-- The inverse twist carries equal sets of circles to equal sets of circles. -/
theorem range_range_twist {c c' : Fin (1 + 1 - 1) → Circle → AngleTorus}
    (h : (range fun i => range (c i)) = range (range ∘ c')) :
    (range fun i => range (twist (-1) ∘ c i)) = range (range ∘ fun i => twist (-1) ∘ c' i) := by
  have key : ∀ b : Fin (1 + 1 - 1) → Circle → AngleTorus,
      (range fun i => range (twist (-1) ∘ b i)) =
        image (twist (-1)) '' range fun i => range (b i) := fun b => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp _ _)
  exact (key c).trans ((congrArg _ h).trans (key c').symm)

end FingerSteps

end FloerAnalysis

end
