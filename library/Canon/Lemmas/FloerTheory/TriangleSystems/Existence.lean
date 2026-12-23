/-
Systems of orientations for the triangles of three families of circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Systems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerTheory.TriangleSystems.Choices
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric

/-!
# Systems of orientations for every triple of circles

Three families of smooth circles that cross pairwise and have no common point have coherent
systems of orientations for their triangles, over all classes of Spin^c structures at once, with
systems of orientations of the disks of the three pairs; and for their middle pair the index is
the change of a parity, so the degree in such a system does not matter.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 8.7.

## Main results

* `FloerTheory.TriangleSystems.exists_systems`: existence of the systems and of the parity.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.ContactIndependence
open FloerAnalysis.Orientation (IsTamedPath exists_isSignSystem_insertion)

noncomputable section

namespace FloerTheory.TriangleSystems

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {a b c : Fin d → Circle → S}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [T2Space (SymmetricProductSpace S d)]

/-- **Systems exist for every triple of circles**, as in Lemma 8.7 for one choice of the systems
of disks, at any tamed paths at the vertices, and the index of the disks of the middle pair is the
change of a parity. -/
theorem exists_systems (hd : 0 < d) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) :
    ∃ (oab : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)))
      (obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
        (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
        (torus (range ∘ a)) (torus (range ∘ c))),
      ∀ Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab →
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac
            {K | FarFloer.Signs.IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b))
              (torus (range ∘ c)) K} ∅) ∧
          (IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) Jbc →
            ∃ g, IsIndexParity (torus (range ∘ b)) (torus (range ∘ c)) Jbc g) := by
  have he := FarFloer.Signs.torus_inter_inter_eq_empty hd hno
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := FarFloer.Signs.exists_isTriangleSignSystem hs hins
  obtain ⟨oab, obc, oac, h⟩ := FarFloer.Signs.exists_systems_triangleOrientation ha hb hc hab hbc
    hac has hbs hcs he hs hins
    (fun F hF => FarFloer.Signs.exists_triangleDeterminantOrientation hF hsgn.isModelSign)
    fun F hF => FarFloer.Signs.hasTriangleGlueLaws hF hs hsgn
  obtain ⟨F, hF⟩ := FarFloer.Signs.exists_framedTriple ha hb hc hab hbc hac has hbs hcs he
  exact ⟨oab, obc, oac, fun Jab Jbc Jac hJ => ⟨h Jab Jbc Jac hJ,
    fun hJ' => ⟨_, isIndexParity_endParity F.bc hF.2.1 hJ'⟩⟩⟩

end FloerTheory.TriangleSystems

end
