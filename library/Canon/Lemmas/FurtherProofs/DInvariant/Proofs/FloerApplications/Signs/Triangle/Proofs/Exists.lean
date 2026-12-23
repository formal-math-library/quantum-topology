import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Systems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.BaseSystems

/-!
# Systems of orientations of triangles on closed surfaces

Transported signs that orient the determinant lines and multiply under the three splicings give
systems for the tamed families of any three families of circles on a closed surface.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Definition 8.6 and Lemma 8.7.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.hasTamedTriangleSystems_of_laws`: systems for all
  closed surfaces. -/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.CurveFamily SingularInstanton

open FloerAnalysis (TriangleClass)

open FloerAnalysis.Orientation (IsTamedPath IsSignSystem)

open FarFloer.ContactIndependence

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

/-- **Systems on all closed surfaces.**  Transported signs that orient the determinant lines over
tamed families and multiply under the three splicings give systems for the tamed families of any
three families of circles. -/
theorem hasTamedTriangleSystems_of_laws
    (h : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      [CompactSpace S] (d : ℕ) (a b c : Fin d → Circle → S), 0 < d →
      ∀ s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d, IsSignSystem s → IsNormalised s →
      ∃ sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d,
        ∀ F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)),
          F.ExtendsLocally →
          (∃ o : TriangleDeterminantOrientation (torus (range ∘ a)) (torus (range ∘ b))
              (torus (range ∘ c)) {K | IsTamedTriangleFamily (torus (range ∘ a))
                (torus (range ∘ b)) (torus (range ∘ c)) K},
            ∀ ⦃x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
              ⦃y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
              ⦃v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
              (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
                (x : SymmetricProductSpace S d) y v) K r β,
                o.sign ψ K r β = triangleOrientationSign sgn F
                  (x : SymmetricProductSpace S d) y v K r β) ∧
            HasTriangleGlueLaws s sgn F) :
    HasTamedTriangleSystems := by
  intro S _ _ _ _ _ d a b c hd hno ha hb hc hab hbc hac has hbs hcs
  obtain ⟨s, hs, hins⟩ := FloerAnalysis.Orientation.exists_isSignSystem_insertion d
  obtain ⟨sgn, hsgn⟩ := h S d a b c hd s hs hins
  obtain ⟨Oab, Obc, Oac, hO⟩ := exists_systems_triangleOrientation ha hb hc hab hbc hac has hbs
    hcs (torus_inter_inter_eq_empty hd hno) hs hins (fun F hF => (hsgn F hF).1)
    fun F hF => (hsgn F hF).2
  exact ⟨Oab, Obc, Oac, fun Jab Jbc Jac hJ _ _ => ⟨∅, hO Jab Jbc Jac hJ⟩⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
