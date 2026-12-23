import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.Systems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.TwistedSystems

/-!
# Twists at points of the systems of a triple

Signs at points off the curves of a triple of a multi-diagram, less the sign at a fixed point,
twist systems of the three pairs together: the new systems carry a system for triangles wherever
the old ones do, and on a class of discs of the middle pair the ratio is the product of the signs
to the multiplicities of its domain at the points.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_twistedSystems_at_points`: the
  twisted systems.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_systems_of_signs`: one system for
  each choice of signs, chosen before the paths.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

open FarFloer.Signs (offTriple restrictPaths isTamedPath_of_isPath)
open FurtherProofs.DInvariant.FarFloer.Signs (exists_baseSystems hasTamedTriangleSystems
  restrictTriangle)

open FarFloer.ContactIndependence (TriangleOrientation)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- **The twists at points.** -/
theorem exists_twistedSystems_at_points {N : ℕ} (D : MultiDiagram N) {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {ι : Type*} [Fintype ι] {p : ι → D.Surface}
    (hp : ∀ k n m, p k ∉ range (D.curve n m)) {z : D.Surface} (hz : ∀ n m, z ∉ range (D.curve n m))
    (s : ι → ℤˣ) {𝒥ab 𝒥bc 𝒥ac : Set D.PathOn}
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
      (obc' : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)))
      (oac' : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))),
      (∀ (x y : D.Generator j l)
        (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
          (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
        IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f →
          HasSignRatio obc obc' φ (∏ k, s k ^ (f (p k) - f z))) ∧
      ∀ {Jab Jbc Jac : D.PathOn} {𝒦 : Set D.FamilyOn} {G : Set (D.Generator i j)},
        TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab' obc' oac' Jab Jbc Jac 𝒦 G) := by
  have : PreconnectedSpace D.Surface := D.isOfType.connectedSpace.toPreconnectedSpace
  have hoff : ∀ x : D.Surface, (∀ n m, x ∉ range (D.curve n m)) →
      x ∈ offTriple (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) := fun x hx => by
    simp only [offTriple, offCurves, curveUnion, mem_inter_iff, mem_compl_iff, mem_union, mem_iUnion,
      comp_apply]
    simp [hx]
  set U := offTriple (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
  set G : (↥U → ℤ) → ℤˣ := fun f =>
    ∏ k, s k ^ (f ⟨p k, hoff _ (hp k)⟩ - f ⟨z, hoff _ hz⟩)
  have hG : ∀ f h, G (f + h) = G f * G h := fun f h => by
    simp only [G, ← Finset.prod_mul_distrib, ← zpow_add, Pi.add_apply, add_sub_add_comm]
  have hG1 : ∀ n : ℤ, G (fun _ => n) = 1 := fun n => by simp [G]
  obtain ⟨hsab, hsbc, hsac⟩ := FarFloer.Signs.offTriple_subset (a := range ∘ D.curve i)
    (b := range ∘ D.curve j) (c := range ∘ D.curve l)
  obtain ⟨oab', hoab⟩ := Differences.exists_twistedSystem (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) hsab G hG hG1 oab
  obtain ⟨obc', hobc⟩ := Differences.exists_twistedSystem (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse j l hjl) hsbc G hG hG1 obc
  obtain ⟨oac', hoac⟩ := Differences.exists_twistedSystem (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) (D.transverse i l hil) hsac G hG hG1 oac
  exact ⟨oab', obc', oac', fun x y φ f hf => hobc φ f hf, fun O =>
    Differences.nonempty_triangleOrientation_of_hasSignRatio G hG hoab hobc hoac O⟩

/-- **Systems for every choice of signs.**  Before the paths there are a system of the middle
pair and, for each choice of signs at the points, systems of the three pairs that carry one for
triangles at any paths and family of the data, the middle one being that system twisted. -/
theorem exists_systems_of_signs {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {ι : Type*} [Fintype ι]
    {p : ι → D.Surface} (hp : ∀ k n m, p k ∉ range (D.curve n m)) {z : D.Surface}
    (hz : ∀ n m, z ∉ range (D.curve n m)) :
    ∃ (obc₀ : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)))
      (oab : (ι → ℤˣ) → CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
      (obc : (ι → ℤˣ) → CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)))
      (oac : (ι → ℤˣ) → CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))),
      ∀ s, (∀ (x y : D.Generator j l)
        (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
          (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
        IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f →
          HasSignRatio obc₀ (obc s) φ (∏ k, s k ^ (f (p k) - f z))) ∧
        ∀ {Jab Jbc Jac : D.PathOn}, (Δ.pairData i j hij).IsPath Jab →
          (Δ.pairData j l hjl).IsPath Jbc → (Δ.pairData i l hil).IsPath Jac →
          ∀ {T : ℝ} {K : D.FamilyOn}, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
              (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K →
            ∃ (𝒦 : Set D.FamilyOn) (G : Set (D.Generator i j)),
              K ∈ 𝒦 ∧ Nonempty (TriangleOrientation (oab s) (obc s) (oac s) Jab Jbc Jac 𝒦 G) := by
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, -, hdiag, -, hVab, hg⟩ := (hF i j).1
  obtain ⟨-, -, -, -, -, hVlj, -⟩ := (hF l j).1
  have hang : ∀ m k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m k (Circle.exp θ) :=
    fun m k => (D.curve_isSmoothEmbedding m k).contMDiff.comp contMDiff_circleExp
  obtain ⟨Oab, Obc, Oac, hO⟩ := exists_baseSystems hasTamedTriangleSystems D.d_pos
    (D.no_triple_point i j l hij hjl hil) (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) (hang i) (hang j) (hang l) Δ.marked
    Δ.nearDiagonal Δ.metric hdiag hg (disjoint_union_right.1 hVab).1
    (disjoint_union_right.1 hVab).2 (disjoint_union_right.1 hVlj).1
  choose oab obc oac hobc hO' using fun s => exists_twistedSystems_at_points D hij hjl hil hp hz s
    (restrictPaths Oab fun J (h : (Δ.pairData i j hij).IsPath J) => isTamedPath_of_isPath h)
    (restrictPaths Obc fun J (h : (Δ.pairData j l hjl).IsPath J) => isTamedPath_of_isPath h)
    (restrictPaths Oac fun J (h : (Δ.pairData i l hil).IsPath J) => isTamedPath_of_isPath h)
  refine ⟨_, oab, obc, oac, fun s => ⟨hobc s, fun h₁ h₂ h₃ T K hK => ?_⟩⟩
  obtain ⟨𝒦, G, h𝒦, ⟨O⟩⟩ := hO _ _ _ h₁ h₂ h₃
  exact ⟨𝒦, G, h𝒦 T K hK, hO' s (restrictTriangle O _ _ _)⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
