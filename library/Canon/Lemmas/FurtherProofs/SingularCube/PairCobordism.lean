/-
The orbifolds of a pair of vertices of a cube of resolutions with given slices at their ends.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.PairOrbifold

/-!
# The orbifolds of a pair of vertices with given slices

The bundle over the orbifold of a pair of vertices can be chosen so that its ends, before and after
the times of all pieces, are the cylinders over given bundles of the two links.  These may lie over
other orbifolds than the three-sphere.

## Main result

* `FurtherProofs.SingularCube.exists_cobordism_pair`
-/

open Set SingularInstanton TranslationFamily
open scoped Quaternion Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : P.Crossing → Fin 2} (h : u < v) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
  (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : P.Crossing → ℝ)
  {ζ₁ ζ₀ : SimpleFunction} {N₁ N₀ : SliceDatum (𝓡 3)} {q₁ : N₁.Slice ≃ₜ ConeSphere ζ₁}
  {q₀ : N₀.Slice ≃ₜ ConeSphere ζ₀}

include hψ in
/-- **The orbifold of a pair of vertices with given slices at its ends**, which begin before and
after all pieces. -/
theorem exists_cobordism_pair (hζ₁ : IsDefiningFunction (X.ball v).arcLink ζ₁.toFun)
    (hζ₀ : IsDefiningFunction (X.ball u).arcLink ζ₀.toFun) {g₁ : ConeMetric ζ₁} {g₀ : ConeMetric ζ₀}
    (hg₁ : g₁.gram = (X.aux v).metric) (hg₀ : g₀.gram = (X.aux u).metric)
    (hq₁ : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) q₁.toOpenPartialHomeomorph x e)
    (hq₀ : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) q₀.toOpenPartialHomeomorph x e)
    (h₁ : IsSphere (X.ball v).arcLink.complement (X.aux v).metric (X.model v) g₁.frameMatrix
      N₁.bundle fun x => (q₁ x).1)
    (h₀ : IsSphere (X.ball u).arcLink.complement (X.aux u).metric (X.model u) g₀.frameMatrix
      N₀.bundle fun x => (q₀ x).1) {a b : ℝ}
    (ha : a ≤ lower (differing v u) (differing_nonempty h) τ)
    (hb : upper (differing v u) (differing_nonempty h) τ ≤ b) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀),
      IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
        (pairMetrics X h τ) ∧
      IsCobordism (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X h τ t x)) F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      (∀ p : ℝ × N₁.Slice, p.1 < 0 →
        (Z.endAt (.inl 0)).map p = (a + p.1, (toConeSphere ζ₁).symm (q₁ p.2))) ∧
      ∀ p : ℝ × N₀.Slice, 0 < p.1 →
        (Z.endAt (.inr 0)).map p = (b + p.1, (toConeSphere ζ₀).symm (q₀ p.2)) := by
  obtain ⟨D, T, F, hD, hF⟩ := exists_isCobordism_pair X h hψ τ
  obtain ⟨hc₁, hc₀⟩ := isCollar_pair X h hψ τ hζ₁ hζ₀ hg₁ hg₀ ha hb
  obtain ⟨-, -, -, -, -, hM₁, -⟩ := (X.aux v).isAdmissible
  obtain ⟨-, -, -, -, -, hM₀, -⟩ := (X.aux u).isAdmissible
  obtain ⟨i, hi⟩ := differing_nonempty h
  have hab : a < b := (ha.trans (Finset.inf'_le τ hi)).trans_lt
    (((Finset.le_sup' τ hi).trans_lt (lt_add_one _)).trans_le hb)
  obtain ⟨T', F', Z, hF', hZ₁, hZ₀⟩ := hF.exists_cobordism_of_isLift hab hD hζ₁ hζ₀ hM₁ hM₀ hq₁ hq₀
    (hg₁.symm ▸ h₁) (hg₀.symm ▸ h₀) hc₁ hc₀
  exact ⟨D, T', F', Z, hD, hF', hZ₁, hZ₀⟩

end FurtherProofs.SingularCube
