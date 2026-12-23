/-
The quadratic correction function has one value at each class, given by formula (27).
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseAssembly
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.Comparison
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Basic
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Existence

/-!
# The values of the quadratic correction function

Division by two turns the products of a class of `H¹(M; ℂ/2ℤ)` into those of its half, so the
quadratic correction is given by formula (27), and it is the correction that surgery presentations
give.  As every class has products, the correction has exactly one value.

## Main results

* `FurtherNotions.isQuadraticCorrection_iff_hasSurgeryProducts`: formula (27).
* `FurtherNotions.existsUnique_isQuadraticCorrection`: there is exactly one value.
* `FurtherNotions.isQuadraticCorrection_iff_isSurgeryCorrection`: the correction by surgery
  presentations.
* `FurtherNotions.isQuadraticCorrection_iff_isSpincPhase`: the correction is the phase.
-/

open AlgebraicTopology CGP.IsQuadraticLinkingValue SmoothEulerStructure
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)
  (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
  (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))

variable {o σ w q}

/-- The quadratic correction of `w` is `-(1/8) p - (1/4) r` for any products `p` and `r` of `w`. -/
theorem HasSurgeryProducts.isQuadraticCorrection_iff {p r : ℂ} (h : HasSurgeryProducts o σ w p r) :
    IsQuadraticCorrection o σ w q ↔
      q = ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have := Manifold.metrizableSpace (𝓡 3) M
  have key : ∀ y, IsPoincareDual o w y →
      (ComparisonTheorems.QuadraticLinking.IsLinkingValue o σ.conj (halfHomology M y) q ↔
        q = ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) := fun y hy => by
    obtain ⟨u, hu, hx⟩ := exists_isPoincareDual_halfHomology hy
    refine (ComparisonTheorems.QuadraticLinking.isLinkingValue_iff (HasSurgeryProducts.map (f := half)
      (k := 1 / 2) (fun t => congrArg _ (mul_comm t (1 / 2))) hu h.conj) hx).trans ?_
    ring_nf
  obtain ⟨y, hy⟩ := exists_isPoincareDual_three o w
  exact ⟨fun ⟨x, hx, h⟩ => (key x hx).1 h, fun h => ⟨y, hy, (key y hy).2 h⟩⟩

variable (o σ w q)

/-- **Formula (27).**  The quadratic correction of `w` is `-(1/8) p - (1/4) r` for the products `p`
and `r` of `w`. -/
theorem isQuadraticCorrection_iff_hasSurgeryProducts : IsQuadraticCorrection o σ w q ↔
    ∃ p r : ℂ, HasSurgeryProducts o σ w p r ∧
      q = ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨p, r, h⟩ := QuadraticCorrection.exists_hasSurgeryProducts o σ w
  exact ⟨fun hq => ⟨p, r, h, h.isQuadraticCorrection_iff.1 hq⟩,
    fun ⟨_, _, h, hq⟩ => h.isQuadraticCorrection_iff.2 hq⟩

/-- **The correction has exactly one value.** -/
theorem existsUnique_isQuadraticCorrection :
    ∃! q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), IsQuadraticCorrection o σ w q := by
  obtain ⟨p, r, h⟩ := QuadraticCorrection.exists_hasSurgeryProducts o σ w
  exact ⟨_, h.isQuadraticCorrection_iff.2 rfl, fun _ hq => h.isQuadraticCorrection_iff.1 hq⟩

/-- **The correction by surgery presentations.**  All surgery presentations of a connected
3-manifold give the quadratic correction. -/
theorem isQuadraticCorrection_iff_isSurgeryCorrection :
    IsQuadraticCorrection o σ w q ↔ CGP.IsSurgeryCorrection o σ w q :=
  exists_congr fun _ => and_congr_right fun _ =>
    ComparisonTheorems.QuadraticLinking.isLinkingFunctionValue_iff_isLinkingValue.symm

variable {w q} in
/-- **The correction is the phase.**  The quadratic correction of `w` for the structure of a field
`v` is the phase of `v` for the homomorphism `c` on homology that belongs to `w`. -/
theorem isQuadraticCorrection_iff_isSpincPhase {v : Canon.NonsingularVectorField 3 M}
    (hv : IsRelativeVectorField (𝓡 3) v)
    {c : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hc : ∀ γ : C(Circle, M), c (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w) :
    IsQuadraticCorrection o (mk v hv) w q ↔
      ∃ (F : Canon.SpatialFramedLink)
        (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → M) (s : Fin F.numComponents → ℝ × ℂ → M)
        (k : Fin F.numComponents → ℤ),
        F.toLink.IsSurgeryGluing o.toOther τ ψ s ∧ F.IsSpincPhase o.toOther τ ψ s v k c q := by
  have h := CGP.isSurgeryCorrection_iff_isSpincPhase o hv w (Diffeomorph.refl (𝓡 3) M ∞)
    (Canon.isOrientationPreserving_id _) hc q
  rw [pullField_refl ⟨v, hv.1, hv.2.1⟩ hv] at h
  exact (isQuadraticCorrection_iff_isSurgeryCorrection o _ w q).trans h

end FurtherNotions

end
