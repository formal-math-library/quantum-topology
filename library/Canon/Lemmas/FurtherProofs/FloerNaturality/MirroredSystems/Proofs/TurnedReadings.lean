/-
The pair of handlebodies of the conjugate of a diagram.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.ConjugateSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.OfficialPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiagramPairs

/-!
# The pair of the conjugate diagram

The conjugate of a diagram of a rational homology sphere is read on the surface with the opposite
orientation. There its pair of handlebodies is the pair of the diagram from the other side.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsReadOn.reverse_comp`: the opposite orientation;
* `FurtherProofs.FloerNaturality.IsDiagramPair.isTorsion`: pairs of rational homology spheres;
* `FurtherProofs.FloerNaturality.IsDiagramPair.exists_conjugate`: the pair of the conjugate.
-/

noncomputable section

open Set Canon HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A diffeomorphism of Riemann surfaces that reverses the orientation takes a based surface read on
the one to the surface with the opposite orientation read on the other. -/
theorem BasedSurface.IsReadOn.reverse_comp {F : BasedSurface} {S T : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {v : T} {g : T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hd : F.IsReadOn (g v) d)
    (hg : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p : ℂ →L[ℝ] ℂ).det < 0) :
    F.reverse.IsReadOn v (g.trans d) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  have : IsManifold 𝓘(ℝ, ℂ) ∞ T := RiemannSurface.isManifold_real
  obtain ⟨o, ho, hdo⟩ := hd.exists_preserves
  obtain ⟨o', ho'⟩ := Diag.exists_complexPositive_orientation T
  exact ⟨hd.map_point, o', ho', fun x => (hdo (g x)).neg_neg.comp
    (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (ho' x) (ho _) rfl (hg x))
    (d.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) _)⟩

variable {X : BasedThreeManifold} {s s' : X.SpinClass} {D : AnalyticDiagram X.orientation}
  {F : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
  (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
include hY

/-- The generators of a diagram of a rational homology sphere have the label zero. -/
theorem hasLabel_zero (hg : 0 < D.genus) {x : D.Generator} (hx : x ∈ D.spinGenerators s) :
    HasLabel 0 D.lower D.upper D.basepoint x.1 := fun ψ μ n p _ hμ hn _ => by
  rw [map_zero]
  exact TorsionGrading.shiftedIndex_loop_eq_zero
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY s) D hx hg hμ
    ((hn _ (RationalGrading.basepoint_mem_offCurves D) _).2 rfl)

/-- The pairs of a rational homology sphere have a torsion Chern class. -/
theorem IsDiagramPair.isTorsion (h : IsDiagramPair s D d P) (hs : (D.spinGenerators s).Nonempty) :
    P.IsTorsion := by
  obtain ⟨κ, hκ, hx⟩ := h.exists_label
  obtain ⟨x, hxs⟩ := hs
  rw [BodyPair.IsTorsion, hκ, chernLabel_eq_of_hasLabel (κ' := 0) h.lower h.upper (hx x hxs)
    (by rw [map_zero]; exact hasLabel_zero hY h.genus_pos hxs)]
  rintro z ⟨-, hz⟩
  exact hz.symm.trans (map_zero _)

/-- **The pair of the conjugate diagram** is that from the other side. -/
theorem IsDiagramPair.exists_conjugate (h : IsDiagramPair s D d P) (hP : P.IsTorsion) :
    ∃ d' : (conjugateDiagram D).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F.reverse,
      (∀ x, d' (conjugateHomeomorph D x) = d x) ∧
        IsDiagramPair s' (conjugateDiagram D) d' P.turn := by
  have hl : ∀ {V : Body F} {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}, V.IsReadBy d γ →
      Body.IsReadBy (F := F.reverse) V ((conjDiffeo D.Surface).symm.trans d)
        (fun i => toConj D.Surface ∘ γ i) := fun {V γ} ⟨a, ha, har⟩ => ⟨a, ha.reverse, fun i => by
    rw [har, ← range_comp, ← range_comp]
    rfl⟩
  refine ⟨(conjDiffeo D.Surface).symm.trans d, fun x => rfl, ?_, hl h.upper, hl h.lower, 0, ?_,
    fun x hx => ?_⟩
  · exact BasedSurface.IsReadOn.reverse_comp (g := (conjDiffeo D.Surface).symm) h.isReadOn
      fun p => (congrArg ContinuousLinearMap.det ((hasMFDerivAt_ofConj p).mfderiv.trans
        (hasMFDerivAt_toConj (S := D.Surface) p).mfderiv.symm)).trans_lt (det_mfderiv_toConj _)
  · exact BodyPair.IsTorsion.label_eq (P := P.turn) hP
  · rw [map_zero]
    exact hasLabel_zero (D := conjugateDiagram D) hY h.genus_pos hx

end FurtherProofs.FloerNaturality

end
