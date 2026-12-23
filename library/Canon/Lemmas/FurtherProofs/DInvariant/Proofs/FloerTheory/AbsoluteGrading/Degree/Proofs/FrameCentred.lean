import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Transport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Centred
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Degree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Dual.Value

/-!
# Torsion read in a frame

The two systems of a model with a diffeomorphism in general position form a pointed diagram, and
a frame carries it to the diagram that it frames.  So torsion of a generator passes to its
preimage, whose class then reaches the centre.  Torsion is kept when the two systems are
interchanged, so the same holds in a frame of the dual diagram.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.pairDiagram`: the diagram of
  two systems of a model.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsFrame.isCentredAt`: the centre is reached.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isTorsionAt_dual_iff`: torsion in the dual
  diagram. -/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.FlavourLevels

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **Torsion in the dual diagram** is torsion in the diagram. -/
theorem isTorsionAt_dual_iff (E : PointedDiagram) (x : (Duality.dual E).Generator) :
    IsTorsionAt (Duality.dual E) x ↔ IsTorsionAt E (Duality.dualGenerator E x) :=
  forall_congr' fun m => imp_congr_left (Duality.hasDegreeDifference_dual_iff E x x m)

namespace GradingModel

variable {n : ℕ} (M : GradingModel n) {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The standard system and the moved one as a diagram with one basepoint. -/
def pairDiagram (hn : 0 < n) (hs : M.IsGeneral s) : PointedDiagram where
  genus := n
  k := 1
  d := n
  d_add_one := rfl
  d_pos := hn
  Surface := M.Surface
  isOfType := M.isOfType
  lower := M.circle
  upper := M.movedCircle s
  w := fun _ => M.base
  lower_isSmoothEmbedding := M.circle_attaching.1
  upper_isSmoothEmbedding := fun i =>
    (M.circle_attaching.1 i).diffeomorph_comp s
  lower_disjoint := M.circle_attaching.2.1
  upper_disjoint := (M.isCurveFamily_movedCircle s).disjoint
  transverse := SmallTranslate.crosses_of_isTransversePair hs.transverse
  w_injective := injective_of_subsingleton _
  w_notMem := fun _ h => h.elim M.circle_attaching.2.2.2 fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact M.notMem_movedCircle hs.mem (mem_of_mem_nhds M.disc_mem) k hk
  lower_component := fun p hp => ⟨0,
    M.circle_attaching.2.2.1.subset_connectedComponentIn hp subset_rfl M.circle_attaching.2.2.2,
    fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun p hp => by
    have he : (⋃ j, range (M.movedCircle s j))ᶜ = s '' (Manifold3.circleSet M.circle)ᶜ := by
      refine Eq.trans ?_ (image_compl_eq (f := ⇑s) s.bijective).symm
      simp only [Manifold3.circleSet, image_iUnion, movedCircle, range_comp]
    have hb : M.base ∈ (⋃ j, range (M.movedCircle s j))ᶜ := fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact M.notMem_movedCircle hs.mem (mem_of_mem_nhds M.disc_mem) k hk
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    have hc : IsPreconnected (⋃ j, range (M.movedCircle s j))ᶜ :=
      he ▸ M.circle_attaching.2.2.1.image _ s.continuous.continuousOn
    exact hc.subset_connectedComponentIn hp subset_rfl hb

end GradingModel

variable {E : PointedDiagram} {M : GradingModel E.d}
  {e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
  {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- A frame carries the diagram of its two systems to the diagram that it frames. -/
theorem IsFrame.isPointedDiffeomorphism (h : IsFrame E M e s) :
    (M.pairDiagram E.d_pos h.general).IsPointedDiffeomorphism E e :=
  ⟨h.preserves, h.lower_eq, h.upper_eq, by
    rw [h.base_eq]
    exact (congrArg (image e) (range_const (ι := Fin 1))).trans image_singleton⟩

/-- **In a frame of a generator with torsion the classes of its preimage reach the centre.** -/
theorem IsFrame.isCentredAt (h : IsFrame E M e s) {x : E.Generator} {p : Fin E.d → M.Surface}
    (hp : SymmetricProductSpace.mk (e ∘ p) = x.1) (hx : IsTorsionAt E x) :
    M.IsCentredAt s (SymmetricProductSpace.mk p) := by
  intro θ θ' hθ hθ'
  let y : (M.pairDiagram E.d_pos h.general).Generator := ⟨SymmetricProductSpace.mk p,
    hθ ▸ ⟨_, fun k => mem_range_self _, rfl⟩, hθ' ▸ ⟨_, fun k => mem_range_self _, rfl⟩⟩
  have hy : IsTorsionAt (M.pairDiagram E.d_pos h.general) y :=
    isTorsionAt_of_isPointedDiffeomorphism (D := M.pairDiagram E.d_pos h.general)
      h.isPointedDiffeomorphism rfl (q := p) rfl hp.symm hx
  refine GradingModel.isCentred_of_torsion h.general hθ hθ' fun φ μ m hμ hm => ?_
  have hd : μ - 2 * ∑ _i : Fin 1, m = 0 := hy _ ⟨φ, μ, fun _ => m, hμ, fun _ => hm, rfl⟩
  simp only [Finset.univ_unique, Finset.sum_singleton] at hd
  linarith

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
