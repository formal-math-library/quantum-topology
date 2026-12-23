/-
Paths that are the complex structure on the tuples with a point in the disc of a neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.MarkedData
import Canon.Lemmas.FloerAnalysis.CPT.DiagramPrimitives
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck

/-!
# Guarded paths

A short neck shows the path of the old diagram on the tuples outside a small disc only.  There it is
the complex structure where a point is in the unit disc.  Such a path is changed, on the tuples with
a point in the small disc, to one that is the complex structure wherever a point is in the unit
disc.

## Main definitions

* `FurtherProofs.FloerNaturality.NeckPlace.discTuples`: the tuples with a point in the unit disc.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.exists_guardedPath`: the path.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} (N : NeckPlace D)

/-- The tuples with a point in the unit disc. -/
def NeckPlace.discTuples : Set (SymmetricProductSpace D.Surface D.d) :=
  {x | ∃ a ∈ points x, a ∈ (N.coord.coord 0).source ∩ N.coord.coord 0 ⁻¹' ball 0 1}

/-- They form an open set. -/
theorem NeckPlace.isOpen_discTuples : IsOpen N.discTuples :=
  isOpen_and_isClosed_setOf_exists_mem.1 ((N.coord.coord 0).isOpen_inter_preimage isOpen_ball)

variable {A : AnalyticData D} {J : D.target.Path D.d}

/-- **Guarded paths.**  Let the path be the complex structure on the tuples outside the disc of
radius one half with a point in the unit disc.  Then it agrees outside that disc with a path that is
the complex structure on all tuples with a point in the unit disc. -/
theorem NeckPlace.exists_guardedPath (hJ : A.IsPath J)
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples,
      (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 1 / 2)) →
        ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v) :
    ∃ J' : D.target.Path D.d, A.IsPath J' ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J' s x v = Complex.I • v) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
        (∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 1 / 2)) →
          J' s x = J s x := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set K : Set D.Surface := (N.coord.coord 0).symm '' closedBall 0 (1 / 2) with hK
  have hKm : ∀ a, a ∈ K ↔ a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ 1 / 2 := by
    refine fun a => ⟨?_, fun h => ⟨_, mem_closedBall_zero_iff.2 h.2,
      (N.coord.coord 0).left_inv h.1⟩⟩
    rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ (N.coord.coord 0).target :=
      N.target ▸ closedBall_subset_ball (by norm_num) hw
    exact ⟨(N.coord.coord 0).map_target hwt, by
      rw [(N.coord.coord 0).right_inv hwt]; exact mem_closedBall_zero_iff.1 hw⟩
  have hdisj : Disjoint {x : SymmetricProductSpace D.Surface D.d | ∃ a ∈ points x, a ∈ K}
      N.discTuplesᶜ := disjoint_left.2 fun x ⟨a, ha, haK⟩ hx => hx
    ⟨a, ha, ((hKm a).1 haK).1, mem_ball_zero_iff.2 (by linarith [((hKm a).1 haK).2])⟩
  obtain ⟨θ, h0, h1, hθ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ, Fin D.d → ℂ)) (n := ⊤)
    (isOpen_and_isClosed_setOf_exists_mem.2 (isClosed_disc N.target (by norm_num)))
    N.isOpen_discTuples.isClosed_compl hdisj
  have hg := A.isInvariantI_metric
  refine ⟨scaledPath (fun _ => θ) J, isNearlySymmetricPathFor_scaledPath A.diagonal_subset hg hJ
    (θ.contMDiff.comp contMDiff_snd).contMDiffOn fun _ _ => hθ, fun s hs x hx v => ?_,
    fun s hs x hx => ?_⟩
  · by_cases h : ∃ a ∈ points x, a ∈ K
    · have h2 : θ x = 0 := h0.self_of_nhdsSet x h
      show scaleToI (θ x) (modelMap (J s x)) v = _
      rw [h2, scaleToI_zero]
      rfl
    · exact scaledPath_apply_of_eq (hI s hs x hx fun a ha h' => h ⟨a, ha, (hKm a).2 h'⟩) v
  · by_cases h : x ∈ N.discTuples
    · exact ContinuousLinearMap.ext fun v =>
        (scaledPath_apply_of_eq (hI s hs x h hx) v).trans (hI s hs x h hx v).symm
    · have h2 : θ x = 1 := h1.self_of_nhdsSet x h
      show scaleToI (θ x) (modelMap (J s x)) = _
      rw [h2]
      exact scaleToI_one (ContinuousLinearMap.ext fun v => hJ.1.1 s hs x v)
        (isUnit_scaling A.diagonal_subset hg hJ hs ⟨zero_le_one, le_rfl⟩ x).1

end FurtherProofs.FloerNaturality

end
