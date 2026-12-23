/-
The unit ball: the two models of the proofs and the official notion.
-/
import Canon.Bridge.Proofs.CGP.State.UnitBallTranslation
import Canon.Lemmas.CGP.UnitBall.Cobordism
import Canon.Lemmas.CGP.UnitBall.Unique

/-!
# The unit ball

The official `CGP.DecoratedCobordism.IsUnitBall` recognises a decorated cobordism from the empty
surface to the sphere `Ŝ_0` as the unit ball by a map of its manifold to space. The proofs have two
models of it.

* `CGP.UnitBall.Model.cobordism` is built over a ball in space. A decorated cobordism is a unit ball
  exactly when it is diffeomorphic to this model with the weight `0`.
* `Canon.BallArc.cobordism` is a decorated cobordism of the proofs' own kind, with an arc orthogonal
  to the sphere. The translation of decorated cobordisms to the proofs' own kind carries every unit
  ball to its mirror image, the two kinds having mirror images of each other as spheres `Ŝ_0`.

## Main results

* `Published2.Links.UnitBall.isUnitBall_iff_isDiffeomorphic`
* `Published2.Links.UnitBall.isDiffeomorphic_ballArc`
-/

noncomputable section

open scoped Manifold ContDiff
open Set CGP

namespace Published2.Links.UnitBall

variable {r : ℕ} [NeZero r]

/-- A decorated cobordism diffeomorphic to a unit ball is a unit ball. -/
theorem isUnitBall_of_isDiffeomorphic
    {M M' : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    (hd : M'.IsDiffeomorphic M) (h : M.IsUnitBall) : M'.IsUnitBall := by
  obtain ⟨ψ, ⟨hψ, -, δ, hδ, hψc⟩, hfig, -, hw⟩ := hd
  obtain ⟨ι, ⟨hs, hi, hr, ho⟩, ⟨ε, hε, hc⟩, hf, h0⟩ := h
  have hψd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ := ψ.mdifferentiable (by simp)
  have hιd : MDifferentiable (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι := hs.mdifferentiable (by simp)
  refine ⟨ι ∘ ψ, ⟨hs.comp ψ.contMDiff, hi.comp ψ.injective, ?_,
    fun x => (ho (ψ x)).comp (hψ x) (hιd _) (hψd x)⟩, ⟨min ε δ, lt_min hε hδ, fun u hu x => ?_⟩,
    ?_, hw.trans h0⟩
  · exact (ψ.surjective.range_comp ι).trans hr
  · exact (congrArg ι (hψc (u, x) (hu.trans_le (min_le_right _ _)))).trans
      (hc u (hu.trans_le (min_le_left _ _)) x)
  · have hC : M.graph.figure.2 = ∅ := image_eq_empty.1 (congrArg Prod.snd hf)
    have hC' : M'.graph.figure.2 = ∅ := eq_empty_of_forall_notMem fun w hw' => by
      obtain ⟨w', hw', -⟩ := hfig.2.1 _ (mem_image_of_mem _ hw')
      exact (hC ▸ hw' : w' ∈ (∅ : Set _))
    rw [← hf]
    refine Prod.ext ?_ ((congrArg _ hC').trans ((image_empty _).trans
      ((congrArg _ hC).trans (image_empty _)).symm))
    refine Eq.trans ?_ (congrArg (image _) hfig.1)
    refine Eq.trans (image_congr fun z _ => ?_) (image_image _ _ _).symm
    rw [mfderiv_comp z.1 (hιd _) (hψd _)]
    rfl

/-- **The model over a ball in space.** A decorated cobordism from the empty surface to `Ŝ_0` is a
unit ball if and only if it is diffeomorphic to the model of the proofs with the weight `0`, over
any ball in space. -/
theorem isUnitBall_iff_isDiffeomorphic (B : CGP.UnitBall.Model)
    (M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)) :
    M.IsUnitBall ↔ M.IsDiffeomorphic (B.cobordism r 0) := by
  have hB : (B.cobordism r 0).IsUnitBall :=
    ⟨B.ι, B.isSpaceModel, ⟨1 / 8, by norm_num, fun u hu x => (B.ι_outCollar u hu x).trans (by
      rw [spherePoint, zero_add])⟩, B.image_figure_graph, rfl⟩
  exact ⟨fun h => h.isDiffeomorphic hB, fun h => isUnitBall_of_isDiffeomorphic h hB⟩

/-- **The ball with the orthogonal arc.** For `r ≥ 2` the translation to the decorated cobordisms of
the proofs carries every unit ball to the ball with the orthogonal arc, up to a diffeomorphism: the
translated ball, between the surfaces relabelled by `CGP.sphereImage`, is the mirror image of
`Canon.BallArc.cobordism r`, with the colours renamed by `CGP.sigmaRecolouring`, which keeps the
colour `V_0` of the arc. -/
theorem isDiffeomorphic_ballArc [r.AtLeastTwo]
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (hM : M.IsUnitBall) :
    ((M.toOther.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
        (sphereImage r 0)).IsDiffeomorphic
      ((Canon.BallArc.cobordism r).reflect.recolour (sigmaRecolouring r)).changeEmptyIn :=
  CGP.UnitBall.isDiffeomorphic_relabel_ballArc hM M.isReading_toOther (sigmaRecolouring r)
    (sigmaRecolouring_colour_highestWeightModule 0)

end Published2.Links.UnitBall
