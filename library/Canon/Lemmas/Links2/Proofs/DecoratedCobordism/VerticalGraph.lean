import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Published2.GraphEnds.Vertical

/-!
# The vertical graph in the cylinder over a decorated surface

The proofs put one framed arc over each marked point of a decorated surface into its product with
the interval.  The official vertical graph is a figure: the points of the ribbons, with their
directions, framings and colours.  It is the figure of the arcs of the proofs.

## Main results

* `Published2.Links.DecoratedCobordism.verticalGraph_eq`
-/

open SharedLemmasB.DecoratedSurface BordismB CGP Set
open Canon (CouponColour EmbeddedRibbonGraph UnrolledWeightModule collarModel segmentHeight)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- The figure of the strands of a ribbon graph in `Y` after a map `K` from `Y` to a 3-manifold
`X`: the points inside the strands with their colours, the images of the vectors in the direction
of the strand, and the images of the framing vectors, up to positive factors and multiples of the
direction. -/
def strandFigure {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [TopologicalSpace Y]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
    [IsManifold (collarModel 2) ∞ Y] (K : Y → X)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) Y) : ManifoldFigure r X :=
  ({z | ∃ e, ∃ t ∈ interior (G.domain e), ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨K (G.curve e t),
      a • mfderiv (collarModel 2) (𝓡∂ (2 + 1)) K (G.curve e t) (G.velocity e t),
      b • mfderiv (collarModel 2) (𝓡∂ (2 + 1)) K (G.curve e t) (G.band e t).2 +
        c • mfderiv (collarModel 2) (𝓡∂ (2 + 1)) K (G.curve e t) (G.velocity e t),
      Bridge.ofOtherObj (G.strandColour e)⟩}, ∅)

variable (T : Canon.DecoratedSurface r)

/-- The product with the interval in the proofs, onto the official cylinder. -/
def tubeDiffeomorph : T.Tube ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯
    (BordismB.cylinder (ofOther T).surface).carrier :=
  (cylinderDiffeomorphSwap (ofOther T).surface).symm

variable {T} in
/-- The heights inside a vertical arc are those strictly between `0` and `1`. -/
theorem height_mem_Ioo (i : Fin T.numPoints) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (if T.sign i then 1 - t else t) ∈ Ioo (0 : ℝ) 1 := by
  split_ifs
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact ht

variable {T} in
/-- The image of the direction of a vertical arc. -/
theorem mfderiv_velocity (i : Fin T.numPoints) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (mfderiv (collarModel 2) (𝓡∂ (2 + 1)) (tubeDiffeomorph T)
      (T.verticalGraph.curve (Sum.inr i) t) (T.verticalGraph.velocity (Sum.inr i) t) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      (if !T.sign i then (1 : ℝ) else -1) • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => tubeDiffeomorph T ((T.point i).proj, projIcc 0 1 zero_le_one s))
        (if T.sign i then 1 - t else t) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hn : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  let σ : ℝ → ℝ := fun s => if T.sign i then 1 - s else s
  have hσ : σ t ∈ Ioo (0 : ℝ) 1 := height_mem_Ioo i ht
  have hK : MDifferentiable (collarModel 2) (𝓡∂ (2 + 1)) (tubeDiffeomorph T) :=
    (tubeDiffeomorph T).mdifferentiable (by simp)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (collarModel 2) (T.verticalGraph.curve (Sum.inr i)) t :=
    mdifferentiableAt_const.prodMk
      (((Canon.DecoratedSurface.contMDiffOn_segmentHeight (T.sign i)).contMDiffAt
        hn).mdifferentiableAt (by simp))
  let f : ℝ → (BordismB.cylinder (ofOther T).surface).carrier :=
    fun s => tubeDiffeomorph T ((T.point i).proj, projIcc 0 1 zero_le_one s)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) f (σ t) :=
    (hK _).comp _ (mdifferentiableAt_const.prodMk
      ((contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds hσ.1 hσ.2)).mdifferentiableAt one_ne_zero))
  have hσd : HasDerivAt σ (if !T.sign i then (1 : ℝ) else -1) t := by
    show HasDerivAt (fun s => if T.sign i then 1 - s else s) _ t
    cases T.sign i
    · exact hasDerivAt_id t
    · exact (hasDerivAt_id t).const_sub 1
  have hv : T.verticalGraph.velocity (Sum.inr i) t =
      mfderiv 𝓘(ℝ, ℝ) (collarModel 2) (T.verticalGraph.curve (Sum.inr i)) t (1 : ℝ) :=
    DFunLike.congr_fun (mfderivWithin_of_mem_nhds hn) (1 : ℝ)
  have h₁ := mfderiv_comp_apply t (hK (T.verticalGraph.curve (Sum.inr i) t)) hγ (1 : ℝ)
  have h₂ := mfderiv_comp_apply t hf hσd.differentiableAt.mdifferentiableAt (1 : ℝ)
  have h₃ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ t (1 : ℝ) = (if !T.sign i then (1 : ℝ) else -1) := by
    rw [mfderiv_eq_fderiv]
    exact hσd.hasFDerivAt.fderiv ▸ one_smul ℝ _
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) f (σ t)
  have h₄ : L (if !T.sign i then (1 : ℝ) else -1) = (if !T.sign i then (1 : ℝ) else -1) • L 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  exact (congrArg _ hv).trans (h₁.symm.trans (h₂.trans ((congrArg L h₃).trans h₄)))

/-- The image of the framing of a vertical arc. -/
theorem mfderiv_band (i : Fin T.numPoints) (t : ℝ) :
    (mfderiv (collarModel 2) (𝓡∂ (2 + 1)) (tubeDiffeomorph T)
      (T.verticalGraph.curve (Sum.inr i) t) (T.verticalGraph.band (Sum.inr i) t).2 :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => tubeDiffeomorph T (x, segmentHeight (T.sign i) t))
        (T.point i).proj (-(markOf T i).vec) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hK : MDifferentiable (collarModel 2) (𝓡∂ (2 + 1)) (tubeDiffeomorph T) :=
    (tubeDiffeomorph T).mdifferentiable (by simp)
  have h₁ := mfderiv_comp_apply (I := 𝓡 2) (f := fun x : T.surface.carrier =>
    (x, segmentHeight (T.sign i) t)) (T.point i).proj (hK _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (-(markOf T i).vec)
  have h₂ : T.strandVector i = -((markOf T i).vec : EuclideanSpace ℝ (Fin 2)) := by
    show ((if T.sign i then (1 : ℝ) else -1) • (T.point i).2 : EuclideanSpace ℝ (Fin 2)) =
      -((if T.sign i then -(T.point i).2 else (T.point i).2) : EuclideanSpace ℝ (Fin 2))
    cases T.sign i
    · exact neg_one_smul ℝ _
    · exact (one_smul ℝ _).trans (neg_neg _).symm
  refine Eq.trans (congrArg _ ?_) h₁.symm
  rw [mfderiv_prod_left]
  exact (T.strandBand_vector i t).trans (congrArg (·, 0) h₂)

/-- **The vertical graph.** The official vertical graph of a decorated surface is the figure of the
vertical arcs that the proofs put over the marked points. -/
theorem verticalGraph_eq : GraphEnds.verticalGraph (ofOther T) =
    strandFigure (tubeDiffeomorph T) T.verticalGraph := by
  have hint : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  have hsq : ∀ i : Fin T.numPoints, (if !T.sign i then (1 : ℝ) else -1) *
      (if !T.sign i then (1 : ℝ) else -1) = 1 := fun i => by
    cases T.sign i <;> simp
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨_, ⟨i, rfl⟩, h, hh, a, ha, b, hb, c, rfl⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, (if T.sign i then 1 - t else t) = h :=
      ⟨if T.sign i then 1 - h else h, height_mem_Ioo i hh, by split_ifs <;> simp⟩
    refine ⟨Sum.inr i, t, hint.ge ht, a, ha, b, hb,
      c * (if !T.sign i then (1 : ℝ) else -1), ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · exact (mul_smul _ _ _).trans (congrArg (a • ·) (mfderiv_velocity i ht).symm)
    · refine congrArg₂ (· + ·) (congrArg (b • ·) (mfderiv_band T i t).symm) (Eq.symm ?_)
      refine (congrArg (_ • ·) (mfderiv_velocity i ht)).trans ((smul_smul _ _ _).trans ?_)
      rw [mul_assoc, hsq, mul_one]
      rfl
  · rintro ⟨e | i, t, ht, a, ha, b, hb, c, rfl⟩
    · exact e.elim0
    have ht : t ∈ Ioo (0 : ℝ) 1 := hint.le ht
    refine ⟨markOf T i, ⟨i, rfl⟩, _, height_mem_Ioo i ht, a, ha, b, hb,
      c * (if !T.sign i then (1 : ℝ) else -1), ?_⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · exact (congrArg (a • ·) (mfderiv_velocity i ht)).trans (mul_smul _ _ _).symm
    · exact congrArg₂ (· + ·) (congrArg (b • ·) (mfderiv_band T i t))
        ((congrArg (c • ·) (mfderiv_velocity i ht)).trans (smul_smul _ _ _))

end Published2.Links.DecoratedCobordism

end
