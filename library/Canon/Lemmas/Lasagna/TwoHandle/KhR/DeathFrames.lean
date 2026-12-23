/-
The death of the round circle as a one-step movie with its frames.
-/
import Canon.Lasagna.Cable
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.Cobordism.StillFrame
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.TwoHandle.KhR.IslandDeath
import Canon.Lemmas.Lasagna.TwoHandle.KhR.RoundRecord

/-!
# The death of the round circle

The record of a circle in an island is shown by the round unknot of the plane, the empty record by
the link without components, and the step that removes the circle is realised by the cap of
`Knot.capCobordism` seen backwards in time.  The vertically framed mirror image of the round
unknot is `Lasagna.roundUnknot`.

## Main results

* `Lasagna.DeathMovie.exists_frames`: frames, plane records and the presentation.
* `Lasagna.DeathMovie.isVerticalMirror_roundUnknot`.
-/

open BarNatan Knot
open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.DeathMovie

/-- A cobordism is isotopic to itself with product cobordisms stacked before and after it. -/
theorem isotopicB_cylinders {m n : ℕ} {A : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (E : LinkCobordism A B) :
    E.IsotopicB (((LinkCobordism.cylinder A).stack E).stack (LinkCobordism.cylinder B)) := by
  obtain ⟨ψ, hψ, h0, hfix, him, hch⟩ := LinkCobordism.isotopic_cylinder_stack E
  obtain ⟨χ, hχ, h0', hfix', him', hch'⟩ :=
    LinkCobordism.isotopic_stack_cylinder ((LinkCobordism.cylinder A).stack E)
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [h0, h0']
  · show χ u (ψ u p) = p
    rw [hfix u p hp, hfix' u p hp]
  · show (fun p => χ 1 (ψ 1 p)) '' E.carrier = _
    rw [← him', ← him, Set.image_image]

/-- Frames of the two records of the death with the round unknot and the empty link, which show
the two records and present the cap seen backwards. -/
theorem exists_frames :
    ∃ (F : Frame circleRecord.toCode) (G : Frame emptyRecord.toCode)
      (S : LinkCobordism F.link G.link),
      circleRecord.IsPlaneRecord F ∧ emptyRecord.IsPlaneRecord G ∧
      F.n = 1 ∧ HEq F.link Knot.unknot ∧ G.n = 0 ∧
      S.surface = timeFlip '' capCobordism.surface ∧
      deathMovie.toKnot.Represents F [] G S := by
  let X : OrientedTangleDiagram [] := emptyRecord
  let Y : OrientedTangleDiagram [] := circleRecord
  obtain ⟨hYn, hYl, hXn, hXl⟩ : Y.numCrossings = 0 ∧ Y.arcs.loops = 1 ∧ X.numCrossings = 0 ∧
      X.arcs.loops = 0 := counts_records
  obtain ⟨hXr, hYr, hs⟩ : X.regions = 1 ∧ Y.regions = 2 ∧
      ∀ l, Y.sides l = s(Y.base none, Y.left l) ∧ Y.left l ≠ Y.base none := regions_records
  obtain ⟨c₀, p₀, m₀⟩ := Diagram.PD.presents_of_numCrossings_eq_zero X.toCode.1 X.toCode.2
    (Diagram.PlaneExample.splitCircles 0) hXn hXl (Diagram.PlaneExample.crossings_splitCircles 0)
  obtain ⟨c₁, p₁, m₁⟩ := Diagram.PD.presents_of_numCrossings_eq_zero Y.toCode.1 Y.toCode.2
    Diagram.Example.roundPlane hYn hYl Diagram.Example.roundPlane_crossings
  let G : Frame X.toCode := ⟨0, Knot.unlink 0, _,
    Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, c₀, p₀, m₀,
    (finCongr m₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let F : Frame Y.toCode := ⟨1, Knot.unknot, _, Diagram.Example.roundPlane_isProjectionOf_unknot,
    c₁, p₁, m₁, (finCongr m₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have hX : X.IsRelabelling (X.ofFrame G) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
    have hreg : (X.ofFrame G).regions = X.regions := by
      have h := (X.ofFrame G).isRegions.2.2.2.2
      have h' := X.isRegions.2.2.2.2
      change X.arcs.numFaces + X.arcs.loops + 1 = X.arcs.numPieces + (X.ofFrame G).regions at h
      omega
    refine ⟨fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hXn y.1).elim0),
      fun c => (Fin.cast hXn c).elim0,
      fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hXn y.1).elim0), finCongr hreg.symm,
      fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hXn y.1).elim0),
      Fin.ext (by omega), fun l => (Fin.cast hXl l).elim0, fun l => (Fin.cast hXl l).elim0⟩
  have hY := isRelabelling_round (X := Y) F (fun _ _ => rfl) hYn hYl hYr hs
  let σ := deathStep
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖Diagram.vertProj x - 0‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    simp [Diagram.vertProj, Fin.sum_univ_two]
  have hball : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ 2 →
      x ∈ vertCylinder (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := fun x h => by
    show Diagram.vertProj x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    rw [mem_closedBall_iff_norm]
    by_contra hcon
    nlinarith [hnorm x, norm_nonneg (Diagram.vertProj x - 0), not_le.1 hcon]
  have hr : σ.toKnot.IsRealizedBy F G capCobordism.reverse := by
    show IsDeathStep F G capCobordism.reverse σ.toKnot
    refine ⟨0, 2, 0, 1 / 2, fun t => capProfile (1 - t), two_pos, by norm_num, by norm_num,
      fun t ht x hx => ?_, fun t _ x _ => ?_, fun t ht => ⟨fun h => ⟨capProfile_pos (by linarith), ?_⟩,
        fun h => capProfile_neg (by linarith)⟩,
      fun d => (Fin.cast hYn d.1).elim0, fun _ j' => (Fin.cast hXl j').elim0,
      fun _ d' => (Fin.cast hXn d'.1).elim0, fun d => (Fin.cast hYn d.1).elim0⟩
    · rw [LinkCobordism.mem_reverse_carrier]
      constructor
      · intro h
        refine (hx (hball x ?_)).elim
        rw [(h : x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)).2]
        exact capProfile_le_two (by linarith [ht.1])
      · intro h
        refine (hx (hball x ?_)).elim
        rw [(mem_carrier_unknot_iff.1 h).1]
        norm_num
    · rw [LinkCobordism.mem_reverse_carrier]
      show (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ↔ _
      rw [hnorm]
    · show capProfile (1 - t) < 2 ^ 2
      linarith [capProfile_le_two (show 1 - t ≤ 1 by linarith [ht.1])]
  refine ⟨F, G, capCobordism.reverse, (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hY,
    (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hX, rfl, HEq.rfl, rfl,
    LinkCobordism.reverse_surface _, ?_⟩
  exact (Knot.Movie.represents_single _ _ _ _ _).2 ⟨rfl, F, G, LinkCobordism.cylinder F.link,
    capCobordism.reverse, LinkCobordism.cylinder G.link,
    isPlanarIsotopy_cylinder_of_numCrossings_eq_zero hYn F, hr,
    isPlanarIsotopy_cylinder_of_numCrossings_eq_zero hXn G,
    isotopicB_cylinders capCobordism.reverse⟩

/-- In `ℝ⁴` the inverse stereographic projection sends the vertical vector at a point of the unit
circle of the horizontal plane to the third coordinate vector. -/
theorem fderiv_coe_stereoInv_single (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (h2 : x 2 = 0) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = FlatDisc.normalVector := by
  have hd := contDiff_coe_stereoInv.differentiable (by simp) x
  have hp : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  have hv : HasDerivAt (fun s : ℝ => (s ^ 2 + 2)⁻¹ •
      ((!₂[2 * x 0, 2 * x 1, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
        (2 * s) • FlatDisc.normalVector + s ^ 2 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
      FlatDisc.normalVector 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s ^ 2 + 2)⁻¹) 0 0 := by
      have h : HasDerivAt (fun s : ℝ => s ^ 2 + 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (2 : ℝ)
      exact (h.fun_inv (by norm_num)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ =>
        (!₂[2 * x 0, 2 * x 1, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
          (2 * s) • FlatDisc.normalVector + s ^ 2 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
        ((2 : ℝ) • FlatDisc.normalVector) 0 := by
      have a := (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const FlatDisc.normalVector).const_add
        (!₂[2 * x 0, 2 * x 1, 0, 0] : EuclideanSpace ℝ (Fin 4))
      have b := (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
      exact (a.add b).congr_deriv (by simp)
    refine (h1.fun_smul h2).congr_deriv ?_
    simp [smul_smul]
  refine hc.unique ?_
  refine hv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have hn : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have := norm_sq_eq_sum_three x
    rw [hx, h2] at this
    linarith
  have hz : ‖x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 + s ^ 2 := by
    rw [norm_sq_eq_sum_three]
    simp [h2, hn]
  simp only [Function.comp_apply]
  rw [stereoInv_coe, hz, show (1 : ℝ) + s ^ 2 + 1 = s ^ 2 + 2 by ring]
  refine congrArg _ ?_
  rw [stereoVec, hz]
  ext i
  fin_cases i <;> simp [FlatDisc.normalVector, h2]

/-- A tangent vector of the sphere is determined by its image in the surrounding space. -/
theorem tangentMap_coe_injective :
    Function.Injective (tangentMap (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rintro ⟨p, v⟩ ⟨q, w⟩ h
  obtain rfl : p = q := Subtype.ext (congrArg Bundle.TotalSpace.proj h)
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere (n := 3) p
    (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp h).2)))

/-- The differential of the inverse stereographic projection, read in the surrounding space. -/
theorem tangentMap_coe_stereoInv (x v : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (tangentMap (𝓡 3) (𝓡 3) stereoInv
          (⟨x, v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) =
      ⟨(stereoInv x : EuclideanSpace ℝ (Fin 4)),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
          x v⟩ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← tangentMap_comp_at _ (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
    (contMDiff_stereoInv.mdifferentiableAt (by simp))]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 4) _ x v = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The vertically framed mirror image of the round unknot of the plane is the round unknot of the
sphere. -/
theorem isVerticalMirror_roundUnknot : IsVerticalMirror roundUnknot Knot.unknot := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hm : ∀ t, Knot.unknot.mirror 0 t = unknotCurve t := fun t => by
    show mirrorMap (unknotCurve t) = unknotCurve t
    rw [mirrorMap_apply]
    ext i
    fin_cases i <;> simp [unknotCurve]
  have hn : ∀ t, ‖unknotCurve t‖ = 1 := fun t => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, unknotCurve]
  have hg : ∀ t, SphereTube.greatCircle 0 t = stereoInv (unknotCurve t) := fun t =>
    Subtype.ext <| by
      rw [FlatDisc.coe_greatCircle_eq_plane, stereoInv_coe, hn, FlatDisc.plane_apply]
      ext i
      fin_cases i <;> simp only [stereoVec, hn] <;> simp [unknotCurve] <;> norm_num <;> ring
  have hc : (SphereTube.greatCircle 0 : ℝ → _) = Knot.unknot.mirror.toSphere 0 := funext fun t => by
    rw [hg, Link.toSphere_apply, hm]
  have hf : ∀ t, (SphereTube.tube 0).coreField 1 0 t = tangentMap (𝓡 3) (𝓡 3) stereoInv
      ⟨Knot.unknot.mirror 0 t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := fun t => by
    refine tangentMap_coe_injective
      (((FlatDisc.tangentMap_coe_coreField t).trans ?_).trans (tangentMap_coe_stereoInv _ _).symm)
    rw [hm, fderiv_coe_stereoInv_single _ (hn t) (by simp [unknotCurve]), ← hg,
      FlatDisc.coe_greatCircle_eq_plane]
  constructor
  · ext v
    simp only [roundUnknot, Set.mem_ofPred_eq, Fin.exists_fin_one]
    have key : ∀ t, (⟨SphereTube.greatCircle 0 t,
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (SphereTube.greatCircle 0) t (1 : ℝ)⟩ :
          TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        ⟨Knot.unknot.mirror.toSphere 0 t,
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.mirror.toSphere 0) t (1 : ℝ)⟩ := fun t => by
      rw [hc]
    refine exists_congr fun t => exists_congr fun a => and_congr_right fun _ => ?_
    have := congrArg (fun w : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      (⟨w.proj, a • w.2⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (key t)
    exact ⟨fun h => h.trans this, fun h => h.trans this.symm⟩
  · show Set.range _ = _
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq, Fin.exists_fin_one, hf, eq_comm]

end Lasagna.DeathMovie

end
