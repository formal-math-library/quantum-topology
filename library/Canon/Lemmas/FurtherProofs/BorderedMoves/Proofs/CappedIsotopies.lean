/-
Systems with the same circles and the same lower body are isotopic in the capped surface.
-/
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedIsotopy
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.CappedDiffeomorph
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredIsotopy

/-!
# Capped isotopies

Let the arcs of a diagram leave the puncture at the middle angles.  Of two systems with the same
circles and the same lower body the arcs are carried to one another in the capped surface by a
diffeomorphism which is the identity near the puncture and acts trivially on the fundamental group
there.  It is isotopic to the identity by maps fixing the puncture; at a disc about the puncture
the isotopy is straightened at the cost of an integral swirl, and this swirl is the turn.

Route: a circle without points has no arcs, and one of genus one is
`FloerTheory.BorderedUniqueness.hasCappedIsotopies_of_genusOne`; in higher genus the isotopy is
`StableMappingClass.smoothIsotopicThrough_singleton_of_mapOfEq_eq`.

## Main results

* `FurtherProofs.hasCappedIsotopies`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer BorderedFloer.PointedMatchedCircle FloerAnalysis
  FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Baer
  Sutured.Slides StableMappingClass

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Capped isotopies in genus at least two. -/
theorem hasCappedIsotopies_of_two_le (hk : 2 ≤ k) (H : AnalyticBorderedDiagram Z)
    (hang : ∀ q, H.angle q = -midAngle q) : HasCappedIsotopies H := by
  rintro A A' ⟨σ, hσ⟩ hL C V hV
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have := C.compactSpace
  have := connectedSpace_capped A C
  have : Nonempty H.Surface := ⟨H.puncture⟩
  obtain ⟨o⟩ := C.exists_orientation
  -- both surfaces over the plane
  obtain ⟨hψ, hψ'⟩ := Moduli.contMDiffOn_planeCoords
  have hmemC : ∀ x : C.Surface, chartAt ℂ x x ∈ Moduli.planeCoords.source := fun _ => mem_univ _
  have hmemX : ∀ x : H.Surface, chartAt ℂ x x ∈ Moduli.planeCoords.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' C.Surface hmemC
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' H.Surface hmemX
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' C.Surface hmemC
  let Φx := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' H.Surface hmemX
  let Q := Manifold.ModelChange Moduli.planeCoords C.Surface hmemC
  let X' := Manifold.ModelChange Moduli.planeCoords H.Surface hmemX
  have : T2Space Q := Φ.toHomeomorph.t2Space
  have : T2Space X' := Φx.toHomeomorph.t2Space
  obtain ⟨oQ, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  obtain ⟨hC, g, hg, hgim, hgp, hgπ⟩ := exists_capDiffeomorph (by omega) hang (e := σ.symm)
    (fun i => by rw [hσ, Equiv.apply_symm_apply]) hL C Φ
  let gQ : Q ≃ₜ Q := g.toHomeomorph
  -- the discs
  set W := {y : C.Surface | g (Φ y) = Φ y}
  have hp : H.puncture ∈ (⋃ i, range (A.2.alpha i))ᶜ := by
    have := endChart_symm_notMem_circles (A := A) A.1.2.1 le_rfl (mem_ball_self zero_lt_one)
    rwa [mul_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1] at this
  have hnear : V ∩ C.incl ⁻¹' W ∈ 𝓝 H.puncture := inter_mem hV
    ((C.contMDiffOn_incl.continuousOn.continuousAt
      (C.isClosed_circles.isOpen_compl.mem_nhds hp)).preimage_mem_nhds
        (Φ.continuous.continuousAt.eventually hg))
  obtain ⟨ρ, hρ, hρV⟩ : ∃ ρ > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) ρ,
      H.endChart.symm z ∈ V ∩ C.incl ⁻¹' W := by
    have h0 : H.endChart H.puncture ∈ H.endChart.target := H.endChart.map_source H.endChart_spec.1
    have hc : ContinuousAt H.endChart.symm 0 := by
      rw [← H.endChart_spec.2.1]; exact H.endChart.continuousAt_symm h0
    have he : H.endChart.symm 0 = H.puncture := by
      rw [← H.endChart_spec.2.1]; exact H.endChart.left_inv H.endChart_spec.1
    exact Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (he.symm ▸ hnear))
  set c := min ρ (A.1 : ℝ)
  have hc : 0 < c := lt_min hρ A.1.2.1
  have hcA : c ≤ (A.1 : ℝ) := min_le_right _ _
  have hcV : ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm ((c : ℂ) * z) ∈ V ∩ C.incl ⁻¹' W :=
    fun z hz => hρV _ (mem_scaled_ball hc (min_le_left _ _) hz)
  let y : ℂ → H.Surface := fun z => H.endChart.symm ((c : ℂ) * z)
  have hy : IsBallChart y 1 := by
    have h := (isBallChart_endChart (H := H)).affine hc.ne' (b := 0) fun z hz => by
      rw [add_zero, Complex.real_smul]
      exact mem_scaled_ball hc (hcA.trans A.1.2.2) hz
    simpa only [add_zero, Complex.real_smul] using h
  obtain ⟨sh, hsh, hshi, hsh0, hshb, hshd⟩ := exists_shrink
  let D : EuclideanSpace ℝ (Fin 2) → Q := fun z => Φ (C.incl (y (sh z)))
  let DX : EuclideanSpace ℝ (Fin 2) → X' := fun z => Φx (y (sh z))
  obtain ⟨hDs, hD, hDd, hDo⟩ : ContMDiff (𝓡 2) (𝓡 2) ∞ D ∧ Injective D ∧
      (∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) ∧ IsOpen (D '' ball 0 2) :=
    planeChart_properties Φ (isBallChart_capChart (C := C) hc hcA) hsh hshi hshb hshd
  obtain ⟨hXs, hX, hXd, hXo⟩ : ContMDiff (𝓡 2) (𝓡 2) ∞ DX ∧ Injective DX ∧
      (∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) DX z)) ∧ IsOpen (DX '' ball 0 2) :=
    planeChart_properties Φx hy hsh hshi hshb hshd
  have hD0 : D 0 = Φ (C.incl H.puncture) := by
    show Φ (capChart A C c (sh 0)) = _
    rw [hsh0, capChart_zero]
  have hgD : ∀ z, gQ (D z) = D z := fun z => (hcV _ (hshb z)).2
  -- the isotopy which keeps the puncture
  have : ConnectedSpace Q := Φ.surjective.connectedSpace Φ.continuous
  have hgG : gQ ∈ Surface.diffeoGroup oQ (∅ : Set Q) :=
    ⟨⟨⟨g.contMDiff, g.symm.contMDiff, Manifold.Orientation.preserves_of_connected
      g.isLocalDiffeomorph ((oQ.preservesAt_id _).congr_of_eventuallyEq
        (hg.mono fun _ hy => hy.symm))⟩, fun y hy => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact hy.elim⟩, image_empty _⟩
  obtain ⟨K, hKP, hKs, hK0, hK1'⟩ := (smoothIsotopicThrough_singleton_of_mapOfEq_eq
    ⟨oQ, hC.of_homeomorph Φ.toHomeomorph⟩ hk ⟨gQ, hgG⟩ hgp hgπ).symm
  have hKm : ∀ t, K t ∈ Surface.diffeoGroup oQ (∅ : Set Q) := fun t => ⟨(hKP t).1, image_empty _⟩
  have hKD : ∀ t, K t (D 0) = D 0 := fun t => by
    rw [hD0]
    exact (hKP t).2.subset (mem_image_of_mem _ rfl)
  obtain ⟨m, hm⟩ := exists_int_smoothIsotopicThrough_fixing hDs hD hDd K hKm hKs hK0 hKD (o := oQ)
    two_pos le_rfl (fun z _ => by rw [hK1', hgD])
  rw [hK1'] at hm
  obtain ⟨P, hP, hPs, hP0, hP1⟩ := hm.symm
  -- the turn
  have hsX : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X' => swirl DX p.1 p.2) :=
    contMDiff_swirl hXs hX hXd
  let SX : ℝ → X' ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X' := fun s =>
    { (swirlHomeo hXs hX hXd s).toEquiv with
      contMDiff_toFun := hsX.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsX.comp (contMDiff_const.prodMk contMDiff_id) }
  let τt : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface := fun s =>
    (Φx.trans (SX s)).trans Φx.symm
  have hτ : ∀ s x, τt s x = Φx.symm (swirl DX s (Φx x)) := fun _ _ => rfl
  set N := Φ ⁻¹' (D '' ball 0 2) with hN
  refine ⟨τt m, ⟨?_, ?_, fun x hx => ?_⟩, N,
    (hDo.preimage Φ.continuous).mem_nhds ⟨0, mem_ball_self two_pos, hD0⟩, ?_⟩
  · refine FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy τt ?_ (fun x => ?_) _
    · have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ).prod (𝓡 2)) ∞
          (fun p : ℝ × H.Surface => ((p.1, Φx p.2) : ℝ × X')) :=
        contMDiff_fst.prodMk (Φx.contMDiff.comp contMDiff_snd)
      exact Φx.symm.contMDiff.comp
        (ContMDiff.comp (g := fun p : ℝ × X' => swirl DX p.1 p.2) hsX h)
    · rw [hτ, swirl_zero hX, Φx.symm_apply_apply]
  · refine mem_of_superset ((hXo.preimage Φx.continuous).mem_nhds
      ⟨0, mem_ball_self two_pos, ?_⟩) ?_
    · show Φx (y (sh 0)) = Φx H.puncture
      rw [hsh0, show y 0 = H.puncture from by
        show H.endChart.symm _ = _
        rw [mul_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]]
    · rintro x ⟨z, hz, hzx⟩
      show τt m x = x
      rw [hτ, ← hzx, swirl_apply hX,
        planeSwirl_intCast_of_le_two m (by simpa using (mem_ball_zero_iff.1 hz).le), hzx,
        Φx.symm_apply_apply]
  · rw [hτ, swirl_of_notMem hX, Φx.symm_apply_apply]
    rintro ⟨z, -, hz⟩
    exact hx (Φx.injective hz ▸ (hcV _ (hshb z)).1)
  -- the turn read in the capped surface
  have hcomm : ∀ x ∉ ⋃ i, range (A.2.alpha i),
      Φ (C.incl (τt m x)) = swirl D m (Φ (C.incl x)) := by
    intro x hx
    by_cases hr : Φx x ∈ range DX
    · obtain ⟨z, hz⟩ := hr
      obtain rfl : y (sh z) = x := Φx.injective hz
      rw [hτ, show Φx (y (sh z)) = DX z from rfl, swirl_apply hX,
        show Φ (C.incl (y (sh z))) = D z from rfl, swirl_apply hD]
      show Φ (C.incl (Φx.symm (Φx (y (sh _))))) = _
      rw [Φx.symm_apply_apply]
    · rw [hτ, swirl_of_notMem hX _ fun h => hr (image_subset_range _ _ h), Φx.symm_apply_apply,
        swirl_of_notMem hD _ ?_]
      rintro ⟨z, -, hz⟩
      exact hr ⟨z, congrArg Φx (C.injOn_incl
        (endChart_symm_notMem_circles hc hcA (hshb z)) hx (Φ.injective hz))⟩
  -- the isotopy
  let S : Q ≃ₜ Q := swirlHomeo hDs hD hDd m
  have hSG : S ∈ Surface.diffeoGroup oQ (∅ : Set Q) ⊓ Homeomorph.fixing (D '' ball 0 2) :=
    hP0.subst (motive := fun f => f ∈ Surface.diffeoGroup oQ (∅ : Set Q) ⊓
      Homeomorph.fixing (D '' ball 0 2)) (hP 0)
  let Pd : ℝ → Q ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q := fun t =>
    { (P t * S⁻¹).toEquiv with
      contMDiff_toFun := (hP t).1.1.1.1.comp hSG.1.1.1.2.1
      contMDiff_invFun := hSG.1.1.1.1.comp (hP t).1.1.1.2.1 }
  have hPd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Q => Pd p.1 p.2 :=
    hPs.comp (contMDiff_fst.prodMk (hSG.1.1.1.2.1.comp contMDiff_snd))
  have hPd' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Q => (Pd p.1).symm p.2 :=
    fun p => Manifold.contMDiffAt_symm_family hPd BoundarylessManifold.isInteriorPoint
  have hfixS : ∀ z ∈ D '' ball (0 : EuclideanSpace ℝ (Fin 2)) 2, S⁻¹ z = z := fun z hz =>
    S.symm_apply_eq.2 (hSG.2 z hz).symm
  have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × C.Surface => ((p.1, Φ p.2) : ℝ × Q)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  refine ⟨{
      map := fun t => (Φ.trans (Pd t)).trans Φ.symm
      contMDiff_map := Φ.symm.contMDiff.comp
        (ContMDiff.comp (g := fun p : ℝ × Q => Pd p.1 p.2) hPd hΦ)
      contMDiff_symm := Φ.symm.contMDiff.comp
        (ContMDiff.comp (g := fun p : ℝ × Q => (Pd p.1).symm p.2) hPd' hΦ)
      map_zero := fun z => by
        show Φ.symm (P 0 (S⁻¹ (Φ z))) = z
        rw [hP0, show S (S⁻¹ (Φ z)) = Φ z from S.apply_symm_apply _, Φ.symm_apply_apply]
      map_eq_self := fun t z hz => by
        show Φ.symm (P t (S⁻¹ (Φ z))) = z
        rw [hfixS (Φ z) hz, (hP t).2 (Φ z) hz, Φ.symm_apply_apply] }, fun i => ?_⟩
  show (fun z => Φ.symm (P 1 (S⁻¹ (Φ z)))) '' _ = _
  have himg : C.incl '' range (A'.2.arc i) =
      Φ.symm '' (g '' (Φ '' (C.incl '' range (A.2.arc i)))) := by
    rw [hgim, image_image]
    simp only [Φ.symm_apply_apply, image_id']
  rw [himg, image_image, image_image, image_image, image_image, image_image]
  refine image_congr fun x hx => ?_
  obtain ⟨s, rfl⟩ := hx
  rw [hP1, hcomm _ (A.arc_notMem_circles i s)]
  show Φ.symm (g (S.symm (S (Φ (C.incl (A.2.arc i s)))))) = _
  rw [S.symm_apply_apply]

/-- **Capped isotopies.**  Systems with the same circles and the same lower body are joined in the
capped surface by a turn and an isotopy. -/
theorem hasCappedIsotopies (H : AnalyticBorderedDiagram Z) (hang : ∀ q, H.angle q = -midAngle q) :
    HasCappedIsotopies H := by
  match k, Z, H, hang with
  | 0, _, H, _ =>
    refine fun A A' _ _ C V _ => ⟨.refl _ _ _, ⟨fun x _ => ?_, .of_forall fun _ => rfl,
      fun _ _ => rfl⟩, univ, univ_mem, .refl, fun i => i.elim0⟩
    have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : H.Surface → H.Surface) x : ℂ →L[ℝ] ℂ) = .id ℝ ℂ :=
      mfderiv_id
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : H.Surface → H.Surface) x : ℂ →L[ℝ] ℂ).det
    rw [h]
    exact one_pos.trans_eq (LinearMap.det_id (M := ℂ) (A := ℝ)).symm
  | 1, _, H, _ => exact hasCappedIsotopies_of_genusOne H
  | k + 2, _, H, hang => exact hasCappedIsotopies_of_two_le (by omega) H hang

end FurtherProofs

end
