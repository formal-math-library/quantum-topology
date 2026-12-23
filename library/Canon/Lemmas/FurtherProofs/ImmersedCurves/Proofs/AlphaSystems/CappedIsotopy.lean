/-
Systems of genus one with the same circles and lower body are isotopic in the capped torus.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.GenusOne
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.AlphaSystems.LiftedLoops
import Canon.Lemmas.StableMappingClass.Bridge.DiscStraightening

/-!
# Capped isotopies in genus one

Over a circle of genus one the capped surface is a torus, and a diffeomorphism homotopic to the
identity carries the loops of the arcs of the one system to those of the other.  Such a
diffeomorphism is isotopic to the identity, by translations through maps fixing the puncture; at
a disc about the puncture the isotopy is straightened at the cost of an integral swirl, and this
swirl is the turn.

Route: Baer's theorem on the torus, `Canon.isSmoothlyIsotopicToId_of_homotopic_torus`, and the
straightening at a disc, `StableMappingClass.exists_int_smoothIsotopicThrough_fixing`.

These are lemmas of
`Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedIsotopy`, over fewer
files.

## Main results

* `FloerTheory.BorderedUniqueness.hasCappedIsotopies_of_genusOne`: the capped isotopies.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides
  HeegaardFloer
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Baer

/-- The plane shrunk into the unit disc. -/
theorem exists_shrink :
    ∃ sh : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ∞ sh ∧ Injective sh ∧ sh 0 = 0 ∧
      (∀ z, sh z ∈ ball (0 : ℂ) 1) ∧ ∀ z, Injective (fderiv ℝ sh z) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let S : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hS : ∀ w, S w ∈ ball (0 : ℂ) 1 := fun w => S.map_source (mem_univ w)
  have hinv : ∀ w, S.symm (S w) = w := fun w => S.left_inv (mem_univ w)
  refine ⟨fun z => S (L z), OpenPartialHomeomorph.contDiff_univUnitBall.comp L.contDiff,
    fun a b h => L.injective (by rw [← hinv (L a), ← hinv (L b), show S (L a) = S (L b) from h]),
    ?_, fun z => hS _, fun z => ?_⟩
  · show S (L 0) = 0
    rw [map_zero]
    exact OpenPartialHomeomorph.univUnitBall_apply_zero
  · have hd : DifferentiableAt ℝ (fun z => S (L z)) z :=
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).comp L.contDiff).differentiable
        (by simp) z
    have hd' : DifferentiableAt ℝ (fun y => L.symm (S.symm y)) (S (L z)) :=
      L.symm.differentiableAt.comp _ (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
        (n := 1)).contDiffAt (isOpen_ball.mem_nhds (hS _))).differentiableAt (by simp))
    have h := fderiv_comp z hd' hd
    rw [show (fun y => L.symm (S.symm y)) ∘ (fun z => S (L z)) = id from
      funext fun w => by simp [hinv], fderiv_id] at h
    intro v w hvw
    have hv := DFunLike.congr_fun h v
    have hw := DFunLike.congr_fun h w
    simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq]
      at hv hw
    rw [hv, hw, hvw]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']
  [IsManifold (𝓡 2) ∞ M']

/-- A ball chart read through a diffeomorphism in the shrunk plane. -/
theorem planeChart_properties (Φ : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M') {χ : ℂ → M} (hχ : IsBallChart χ 1)
    {sh : EuclideanSpace ℝ (Fin 2) → ℂ} (hs : ContDiff ℝ ∞ sh) (hsi : Injective sh)
    (hsb : ∀ z, sh z ∈ ball (0 : ℂ) 1) (hsd : ∀ z, Injective (fderiv ℝ sh z)) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (fun z => Φ (χ (sh z))) ∧ Injective (fun z => Φ (χ (sh z))) ∧
      (∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) (fun z => Φ (χ (sh z))) z)) ∧
      IsOpen ((fun z => Φ (χ (sh z))) '' ball 0 2) := by
  obtain ⟨h1, h2, h3⟩ := hχ
  have hχs : ∀ z, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (χ ∘ sh) z := fun z =>
    (h1.contMDiffAt (isOpen_ball.mem_nhds (hsb z))).comp z hs.contMDiff.contMDiffAt
  have hD : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun z => Φ (χ (sh z))) := Φ.contMDiff.comp hχs
  have hbij : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) (fun z => Φ (χ (sh z))) z) := by
    intro z
    have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) (⇑Φ ∘ (χ ∘ sh)) z) := by
      rw [mfderiv_comp z (Φ.mdifferentiable (by simp) _)
          ((hχs z).mdifferentiableAt (by simp)),
        mfderiv_comp z ((h1.contMDiffAt (isOpen_ball.mem_nhds (hsb z))).mdifferentiableAt
          (by simp)) (hs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        ((h3 _ (hsb z)).comp (hsd z))
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 2) (𝓡 2) (fun z => Φ (χ (sh z))) z).toLinearMap)).1 hinj⟩
  refine ⟨hD, fun a b h => hsi (h2 (hsb a) (hsb b) (Φ.injective h)), hbij,
    Manifold.isOpen_image_of_isLocalDiffeomorphAt (n := ∞) isOpen_ball fun z _ =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hD y) (hbij z)⟩

end Baer

open Baer StableMappingClass in
/-- **Capped isotopies.**  Over a circle of genus one, systems with the same circles and the same
lower body are joined in the capped surface by a turn and an isotopy. -/
theorem hasCappedIsotopies_of_genusOne {Z : PointedMatchedCircle 1}
    (H : AnalyticBorderedDiagram Z) : HasCappedIsotopies H := by
  rintro A A' ⟨σ, hσ⟩ hL C V hV
  have hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i) :=
    ((iUnion_congr hσ).trans (σ.surjective.iUnion_comp fun j => range (A'.2.alpha j))).symm
  have := SmoothEmbedding.isManifold_real H.Surface
  have := C.compactSpace
  have : Nonempty H.Surface := ⟨H.puncture⟩
  obtain ⟨g, hg, hgim, hgh⟩ := exists_loopDiffeomorph hU hL C
  obtain ⟨ψ⟩ := nonempty_diffeomorph_torus A C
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
  let ψQ : Q ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) := Φ.symm.trans ψ
  let gQ : Q ≃ₜ Q := (Φ.symm.toHomeomorph.trans g.toHomeomorph).trans Φ.toHomeomorph
  have hgQ : gQ ∈ Canon.diffeomorphismGroup (𝓡 2) Q :=
    ⟨Φ.contMDiff.comp (g.contMDiff.comp Φ.symm.contMDiff),
      Φ.contMDiff.comp (g.symm.contMDiff.comp Φ.symm.contMDiff)⟩
  have hom : ((ψQ.toHomeomorph.symm.trans gQ).trans ψQ.toHomeomorph : C(Circle × Circle,
      Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    have h := ((ContinuousMap.Homotopic.refl (⟨ψ, ψ.continuous⟩ :
      C(C.Surface, Circle × Circle))).comp hgh).comp (ContinuousMap.Homotopic.refl
        (⟨ψ.symm, ψ.symm.continuous⟩ : C(Circle × Circle, C.Surface)))
    convert h using 1 <;> ext1 y <;> simp [ψQ, gQ]
  obtain ⟨F, G, hFs, hGs, hGF, hFG, -, hF0, hF1⟩ :=
    Canon.isSmoothlyIsotopicToId_of_homotopic_torus ψQ gQ hgQ hom
  have hcF : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ fun y : Q => F (t, y) := fun t =>
    hFs.comp (contMDiff_const.prodMk contMDiff_id)
  have hcG : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ fun y : Q => G (t, y) := fun t =>
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  -- the discs
  set W := {y : C.Surface | g y = y}
  have hp : H.puncture ∈ (⋃ i, range (A.2.alpha i))ᶜ := by
    have := endChart_symm_notMem_circles (A := A) A.1.2.1 le_rfl (mem_ball_self zero_lt_one)
    rwa [mul_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1] at this
  have hnear : V ∩ C.incl ⁻¹' W ∈ 𝓝 H.puncture := inter_mem hV
    ((C.contMDiffOn_incl.continuousOn.continuousAt
      (C.isClosed_circles.isOpen_compl.mem_nhds hp)).preimage_mem_nhds hg)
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
  have hgD : ∀ z, gQ (D z) = D z := fun z => by
    show Φ (g (Φ.symm (Φ (C.incl (y (sh z)))))) = _
    rw [Φ.symm_apply_apply, show g (C.incl (y (sh z))) = C.incl (y (sh z)) from
      (hcV _ (hshb z)).2]
  -- the isotopy made to keep the puncture by translations, then straightened
  let v : ℝ → Circle × Circle := fun t => ψQ (D 0) * (ψQ (F (t, D 0)))⁻¹
  have hv : ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) ∞ v :=
    contMDiff_const.mul
      (ψQ.contMDiff.comp (hFs.comp (contMDiff_id.prodMk contMDiff_const))).inv
  let Kd : ℝ → Q ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q := fun t =>
    { toFun := fun y => ψQ.symm (v t * ψQ (F (t, y)))
      invFun := fun y => G (t, ψQ.symm ((v t)⁻¹ * ψQ y))
      left_inv := fun y => by simp [hGF t y]
      right_inv := fun y => by simp [hFG t]
      contMDiff_toFun := ψQ.symm.contMDiff.comp
        (contMDiff_const.mul (ψQ.contMDiff.comp (hcF t)))
      contMDiff_invFun := (hcG t).comp
        (ψQ.symm.contMDiff.comp (contMDiff_const.mul ψQ.contMDiff)) }
  let K : ℝ → Q ≃ₜ Q := fun t => (Kd t).toHomeomorph
  have hKs : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Q => K p.1 p.2 :=
    ψQ.symm.contMDiff.comp ((hv.comp contMDiff_fst).mul (ψQ.contMDiff.comp hFs))
  have hK0 : K 0 = 1 := Homeomorph.ext fun y => by
    show ψQ.symm (v 0 * ψQ (F (0, y))) = y
    simp [v, hF0]
  have hKm : ∀ t, K t ∈ Surface.diffeoGroup oQ (∅ : Set Q) := fun t =>
    ⟨⟨⟨(Kd t).contMDiff, (Kd t).symm.contMDiff,
      Manifold.Orientation.preserves_of_family oQ (F := fun s y => K s y) hKs
        (fun s p => ((Kd s).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)
          |>.bijective)
        (by rw [hK0]; exact Manifold.Orientation.Preserves.id oQ) t⟩, fun y hy => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact hy.elim⟩, image_empty _⟩
  have hKD : ∀ t, K t (D 0) = D 0 := fun t => by
    show ψQ.symm (v t * ψQ (F (t, D 0))) = D 0
    simp [v]
  have hK1' : K 1 = gQ := Homeomorph.ext fun y => by
    show ψQ.symm (v 1 * ψQ (F (1, y))) = gQ y
    simp [v, hF1, hgD]
  obtain ⟨k, hk⟩ := exists_int_smoothIsotopicThrough_fixing hDs hD hDd K hKm hKs hK0 hKD (o := oQ)
    two_pos le_rfl (fun z _ => by rw [hK1', hgD])
  rw [hK1'] at hk
  obtain ⟨P, hP, hPs, hP0, hP1⟩ := hk.symm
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
  refine ⟨τt k, ⟨?_, ?_, fun x hx => ?_⟩, N,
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
      show τt k x = x
      rw [hτ, ← hzx, swirl_apply hX,
        planeSwirl_intCast_of_le_two k (by simpa using (mem_ball_zero_iff.1 hz).le), hzx,
        Φx.symm_apply_apply]
  · rw [hτ, swirl_of_notMem hX, Φx.symm_apply_apply]
    rintro ⟨z, -, hz⟩
    exact hx (Φx.injective hz ▸ (hcV _ (hshb z)).1)
  -- the turn read in the capped surface
  have hcomm : ∀ x ∉ ⋃ i, range (A.2.alpha i),
      Φ (C.incl (τt k x)) = swirl D k (Φ (C.incl x)) := by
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
  let S : Q ≃ₜ Q := swirlHomeo hDs hD hDd k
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
  rw [← hgim i, image_image, image_image, image_image]
  refine image_congr fun x hx => ?_
  obtain ⟨s, rfl⟩ := hx
  rw [hP1, hcomm _ (A.arc_notMem_circles i s)]
  show Φ.symm (Φ (g (Φ.symm (S.symm (S (Φ (C.incl (A.2.arc i s)))))))) = _
  rw [S.symm_apply_apply, Φ.symm_apply_apply, Φ.symm_apply_apply]

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
