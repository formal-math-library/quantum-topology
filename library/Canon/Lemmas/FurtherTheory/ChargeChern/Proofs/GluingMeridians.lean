/-
The classes of closed curves in the result of a surgery on the meridians.
-/
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.MeridianClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.StructureDifference
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Meridians of a positive gluing

In the result of a surgery along positive tubes the meridians span the classes of the curves of
the exterior by the linking numbers, and satisfy the relations of the linking matrix.

## Main results

* `FurtherTheory.ChargeChern.exists_meridianClasses`
-/

open Set Function Knot AlgebraicTopology SingularHomology FundamentalGroup
open scoped Manifold ContDiff Real
open Metric (sphere)

noncomputable section

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

namespace FurtherTheory.ChargeChern

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : Canon.SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- **The meridians of a positive gluing.**  They give the classes of the curves of the exterior
by the linking numbers and satisfy the relations of the linking matrix. -/
theorem exists_meridianClasses (g : F.toLink.IsSurgeryGluing o.toOther τ ψ σ)
    (hpos : ∀ i p,
      Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
        (Canon.standardOrientation 3) (τ i) p)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) :
    ∃ μ : Fin F.numComponents → integralH1 M,
      (∀ i (γ : C(Circle, ↥F.toLink.imageᶜ)) (γ' : C(Circle, M)),
        Canon.IsMeridianLoop (Canon.standardOrientation 3) F.toLink.image (F.curve i) univ γ →
        (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
          μ i = integralH1.map γ' integralH1.circleGenerator) ∧
      (∀ (c : C(Circle, M)) (d : C(Circle, EuclideanSpace ℝ (Fin 3)))
        (h : ∀ j, Canon.AreDisjointLoops (fun t => d (Circle.exp (2 * π * t))) (F.curve j)),
        (∀ z, c z = ψ (Canon.toSphereThree (d z))) →
          integralH1.map c integralH1.circleGenerator = ∑ j, Canon.linkingNumber (h j) • μ j) ∧
      ∀ j, ∑ i, F.linkingMatrix j i • μ i = 0 := by
  classical
  have := g.t2Space
  have hφ := Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing g hpos
  let T : Tube _ := (Tube.ofPeriodOne g.tubes (Equiv.refl (Fin F.numComponents))).toSphere
  let K := (Link.ofPeriodOne F.toLink (Equiv.refl (Fin F.numComponents))).toSphere
  have hK : ∀ i t, K i t = Canon.toSphereThree (F.curve i ((2 * π)⁻¹ * t)) := fun i t => by
    rw [Knot.toSphereThree_eq_stereoInv]
    rfl
  have hcompl : ∀ y : K.complement, (y : S3) ∉ F.toLink.sphereImage := fun y hy => by
    rw [Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl _)] at hy
    exact y.2 hy
  have hψ : Continuous fun y : K.complement => ψ y.1 := continuous_iff_continuousAt.2 fun y =>
    (g.exterior_localDiffeomorph _ (hcompl y)).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt
  have hmer := SeibergWitten.TorsionSide.exists_isMeridianLoop_toSphere g.tubes hφ.2.1
  choose γ₀ hγ₀ hγ₀T using hmer
  let γ : Fin F.numComponents → C(Circle, M) :=
    fun i => (Canon.SpatialFramedLink.exteriorInSpace g).comp (γ₀ i)
  have hγ : ∀ i (z : Circle), γ i z = ψ (T i (0, (z : ℂ))) := fun i z => congrArg ψ (hγ₀T i z)
  set μ : Fin F.numComponents → integralH1 M := fun i =>
    singularHomologyCongr ℤ (Homeomorph.refl M) 1
      (integralH1.map (γ i) integralH1.circleGenerator) with hμ
  have hrefl : ∀ c : C(Circle, M), singularHomologyCongr ℤ (Homeomorph.refl M) 1
      (integralH1.map c integralH1.circleGenerator) =
        integralH1.map c integralH1.circleGenerator := fun c => by
    rw [singularHomologyCongr_map_circleGenerator, integralH1.map_circleGenerator]
    rfl
  obtain ⟨π₀, hπ⟩ := T.exists_hom_pieceMeridian fun i => (Pi.single i 1 : Fin F.numComponents → ℤ)
  refine ⟨μ, fun i ε ε' hε hε' => ?_, fun c d h hc => ?_, fun j => ?_⟩
  · refine (SeibergWitten.TorsionSide.eq_loopClass_of_isMeridianLoop (Homeomorph.refl M) T hγ
      (fun _ => rfl) hπ hψ hK (fun j => ⟨γ₀ j, hγ₀ j, hγ₀T j⟩) i hε hε').trans ?_
    rw [integralH1.map_circleGenerator]
    rfl
  · have hmem : ∀ z, Canon.toSphereThree (d z) ∈ K.complement := fun z =>
      (K.mem_complement _).2 fun j s e => by
        obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
          ⟨Complex.arg z / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
        rw [hK] at e
        exact (h j).apply_ne t ((2 * π)⁻¹ * s) (Canon.toSphereThree_injective e).symm
    let d₀ : C(Circle, (SeibergWitten.TorsionSide.linkPiece T o3).carrier) :=
      ⟨fun z => ⟨Canon.toSphereThree (d z), hmem z⟩,
        (Canon.continuous_toSphereThree.comp d.continuous).subtype_mk _⟩
    let ψ₁ : C((SeibergWitten.TorsionSide.linkPiece T o3).carrier, M) := ⟨fun x => ψ x.1, hψ⟩
    let s : C(stdSimplex ℝ (Fin 2), (SeibergWitten.TorsionSide.linkPiece T o3).carrier) :=
      d₀.comp Circle.loopSimplex
    have hs : ∀ q, s q = d₀ (Circle.exp (2 * π * q.1 1)) := fun q => by
      show d₀ (Circle.loopSimplex q) = _
      rw [Circle.loopSimplex_apply]
      rfl
    have key := SeibergWitten.TorsionSide.congr_map_linkPiece_eq_sum (Homeomorph.refl M) T hγ
      (fun _ => rfl) hπ ψ₁ (fun _ => rfl) (integralH1.map d₀ integralH1.circleGenerator)
    have hsd := (cycleClass_eq_curveLoopClass d₀ s hs).trans
      (integralH1.map_circleGenerator d₀).symm
    rw [← hsd] at key
    refine Eq.trans ?_ (key.trans (Finset.sum_congr rfl fun j _ => ?_))
    · rw [hsd]
      show _ = singularHomologyCongr ℤ (Homeomorph.refl M) 1 (integralH1.map ψ₁ _)
      rw [← integralH1.map_comp_apply, hrefl]
      exact congrArg (fun k => integralH1.map k _) (ContinuousMap.ext hc)
    · rw [SeibergWitten.TorsionSide.linkPiece_hom_loop_eq_linkingNumber T hK
        (fun j => ⟨γ₀ j, hγ₀ j, hγ₀T j⟩) π₀ hπ (fun t => d (Circle.exp (2 * π * t))) h s
        (fun q => congrArg Subtype.val (hs q)) j]
  · have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hrel := sum_linkingMatrix_zsmul_eq_zero hφ γ hγ j
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hrel
    simp only [hμ, hrefl, Knot.Link.linkingMatrix, Matrix.of_apply]
    rw [show Canon.curveLoopClass (γ i) = integralH1.map (γ i) integralH1.circleGenerator from
      (integralH1.map_circleGenerator (γ i)).symm]
    congr 1
    split_ifs with hji
    · subst hji
      rw [Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ]
      simp [Canon.SpatialFramedLink.linkingMatrix]
    · rw [Canon.SpatialFramedLink.linkingMatrix, dif_neg hji]
      exact (Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne F.toLink (Equiv.refl _)
        hji).symm

end FurtherTheory.ChargeChern
