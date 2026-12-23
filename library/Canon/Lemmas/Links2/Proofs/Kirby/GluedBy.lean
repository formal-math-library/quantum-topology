/-
Framed links glued onto a manifold by a map, and the official surgery along a tube.
-/
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.SphereFrames
import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Links2.Proofs.FramedSurgery.SphereLink
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryMapDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStep
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing

/-!
# Maps that exhibit a manifold as surgery on a framed link

The proofs say with `Canon.SpatialFramedLink.IsGluedBy` that a map of the 3-sphere is the exterior
map of a surgery gluing of a framed link of `ℝ³`, parametrised with period `1`.  The official
relation `Export.IsSurgeryAlong` says that a map of the 3-sphere exhibits an oriented manifold as
surgery on a framed link of the sphere, through a given tube.  The same maps have the two
properties, for every framed link of `ℝ³` and every oriented 3-manifold.

## Main results

* `Published2.Links.Kirby.isGluedBy_iff`: the comparison.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff Real

namespace Published2.Links.Kirby

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A thinner tube of a link of the 3-sphere has the same framings. -/
theorem sphereLinkingNumber_corePair_univBall {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T T' : Knot.Tube L}
    {i : Fin n} {R : ℝ}
    (h : ∀ x, T' i x = T i (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) R x.2)) :
    (T'.corePair i).sphereLinkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1 := by
  have hne : (0 : ℂ) ≠ OpenPartialHomeomorph.univBall (0 : ℂ) R 1 := fun e =>
    zero_ne_one (α := ℂ) (ThinTube.injective_univBall (r := R)
      ((OpenPartialHomeomorph.univBall_apply_zero 0 R).trans e))
  rw [← (T.curvePair_isotopic_corePair i hne).sphereLinkingNumber_eq]
  congr 1
  refine Knot.Link.ext fun a t => ?_
  change T' i (t, ((a : ℕ) : ℂ)) = T (![i, i] a) (t, _)
  rw [h]
  fin_cases a <;> simp

/-- The change of the core coordinate from period `1` to period `2π`, run backwards. -/
def backwards : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (-(2 * π)) (neg_ne_zero.2 (by positivity)))).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The map `backwards` in coordinates. -/
theorem backwards_apply (p : ℝ × ℂ) : backwards p = (-(2 * π) * p.1, p.2) := rfl

/-- A surgery map along a tube in `ℝ³` is the exterior map of a surgery gluing. -/
theorem exists_isSurgeryGluing {F : Canon.Link}
    {S : Knot.Tube (Knot.Link.ofPeriodOne F (Equiv.refl _))}
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) S.toSphere 0 1 o ψ) :
    ∃ (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hτ : F.IsOpenTubeFamily τ),
      Knot.Tube.ofPeriodOne hτ (Equiv.refl _) = S ∧ ∃ σ, F.IsSurgeryGluing o.toOther τ ψ σ := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hS : F.IsOpenTubeFamily S.toPeriodOne :=
    { S.isOpenTubeFamily_toPeriodOne with
      core := fun i t => (S.core i _).trans (congrArg (F.curve i) (inv_mul_cancel_left₀ hπ t)) }
  refine ⟨S.toPeriodOne, hS, Knot.Tube.ext fun i p => ?_, ?_⟩
  · change S i (2 * π * ((2 * π)⁻¹ * p.1), p.2) = S i p
    rw [mul_inv_cancel_left₀ hπ]
  set L := (Knot.Link.ofPeriodOne F (Equiv.refl _)).toSphere with hL
  obtain ⟨hT2, -, h, r, s, he, hgs, ⟨oU, hoU, hoU'⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ :=
    id hψ
  have hr : ∀ i, r i = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  have hmem : ∀ q, q ∉ F.sphereImage ↔ q ∈ L.complement := fun q => by
    rw [Knot.sphereImage_eq_carrier_ofPeriodOne F (Equiv.refl _)]
    rfl
  have hsm : ∀ q (hq : q ∈ L.complement), ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ q := fun q hq =>
    (contMDiffAt_subtype_iff (U := L.complement) (x := ⟨q, hq⟩)).1 (hgs _)
  have hpres : ∀ q ∈ L.complement,
      (Manifold.sphereOrientation 3).PreservesAt o ψ q := fun q hq =>
    Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : L.complement → _))
      (hoU ⟨q, hq⟩) (hoU' ⟨q, hq⟩) ((hsm q hq).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  refine ⟨fun i => h i ∘ Manifold3.SurgeryData.shear (s i) ∘ backwards, {
    tubes := hS
    exterior_localDiffeomorph := fun q hq => (hpres q ((hmem q).1 hq)).isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem
        (L.complement.isOpen.mem_nhds ((hmem q).1 hq)) hsm)
    exterior_injective := fun q hq q' hq' e =>
      hψ.injOn ((hmem q).1 hq) ((hmem q').1 hq') e
    exterior_oriented := fun x hx => ?_
    solid_localDiffeomorph := fun i p => ?_
    solid_periodic := fun i t z => ?_
    gluing := fun i t u ρ hρ => ?_
    core_eq_imp := fun i j a b e => ?_
    core_notMem := fun i t => ?_
    cover := fun x => ?_ }⟩
  · have hq : Knot.stereoInv x ∈ L.complement := (hmem _).1 fun hm => hx <| by
      rw [← Knot.toSphereThree_eq_stereoInv] at hm
      exact Canon.toSphereThree_injective.mem_set_image.1 hm
    exact o.isPositiveFrame_of_preservesAt_stereoInv ((hsm _ hq).mdifferentiableAt (by simp))
      (hpres _ hq)
  · have h2 := (Manifold3.SurgeryData.preservesAt_shear (s i) (backwards p)).isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (.of_forall fun y =>
        (Manifold3.SurgeryData.contDiff_shear (s i)).contMDiff y)
    have h3 := (hho i (Manifold3.SurgeryData.shear (s i) (backwards p))).isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hhs i y)
    exact ((backwards.toDiffeomorph.isLocalDiffeomorph p).comp _ _ h2).comp _ _ h3
  · have h1 := Manifold3.SurgeryData.apply_add_two_pi (e := fun y : L.complement => ψ y)
      (fun i => (hhs i).continuous) hglue i (-(2 * π) * (t + 1))
      (Complex.exp (-((s i * (-(2 * π) * (t + 1)) : ℝ) : ℂ) * Complex.I) * z)
    refine h1.symm.trans (congrArg (h i) (Prod.ext ?_ (congrArg (· * z) ?_)))
    · change -(2 * π) * (t + 1) + 2 * π = -(2 * π) * t
      ring
    · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨s i, by push_cast [backwards_apply]; ring⟩
  · have hy : S.toSphere i (2 * π * u, ρ * Canon.unitPoint t) ∈ L.complement :=
      S.toSphere.mem_complement i _ (mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero _))
    rw [Knot.toSphereThree_eq_stereoInv]
    refine Eq.trans ?_ (hglue i ⟨_, hy⟩ (-(2 * π) * t) (Real.log ρ)
      (2 * π * u - s i * (-(2 * π) * t)) ?_).symm
    · refine congrArg (fun w => h i (-(2 * π) * t, w)) ?_
      simp only [backwards_apply]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, Canon.unitPoint, Circle.coe_exp,
        mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    · refine congrArg (S.toSphere i) (Prod.ext (by simp) ?_)
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, Canon.unitPoint, Circle.coe_exp,
        hr]
      push_cast [Pi.zero_apply]
      ring_nf
  · obtain ⟨rfl, -, k, hk⟩ := hinj i j (-(2 * π) * a) (-(2 * π) * b) 0 0
      (by simpa [Manifold3.SurgeryData.shear, backwards_apply] using e)
    exact ⟨rfl, k, mul_left_cancel₀ hπ (by linear_combination hk)⟩
  · rintro ⟨q, hq, e⟩
    refine hcore i (-(2 * π) * t) ⟨⟨q, (hmem q).1 hq⟩, e.trans ?_⟩
    simp [Manifold3.SurgeryData.shear, backwards_apply]
  · rcases (hcov.symm ▸ mem_univ x : x ∈ _ ∪ _) with ⟨y, rfl⟩ | hx
    · exact Or.inl ⟨y, (hmem _).2 y.2, rfl⟩
    · obtain ⟨i, ⟨a, z⟩, rfl⟩ := mem_iUnion.1 hx
      by_cases hz : z = 0
      · subst hz
        refine Or.inr ⟨i, -(2 * π)⁻¹ * a, ?_⟩
        have ha : -(2 * π) * (-(2 * π)⁻¹ * a) = a := by field_simp
        exact congrArg (h i) (Prod.ext ha (mul_zero _))
      · obtain ⟨y, -, -, hy, -, -⟩ :=
          Manifold3.SurgeryData.exists_tube_eq hglue i (x := (a, z)) hz
        exact Or.inl ⟨y, (hmem _).2 y.2, hy.symm⟩

/-- **Surgery on framed links of `ℝ³`, given by a map.**  For every framed link `L` of `ℝ³`, every
oriented 3-manifold and every map `ψ` of the 3-sphere to it, `ψ` is the exterior map of a surgery
gluing of `L` with its framing numbers exactly when, for some tube, it exhibits the manifold as
surgery on `L` in the official sense. -/
theorem isGluedBy_iff (L : Canon.SpatialFramedLink) :
    L.IsGluedBy o.toOther ψ ↔
      ∃ T, Export.IsSurgeryAlong (Knot.IntFramedLink.ofPeriodOne L (Equiv.refl _)).toSphere T o
        ψ := by
  constructor
  · rintro ⟨τ, σ, hτ, g⟩
    obtain ⟨-, -, -, b, hb⟩ := (FramedSurgery.isSurgeryGluing_iff o).1 g
    have := hb.t2Space
    choose ε hε using g.tubes.exists_unit_eq_tubeSign
    obtain ⟨hτ', g', hpos⟩ := g.signed hτ hε
    exact ⟨_, Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ' (Equiv.refl _),
      Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing g' hpos⟩
  · rintro ⟨T, hf, hψ⟩
    choose R hR hRP using fun i => T.exists_pos_forall_mem_of_isOpen i
      (isOpen_compl_singleton (x := Knot.spherePole)) fun t => Knot.stereoInv_ne_spherePole _
    obtain ⟨T', -, hT'⟩ := T.exists_univBall hψ.2.1 hR
    obtain ⟨S, rfl⟩ := Knot.Tube.exists_toSphere_eq T' fun i p => by
      rw [hT']
      exact hRP i _ _ (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball (hR i) _)).le
    obtain ⟨τ, hτ, rfl, σ, g⟩ := exists_isSurgeryGluing (hψ.of_univBall hR hT')
    refine ⟨τ, σ, (Knot.Tube.hasTubeFramings_iff hτ (Equiv.refl _) _).2 fun i => ?_, g⟩
    rw [← Knot.Tube.sphereLinkingNumber_corePair_toSphere]
    exact (sphereLinkingNumber_corePair_univBall (hT' i)).trans (hf i)

end Published2.Links.Kirby
