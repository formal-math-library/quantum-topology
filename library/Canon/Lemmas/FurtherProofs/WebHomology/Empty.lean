/-
The empty web is visible.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfSlice
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OneGenerator
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Signed
import Canon.Lemmas.FurtherProofs.SingularDetection.Hopf
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBifold
import Canon.Lemmas.FurtherProofs.WebHomology.HopfSphere
import Canon.Lemmas.FurtherProofs.WebHomology.Transport
import Canon.Lemmas.FurtherProofs.WebHomology.Unique

/-!
# The empty web

With the empty web there is only the Hopf link.  It has one flat connection.

## Main result

* `FurtherProofs.WebHomology.isVisible_empty`: **the empty web is visible**.
-/

open scoped Manifold ContDiff ComplexConjugate ComplexOrder RealInnerProductSpace
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Lasagna.SphereSquare (complexCoords)
open Orbifold TightWeb
open InstantonWeb (hopfLink ThreeSphere)
open SingularInstanton (greatDisk)

private theorem isWeb_empty {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] :
    IsWeb (∅ : Set N) ∅ where
  isClosed := isClosed_empty
  finite_vertices := finite_empty
  exists_lineChart _ hx := hx.1.elim
  exists_coneChart _ hx := hx.elim

/-- On the ball the functions of a bundle may be positive multiples of those of the Hopf link. -/
private theorem isMarked {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [OrbifoldSpace (𝓡 3) N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
    {φ : OpenPartialHomeomorph N Space} (hb : closedBall 0 1 ⊆ φ.target) {ψ : N → ℂ × ℂ}
    (hψ : IsHopfMap (𝓡 3) ψ) {U} (hF : F.IsHopfBy ψ U)
    (h : ∀ x ∈ φ.source, ∃ t : ℝ, 0 < t ∧ ψ x = t • hopfFunctions (φ x)) : IsMarked F φ := by
  have h1 {t : ℝ} (ht : 0 < t) (z : ℂ) : t • z = 0 ∧ z = 0 ∨ 0 < ⟪t • z, z⟫ := by
    by_cases hz : z = 0
    · exact .inl ⟨by rw [hz, smul_zero], hz⟩
    · right
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
  refine ⟨fun x => ψ x, hψ.comp (Manifold.isLocalDiffeomorph_subtype_val _),
    ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
  · obtain ⟨t, ht, h2⟩ := h x x.2.1
    simpa only [h2, Prod.smul_fst] using h1 ht _
  · obtain ⟨t, ht, h2⟩ := h x x.2.1
    simpa only [h2, Prod.smul_snd] using h1 ht _
  · have h2 : (0 : Space) ∈ φ.target := hb (mem_closedBall_self zero_le_one)
    have : Nonempty (unitPart φ) := ⟨⟨φ.symm 0, φ.map_target h2, by
      rw [mem_preimage, φ.right_inv h2]
      exact mem_ball_self one_pos⟩⟩
    exact ⟨_, hF.comp (j := (unitPart φ).openPartialHomeomorphSubtypeCoe this)
      (V := fun _ => .refl ℝ _) (fun _ _ _ => rfl)
      (F.toMetricBundle.isIdentification_onPart fun _ _ => rfl).isCovered rfl⟩

/-- The complex coordinates of the 3-sphere, one of them reflected. -/
private def sphereCoords (x : ThreeSphere) : ℂ × ℂ :=
  ((complexCoords x).1, conj (complexCoords x).2)

private theorem isHopfMap_sphereCoords :
    greatDisk.arcLink.toTwistedLink.IsHopfMap sphereCoords := by
  let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (complexCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (complexCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))
  have h1 := InstantonKnot.isHopfMap_greatDisk (A := A) (B := B) (a := fun _ => 1)
    (b := fun _ => 1) contDiff_const contDiff_const (fun _ => one_pos) (fun _ => one_pos)
    (fun z w => ⟨complexCoords.symm (z, conj w), by simp [A], by simp [B]⟩)
    (fun x => (InstantonKnot.mem_greatDisk_link_iff x).trans
      (or_comm.trans (or_congr Iff.rfl (map_eq_zero (starRingEnd ℂ)).symm)))
    (fun x => (InstantonKnot.mem_greatDisk_curve_iff x).trans
      (and_comm.trans (and_congr Iff.rfl (by simp [B, Complex.nonneg_iff, eq_comm]))))
  simp only [one_smul] at h1
  exact h1

/-- **The empty web is visible.** -/
theorem isVisible_empty : IsVisible (Manifold.sphereOrientation 3) ∅ ∅ := by
  have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
  obtain ⟨N, hN, hs, hr, -, h1⟩ := exists_hopfSlice
  obtain ⟨M, S, hM, -, h2⟩ := N.exists_floerSlice_of_presents hN hs hr
  obtain ⟨φ, hφ, -, hn, hl⟩ := exists_isHopfBall_sphere (one_pow 2)
  obtain ⟨a, m, ⟨_, _, o', ha, ho, hF⟩, hab⟩ := FloerSlice.exists_isHopf_of_presents (N := M)
    ((congrArg (fun K : SliceDatum (𝓡 3) => K.bundle.Presents greatDisk.arcLink) hM).mpr hN)
      isHopfMap_sphereCoords
  let g := ha.diffeomorphOfBijective hab
  have hg : (Manifold.sphereOrientation 3).Preserves o' g.symm := ho.diffeomorph_symm
  let φ' := g.toHomeomorph.transOpenPartialHomeomorph φ
  have hφ' : IsHopfBall o' ∅ φ' :=
    ⟨hφ.contMDiffOn.comp ha.contMDiff.contMDiffOn fun x hx => hx,
      g.symm.contMDiff.comp_contMDiffOn hφ.contMDiffOn_symm, fun {v} hv => (hg _).comp
        (hφ.preservesAt hv) (g.symm.mdifferentiable (by simp) _) ((hφ.contMDiffOn_symm.contMDiffAt
          (φ.open_target.mem_nhds hv)).mdifferentiableAt (by simp)),
      hφ.closedBall_subset, disjoint_empty _⟩
  have h3 : φ'.symm '' hopfLink 1 =
      {x | (sphereCoords (a x)).1 = 0 ∨ (sphereCoords (a x)).2 = 0} := by
    refine (image_comp g.symm φ.symm _).trans ((congrArg _ hl).trans
      ((g.toEquiv.image_symm_eq_preimage _).trans (ext fun x => or_congr Iff.rfl ?_)))
    exact (map_eq_zero (starRingEnd ℂ)).symm
  have h4 : IsBifold (∅ ∪ φ'.symm '' hopfLink 1) ∅ := by
    rw [empty_union, h3]
    exact hF.isHopfSpace.isBifold hF.isHopfMap
  have h6 (x) (hx : x ∈ φ'.source) :
      ∃ t : ℝ, 0 < t ∧ sphereCoords (a x) = t • hopfFunctions (φ (a x)) := by
    obtain ⟨t, ht, h⟩ := hn (φ (a x))
    rw [show φ.symm (φ (a x)) = a x from φ.left_inv hx] at h
    exact ⟨t, ht, by simp [sphereCoords, h, Prod.ext_iff]⟩
  have h7 := isMarked (φ := φ') hφ.closedBall_subset hF.isHopfMap hF.toIsHopfBy h6
  have h5 : IsVisibleAt o' ∅ ∅ φ' := @IsVisibleAt.of_isBifold _ _ _ _ _ _ _ _ isWeb_empty _ hφ' _ h4
    _ _ hF.isOver (fun x hx => hx.elim) h7
      ⟨M.modTwo, .refl _, rfl, rfl, .refl _, ModTwoSlice.not_isExact (h2.trans h1)⟩
  exact .isVisible isWeb_empty hφ
    (h5.of_diffeomorph g.symm hg hφ.closedBall_subset hφ.closedBall_subset fun _ _ => rfl)

end FurtherProofs.WebHomology
