/-
Closed balls as bordisms, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Bordism.EuclideanDomain
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Links2.Proofs.Bordism.Cylinder
import Canon.Lemmas.Links2.Proofs.Bordism.Reverse
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.Other.Proofs.Lemmas.Manifold.Round.Ball
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.Ball
import Canon.Published2.ClosedBall.Bordism

/-!
# Balls as bordisms

The proofs use two closed balls as bordisms.  A round ball in space, with any centre and radius, is
a bordism from the empty surface to the unit sphere, which parametrises its boundary by translation
and scaling.  The closed unit ball of `ℝ⁴` is a bordism from the three-sphere to the empty manifold.
Both are officially the closed unit ball of their dimension, whatever the collars.

## Main results

* `Published2.Links.Bordism.official_roundBallBordism_equiv`: round balls in space.
* `Published2.Links.Bordism.preserves_fourBallDiffeomorph`: the orientation of the four-ball.
* `Published2.Links.Bordism.official_ballBordism_equiv`: the four-ball as a bordism.
-/

open BordismB.ClosedOrientedManifold (ofOther)
open Canon.SpinBall (Ball ballBordism)
open Function Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

/-! ### Bordisms in Euclidean space -/

section Euclidean

variable {m : ℕ}

/-- A null-bordism of the unit sphere that fills the unit ball of Euclidean space, with the sphere
as its boundary, is the official closed ball. -/
theorem equiv_fromEmpty
    {W : BordismB (BordismB.ClosedOrientedManifold.empty m) (ClosedManifold.sphere m)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (h : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι)
    (ho : W.orientation.Preserves (Manifold.Orientation.euclidean (m + 1)) ι)
    (hr : range ι = closedBall 0 1)
    (hb : ∀ y : (ClosedManifold.sphere m).carrier,
      ι (W.outCollar (Manifold.halfLineMk 0, y)) = Subtype.val y) :
    W.Equiv (ClosedBall.fromEmpty m) := by
  refine BordismB.Equiv.of_isSmoothDomain_euclidean h ClosedBall.isSmoothDomain ho
    ClosedBall.preserves_val (hr.trans Subtype.range_coe.symm) (fun x => isEmptyElim x)
    fun y => (hb y).trans (Eq.trans ?_ (ClosedBall.val_collar _).symm)
  show _ = (1 + Manifold.halfLineCoord (Manifold.halfLineMk 0))⁻¹ • _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, add_zero, inv_one, one_smul]

variable {X Y : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y)
  {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- If a bordism of the proofs lies in Euclidean space with the standard orientation, then the
official bordism lies there with the standard orientation times the sign `(-1) ^ m`. -/
theorem preserves_comp_officialDiffeomorph_symm
    (h : Manifold.IsSmoothDomain (Canon.collarModel m) ι)
    (ho : Canon.IsOrientationPreserving W.orientation (Canon.standardOrientation (m + 1)) ι) :
    (official W).orientation.Preserves (signed m (Manifold.Orientation.euclidean (m + 1)))
      (ι ∘ (officialDiffeomorph W).symm) := fun x => by
  have ho' : (Manifold.Orientation.ofOther W.orientation).Preserves
      (Manifold.Orientation.euclidean (m + 1)) ι := by
    rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean,
      Manifold.Orientation.toOther_ofOther]
    exact ho
  exact ((preserves_signed_iff m).2 ho' _).comp (preserves_officialDiffeomorph_symm W x)
    (h.contMDiff.mdifferentiable (by simp) _)
    ((officialDiffeomorph W).symm.mdifferentiable (by simp) _)

/-- A domain of the proofs with collared boundary is a smooth domain of Euclidean space. -/
theorem isSmoothDomain_val {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) T] [IsManifold (𝓡 m) ∞ T]
    (D : Canon.Manifold.CollaredDomain m T) :
    Manifold.IsSmoothDomain (Canon.collarModel m) D.val where
  injective := D.val_injective
  contMDiff := D.contMDiff_val
  lift _ _ _ _ _ _ h := D.contMDiffWithinAt_of_val h

end Euclidean

/-- The identity of the unit sphere, from the sphere of the proofs to the official one. -/
def sphereRefl (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
    (ClosedManifold.sphere n).carrier :=
  Diffeomorph.refl (𝓡 n) _ ∞

/-- The two orientations of the unit sphere agree. -/
theorem preserves_sphereRefl (n : ℕ) :
    (Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere n)).Preserves
      (ClosedManifold.sphere n).orientation (sphereRefl n) := by
  rw [← Manifold.toOther_sphereOrientation, Manifold.Orientation.ofOther_toOther]
  exact fun x => Manifold.Orientation.preservesAt_id _ x

/-! ### Round balls in space -/

/-- **Round balls in space.**  The ball of the proofs with centre `c` and radius `a` is, as a
bordism from the empty surface to the sphere, the official closed unit ball. -/
theorem official_roundBallBordism_equiv (c : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a) :
    ((official (Canon.Manifold.roundBallBordism c ha)).relabelOut (sphereRefl 2)
      (preserves_sphereRefl 2)).Equiv (ClosedBall.fromEmpty 2) := by
  let W := Canon.Manifold.roundBallBordism c ha
  let D := Canon.Manifold.roundBall c ha
  let F := PlaneDiffeo.affineHomeomorph c 0 a⁻¹ (inv_ne_zero ha.ne')
  have hF : PlaneDiffeo.IsOrientedDiffeo F :=
    PlaneDiffeo.isOrientedDiffeo_affineHomeomorph c 0 (inv_pos.2 ha)
  have h : Manifold.IsSmoothDomain (𝓡∂ 3) (D.val ∘ (officialDiffeomorph W).symm) :=
    (isSmoothDomain_val D).comp_diffeomorph (officialDiffeomorph W).symm
  have hr : range (F ∘ D.val ∘ (officialDiffeomorph W).symm) = closedBall 0 1 := by
    have hs : Surjective (officialDiffeomorph W).symm := (officialDiffeomorph W).symm.surjective
    rw [← comp_assoc, hs.range_comp, range_comp, D.range_val]
    refine Subset.antisymm ?_ fun y hy => ⟨c + a • y, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff, PlaneDiffeo.affineHomeomorph_apply, zero_add, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha, mul_one]
      exact mem_closedBall_iff_norm.1 hz
    · show c + a • y ∈ closedBall c a
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_of_le_one_right ha.le (mem_closedBall_zero_iff.1 hy)
    · rw [PlaneDiffeo.affineHomeomorph_apply, zero_add, add_sub_cancel_left,
        inv_smul_smul₀ ha.ne']
  refine equiv_fromEmpty (ι := F ∘ D.val ∘ (officialDiffeomorph W).symm)
    (h.comp_homeomorph F hF.contDiff hF.contDiff_symm) (fun x => ?_) hr fun y => ?_
  · have ho := preserves_comp_officialDiffeomorph_symm W (isSmoothDomain_val D)
      D.isOrientationPreserving_val
    rw [signed_of_even even_two] at ho
    exact (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hF.det_pos _)).comp (ho x)
      (hF.contDiff.differentiable (by simp) _).mdifferentiableAt
      (h.contMDiff.mdifferentiable (by simp) _)
  · have h0 : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
      Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    refine (congrArg (fun t => F (D.val (D.collar (y, t)))) h0).trans
      ((congrArg F (Canon.Manifold.val_roundBall_collar_zero c ha y)).trans ?_)
    rw [PlaneDiffeo.affineHomeomorph_apply, zero_add, add_sub_cancel_left, inv_smul_smul₀ ha.ne']

/-! ### The four-ball -/

/-- The closed unit ball of `ℝ⁴` with its collar in the proofs. -/
def fourBallDomain : Canon.Manifold.CollaredDomain 3 Canon.SphereThree where
  carrier := closedBall 0 1
  collarMap := Ball.spaceCollar
  isCompact_carrier := isCompact_closedBall 0 1
  injective_collarMap := Ball.injective_spaceCollar
  isLocalDiffeomorph_collarMap := Ball.isLocalDiffeomorph_spaceCollar
  mem_carrier_iff _ := mem_closedBall_zero_iff.trans Ball.norm_spaceCollar_le_iff
  isOpen_diff := by
    have h0 : ∀ u, Ball.spaceCollar (u, 0) = u := fun u => by
      rw [Ball.spaceCollar, Canon.Manifold.collarProfile_zero, sub_zero, one_smul]
    have hs : Ball.spaceCollar '' {p | p.2 = 0} = sphere 0 1 := by
      ext v
      constructor
      · rintro ⟨⟨u, _⟩, rfl, rfl⟩
        exact (h0 u).symm ▸ u.2
      · exact fun hv => ⟨(⟨v, hv⟩, 0), rfl, h0 _⟩
    rw [hs, closedBall_sdiff_sphere]
    exact isOpen_ball

/-- The four-ball of the proofs is a smooth domain of `ℝ⁴`. -/
theorem isSmoothDomain_fourBall : Manifold.IsSmoothDomain (Canon.collarModel 3) Ball.val := by
  let D := fourBallDomain
  let e : D.Space → Ball := fun z => ⟨D.val z, mem_closedBall_zero_iff.1 (D.val_mem z)⟩
  have he : ContMDiff (Canon.collarModel 3) (Canon.collarModel 3) ∞ e := fun z => by
    have hc : Continuous e := D.continuous_val.subtype_mk _
    by_cases hz : ‖D.val z‖ < 1
    · exact (Ball.isLocalDiffeomorphAt_val (z := e z) hz).contMDiffAt_of_comp_o hc.continuousAt
        (D.contMDiff_val z)
    · obtain ⟨p, hp⟩ := Ball.exists_collar_eq (z := e z) (by
        show 1 / 2 < ‖D.val z‖
        linarith [not_lt.1 hz])
      obtain rfl : D.collar p = z := D.val_injective (congrArg Ball.val hp)
      exact (D.isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1
        (Ball.isLocalDiffeomorph_collar p).contMDiffAt
  refine ⟨Ball.val_injective, Ball.contMDiff_val, ?_⟩
  intro E' _ _ H' _ J X _ _ f x h
  exact (he _).comp x (D.contMDiffWithinAt_of_val
    (f := fun w => ⟨Ball.val (f w), mem_closedBall_zero_iff.2 (f w).norm_val_le⟩) h)

/-- The identity from the four-ball of the proofs to the official closed unit ball of `ℝ⁴`. -/
def fourBallDiffeomorph : Ball ≃ₘ^∞⟮Canon.collarModel 3, 𝓡∂ 4⟯ ClosedBall 4 where
  toFun z := ⟨z.val, mem_closedBall_zero_iff.2 z.norm_val_le⟩
  invFun z := ⟨z.val, mem_closedBall_zero_iff.1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := ClosedBall.isSmoothDomain.contMDiff_of_comp Ball.contMDiff_val
  contMDiff_invFun :=
    isSmoothDomain_fourBall.contMDiff_of_comp ClosedBall.isSmoothDomain.contMDiff

/-- The orientation of the four-ball which the proofs take from space is preserved by its
inclusion. -/
theorem preserves_fourBall_val :
    (Manifold.Orientation.ofOther Ball.spaceOrientation).Preserves
      (Manifold.Orientation.euclidean 4) Ball.val := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean,
    Manifold.Orientation.toOther_ofOther]
  exact Canon.ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

/-- **The orientation of the four-ball.**  The orientation which the proofs take from space is the
official one. -/
theorem preserves_fourBallDiffeomorph :
    (Manifold.Orientation.ofOther Ball.spaceOrientation).Preserves (ClosedBall.orientation 4)
      fourBallDiffeomorph := fun z =>
  (ClosedBall.preserves_val _).of_comp_left (preserves_fourBall_val z)
    (ClosedBall.isSmoothDomain.contMDiff.mdifferentiable (by simp) _)
    (fourBallDiffeomorph.mdifferentiable (by simp) _)

/-- The collar of the four-ball of the proofs, with the half line as the first factor, reverses the
standard orientations. -/
theorem preservesAt_fourBall_collar_swap
    (p : EuclideanHalfSpace 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (BordismB.halfLine.prod (Manifold.sphereOrientation 3)).PreservesAt
      (-Manifold.Orientation.euclidean 4) (Ball.val ∘ Ball.collar ∘ Prod.swap) p := by
  -- the collar is the radial map after the reflection of the half line and an increasing profile
  let r : ℝ → ℝ := fun s => -Canon.Manifold.collarProfile (-s)
  have hrd : HasDerivAt r (deriv Canon.Manifold.collarProfile (- -(p.1.1 0))) (-(p.1.1 0)) :=
    (((Canon.Manifold.differentiable_collarProfile _).hasDerivAt.comp _
      (hasDerivAt_id _).neg).neg).congr_deriv (by simp)
  have hr : -1 < r (-(p.1.1 0)) := by
    have := Canon.Manifold.collarProfile_lt_half (- -(p.1.1 0))
    show -1 < -Canon.Manifold.collarProfile (- -(p.1.1 0))
    linarith
  have hφ : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation r (-(p.1.1 0)) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hrd.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_ring, Canon.Manifold.deriv_collarProfile_pos]
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r (-(p.1.1 0)) :=
    hrd.differentiableAt.mdifferentiableAt
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (Manifold.radial ∘ Prod.map r id)
      (-(p.1.1 0), p.2) :=
    ((Manifold.contMDiff_radial _).mdifferentiableAt (by simp)).comp _
      (hφd.prodMap mdifferentiableAt_id)
  have h := Manifold.Orientation.PreservesAt.halfCollar_neg (p := p)
    (β := Manifold.radial ∘ Prod.map r id)
    ((RadialOrientation.preservesAt_radial hr).comp
      (hφ.prodMap (Manifold.Orientation.preservesAt_id _ _) hφd mdifferentiableAt_id)
      ((Manifold.contMDiff_radial _).mdifferentiableAt (by simp))
      (hφd.prodMap mdifferentiableAt_id)) hd
  have hf : (fun q : EuclideanHalfSpace 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (Manifold.radial ∘ Prod.map r id) (-(q.1.1 0), q.2)) =
        Ball.val ∘ Ball.collar ∘ Prod.swap := by
    funext q
    show (1 + -Canon.Manifold.collarProfile (- -(q.1.1 0))) • _ = _
    rw [neg_neg, ← sub_eq_add_neg]
    rfl
  rwa [hf] at h

/-- As a bordism the four-ball has in the proofs the orientation which its collar preserves.  This
is the orientation of space. -/
theorem fourBall_orientation : Ball.orientation = Ball.spaceOrientation := by
  let M := ofOther Canon.orientedSphereThree
  have hM : M.orientation = Manifold.sphereOrientation 3 :=
    Manifold.Orientation.otherEquiv.injective (Manifold.toOther_sphereOrientation 3).symm
  have hd : MDifferentiable (Canon.collarModel 3) (𝓡 4) (Ball.val ∘ Ball.collar) :=
    (Ball.contMDiff_val.mdifferentiable (by simp)).comp
      (Ball.isLocalDiffeomorph_collar.mdifferentiable (by simp))
  have h : (M.orientation.prod BordismB.halfLine).Preserves (Manifold.Orientation.euclidean 4)
      (Ball.val ∘ Ball.collar) := fun p => by
    have h1 := preserves_swap_signed_symm M p
    rw [signed_of_odd (by decide)] at h1
    have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2
      (preservesAt_fourBall_collar_swap p.swap)
    rw [Manifold.Orientation.neg_neg, ← hM] at h2
    exact h2.comp h1 ((hd _).comp _ ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 3) (EuclideanHalfSpace 1)
      Canon.SphereThree ∞).mdifferentiable (by simp) _))
      ((Diffeomorph.prodComm (𝓡 3) (𝓡∂ 1) Canon.SphereThree (EuclideanHalfSpace 1)
        ∞).mdifferentiable (by simp) _)
  have h' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 h
  rw [toOther_prod_halfLine, Manifold.Orientation.toOther_euclidean] at h'
  exact if_pos fun p => Canon.PreservesOrientationAt.of_comp_left
    (Canon.ManifoldOrientation.isOrientationPreserving_comap _ _ _ _ _) (h' p)
    ((Ball.contMDiff_val _).mdifferentiableAt (by simp))
    ((Ball.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))

/-- **The four-ball as a bordism.**  The four-ball of the proofs, a bordism from the three-sphere to
the empty manifold, is the official one. -/
theorem official_ballBordism_equiv :
    ((official ballBordism).relabelIn (sphereRefl 3).symm
      (preserves_sphereRefl 3).diffeomorph_symm).Equiv (ClosedBall.toEmpty 3) := by
  refine BordismB.reverse_equiv_reverse_iff.1
    ((congrArg (BordismB.Equiv _) (BordismB.reverse_reverse (ClosedBall.fromEmpty 3))).mpr ?_)
  have hr : range (Ball.val ∘ (officialDiffeomorph ballBordism).symm) = closedBall 0 1 :=
    ((officialDiffeomorph ballBordism).symm.surjective.range_comp Ball.val).trans
      (Subtype.range_val.trans (Set.ext fun _ => mem_closedBall_zero_iff.symm))
  refine equiv_fromEmpty (ι := Ball.val ∘ (officialDiffeomorph ballBordism).symm)
    (isSmoothDomain_fourBall.comp_diffeomorph (officialDiffeomorph ballBordism).symm) ?_ hr
    fun y => ?_
  · have ho := preserves_comp_officialDiffeomorph_symm ballBordism isSmoothDomain_fourBall (by
      show Canon.IsOrientationPreserving Ball.orientation _ _
      rw [fourBall_orientation]
      exact Canon.ManifoldOrientation.isOrientationPreserving_comap _ _ _ _)
    rw [signed_of_odd (by decide)] at ho
    exact Manifold.Orientation.neg_preserves_iff.2 ho
  · have h0 : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
      Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    refine (congrArg (fun t => Ball.val (Ball.collar (y, t))) h0).trans ?_
    show (1 - Canon.Manifold.collarProfile 0) • _ = _
    rw [Canon.Manifold.collarProfile_zero, sub_zero, one_smul]

end Published2.Links.Bordism

end
