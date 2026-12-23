import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Colouring

/-!
# Official surface-knots as members of families

`Published2.Links.SurfaceKnot.member` turns every member of a family of surfaces into an official
surface-knot. All official surface-knots arise in this way: the member of the family of a
surface-knot at rest is that surface-knot, with the same orientation and other charts.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4 chartFlip IsPositiveChart)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold (𝓡 2) ∞ N]
  (o : Manifold.Orientation (𝓡 2) N)

/-- The surface with its own charts and with the positive ones of an orientation are the same
smooth surface. -/
def diffeomorph : Surface (_root_.SurfaceKnot.atlas o) ≃ₘ⟮𝓡 2, 𝓡 2⟯ N where
  toEquiv := Equiv.refl N
  contMDiff_toFun a := by
    have h : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (extChartAt (M := N) (𝓡 2) a).symm
        (extChartAt (M := N) (𝓡 2) a a) :=
      (contMDiffOn_extChartAt_symm (M := N) a).contMDiffAt (extChartAt_target_mem_nhds (M := N) a)
    have h' : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞
        (fun x => (extChartAt (M := N) (𝓡 2) a).symm ((chartFlip o a).symm x))
        (chartFlip o a (extChartAt (M := N) (𝓡 2) a a)) :=
      h.comp_of_eq (chartFlip o a).symm.contDiff.contMDiff.contMDiffAt (by simp)
    exact contMDiffAt_iff_source.2 h'.contMDiffWithinAt
  contMDiff_invFun a := contMDiffAt_iff_target.2 ⟨continuousAt_id,
    (chartFlip o a).contDiff.contMDiff.contMDiffAt.comp a (contMDiffAt_extChartAt (x := a))⟩

/-- The differential of the identity is the change from the positive coordinates. -/
theorem mfderiv_diffeomorph (a : N) :
    mfderiv (𝓡 2) (𝓡 2) (diffeomorph o) a = ((chartFlip o a).symm : E2 →L[ℝ] E2) := by
  have h := (diffeomorph o).mdifferentiable (by simp) a
  refine h.mfderiv.trans ?_
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hmem : ∀ᶠ x in 𝓝 (chartFlip o a (extChartAt (M := N) (𝓡 2) a a)),
      (chartFlip o a).symm x ∈ (extChartAt (M := N) (𝓡 2) a).target :=
    ((chartFlip o a).symm.continuous.tendsto' _ _ (by simp)).eventually
      (extChartAt_target_mem_nhds (M := N) a)
  have hev : writtenInExtChartAt (M := Surface (_root_.SurfaceKnot.atlas o)) (𝓡 2) (𝓡 2) a
      (diffeomorph o) =ᶠ[𝓝 (chartFlip o a (extChartAt (M := N) (𝓡 2) a a))] (chartFlip o a).symm :=
    hmem.mono fun x hx => (extChartAt (M := N) (𝓡 2) a).right_inv hx
  exact hev.fderiv_eq.trans (chartFlip o a).symm.fderiv

/-- The change to the positive coordinates takes the standard orientation to the given one. -/
theorem map_chartFlip (a : N) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E2)) (chartFlip o a).symm.toLinearEquiv
      planeOrientation = o.toFun a := by
  classical
  have hcard : Fintype.card (Fin (Module.finrank ℝ E2)) = Module.finrank ℝ E2 := by simp
  have hdet := _root_.SurfaceKnot.det_chartFlip o a
  rw [_root_.SurfaceKnot.chartFlip_symm]
  by_cases hp : IsPositiveChart o a
  · rw [if_pos hp] at hdet
    have ha : (o.toFun a : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2))) =
        planeOrientation := (Equiv.eq_symm_apply _).2 hp
    refine ((_root_.Orientation.map_eq_iff_det_pos planeOrientation
      (chartFlip o a).toLinearEquiv hcard).2 ?_).trans ha.symm
    exact one_pos.trans_eq hdet.symm
  · rw [if_neg hp] at hdet
    have ha : (o.toFun a : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2))) =
        -planeOrientation :=
      (_root_.Orientation.eq_or_eq_neg _ _ hcard).resolve_left fun h => hp
        ((Equiv.eq_symm_apply _).1 h)
    refine ((_root_.Orientation.map_eq_neg_iff_det_neg planeOrientation
      (chartFlip o a).toLinearEquiv hcard).2 ?_).trans ha.symm
    exact hdet.trans_lt neg_one_lt_zero

/-- The identity of the surface keeps the orientation. -/
theorem preserves_diffeomorph :
    (orientation (_root_.SurfaceKnot.atlas o)).Preserves o (diffeomorph o) :=
  (Manifold.Orientation.preserves_iff _ _ _).2 fun a => ⟨(chartFlip o a).symm.toLinearEquiv,
    fun v => (DFunLike.congr_fun (mfderiv_diffeomorph o a) v).symm, map_chartFlip o a⟩

variable [CompactSpace N] [T2Space N] (K : SurfaceKnot N)

/-- **Every official surface-knot is the member of a family.** -/
theorem member_knotFamily (t : ℝ) :
    (member (knotFamily K) t).orientation.Preserves K.orientation (diffeomorph K.orientation) ∧
      (member (knotFamily K) t).toFun = K.toFun ∘ diffeomorph K.orientation :=
  ⟨preserves_diffeomorph K.orientation, rfl⟩

end Published2.Links.SurfaceKnot
