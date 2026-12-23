/-
Links in the 3-sphere that differ in a ball by the pictures of a crossing and of its smoothings.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Tetrahedron
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBall

/-!
# Skein triples of links

Three links in the 3-sphere agree off a ball, and in the ball they are the picture of a crossing and
of its two smoothings.  The ball is the unit ball of a chart of all of space, in which there is room
for a Hopf link beside it.

## Main definition

* `FurtherProofs.WebHomology.IsSkeinTriple`

## Main results

* `FurtherProofs.WebHomology.exists_squeeze`: space as an open ball.
* `FurtherProofs.WebHomology.exists_isSkeinTriple`: every ball has such a chart.
* `FurtherProofs.WebHomology.IsSkeinTriple.isHopfBall`: the Hopf link does not meet the links.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonFloer.CubeExample (isRayPoint_smul ballEquation_eq_zero_iff_ray)
open SingularCube (longArcs saddleTurn_symm_mem_longArcs)
open TightWeb
open InstantonWeb (ThreeSphere)

/-- The links `A j` in the 3-sphere are the same off a ball, and in the ball they are the three
pictures of a crossing and of its smoothings.  The ball is the unit ball of the chart `b` of all of
space.  The chart `φ` shows a ball beside it. -/
structure IsSkeinTriple (A : ZMod 3 → Set ThreeSphere) (b : Space → ThreeSphere)
    (φ : OpenPartialHomeomorph ThreeSphere Space) : Prop where
  isWeb (j : ZMod 3) : IsWeb (A j) ∅
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b
  injective : Injective b
  preserves : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) b
  mem_iff (j : ZMod 3) (q : Space) : b q ∈ A j ↔ (Knot.saddleTurn j).symm q ∈ longArcs
  sdiff_eq (i j : ZMod 3) : A i \ b '' closedBall 0 1 = A j \ b '' closedBall 0 1
  target_eq : φ.target = univ
  symm_apply (x : Space) : φ.symm x = b (x + EuclideanSpace.single 0 4)

/-- Outside of the unit ball the arcs are rays. -/
private theorem smul_mem_longArcs_iff {q : Space} (hq : 1 ≤ ‖q‖) {r : ℝ} (hr : 0 < r)
    (hrq : 1 ≤ ‖r • q‖) : r • q ∈ longArcs ↔ q ∈ longArcs :=
  (ballEquation_eq_zero_iff_ray (by nlinarith)).trans
    ((isRayPoint_smul hr q).trans (ballEquation_eq_zero_iff_ray (by nlinarith)).symm)

/-- **Space as an open ball.**  The map keeps the points of a smaller ball and the pictures of a
crossing. -/
theorem exists_squeeze {r s : ℝ} (hr : 1 ≤ r) (hrs : r < s) :
    ∃ ψ : Space → Space, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ ∧
        (∀ w, ‖ψ w‖ < s) ∧ (∀ w, ‖w‖ ≤ r → ψ w = w) ∧ ∀ j w,
          (Knot.saddleTurn j).symm (ψ w) ∈ longArcs ↔ (Knot.saddleTurn j).symm w ∈ longArcs := by
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hfix, hray⟩ :=
    Manifold.exists_radialSqueeze (E := Space) hr0.le hrs
  have hbij (w) : Bijective (fderiv ℝ ψ w) := by
    have h1 := ((hσ.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
        (by simp)).hasFDerivAt.comp w (hψ.differentiable (by simp) w).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id w).congr_of_eventuallyEq (.of_forall hσψ))
    have h3 : Injective (fderiv ℝ ψ w) :=
      LeftInverse.injective (g := fderiv ℝ σ (ψ w)) fun u => DFunLike.congr_fun h2 u
    exact ⟨h3, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w).toLinearMap) h3⟩
  have h0 : 0 < LinearMap.det (fderiv ℝ ψ 0 : Space →ₗ[ℝ] Space) := by
    have h1 : ψ =ᶠ[𝓝 0] id := Filter.eventually_of_mem (ball_mem_nhds _ hr0) fun v hv =>
      hfix v (mem_ball_zero_iff.1 hv).le
    rw [h1.fderiv_eq, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  have hψi : Injective ψ := LeftInverse.injective hσψ
  refine ⟨ψ, FloerLinks.Ball.isLocalDiffeomorph_of_bijective_fderiv hψ hbij, hψi,
    fun v => Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (FloerLinks.Ball.det_fderiv_pos_of_bijective isPreconnected_univ
        (hψ.continuous_fderiv (by simp)).continuousOn (fun x _ => hbij x) (mem_univ 0) h0
        (mem_univ v)), hψb, hfix, fun j w => ?_⟩
  rcases le_or_gt ‖w‖ r with hw | hw
  · rw [hfix w hw]
  · have h1 : 1 ≤ ‖ψ w‖ := hr.trans (not_le.1 fun h => hw.not_ge (hψi (hfix (ψ w) h) ▸ h)).le
    obtain ⟨c, hc, h⟩ := hray w
    rw [saddleTurn_symm_mem_longArcs j h1, saddleTurn_symm_mem_longArcs j (hr.trans hw.le), h]
    exact smul_mem_longArcs_iff (hr.trans hw.le) hc (h ▸ h1)

/-- **Every ball in which links are the pictures of a crossing** has a chart of all of space round
it.  The pictures are turned by one. -/
theorem exists_isSkeinTriple {A : ZMod 3 → Set ThreeSphere} (hA : ∀ j, IsWeb (A j) ∅)
    {b : Space → ThreeSphere} (hb : Skein.IsOrientedBall (Manifold.sphereOrientation 3) b)
    (hbA : ∀ j q, ‖q‖ ≤ 2 → (b q ∈ A j ↔ (Knot.saddleTurn j).symm q ∈ longArcs))
    (hA' : ∀ i j, A i \ b '' closedBall 0 1 = A j \ b '' closedBall 0 1) :
    ∃ b' φ, IsSkeinTriple (fun j => A (j + 2)) b' φ := by
  set c : Space → ThreeSphere := b ∘ Knot.thirdTurn
  have hc : Skein.IsOrientedBall (Manifold.sphereOrientation 3) c := hb.comp_thirdTurn
  have hci : InjOn c (closedBall 0 2) := hc.2.2.mono fun (p : Space) hp => fun k =>
    (PiLp.norm_apply_le p k).trans ((mem_closedBall_zero_iff.1 hp).trans (by norm_num))
  obtain ⟨ψ, hψ, hψi, hψo, hψ2, hψ1, hψA⟩ := exists_squeeze le_rfl one_lt_two
  have hcA (j : ZMod 3) (q : Space) (hq : ‖q‖ ≤ 2) :
      c q ∈ A (j + 2) ↔ (Knot.saddleTurn j).symm q ∈ longArcs := by
    refine (hbA _ _ ((Knot.thirdTurn.norm_map q).trans_le hq)).trans (iff_of_eq ?_)
    congr 1
    fin_cases j
    exacts [rfl, rfl, Knot.thirdTurn.symm_apply_apply q]
  have hball : (c ∘ ψ) '' closedBall 0 1 = b '' closedBall 0 1 := by
    rw [image_comp, (image_congr fun w hw => hψ1 w (mem_closedBall_zero_iff.1 hw)).trans
      (image_id _), image_comp, LinearIsometryEquiv.image_closedBall, map_zero]
  have hcψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (c ∘ ψ) := fun w =>
    (hψ w).comp (hg := hc.2.1.isLocalDiffeomorph hc.1 _)
  have hcψi : Injective (c ∘ ψ) := fun w w' h => hψi (hci
    (mem_closedBall_zero_iff.2 (hψ2 w).le) (mem_closedBall_zero_iff.2 (hψ2 w').le) h)
  have hτ : Topology.IsOpenEmbedding fun x => (c ∘ ψ) (x + EuclideanSpace.single 0 4) :=
    (hcψ.isLocalHomeomorph.isOpenEmbedding_of_injective hcψi).comp
      (Homeomorph.addRight (EuclideanSpace.single 0 4 : Space)).isOpenEmbedding
  exact ⟨c ∘ ψ, (hτ.toOpenPartialHomeomorph _).symm, {
    isWeb j := hA _
    isLocalDiffeomorph := hcψ
    injective := hcψi
    preserves := hc.2.1.comp hψo (hc.1.mdifferentiable (by simp))
      (hψ.contMDiff.mdifferentiable (by simp))
    mem_iff j q := (hcA j _ (hψ2 q).le).trans (hψA j q)
    sdiff_eq i j := hball ▸ hA' _ _
    target_eq := rfl
    symm_apply x := rfl }⟩

/-- The links do not meet the larger ball beside the ball. -/
theorem IsSkeinTriple.apply_notMem {A : ZMod 3 → Set ThreeSphere} {b : Space → ThreeSphere}
    {φ : OpenPartialHomeomorph ThreeSphere Space} (h : IsSkeinTriple A b φ) (j : ZMod 3) {q : Space}
    (hq : ‖q - EuclideanSpace.single 0 4‖ ≤ 5 / 4) : b q ∉ A j := fun h1 => by
  have h2 (i : Fin 3) := (PiLp.norm_apply_le (q - EuclideanSpace.single 0 4) i).trans hq
  have h3 := abs_le.1 (h2 0)
  have h4 := abs_le.1 (h2 1)
  simp only [PiLp.sub_apply, PiLp.single_apply, if_true] at h3
  simp only [PiLp.sub_apply, PiLp.single_apply, one_ne_zero, if_false, sub_zero] at h4
  have h5 : 1 ≤ ‖q‖ := (by linarith : 1 ≤ q 0).trans
    ((le_abs_self _).trans (PiLp.norm_apply_le q 0))
  rw [h.mem_iff, saddleTurn_symm_mem_longArcs j h5] at h1
  have h6 := ((ballEquation_eq_zero_iff_ray (by nlinarith)).1 h1).1
  nlinarith

/-- **The Hopf link beside the ball** does not meet the links. -/
theorem IsSkeinTriple.isHopfBall {A : ZMod 3 → Set ThreeSphere} {b : Space → ThreeSphere}
    {φ : OpenPartialHomeomorph ThreeSphere Space} (h : IsSkeinTriple A b φ) (j : ZMod 3) :
    IsHopfBall (Manifold.sphereOrientation 3) (A j) φ := by
  have h1 : (φ.symm : Space → ThreeSphere) = b ∘ fun x => x + EuclideanSpace.single 0 4 :=
    funext h.symm_apply
  have h0 : ContDiff ℝ ∞ fun x : Space => x + EuclideanSpace.single 0 4 :=
    contDiff_id.add contDiff_const
  have h0' (x : Space) : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (fun x => x + EuclideanSpace.single 0 4) x := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [fderiv_add_const, fderiv_fun_id]
    exact (LinearMap.det_id (A := ℝ) (M := Space)).ge.trans_lt' one_pos
  have h2 (x : Space) : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.sphereOrientation 3) φ.symm x := by
    rw [h1]
    exact (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.preserves _).comp (h0' x)
      (h.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
      (h0.contMDiff.mdifferentiable (by simp) _)
  have h3 : ContMDiff (𝓡 3) (𝓡 3) ∞ φ.symm := h1 ▸ h.isLocalDiffeomorph.contMDiff.comp h0.contMDiff
  have h4 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ.symm :=
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 h2).isLocalDiffeomorph h3
  exact {
    contMDiffOn := Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt (j := φ.symm) fun x _ => h4 x
    contMDiffOn_symm := h3.contMDiffOn
    preservesAt _ := h2 _
    closedBall_subset := h.target_eq ▸ subset_univ _
    disjoint := by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ h3
      refine h.apply_notMem j ?_ (h.symm_apply x ▸ h3)
      rw [add_sub_cancel_right]
      exact (mem_closedBall_zero_iff.1 hx).trans (by norm_num) }

end FurtherProofs.WebHomology
