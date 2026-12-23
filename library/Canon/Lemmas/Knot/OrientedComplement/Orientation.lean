/-
Local degree one of the radial extension and in the stereographic chart of the 3-sphere.
-/
import Canon.Knot.Stereographic
import Canon.Topology.OrientationPreserving
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Topology.SphereSmoothOrientation
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Canon.Lemmas.Port.Knot.PeripheralSystem.OrientedSphereHomeomorph

/-!
# The orientation of the 3-sphere in the topological category

`Sphere.IsOrientationPreserving` asks the radial extension to have local degree one in `ℝ⁴`,
`Port.IsOrientationPreservingEmbedding` asks the expression in the stereographic chart to have
local degree one in `ℝ³`. An open embedding with the first property has the second: after an
isotopy of the sphere it is smooth near the given point, and there both properties are the sign
of one determinant. In particular an orientation-preserving homeomorphism of knot complements
is one in the sense of `Port.IsOrientationPreservingComplementMap`.
-/

noncomputable section

open Set Metric Topology Filter Port SphereThree
open scoped Manifold ContDiff unitInterval

namespace Knot.SphereChart

/-- A map `F` of the sphere that is `g` in the stereographic chart and whose radial extension has
local degree one at a point has a positive Jacobian determinant in the chart there. -/
theorem det_fderiv_pos_of_radial {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ O)
    (hg : ContDiffOn ℝ ∞ g O) (hdet : LinearMap.det (fderiv ℝ g a).toLinearMap ≠ 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : _root_.IsOrientationPreservingAt (fun y : EuclideanSpace ℝ (Fin 4) =>
        ‖y‖ • (toSphereThree (g (ofSphereThree (Manifold.SphereCone.radial v y))) :
          EuclideanSpace ℝ (Fin 4)))
        (toSphereThree a : EuclideanSpace ℝ (Fin 4))) :
    0 < LinearMap.det (fderiv ℝ g a).toLinearMap := by
  have hb : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ g a (EuclideanSpace.single j (1 : ℝ))) =
        LinearMap.det (fderiv ℝ g a).toLinearMap := by
    have h1 := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (fderiv ℝ g a).toLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [Module.Basis.det_self, mul_one] at h1
    rw [← h1]
    congr 1
    funext j
    simp
  rcases hdet.lt_or_gt with hneg | hpos
  swap
  · exact hpos
  exfalso
  have hn := Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg (f := g) (x := a)
    (by rw [hb]; exact hneg)
  have hgd : MDifferentiableAt (𝓡 3) (𝓡 3) g a :=
    ((hg.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).mdifferentiableAt
  have hσ : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) toSphereThree y := fun y =>
    (contMDiff_toSphereThree y).mdifferentiableAt (by simp)
  set F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun
      q => toSphereThree (g (ofSphereThree q)) with hF
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := toSphereThree '' O with hW
  have hWo : IsOpen W := isOpenEmbedding_toSphereThree.isOpenMap O hO
  have hWs : ∀ q ∈ W, q ≠ northPole ∧ ofSphereThree q ∈ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨toSphereThree_ne_northPole y, by rwa [ofSphereThree_toSphereThree]⟩
  have hFd : ∀ q ∈ W, MDifferentiableAt (𝓡 3) (𝓡 3) F q := fun q hq =>
    (hσ _).comp q
      (((hg.contDiffAt (hO.mem_nhds (hWs q hq).2)).differentiableAt
        (by simp)).mdifferentiableAt.comp q
        ((contMDiffOn_ofSphereThree.contMDiffAt
          (isOpen_compl_singleton.mem_nhds (hWs q hq).1)).mdifferentiableAt (by simp)))
  have hchart : toSphereThree = Knot.stereoInv := by
    funext x
    refine Subtype.ext ?_
    rw [Knot.stereoInv_apply, Knot.norm_sq_eq_sum_three]
    rfl
  have hσo : ∀ y, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      toSphereThree y := hchart ▸ Knot.preserves_stereoInv
  have haW : toSphereThree a ∈ W := mem_image_of_mem _ ha
  -- in the chart the map reverses, so it reverses on the sphere
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.sphereOrientation 3)
      (F ∘ toSphereThree) a := by
    have := (hσo (g a)).neg.comp hn (hσ _) hgd
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [hF, ofSphereThree_toSphereThree]
  have h2 : (Manifold.sphereOrientation 3).PreservesAt (-Manifold.sphereOrientation 3) F
      (toSphereThree a) := (hσo a).of_comp_right h1 (hFd _ haW) (hσ a)
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) F (toSphereThree a)) := by
    obtain ⟨A, hA, -⟩ := id h2
    exact fun u w e => A.injective ((hA u).trans (e.trans (hA w).symm))
  exact ((Sphere.isOrientationPreservingAt_norm_smul_comp_radial_iff 3 v (f := F) (hFd _ haW)
    (eventually_of_mem (hWo.mem_nhds haW) fun q hq => (hFd q hq).continuousAt) hinj).1 h).not_neg h2

/-- An open embedding of an open subset of the sphere whose radial extension has local degree one
has local degree one in the stereographic chart. -/
theorem isOrientationPreservingAt_chartExpression
    {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) {f : U → V}
    (hf : IsOpenEmbedding fun q => (f q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ho : Sphere.IsOrientationPreserving f)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : toSphereThree a ∈ U)
    (hN : (f ⟨toSphereThree a, ha⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ northPole) :
    Port.IsOrientationPreservingAt
        (chartExpression fun q => (f q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) a := by
  classical
  set H : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun
      q => if hq : q ∈ U then (f ⟨q, hq⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) else northPole
      with hH
  have hHe : ∀ q (hq : q ∈ U), H q = f ⟨q, hq⟩ := fun q hq => by simp [hH, hq]
  have hHc : ContinuousOn H U :=
    continuousOn_iff_continuous_domRestrict.2 <| hf.continuous.congr fun q => (hHe q q.2).symm
  set P : Set (EuclideanSpace ℝ (Fin 3)) := toSphereThree ⁻¹' U with hP
  have hPo : IsOpen P := hU.preimage continuous_toSphereThree
  have hHσ : ContinuousOn (fun x => H (toSphereThree x)) P :=
    hHc.comp continuous_toSphereThree.continuousOn fun x hx => hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hHσ.isOpen_inter_preimage hPo (isOpen_ne (x := northPole))) a ⟨ha, by
      change H (toSphereThree a) ≠ northPole
      rwa [hHe _ ha]⟩
  let j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := OpenPartialHomeomorph.univBall a r
  have hj : IsOpenEmbedding j := (OpenPartialHomeomorph.univBall a r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)
  have hj0 : j 0 = a := OpenPartialHomeomorph.univBall_apply_zero a r
  let B : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toPartialEquiv := (OpenPartialHomeomorph.univBall a r).toPartialEquiv
      open_source := (OpenPartialHomeomorph.univBall a r).open_source
      open_target := (OpenPartialHomeomorph.univBall a r).open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rw [OpenPartialHomeomorph.univBall_target _ hr]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  have hmem : ∀ x, j x ∈ ball a r := fun x => by
    have h := (OpenPartialHomeomorph.univBall a r).map_source (x := x) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at h
  set k : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => f
      ⟨toSphereThree (j x), (hball (hmem x)).1⟩ with hk
  have hko : IsOpenEmbedding k := by
    let lift : EuclideanSpace ℝ (Fin 3) → U := fun x => ⟨toSphereThree (j x), (hball (hmem x)).1⟩
    have hlift : IsOpenEmbedding lift := IsOpenEmbedding.of_comp lift
      hU.isOpenEmbedding_subtypeVal (isOpenEmbedding_toSphereThree.comp hj)
    exact hf.comp hlift
  have hkH : ∀ x, k x = H (toSphereThree (j x)) := fun x => (hHe _ _).symm
  have hkN : ∀ x, k x ≠ northPole := fun x => hkH x ▸ (hball (hmem x)).2
  -- straighten the embedding near the point by an isotopy
  obtain ⟨Φ, hΦi, ⟨L, -, hL, hΦid⟩, hΦ⟩ := exists_areIsotopic_isLocalDiffeomorphAt
    Smoothing.handleStraightens IsOpenEmbedding.id
    (fun x => (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x)
    hko hkN (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3))))
  have hΦN : Φ northPole = northPole := hΦid _ fun hn => by
    obtain ⟨x, hx⟩ := hL hn
    exact hkN x hx
  obtain ⟨D, hD0, hDf⟩ := hΦ 0 rfl
  set O : Set (EuclideanSpace ℝ (Fin 3)) := ball a r ∩ B.symm ⁻¹' D.source with hO
  have hOo : IsOpen O := by
    rw [hO, ← OpenPartialHomeomorph.univBall_target a hr]
    exact B.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage B.open_target D.open_source
  have hsymm : ∀ x ∈ ball a r, j (B.symm x) = x := fun x hx => B.right_inv (by
    change x ∈ (OpenPartialHomeomorph.univBall a r).target
    rwa [OpenPartialHomeomorph.univBall_target _ hr])
  have hB0 : B.symm a = 0 := by
    rw [← hj0]
    exact B.left_inv (by simp [B])
  have haO : a ∈ O := ⟨mem_ball_self hr, by rw [mem_preimage, hB0]; exact hD0⟩
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ofSphereThree
      (Φ (H (toSphereThree x))) with hg
  have hne : ∀ x ∈ O, Φ (H (toSphereThree x)) ≠ northPole := fun x hx h =>
    (hball hx.1).2 (Φ.injective (h.trans hΦN.symm))
  have hgD : ∀ x ∈ O, Φ (H (toSphereThree x)) = D (B.symm x) := fun x hx => by
    rw [← hDf hx.2, Function.comp_apply, hkH, hsymm x hx.1]
  have hgs : ContDiffOn ℝ ∞ g O := by
    have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => D (B.symm x)) O :=
      D.contMDiffOn_toFun.comp (B.contMDiffOn_invFun.mono (by
        rw [hO, show B.target = ball a r from OpenPartialHomeomorph.univBall_target a hr]
        exact inter_subset_left)) fun x hx => hx.2
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_ofSphereThree.comp h1 fun x hx => by
      change D (B.symm x) ≠ northPole
      rw [← hgD x hx]; exact hne x hx).congr fun x hx => congrArg ofSphereThree (hgD x hx))
  have hga : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hgs.contDiffAt (hOo.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ g a) := by
    set m : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) := fun q => j
        (D.symm q)
    have hav : toSphereThree (g a) = D (B.symm a) := by
      rw [← hgD a haO]
      exact toSphereThree_ofSphereThree (hne a haO)
    have hm : ContDiffAt ℝ ∞ (fun y => m (toSphereThree y)) (g a) := by
      have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ m (toSphereThree (g a)) := by
        rw [hav]
        exact OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt.comp _
          (D.contMDiffOn_invFun.contMDiffAt (D.open_target.mem_nhds (D.map_source (by
            rw [hB0]; exact hD0))))
      exact contMDiffAt_iff_contDiffAt.1 (hs.comp (g a) contMDiff_toSphereThree.contMDiffAt)
    have hcomp : (fun y => m (toSphereThree y)) ∘ g =ᶠ[𝓝 a] id :=
      eventually_of_mem (hOo.mem_nhds haO) fun x hx => by
        change m (toSphereThree (ofSphereThree (Φ (H (toSphereThree x))))) = x
        rw [toSphereThree_ofSphereThree (hne x hx), hgD x hx]
        change j (D.symm (D (B.symm x))) = x
        rw [show D.symm (D (B.symm x)) = B.symm x from D.left_inv hx.2, hsymm x hx.1]
    have hd := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp a (hm.differentiableAt (by simp)) hga.differentiableAt, fderiv_id] at hd
    exact fun u w huw => by
      simpa [huw] using (congrArg (fun T => T u) hd).symm.trans
        ((congrArg (fderiv ℝ (fun y => m (toSphereThree y)) (g a)) huw).trans
          (congrArg (fun T => T w) hd))
  have hdne : LinearMap.det (fderiv ℝ g a).toLinearMap ≠ 0 := fun h0 =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hinj)
  -- the radial extension of the straightened map has local degree one
  have hdet : 0 < LinearMap.det (fderiv ℝ g a).toLinearMap := by
    obtain ⟨T, hT, hT0, hT1⟩ := id hΦi
    have hΦu : Sphere.IsOrientationPreserving
        (fun q : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
            (⟨Φ q, mem_univ _⟩ : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) := by
      refine Sphere.isOrientationPreserving_of_isotopy isOpen_univ
        (h := fun p => (T (p.2, p.1)).2)
        (continuous_snd.comp (T.continuous.comp (continuous_snd.prodMk continuous_fst)))
        (fun t x y e => ?_) (fun x => by simp [hT0]) fun q => by simp [hT1]
      exact (Prod.ext_iff.1 (T.injective
        (Prod.ext ((hT (t, x)).trans (hT (t, y)).symm) e))).2
    have hf' : Sphere.IsOrientationPreserving
        (fun q : U => (⟨f q, mem_univ _⟩ : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
        :=
      ho.restrict subset_rfl _ fun q => rfl
    set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := toSphereThree '' O with hW
    have hWo : IsOpen W := isOpenEmbedding_toSphereThree.isOpenMap O hOo
    have hWU : W ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hball hy.1).1
    have hr' : Sphere.IsOrientationPreserving
        (fun q : W => (⟨toSphereThree (g (ofSphereThree q)), mem_univ _⟩ :
            (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) := by
      refine (hΦu.comp isOpen_univ hf').restrict hWU _ fun q => ?_
      obtain ⟨_, y, hy, rfl⟩ := q
      change (toSphereThree (ofSphereThree (Φ (H (toSphereThree
        (ofSphereThree (toSphereThree y)))))) : EuclideanSpace ℝ (Fin 4)) = _
      rw [ofSphereThree_toSphereThree, toSphereThree_ofSphereThree (hne y hy),
        hHe _ (hball hy.1).1]
      rfl
    have haW : toSphereThree a ∈ interior W :=
      hWo.interior_eq.symm ▸ mem_image_of_mem _ haO
    exact det_fderiv_pos_of_radial hOo haO hgs hdne northPole
      ((Sphere.isOrientationPreserving_iff_of_radial fun p s hs =>
        Sphere.norm_smul_comp_radial_smul northPole
          (fun q => toSphereThree (g (ofSphereThree q))) p hs).1 hr' _ haW)
  let e := (fderiv ℝ g a).toContinuousLinearEquivOfDetNeZero hdne
  have hgo : Port.IsOrientationPreservingAt g a :=
    (isOrientationPreservingAt_iff_det_pos (L := e) (by simpa [e] using hga)
      (eventually_of_mem (hOo.mem_nhds haO) fun x hx =>
        hgs.continuousOn.continuousAt (hOo.mem_nhds hx))).2 (by simpa [e] using hdet)
  -- undo the isotopy
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => ofSphereThree
      (Φ.symm (toSphereThree y)) with hG
  have hGg : ∀ x ∈ O, Φ.symm (toSphereThree (g x)) = H (toSphereThree x) := fun x hx => by
    rw [hg, toSphereThree_ofSphereThree (hne x hx), Φ.symm_apply_apply]
  have hGa : Φ.symm (toSphereThree (g a)) ≠ northPole := by
    rw [hGg a haO]
    exact (hball haO.1).2
  have hGo : Port.IsOrientationPreservingAt G (g a) := by
    have h := (show AreIsotopic (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) Φ.symm
        from
      hΦi.symm_congr).isOrientationPreservingEmbedding.2.2 (g a) (mem_univ _) hGa
    have e' : chartExpression
        (fun q : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) => Φ.symm q) = G :=
      funext fun y => by simp [chartExpression, G]
    rwa [e'] at h
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := {y | Φ.symm (toSphereThree y) ≠ northPole} with hQ
  have hQo : IsOpen Q := isOpen_ne_fun (Φ.symm.continuous.comp continuous_toSphereThree)
    continuous_const
  have hQc : ContinuousOn G Q := continuousOn_ofSphereThree.comp
    (Φ.symm.continuous.comp continuous_toSphereThree).continuousOn fun y hy => hy
  have hQi : InjOn G Q := fun x hx y hy e => toSphereThree_injective <| Φ.symm.injective <| by
    rw [← toSphereThree_ofSphereThree hx, ← toSphereThree_ofSphereThree hy]
    exact congrArg toSphereThree e
  refine IsOrientationPreservingAt.congr_of_eventuallyEq
    (hGo.comp hgo (hgs.continuousOn.continuousAt (hOo.mem_nhds haO))
      (eventually_of_mem (hQo.mem_nhds hGa) fun y hy => hQc.continuousAt (hQo.mem_nhds hy)) ?_)
    (eventually_of_mem (hOo.mem_nhds haO) fun x hx => ?_)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hQo.mem_nhds hGa), self_mem_nhdsWithin]
      with y hy hne' e using hne' (hQi hy hGa e)
  · change ofSphereThree (Φ.symm (toSphereThree (g x))) = _
    rw [hGg x hx, chartExpression, dif_pos (show toSphereThree x ∈ U from (hball hx.1).1),
      hHe _ (hball hx.1).1]

/-- An open embedding of an open subset of the sphere whose radial extension has local degree one
is an orientation-preserving embedding in the stereographic chart. -/
theorem isOrientationPreservingEmbedding_of_sphere
    {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) {f : U → V}
    (hf : IsOpenEmbedding fun q => (f q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ho : Sphere.IsOrientationPreserving f) :
    IsOrientationPreservingEmbedding fun q => (f q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨hU, hf, fun _ hp hN => isOrientationPreservingAt_chartExpression hU hf ho hp hN⟩

/-- An orientation-preserving homeomorphism of the complements of two closed subsets of the
sphere preserves orientation in the stereographic chart. -/
theorem isOrientationPreservingComplementMap_of_sphere
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsClosed A)
    (hB : IsClosed B) {e : ↥Aᶜ ≃ₜ ↥Bᶜ} (ho : Sphere.IsOrientationPreserving e) :
    IsOrientationPreservingComplementMap e :=
  isOrientationPreservingEmbedding_of_sphere hA.isOpen_compl
    (hB.isOpen_compl.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding) ho

end Knot.SphereChart
