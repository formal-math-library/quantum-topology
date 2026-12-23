import Canon.Lemmas.Manifold.HalfLineDeriv
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CGP.SphereFrame
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Polar coordinates of space

The map `(s, y) ↦ (1 - s) y` from `ℝ × S²` to space is a local diffeomorphism for `s < 1`; it
sends the sphere `s = 0` to the unit sphere and the lines `y = const` to the radii.  Read on the
half-line, it is the radial collar of the unit ball.

## Main definitions and results

* `FurtherProofs.DInvariant.CGP.UnitBall.polarMap`: the map.
* `FurtherProofs.DInvariant.CGP.UnitBall.isLocalDiffeomorphAt_polarMap`,
  `FurtherProofs.DInvariant.CGP.UnitBall.injOn_polarMap`: it is an injective local diffeomorphism
  for `s < 1`.
* `FurtherProofs.DInvariant.CGP.UnitBall.preservesAt_neg_polarMap`: on the half-line it reverses
  orientation. -/

open scoped Manifold ContDiff Topology

open Set BordismB FurtherProofs.DInvariant.BordismB

noncomputable section

namespace FurtherProofs.DInvariant.CGP.UnitBall

/-- Polar coordinates of space around the origin, with the radius `1 - s`: the point at
depth `s` under the point `y` of the unit sphere. -/
def polarMap (p : ℝ × (ClosedOrientedManifold.sphere 2).carrier) : EuclideanSpace ℝ (Fin 3) :=
  (1 - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3))

/-- The polar formula `(s, v) ↦ (1 - s) • v` is smooth on `ℝ × ℝ³`. -/
theorem contMDiff_polarAux :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 - q.1) • q.2) := by
  rw [contMDiff_iff]
  refine ⟨by fun_prop, fun x y => ContDiff.contDiffOn ?_⟩
  exact (contDiff_const.sub contDiff_fst).smul contDiff_snd

/-- The inclusion of the cylinder `ℝ × S²` into `ℝ × ℝ³` is smooth. -/
theorem contMDiff_prod_coe_sphere :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier =>
        (p.1, (p.2.1 : EuclideanSpace ℝ (Fin 3)))) :=
  contMDiff_fst.prodMk
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp contMDiff_snd)

/-- The polar map is smooth. -/
theorem contMDiff_polarMap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ polarMap :=
  contMDiff_polarAux.comp contMDiff_prod_coe_sphere

/-- A point of the unit sphere has norm one. -/
theorem norm_coe_sphere (y : (ClosedOrientedManifold.sphere 2).carrier) :
    ‖(y.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 y.2

/-- The distance to the origin of the point at depth `s < 1` is `1 - s`. -/
theorem norm_polarMap {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1 < 1) :
    ‖polarMap p‖ = 1 - p.1 := by
  rw [polarMap, norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The point at depth `s < 1` is not the origin. -/
theorem polarMap_ne_zero {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1 < 1) :
    polarMap p ≠ 0 := by
  rw [← norm_pos_iff, norm_polarMap hp]
  linarith

/-- The polar map is injective for `s < 1`. -/
theorem injOn_polarMap : InjOn polarMap {p | p.1 < 1} := by
  intro p hp q hq h
  have hp' : p.1 < 1 := hp
  have hq' : q.1 < 1 := hq
  have h1 : 1 - p.1 = 1 - q.1 := by rw [← norm_polarMap hp', ← norm_polarMap hq', h]
  have h2 : p.1 = q.1 := by linarith
  have h3 : (1 - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)) =
      (1 - p.1) • (q.2.1 : EuclideanSpace ℝ (Fin 3)) := by
    have h4 : (1 - q.1) • (q.2.1 : EuclideanSpace ℝ (Fin 3)) = polarMap q := rfl
    have h5 : (1 - p.1) • (p.2.1 : EuclideanSpace ℝ (Fin 3)) = polarMap p := rfl
    rw [h5, h, ← h4, h1]
  exact Prod.ext h2 (Subtype.ext (smul_right_injective _ (by linarith : (1 - p.1) ≠ 0) h3))

/-- The direction `v / ‖v‖` of a vector of space as a point of the unit sphere; by convention
the direction of `0` is the first basis vector. -/
def dir (v : EuclideanSpace ℝ (Fin 3)) : (ClosedOrientedManifold.sphere 2).carrier :=
  if h : v = 0 then
    (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  else
    (⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The direction of a non-zero vector, as a vector. -/
theorem coe_dir {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ((dir v).1 : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := by
  simp [dir, hv]

/-- The direction of a positive multiple of a point of the sphere is that point. -/
theorem dir_smul_coe {c : ℝ} (hc : 0 < c) (y : (ClosedOrientedManifold.sphere 2).carrier) :
    dir (c • (y.1 : EuclideanSpace ℝ (Fin 3))) = y := by
  have hy : (y.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [← norm_pos_iff, norm_coe_sphere]
    exact one_pos
  have hne : c • (y.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := smul_ne_zero hc.ne' hy
  apply Subtype.ext
  rw [coe_dir hne, norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- The map `v ↦ v / ‖v‖` is smooth away from the origin. -/
theorem contDiffAt_inv_norm_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖⁻¹ • w) v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul contDiffAt_id

/-- The direction map is smooth away from the origin, as a map into the sphere. -/
theorem contMDiffAt_dir {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ dir v := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{w | w ≠ 0}, isOpen_ne⟩
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun w : U => ‖(w : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 3))) := by
    intro w
    refine (contMDiffAt_subtype_iff (I := 𝓡 3) (I' := 𝓡 3) (U := U)
      (f := fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖⁻¹ • w) (x := w)).2 ?_
    exact (contDiffAt_inv_norm_smul w.2).contMDiffAt
  have hmem : ∀ w : U, ‖(w : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro w
    have hw : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 := w.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have h : ContMDiff (𝓡 3) (𝓡 2) ∞ (Set.codRestrict _ _ hmem) :=
    ContMDiff.codRestrict_sphere (n := 2) hg hmem
  have heq : (fun w : U => dir (w : EuclideanSpace ℝ (Fin 3))) = Set.codRestrict _ _ hmem := by
    funext w
    have hw : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 := w.2
    apply Subtype.ext
    rw [coe_dir hw]
    rfl
  have h2 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun w : U => dir (w : EuclideanSpace ℝ (Fin 3)))
      ⟨v, hv⟩ := by
    rw [heq]
    exact h _
  exact (contMDiffAt_subtype_iff (I := 𝓡 3) (I' := 𝓡 2) (U := U) (f := dir)
    (x := ⟨v, hv⟩)).1 h2

/-- The inverse of the polar coordinates of space: `v ↦ (1 - ‖v‖, v / ‖v‖)`. -/
def polarInv (v : EuclideanSpace ℝ (Fin 3)) : ℝ × (ClosedOrientedManifold.sphere 2).carrier :=
  (1 - ‖v‖, dir v)

/-- The inverse polar map undoes the polar coordinates at depth `s < 1`. -/
theorem polarInv_polarMap {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1 < 1) :
    polarInv (polarMap p) = p := by
  refine Prod.ext ?_ ?_
  · simp only [polarInv]
    rw [norm_polarMap hp]
    ring
  · simp only [polarInv]
    exact dir_smul_coe (by linarith) p.2

/-- The polar coordinates undo the inverse polar map away from the origin. -/
theorem polarMap_polarInv {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    polarMap (polarInv v) = v := by
  simp only [polarMap, polarInv]
  rw [coe_dir hv, sub_sub_cancel, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- The inverse polar map is smooth away from the origin. -/
theorem contMDiffAt_polarInv {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ polarInv v := by
  refine ContMDiffAt.prodMk ?_ (contMDiffAt_dir hv)
  exact (contDiffAt_const.sub (contDiffAt_norm ℝ hv)).contMDiffAt

/-- The polar coordinates of space as a partial diffeomorphism from the cylinder `ℝ × S²` to
space: they carry the depths `s < 1` onto the complement of the origin, with inverse
`polarInv`. -/
def polarPartialDiffeomorph :
    PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3)
      (ℝ × (ClosedOrientedManifold.sphere 2).carrier) (EuclideanSpace ℝ (Fin 3)) ∞ where
  toFun := polarMap
  invFun := polarInv
  source := {p | p.1 < 1}
  target := {v | v ≠ 0}
  map_source' _ hp := polarMap_ne_zero hp
  map_target' v hv := by
    have h : 0 < ‖v‖ := norm_pos_iff.2 hv
    change 1 - ‖v‖ < 1
    linarith
  left_inv' _ hp := polarInv_polarMap hp
  right_inv' _ hv := polarMap_polarInv hv
  open_source := isOpen_lt continuous_fst continuous_const
  open_target := isOpen_ne
  contMDiffOn_toFun := contMDiff_polarMap.contMDiffOn
  contMDiffOn_invFun _ hv := (contMDiffAt_polarInv hv).contMDiffWithinAt

/-- The polar map is a local diffeomorphism for `s < 1`. -/
theorem isLocalDiffeomorphAt_polarMap {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p.1 < 1) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ polarMap p :=
  ⟨polarPartialDiffeomorph, hp, fun _ _ => rfl⟩

/-- The derivative of the polar formula `(t, v) ↦ (1 - t) • v` on `ℝ × ℝ³`. -/
theorem hasFDerivAt_polarAux (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 - q.1) • q.2)
      ((1 - s) • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
        (-(ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).smulRight y) (s, y) := by
  have hc : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => 1 - q.1)
      (-(ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (s, y) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)) (p := (s, y))).const_sub 1
  exact hc.smul hasFDerivAt_snd

/-- The differential of the polar coordinates read on the half-line, at the point `(u, y)` of
depth `s`: a tangent vector `(x, w)` goes to `(1 - s) • dι w - x 0 • y`, where `dι` is the
differential of the inclusion of the sphere into space. -/
theorem mfderiv_polarMap_halfLine (u : EuclideanHalfSpace 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) (x : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3)
        (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
          polarMap (q.1.1 0, q.2)) (u, y)
        ((x, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      (1 - u.1 0) • mvfderiv (𝓡 2)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) y w -
        x 0 • (y.1 : EuclideanSpace ℝ (Fin 3)) := by
  have hG := Manifold.hasMFDerivAt_comp_halfLineCoord_prod
    (F := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 - q.1) • q.2)
    ((u, (y.1 : EuclideanSpace ℝ (Fin 3))) : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3))
    (hasFDerivAt_polarAux (Manifold.halfLineCoord u) y.1)
  have hι : MDifferentiableAt (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      y :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
      (by simp)
  have hΨ : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 3))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3))) (u, y)
      ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) u).prodMap
        (mfderiv (𝓡 2) (𝓡 3)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) y)) :=
    HasMFDerivAt.prodMap (p := (u, y)) (hasMFDerivAt_id u) hι.hasMFDerivAt
  have hid : mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := mfderiv_id
  rw [hid] at hΨ
  have hcomp := HasMFDerivAt.comp (x := (u, y))
    (g := fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3) =>
      (1 - Manifold.halfLineCoord q.1) • q.2)
    (f := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3))) hG hΨ
  have hfun : (fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3) =>
        (1 - Manifold.halfLineCoord q.1) • q.2) ∘
      Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) =
      fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        polarMap (q.1.1 0, q.2) := rfl
  rw [hfun] at hcomp
  have h := DFunLike.congr_fun hcomp.mfderiv
    ((x, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  refine h.trans ?_
  change (1 - u.1 0) • mvfderiv (𝓡 2)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) y w + (-(x 0)) • (y.1 : EuclideanSpace ℝ (Fin 3)) =
      (1 - u.1 0) • mvfderiv (𝓡 2)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) y w - x 0 • (y.1 : EuclideanSpace ℝ (Fin 3))
  rw [neg_smul]
  exact (sub_eq_add_neg _ _).symm

/-- The product orientation of a line and a plane: if `e` is a basis vector of the line `E`
and `f` a basis of the plane `F`, then the product of their orientations is the orientation of
any basis of `E × F` whose vectors are `(e, 0)`, `(0, f 0)` and `(0, f 1)`, in this order. -/
theorem prod_orientation_of_finrank_one_two {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hE : Module.finrank ℝ E = 1) (hF : Module.finrank ℝ F = 2)
    (hn : Module.finrank ℝ (E × F) = 3) (e : Module.Basis (Fin 1) ℝ E)
    (f : Module.Basis (Fin 2) ℝ F) (b : Module.Basis (Fin 3) ℝ (E × F))
    (h0 : b 0 = (e 0, 0)) (h1 : b 1 = (0, f 0)) (h2 : b 2 = (0, f 1)) :
    Orientation.prod (e.reindex (finCongr hE.symm)).orientation
        (f.reindex (finCongr hF.symm)).orientation =
      (b.reindex (finCongr hn.symm)).orientation := by
  rw [Orientation.prod_basis_orientation]
  congr 1
  apply Module.Basis.eq_of_apply_eq
  intro k
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  rcases h : (Orientation.finSumFinrankEquiv ℝ E F).symm k with i | j
  · have hk : k = Orientation.finSumFinrankEquiv ℝ E F (Sum.inl i) := by
      rw [← h, Equiv.apply_symm_apply]
    have hi : (i : ℕ) = 0 := by
      have := i.2
      omega
    have hk0 : (finCongr hn.symm).symm k = 0 := by
      apply Fin.ext
      rw [hk]
      simp [Orientation.finSumFinrankEquiv, hi]
    rw [hk0, h0, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, Module.Basis.reindex_apply,
      LinearMap.inl_apply]
    exact congrArg (fun x => (e x, (0 : F))) (Subsingleton.elim _ _)
  · have hk : k = Orientation.finSumFinrankEquiv ℝ E F (Sum.inr j) := by
      rw [← h, Equiv.apply_symm_apply]
    have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by
      have := j.2
      omega
    rcases hj with hj | hj
    · have hk1 : (finCongr hn.symm).symm k = 1 := by
        apply Fin.ext
        rw [hk]
        simp [Orientation.finSumFinrankEquiv, hj, hE]
      rw [hk1, h1, Module.Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, Module.Basis.reindex_apply,
        LinearMap.inr_apply]
      exact congrArg (fun x => ((0 : E), f x)) (Fin.ext (by simp [hj]))
    · have hk2 : (finCongr hn.symm).symm k = 2 := by
        apply Fin.ext
        rw [hk]
        simp [Orientation.finSumFinrankEquiv, hj, hE]
      rw [hk2, h2, Module.Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, Module.Basis.reindex_apply,
        LinearMap.inr_apply]
      exact congrArg (fun x => ((0 : E), f x)) (Fin.ext (by simp [hj]))

/-- The product of the half-line and the plane has dimension three. -/
theorem finrank_halfLine_prod_plane :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- Read on the half-line, polar coordinates reverse orientation: the half-line points into
the ball, and the sphere is oriented with the outward normal first. -/
theorem preservesAt_neg_polarMap
    {p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1.1 0 < 1) :
    (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).PreservesAt
      (-(Manifold.Orientation.euclidean 3))
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        polarMap (q.1.1 0, q.2)) p := by
  obtain ⟨u, y⟩ := p
  have hu : u.1 0 < 1 := hp
  have hne : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  -- a positive basis of the tangent plane of the sphere
  let oy : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Manifold.sphereOrientation 2).toFun y
  let c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation oy
  have hc : c.orientation = oy := Module.Basis.orientation_adjustToOrientation _ _
  let c' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    c.reindex (finCongr finrank_euclideanSpace_fin)
  let e : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
    (e.prod c').reindex finSumFinEquiv
  have hb0 : b 0 = (e 0, 0) := by
    change ((e.prod c').reindex finSumFinEquiv) 0 = _
    rw [Module.Basis.reindex_apply]
    have h : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by decide
    rw [h, Module.Basis.prod_apply]
    rfl
  have hb1 : b 1 = (0, c' 0) := by
    change ((e.prod c').reindex finSumFinEquiv) 1 = _
    rw [Module.Basis.reindex_apply]
    have h : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by decide
    rw [h, Module.Basis.prod_apply]
    rfl
  have hb2 : b 2 = (0, c' 1) := by
    change ((e.prod c').reindex finSumFinEquiv) 2 = _
    rw [Module.Basis.reindex_apply]
    have h : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by decide
    rw [h, Module.Basis.prod_apply]
    rfl
  have hc' : c'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) = c := by
    apply Module.Basis.eq_of_apply_eq
    intro k
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact congrArg c (Fin.ext rfl)
  have hor : (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).toFun (u, y) =
      (b.reindex (finCongr finrank_halfLine_prod_plane.symm)).orientation := by
    have h := prod_orientation_of_finrank_one_two
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      finrank_halfLine_prod_plane e c' b hb0 hb1 hb2
    rw [hc', hc] at h
    exact h
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_halfLine_prod_plane
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) b
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hor ?_ ?_
  · exact (Module.Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  · have hpos := (Manifold.basis_orientation_eq_sphereOrientation_iff 2 y c).1 hc
    have hc0 : c' 0 = c (finCongr finrank_euclideanSpace_fin.symm 0) :=
      Module.Basis.reindex_apply _ _ _
    have hc1 : c' 1 = c (finCongr finrank_euclideanSpace_fin.symm 1) :=
      Module.Basis.reindex_apply _ _ _
    have he0 : (e 0) 0 = 1 := by simp [e]
    have h0 := mfderiv_polarMap_halfLine u y (e 0) 0
    have h1 := mfderiv_polarMap_halfLine u y 0 (c' 0)
    have h2 := mfderiv_polarMap_halfLine u y 0 (c' 1)
    rw [← hb0] at h0
    rw [← hb1] at h1
    rw [← hb2] at h2
    have hz : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) z (0 : EuclideanSpace ℝ (Fin 2)) = 0 := fun z => map_zero _
    have hzero : ((0 : EuclideanSpace ℝ (Fin 1)) 0 : ℝ) = 0 := rfl
    rw [hz y, he0, smul_zero, zero_sub, one_smul] at h0
    rw [hzero, zero_smul, sub_zero, hc0] at h1
    rw [hzero, zero_smul, sub_zero, hc1] at h2
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      Fin.cons (y.1 : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
        mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) y (c (finCongr finrank_euclideanSpace_fin.symm j))
    have hfam : (fun i => mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3)
        (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
          polarMap (q.1.1 0, q.2)) (u, y) (b i)) =
        fun i => (![-1, 1 - u.1 0, 1 - u.1 0] : Fin 3 → ℝ) i • w i := by
      funext i
      fin_cases i
      · refine h0.trans ?_
        change -(y.1 : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • (y.1 : EuclideanSpace ℝ (Fin 3))
        rw [neg_one_smul]
      · exact h1
      · exact h2
    have hlt : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun i => (![-1, 1 - u.1 0, 1 - u.1 0] : Fin 3 → ℝ) i • w i) < 0 := by
      rw [AlternatingMap.map_smul_univ, Fin.prod_univ_three]
      have hw : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w := hpos
      have hs : 0 < 1 - u.1 0 := by linarith
      have e0 : (![-1, 1 - u.1 0, 1 - u.1 0] : Fin 3 → ℝ) 0 = -1 := rfl
      have e1 : (![-1, 1 - u.1 0, 1 - u.1 0] : Fin 3 → ℝ) 1 = 1 - u.1 0 := rfl
      have e2 : (![-1, 1 - u.1 0, 1 - u.1 0] : Fin 3 → ℝ) 2 = 1 - u.1 0 := rfl
      rw [e0, e1, e2, smul_eq_mul]
      nlinarith [mul_pos (mul_pos hs hs) hw]
    exact lt_of_eq_of_lt (congrArg (fun f : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det f) hfam) hlt

end FurtherProofs.DInvariant.CGP.UnitBall
