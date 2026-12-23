/-
The quotient map of space by the even sign changes of three axes.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Seams

/-!
# The quotient map of space by even sign changes

The map `fold m` identifies the quotient of space by the even sign changes of the three coordinates
with space and carries the axes to the rays in three given directions.  Off the origin it is smooth,
also in the directions.

## Main results

* `FoamBifolds.fold_eq_iff`, `FoamBifolds.fold_mem_rays_iff`: its fibres and its singular points.
* `FoamBifolds.contDiffAt_fold`, `FoamBifolds.isLocalDiffeomorphAt_fold`: smoothness.
* `FoamBifolds.exists_inverse_radial_rayMap`: maps which carry the model rays to given ones have
  smooth inverses.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.VertexModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

/-! ### The map of rays and its inverse -/

/-- The inverse of `rayMap` at three different unit vectors. -/
def rayInverse (m : Fin 3 → Space) : (ℝ × Space) →ₗ[ℝ] ℝ × Space where
  toFun a := (-lorentz (rayMap m (1, 0)) a,
    ∑ i, lorentz (rayMap m (0, EuclideanSpace.single i 1)) a • EuclideanSpace.single i 1)
  map_add' a b := by
    simp only [map_add, add_smul, Finset.sum_add_distrib, neg_add, Prod.mk_add_mk]
  map_smul' t a := by
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← mul_neg, Prod.smul_mk,
      RingHom.id_apply]

section

variable {m : Fin 3 → Space} (hm : ∀ i, ‖m i‖ = 1) (hne : ∀ i j, i ≠ j → m i ≠ m j)

include hm hne

theorem rayInverse_rayMap (a : ℝ × Space) : rayInverse m (rayMap m a) = a := by
  refine Prod.ext ?_ (coord_ext fun k => ?_)
  · simp only [rayInverse, LinearMap.coe_mk, AddHom.coe_mk, lorentz_rayMap hm hne]
    simp [lorentz_apply]
  · simp only [rayInverse, LinearMap.coe_mk, AddHom.coe_mk, lorentz_rayMap hm hne]
    simp [lorentz_apply, Pi.single_apply, EuclideanSpace.inner_single_left]

theorem rayMap_rayInverse (a : ℝ × Space) : rayMap m (rayInverse m a) = a := by
  obtain ⟨b, rfl⟩ := (LinearMap.injective_iff_surjective.1
    (injective_of_lorentz (lorentz_rayMap hm hne))) a
  rw [rayInverse_rayMap hm hne]

theorem future_rayMap {x : Space} (hx : x ≠ 0) :
    0 < (rayMap m (‖x‖, x)).1 ∧ ‖(rayMap m (‖x‖, x)).2‖ = (rayMap m (‖x‖, x)).1 :=
  future_map (lorentz_rayMap hm hne) (norm_modelDirections 0) (norm_modelDirections 1)
    (modelDirections_ne 0 1 (by decide)) (rayScale_pos hm hne 0) (rayScale_pos hm hne 1) (hm 0)
    (hm 1) (rayMap_modelDirections m 0) (rayMap_modelDirections m 1) hx

theorem future_rayInverse {x : Space} (hx : x ≠ 0) :
    0 < (rayInverse m (‖x‖, x)).1 ∧ ‖(rayInverse m (‖x‖, x)).2‖ = (rayInverse m (‖x‖, x)).1 := by
  have h (i : Fin 3) :
      rayInverse m (1, m i) = (rayScale m i)⁻¹ • ((1 : ℝ), modelDirections i) := by
    rw [← rayInverse_rayMap hm hne ((1 : ℝ), modelDirections i), rayMap_modelDirections, map_smul,
      smul_smul, inv_mul_cancel₀ (rayScale_pos hm hne i).ne', one_smul]
  refine future_map (fun a b => ?_) (hm 0) (hm 1) (hne 0 1 (by decide))
    (inv_pos.2 (rayScale_pos hm hne 0)) (inv_pos.2 (rayScale_pos hm hne 1))
    (norm_modelDirections 0) (norm_modelDirections 1) (h 0) (h 1) hx
  rw [← lorentz_rayMap hm hne, rayMap_rayInverse hm hne, rayMap_rayInverse hm hne]

/-- The homeomorphism of space which carries the model rays to the rays in the directions `m`. -/
def rayHomeomorph : Space ≃ₜ Space where
  toFun := radial (rayMap m)
  invFun := radial (rayInverse m)
  left_inv := radial_left_inverse (rayInverse_rayMap hm hne) fun _ => future_rayMap hm hne
  right_inv := radial_left_inverse (rayMap_rayInverse hm hne) fun _ => future_rayInverse hm hne
  continuous_toFun := continuous_radial fun _ => future_rayMap hm hne
  continuous_invFun := continuous_radial fun _ => future_rayInverse hm hne

/-- The maps depend smoothly on the directions. -/
theorem contDiffAt_rayMap (a : ℝ × Space) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) => rayMap q.1 q.2) (m, a) := by
  have h (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) => q.1 i) (m, a) :=
    (contDiffAt_pi.1 contDiffAt_fst) i
  have hp (i j : Fin 3) : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → Space) × (ℝ × Space) => 1 - ⟪q.1 i, q.1 j⟫) (m, a) :=
    contDiffAt_const.sub ((h i).inner ℝ (h j))
  have h01 := inner_lt_one hm hne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := inner_lt_one hm hne (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := inner_lt_one hm hne (show (2 : Fin 3) ≠ 0 by decide)
  have hs (i : Fin 3) : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → Space) × (ℝ × Space) => rayScale q.1 i) (m, a) := by
    have d0 : 0 < 2 * (1 - ⟪m 0, m 1⟫) * (1 - ⟪m 2, m 0⟫) := by positivity
    have d1 : 0 < (1 - ⟪m 0, m 1⟫) * (1 - ⟪m 1, m 2⟫) := by positivity
    have d2 : 0 < (1 - ⟪m 2, m 0⟫) * (1 - ⟪m 1, m 2⟫) := by positivity
    fin_cases i
    · exact ((hp 1 2).div ((contDiffAt_const.mul (hp 0 1)).mul (hp 2 0)) d0.ne').sqrt
        (div_pos h12 d0).ne'
    · exact ((contDiffAt_const.mul (hp 2 0)).div ((hp 0 1).mul (hp 1 2)) d1.ne').sqrt
        (div_pos (mul_pos two_pos h20) d1).ne'
    · exact ((contDiffAt_const.mul (hp 0 1)).div ((hp 2 0).mul (hp 1 2)) d2.ne').sqrt
        (div_pos (mul_pos two_pos h01) d2).ne'
  have hc (i k : Fin 3) : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → Space) × (ℝ × Space) => q.1 i k) (m, a) :=
    (contDiffAt_apply k _).comp (m, a) (h i)
  have hN : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) =>
      nullNormal (q.1 0) (q.1 1) (q.1 2)) (m, a) := by
    have hd (i j k l : Fin 3) := ((hc i k).mul (hc j l)).sub ((hc i l).mul (hc j k))
    refine ContDiffAt.prodMk ((((hc 0 0).mul (hd 1 2 1 2)).add ((hc 0 1).mul (hd 1 2 2 0))).add
      ((hc 0 2).mul (hd 1 2 0 1))) (contDiffAt_euclidean.2 fun k => ?_)
    fin_cases k
    · exact ((hd 0 1 1 2).add (hd 1 2 1 2)).add (hd 2 0 1 2)
    · exact ((hd 0 1 2 0).add (hd 1 2 2 0)).add (hd 2 0 2 0)
    · exact ((hd 0 1 0 1).add (hd 1 2 0 1)).add (hd 2 0 0 1)
  have hl : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) =>
      lorentz (nullNormal (q.1 0) (q.1 1) (q.1 2)) (nullNormal (q.1 0) (q.1 1) (q.1 2))) (m, a) :=
    (hN.snd.inner ℝ hN.snd).sub (hN.fst.mul hN.fst)
  have hl0 : 0 < lorentz (nullNormal (m 0) (m 1) (m 2)) (nullNormal (m 0) (m 1) (m 2)) := by
    rw [lorentz_nullNormal_self (hm 0) (hm 1) (hm 2)]
    positivity
  have ha (k : Fin 3) : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → Space) × (ℝ × Space) => q.2.2 k) (m, a) :=
    (contDiffAt_apply k _).comp (m, a) contDiffAt_snd.snd
  have ht : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) => q.2.1) (m, a) :=
    contDiffAt_snd.fst
  have hv (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) =>
      rayScale q.1 i • ((1 : ℝ), q.1 i)) (m, a) := (hs i).smul (contDiffAt_const.prodMk (h i))
  exact ((((ha 2).smul (hv 0)).add ((((ht.sub (ha 2)).add (ha 0)).div_const 2).smul (hv 1))).add
    ((((ht.sub (ha 2)).sub (ha 0)).div_const 2).smul (hv 2))).add
      ((ha 1).smul (((hl.sqrt hl0.ne').inv (Real.sqrt_pos.2 hl0).ne').smul hN))

/-- So do their inverses. -/
theorem contDiffAt_rayInverse (a : ℝ × Space) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) => rayInverse q.1 q.2) (m, a) := by
  have h (b : ℝ × Space) : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → Space) × (ℝ × Space) => lorentz (rayMap q.1 b) q.2) (m, a) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × (ℝ × Space) => rayMap q.1 b) (m, a) :=
      (contDiffAt_rayMap hm hne b).comp (m, a) (contDiffAt_fst.prodMk contDiffAt_const)
    exact (h1.snd.inner ℝ contDiffAt_snd.snd).sub (h1.fst.mul contDiffAt_snd.fst)
  exact (h _).neg.prodMk (.sum fun i _ => (h _).smul contDiffAt_const)

omit hm hne in
/-- Radial extensions depend smoothly on the map, off the origin. -/
theorem contDiffAt_radial {L : (Fin 3 → Space) → (ℝ × Space) →ₗ[ℝ] ℝ × Space} {x : Space}
    (hx : x ≠ 0) (h : 0 < (L m (‖x‖, x)).1) (hL : ContDiffAt ℝ ∞
      (fun q : (Fin 3 → Space) × (ℝ × Space) => L q.1 q.2) (m, (‖x‖, x))) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × Space => radial (L q.1) q.2) (m, x) := by
  have hn : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × Space => ‖q.2‖) (m, x) :=
    (contDiffAt_norm ℝ hx).comp (m, x) contDiffAt_snd
  have h1 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × Space => L q.1 (‖q.2‖, q.2)) (m, x) :=
    ContDiffAt.comp (f := fun q : (Fin 3 → Space) × Space => (q.1, (‖q.2‖, q.2))) (m, x) hL
      (contDiffAt_fst.prodMk (hn.prodMk contDiffAt_snd))
  exact (hn.div h1.fst h.ne').smul h1.snd

theorem contDiffAt_radial_rayMap {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × Space => radial (rayMap q.1) q.2) (m, x) :=
  contDiffAt_radial hx (future_rayMap hm hne hx).1 (contDiffAt_rayMap hm hne _)

omit hm hne in
/-- The maps of space which carry the model rays to the rays in the directions `m` have inverses
which depend smoothly on `m` off the origin. -/
theorem exists_inverse_radial_rayMap : ∃ R : (Fin 3 → Space) → Space → Space,
    ∀ m : Fin 3 → Space, (∀ i, ‖m i‖ = 1) → (∀ i j, i ≠ j → m i ≠ m j) → ∀ x,
      R m (radial (rayMap m) x) = x ∧ radial (rayMap m) (R m x) = x ∧ ‖R m x‖ = ‖x‖ ∧
        (∀ r : ℝ, 0 ≤ r → R m (r • x) = r • R m x) ∧
          (x ≠ 0 → ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × Space => R q.1 q.2) (m, x)) :=
  ⟨fun m => radial (rayInverse m), fun _ hm hne x => ⟨(rayHomeomorph hm hne).left_inv x,
    (rayHomeomorph hm hne).right_inv x, norm_radial (fun _ => future_rayInverse hm hne) x,
    fun _ hr => radial_smul _ hr x, fun hx => contDiffAt_radial hx
      (future_rayInverse hm hne hx).1 (contDiffAt_rayInverse hm hne _)⟩⟩

/-! ### The quotient map -/

omit hm hne in
theorem fold_smul {r : ℝ} (hr : 0 ≤ r) (v : Space) : fold m (r • v) = r ^ 2 • fold m v := by
  rw [fold, corner_smul hr, radial_smul _ (sq_nonneg r), fold]

theorem norm_fold (v : Space) : ‖fold m v‖ = ‖v‖ ^ 2 := by
  rw [fold, norm_radial fun _ => future_rayMap hm hne, norm_corner, norm_sq_eq]

theorem radial_rayMap_modelDirections (k : Fin 3) :
    radial (rayMap m) (modelDirections k) = m k := by
  have h := (rayScale_pos hm hne k).ne'
  rw [radial, norm_modelDirections, rayMap_modelDirections]
  simp [smul_smul, h]

theorem fold_axis (k : Fin 3) (t : ℝ) : fold m (t • EuclideanSpace.single k 1) = t ^ 2 • m k := by
  rw [fold, corner_axis, radial_smul _ (sq_nonneg t), radial_rayMap_modelDirections hm hne]

/-- The fibres are the orbits of the even sign changes. -/
theorem fold_eq_iff (v w : Space) :
    fold m v = fold m w ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), w = signAct s v :=
  (rayHomeomorph hm hne).injective.eq_iff.trans (corner_eq_iff v w)

theorem surjective_fold : Function.Surjective (fold m) :=
  (rayHomeomorph hm hne).surjective.comp surjective_corner

theorem continuous_fold : Continuous (fold m) :=
  (rayHomeomorph hm hne).continuous.comp continuous_corner

theorem isOpenMap_fold : IsOpenMap (fold m) :=
  (rayHomeomorph hm hne).isOpenMap.comp isOpenMap_corner

/-- The singular points lie over the rays. -/
theorem fold_mem_rays_iff (v : Space) :
    fold m v ∈ rays m ↔ ¬ IsFree (Finset.univ : Finset (Fin 3)) v := by
  rw [← corner_mem_rays_iff]
  refine exists_congr fun i => exists_congr fun t => and_congr_right fun ht => ?_
  rw [← radial_rayMap_modelDirections hm hne, ← radial_smul _ ht]
  exact (rayHomeomorph hm hne).injective.eq_iff

/-- The quotient map is smooth off the origin, also in the directions. -/
theorem contDiffAt_fold {v : Space} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → Space) × Space => fold q.1 q.2) (m, v) := by
  have h : corner v ≠ 0 := fun e => (sq3_pos hv).ne' (by rw [← norm_corner, e, norm_zero])
  have hc : ContDiffAt ℝ ∞ (corner ∘ (Prod.snd : (Fin 3 → Space) × Space → Space)) (m, v) :=
    (smoothNear_corner hv).contDiffAt.comp (m, v) contDiffAt_snd
  exact ContDiffAt.comp (f := fun q : (Fin 3 → Space) × Space => (q.1, corner q.2)) (m, v)
    (contDiffAt_radial_rayMap hm hne h) (contDiffAt_fst.prodMk hc)

theorem isLocalDiffeomorphAt_fold {v : Space} (hv : IsFree (Finset.univ : Finset (Fin 3)) v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ (fold m) v := by
  have h0 : corner v ≠ 0 := (corner_mem_recoveryDomain hv).1
  have h1 : radial (rayMap m) (corner v) ≠ 0 := fun h => h0 (norm_eq_zero.1
    ((norm_radial (fun _ => future_rayMap hm hne) _).symm.trans (norm_eq_zero.2 h)))
  have h2 : IsDiffeoAt (radial (rayMap m)) (corner v) :=
    .of_leftInverse (smoothNear_radial (fun _ => future_rayMap hm hne) h0)
      (smoothNear_radial (fun _ => future_rayInverse hm hne) h1).differentiableAt
      (.of_forall (rayHomeomorph hm hne).left_inv)
  have h3 : IsDiffeoAt (fold m) v := h2.comp (isDiffeoAt_corner hv)
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (h3.smooth.mono fun y hy => hy.contMDiffAt)
    (by rw [mfderiv_eq_fderiv]; exact h3.bij)

end

end FoamBifolds
