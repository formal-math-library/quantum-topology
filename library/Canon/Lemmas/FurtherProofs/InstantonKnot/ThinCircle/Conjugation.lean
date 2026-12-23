/-
Complex conjugation of the projective plane and the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.PlaneSign

/-!
# Complex conjugation and the circles of latitude

Complex conjugation of the projective plane turns each circle of latitude and its tube.  It keeps
the metrics and the connections which are flat near these circles.

## Main definitions

* `FurtherProofs.InstantonKnot.conjugateDiffeomorph`: complex conjugation.
* `FurtherProofs.InstantonKnot.reflectSlice`: its action on the slices of the tubes.
* `FurtherProofs.InstantonKnot.jTurn`: its lift to the odd bundle, in a gauge.

## Main results

* `FurtherProofs.InstantonKnot.conjugate_latitudeMap`: the tubes.
* `FurtherProofs.InstantonKnot.IsFrozen.isIsometry_conjugate`: the metrics.
* `FurtherProofs.InstantonKnot.exists_conjugate_latitudeBundle`: the connections.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Matrix InnerProductSpace
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- Complex conjugation as a diffeomorphism of the plane. -/
def conjugateDiffeomorph : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane where
  toFun := conjugate
  invFun := conjugate
  left_inv := conjugate_conjugate
  right_inv := conjugate_conjugate
  contMDiff_toFun := contMDiff_conjugate
  contMDiff_invFun := contMDiff_conjugate

/-- Complex conjugation as a map of the plane without a part which is missing. -/
abbrev conjugateHomeomorph : OpenPartialHomeomorph ProjectivePlane ProjectivePlane :=
  conjugateDiffeomorph.toHomeomorph.toOpenPartialHomeomorph

private theorem conjugate_chartInv_toR4 (k : Fin 3) (z w : ℂ) :
    conjugate (ProjectivePlane.chartInv k (toR4 (z, w))) =
      ProjectivePlane.chartInv k (toR4 (conj z, conj w)) := by
  have h (z w : ℂ) : toR4 (z, w) = !₂[z.re, z.im, w.re, w.im] := rfl
  rw [conjugate_chartInv, h, h]
  refine congrArg _ ?_
  ext i
  fin_cases i <;> simp [imagTurn]

/-- **Conjugation turns the tubes about the circles of latitude.** -/
theorem conjugate_latitudeMap (t : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    conjugate (latitudeMap t v) = latitudeMap t (-v.1, !₂[v.2 0, -v.2 1, v.2 2]) := by
  simp only [latitudeMap, latitudeTurn, latitudePoint, ProjectivePlane.chartFun_chartInv,
    ContinuousLinearEquiv.symm_apply_apply, conjugate_chartInv_toR4, map_mul, map_add,
    ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  simp

/-! ### The gauge of the circles -/

/-- The reflection of the slices. -/
def reflectSlice : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℝ ℝ, .neg ℝ, .refl ℝ ℝ]

theorem reflectSlice_apply (y : EuclideanSpace ℝ (Fin 3)) :
    reflectSlice y = !₂[y 0, -y 1, y 2] := by
  ext i
  fin_cases i <;> rfl

/-- The signs of the frame of the gauge. -/
def turnedSign : Fin 4 → ℝ := ![-1, 1, -1, 1]

variable {x : ProjectivePlane}

theorem conjugate_mem_source (hx : x ∈ latitudeCover.source none) :
    conjugate x ∈ latitudeCover.source none :=
  ⟨conjugate_mem_affine hx.1, conjugate_mem_affine hx.2⟩

/-- The lifts of the gauge correspond. -/
theorem conjCoords_lift (hx : x ∈ latitudeCover.source none)
    (a : EuclideanSpace ℂ (Fin 3)) : conjCoords (latitudeCover.lift none x a) =
      latitudeCover.lift none (conjugate x) !₂[conj (a 0), -conj (a 1), conj (a 2)] := by
  obtain ⟨c, s, ρ, z, w, h, hc, hs, hcs, hρ, hz, hw, rfl⟩ := exists_mk_eq_of_mem hx
  have h1 : conjugateMap ![(ρ * c : ℂ), ρ * s * z, w] = ![(ρ * c : ℂ), ρ * s * conj z, conj w] := by
    funext k
    fin_cases k <;> simp [conjugateMap]
  have h2 : conjugate (ProjectivePlane.mk ⟨_, h⟩) =
      ProjectivePlane.mk ⟨![(ρ * c : ℂ), ρ * s * conj z, conj w], h1 ▸ conjugateMap_ne_zero h⟩ :=
    (conjugate_mk h).trans (congrArg ProjectivePlane.mk (Subtype.ext h1))
  rw [h2, latitudeCover_lift_none hc hs hcs hρ hz hw, latitudeCover_lift_none hc hs hcs hρ
    ((Complex.norm_conj z).trans hz) (by rwa [Complex.norm_conj])]
  ext k
  fin_cases k <;> simp [conjCoords]

private theorem conjCoords_lift_point (hx : x ∈ latitudeCover.source none) :
    latitudeCover.lift none (conjugate x) planeBasis.point =
      conjCoords (latitudeCover.lift none x planeBasis.point) := by
  rw [conjCoords_lift hx]
  refine congrArg _ ?_
  ext k
  fin_cases k <;> simp [planeBasis]

private theorem conjCoords_lift_vec (hx : x ∈ latitudeCover.source none) (i : Fin 4) :
    latitudeCover.lift none (conjugate x) (planeBasis.vec i) =
      turnedSign i • conjCoords (latitudeCover.lift none x (planeBasis.vec i)) := by
  have h (a : EuclideanSpace ℂ (Fin 3)) : turnedSign i • latitudeCover.lift none (conjugate x) a =
      latitudeCover.lift none (conjugate x) (turnedSign i • a) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [conjCoords_lift hx, h]
  refine congrArg _ ?_
  ext k
  fin_cases i <;> fin_cases k <;> simp [planeBasis, turnedSign]

/-- Conjugation carries the frame of the gauge to itself, up to signs. -/
private theorem mfderiv_conjugate_gauge (hx : x ∈ latitudeCover.source none) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) conjugate x (latitudeFrame.gauge none i x) =
      turnedSign i • latitudeFrame.gauge none i (conjugate x) := by
  have hx' := conjugate_mem_source hx
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have h1 {y : ProjectivePlane} (hy : y ∈ latitudeCover.source none) :
      latitudeCover.coframe none y (latitudeFrame.gauge none i y) = Pi.single i 1 :=
    (congrArg _ (ProjectiveCover.gauge_toMetricFrame hy i)).trans
      (apply_dualFrame (ProjectiveCover.isInvertible_coframe hE hy) i)
  have h2 := ProjectiveCover.map_pointDeriv (C := latitudeCover) (J := conjCoords)
    (contMDiff_conjugate.mdifferentiableAt (by simp)) hx hx' (by
      filter_upwards [(latitudeCover.isOpen_source none).mem_nhds hx] with y hy
      exact conjCoords_lift_point hy) (latitudeFrame.gauge none i x)
  refine (ProjectiveCover.isInvertible_coframe hE hx').injective (funext fun m => ?_)
  have h3 : latitudeCover.coframe none (conjugate x)
      (mfderiv (𝓡 4) (𝓡 4) conjugate x (latitudeFrame.gauge none i x)) m =
        turnedSign m * latitudeCover.coframe none x (latitudeFrame.gauge none i x) m := by
    refine (congrArg (fun v => RCLike.re ⟪latitudeCover.lift none (conjugate x) (planeBasis.vec m),
      v⟫_ℂ) h2.symm).trans ?_
    rw [conjCoords_lift_vec hx, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
      inner_conjCoords, RCLike.conj_ofReal, RCLike.re_ofReal_mul, RCLike.conj_re]
    rfl
  refine h3.trans (Eq.trans ?_ (congrFun (map_smul (latitudeCover.coframe none (conjugate x)) _ _)
    m).symm)
  rw [h1 hx]
  refine Eq.trans ?_ (congrArg (fun v : Fin 4 → ℝ => turnedSign i * v m) (h1 hx').symm)
  rcases eq_or_ne m i with rfl | h
  · rfl
  · simp [h]

/-- The derivative of conjugation in the gauge. -/
theorem turn_mul_derivMatrix_conjugate (hx : x ∈ latitudeCover.source none) :
    latitudeFrame.turn none x * latitudeFrame.derivMatrix latitudeFrame conjugate x =
      Matrix.diagonal turnedSign * latitudeFrame.turn none (conjugate x) := by
  refine latitudeFrame.eq_of_sum_smul_frame_eq (x := conjugate x) fun i => ?_
  rw [sum_mul_smul, sum_mul_smul]
  refine Eq.trans (Eq.trans ?_ (mfderiv_conjugate_gauge hx i)) ?_
  · refine Eq.trans ?_ (map_sum (mfderiv (𝓡 4) (𝓡 4) conjugate x) _ _).symm
    exact Finset.sum_congr rfl fun l _ => (congrArg (latitudeFrame.turn none x i l • ·)
      (latitudeFrame.mfderiv_frame_eq_sum latitudeFrame conjugate x l).symm).trans
        (map_smul (mfderiv (𝓡 4) (𝓡 4) conjugate x) _ _).symm
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl

private theorem latitudeCoord_conjugate (t : ℝ) (hx : x ∈ latitudeCover.source none) :
    latitudeCoord t (conjugate x) = reflectSlice (latitudeCoord t x) := by
  rw [latitudeCoord, conjCoords_lift_point hx, reflectSlice_apply]
  ext i
  fin_cases i <;> simp [latitudeCoord, conjCoords, neg_div]

private theorem conjugate_mem_latitudeTube {t r : ℝ} :
    conjugate x ∈ latitudeTube t r ↔ x ∈ latitudeTube t r := by
  have h {x : ProjectivePlane} (hx : x ∈ latitudeTube t r) : conjugate x ∈ latitudeTube t r :=
    ⟨conjugate_mem_source hx.1, by
      show ‖_‖ ≤ r
      rw [latitudeCoord_conjugate t hx.1, LinearIsometryEquiv.norm_map]
      exact hx.2⟩
  exact ⟨fun hx => conjugate_conjugate x ▸ h hx, h⟩

theorem diagonal_turnedSign_mul_self :
    Matrix.diagonal turnedSign * Matrix.diagonal turnedSign = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp [turnedSign]

theorem diagonal_turnedSign_mem :
    Matrix.diagonal turnedSign ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · rw [Matrix.diagonal_transpose, diagonal_turnedSign_mul_self]
  · simp [Matrix.det_diagonal, Fin.prod_univ_four, turnedSign]

private theorem latitudeMatrix_mul (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    latitudeMatrix t y * Matrix.diagonal turnedSign =
      Matrix.diagonal turnedSign * latitudeMatrix t (reflectSlice y) := by
  rw [reflectSlice_apply]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [latitudeMatrix, turnedSign, neg_div]

private theorem frozenMatrix_mul (t R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    frozenMatrix t R y * Matrix.diagonal turnedSign =
      Matrix.diagonal turnedSign * frozenMatrix t R (reflectSlice y) := by
  have h1 : (Matrix.diagonal turnedSign)⁻¹ = Matrix.diagonal turnedSign :=
    Matrix.inv_eq_left_inv diagonal_turnedSign_mul_self
  have h2 (y : EuclideanSpace ℝ (Fin 3)) : (latitudeMatrix t y)⁻¹ * Matrix.diagonal turnedSign =
      Matrix.diagonal turnedSign * (latitudeMatrix t (reflectSlice y))⁻¹ := by
    have h3 : reflectSlice (reflectSlice y) = y := by
      rw [reflectSlice_apply, reflectSlice_apply]
      ext i
      fin_cases i <;> simp
    have h4 := congrArg (·⁻¹) (latitudeMatrix_mul t (reflectSlice y))
    simp only [Matrix.mul_inv_rev, h1, h3] at h4
    exact h4.symm
  rw [frozenMatrix, frozenMatrix, Matrix.mul_assoc, latitudeMatrix_mul, ← Matrix.mul_assoc, h2,
    Matrix.mul_assoc, map_smul, LinearIsometryEquiv.norm_map]

/-- The metric which is flat near a circle is invariant. -/
private theorem IsFrozen.toFun_mul_derivMatrix {t R : ℝ} {G : latitudeFrame.Stretch}
    (hG : IsFrozen t R G) (x : ProjectivePlane) :
    G.toFun x * latitudeFrame.derivMatrix latitudeFrame conjugate x =
      latitudeFrame.derivMatrix latitudeFrame conjugate x * G.toFun (conjugate x) := by
  by_cases hx : x ∈ latitudeTube t (4 * R)
  · have h1 : latitudeFrame.turn none x *
        (G.toFun x * latitudeFrame.derivMatrix latitudeFrame conjugate x) =
          latitudeFrame.turn none x *
            (latitudeFrame.derivMatrix latitudeFrame conjugate x * G.toFun (conjugate x)) := by
      have h2 (x : ProjectivePlane) := G.turned_mul_turn none x
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc,
        turn_mul_derivMatrix_conjugate hx.1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hG.turned_eq hx, hG.turned_eq (conjugate_mem_latitudeTube.2 hx),
        frozenMatrix_mul, latitudeCoord_conjugate t hx.1]
    have h3 : (latitudeFrame.turn none x)ᵀ * latitudeFrame.turn none x = 1 :=
      latitudeFrame.transpose_mul_turn none x
    have h4 := congrArg ((latitudeFrame.turn none x)ᵀ * ·) h1
    simpa only [← Matrix.mul_assoc, h3, Matrix.one_mul] using h4
  · rw [hG.eq_one hx, hG.eq_one (conjugate_mem_latitudeTube.not.2 hx), Matrix.one_mul,
      Matrix.mul_one]

/-- **Conjugation is an isometry** of the plane, also with a metric which is flat near a circle of
latitude. -/
theorem IsFrozen.isIsometry_conjugate {t R : ℝ} {G : latitudeFrame.Stretch} (hG : IsFrozen t R G) :
    (latitudeFrame.stretch G).IsIsometry (latitudeFrame.stretch G) conjugateHomeomorph where
  contMDiffOn := contMDiff_conjugate.contMDiffOn
  contMDiffOn_symm := contMDiff_conjugate.contMDiffOn
  exists_turn x _ := ⟨_, derivMatrix_conjugate_mem x,
    MetricFrame.mfderiv_stretch_eq_iff.2 (hG.toFun_mul_derivMatrix x)⟩

/-! ### The odd bundle -/

/-- The half turn of the imaginary quaternions about the second one of the basis. -/
def jTurn : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  invFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  map_add' p q := QuaternionAlgebra.ext rfl (neg_add _ _) rfl (neg_add _ _)
  map_smul' c q := QuaternionAlgebra.ext rfl (mul_neg _ _).symm rfl (mul_neg _ _).symm
  left_inv q := QuaternionAlgebra.ext rfl (neg_neg _) rfl (neg_neg _)
  right_inv q := QuaternionAlgebra.ext rfl (neg_neg _) rfl (neg_neg _)
  norm_map' q := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    exact congrArg₂ (fun a b => q.re ^ 2 + a + q.imJ ^ 2 + b) (neg_sq _) (neg_sq _)

theorem jTurn_apply (q : ℍ[ℝ]) : jTurn q = ⟨q.re, -q.imI, q.imJ, -q.imK⟩ := rfl

section

variable (p q : ℍ[ℝ])

@[simp]
theorem re_jTurn : (jTurn p).re = p.re := rfl

@[simp]
theorem imI_jTurn : (jTurn p).imI = -p.imI := rfl

@[simp]
theorem imJ_jTurn : (jTurn p).imJ = p.imJ := rfl

@[simp]
theorem imK_jTurn : (jTurn p).imK = -p.imK := rfl

theorem jTurn_mul : jTurn (p * q) = jTurn p * jTurn q := by
  ext <;> simp <;> ring

end

theorem axisTurn_eq_jTurn {c : Circle} (hc : (c : ℂ) = -1) : axisTurn c = jTurn :=
  LinearIsometryEquiv.ext fun p => by
    rw [jTurn_apply]
    ext <;> simp [axisTurn_apply, hc]

/-- The lift of conjugation to the odd bundle. -/
private def bundleLift : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector 0 (phase 0)

private theorem isBundleMap_bundleLift : latitudeBundle.IsBundleMap latitudeBundle
    conjugateHomeomorph bundleLift (latitudeFrame.derivMatrix latitudeFrame conjugate) 0 := by
  have h := isSymmetry_isotopy (F := latitudeBundle) (U := fun _ => .refl ℝ ℍ[ℝ]) 0
    (fun _ _ _ => rfl) projectsOnto_latitudeVector (LineBundle.isSmooth_ofPair_I _)
      isSmooth_latitudeVector
  have h1 := (h.isEquivalence 0 isCompact_univ).isBundleMap
  have h2 : h.diffeomorph 0 = conjugateDiffeomorph :=
    Diffeomorph.ext fun p => planeTurn_eq_conjugate (phase_zero _)
  rw [funext (shift_conjugate 0 projectsOnto_latitudeVector (LineBundle.isSmooth_ofPair_I _)
    isSmooth_latitudeVector), h2] at h1
  exact h1

/-- The lift in the gauge of the circles. -/
private theorem turn_bundleLift (hx : x ∈ latitudeCover.source none) (p : ℍ[ℝ]) :
    latitudeBundle.turn (none : latitudeCover.Index) (conjugate x) (bundleLift x p) =
      jTurn (latitudeBundle.turn (none : latitudeCover.Index) x p) := by
  have h1 {x : ProjectivePlane} (hx : x ∈ latitudeCover.source none) :
      latitudeBundle.turn (none : latitudeCover.Index) x = latitudeBundle.turn (some 0) x := by
    have h2 : latitudeCover.lift none x planeBasis.point =
        latitudeCover.lift (some 0) x planeBasis.point := by
      obtain ⟨c, s, ρ, z, w, h, hc, hs, hcs, hρ, hz, hw, rfl⟩ := exists_mk_eq_of_mem hx
      have h3 : latitudeCover.lift none (ProjectivePlane.mk ⟨_, h⟩) planeBasis.point =
          !₂[(ρ * c : ℂ), ρ * s * z, w] := by
        rw [latitudeCover_lift_none hc hs hcs hρ hz hw]
        simp [planeBasis]
      refine h3.trans (lift_planeCover_point h ?_ (mul_pos hρ hc) (by simp)).symm
      exact (congrArg norm h3).symm.trans
        ((LinearIsometryEquiv.norm_map _ _).trans planeBasis.norm_point)
    exact congrArg lineTurn ((ProjectiveCover.phase_of_mem hx).trans
      ((congrArg (fun v => direction ⟪v, latitudeCover.lift _ x planeBasis.point⟫_ℂ) h2).trans
        (ProjectiveCover.phase_of_mem (C := latitudeCover) (k := some 0) hx.1).symm))
  rw [h1 hx, h1 (conjugate_mem_source hx), ← axisTurn_eq_jTurn (phase_zero 0)]
  exact turn_planeLift projectsOnto_latitudeVector 0 hx.1 p

theorem tubePotential_comp_reflectSlice (R : ℝ) :
    tubePotential R ∘ reflectSlice = tubePotential R := funext fun y => by
  rw [Function.comp_apply, reflectSlice_apply]
  simp [tubePotential]

/-- The change of the connection near the circle is invariant. -/
private theorem jTurn_tubeForm (t R : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (m : Fin 4) :
    jTurn (tubeForm t R y m) = turnedSign m • tubeForm t R (reflectSlice y) m := by
  have h2 (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (tubePotential R) y v =
      fderiv ℝ (tubePotential R) (reflectSlice y) (reflectSlice v) := by
    conv_lhs => rw [← tubePotential_comp_reflectSlice]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (reflectSlice.toContinuousLinearEquiv.comp_right_fderiv)
  have h3 (i : Fin 3) : reflectSlice (EuclideanSpace.single i 1) =
      (![1, -1, 1] i : ℝ) • EuclideanSpace.single i 1 := by
    rw [reflectSlice_apply]
    ext j
    fin_cases i <;> fin_cases j <;> simp
  have h4 (c : ℝ) : jTurn (c • ofPair Complex.I 0) = (-c) • ofPair Complex.I 0 := by
    rw [jTurn_apply]
    ext <;> simp
  refine (h4 _).trans (Eq.trans (congrArg (· • ofPair Complex.I 0) ?_) (mul_smul _ _ _))
  simp only [h2, h3, map_smul]
  fin_cases m <;> simp [turnedSign]

/-- The lift is its own inverse. -/
private theorem bundleLift_bundleLift (x : ProjectivePlane) (p : ℍ[ℝ]) :
    bundleLift (conjugate x) (bundleLift x p) = p := by
  obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine x
  have h1 {y : ProjectivePlane} (hy : y ∈ ProjectivePlane.affine i) (v : ℍ[ℝ]) :
      latitudeBundle.turn (some i) (conjugate y) (bundleLift y v) =
        jTurn (latitudeBundle.turn (some i) y v) := by
    rw [← axisTurn_eq_jTurn (phase_zero 0)]
    exact turn_planeLift projectsOnto_latitudeVector 0 hy v
  have h2 := h1 (conjugate_mem_affine hi) (bundleLift x p)
  rw [h1 hi, conjugate_conjugate] at h2
  exact (latitudeBundle.turn (some i) x).injective (h2.trans (jTurn.symm_apply_apply _))

/-- The connection which is flat near a circle is invariant. -/
private theorem bundleLift_latitudeConnection (G : latitudeFrame.Stretch) (t R : ℝ)
    (x : ProjectivePlane) (i : Fin 4) : bundleLift x (latitudeConnection G t R x i) =
      ∑ j, latitudeFrame.derivMatrix latitudeFrame conjugate x i j •
        latitudeConnection G t R (conjugate x) j := by
  have h1 : latitudeConnection G t R = (latitudeTube t R).indicator fun y =>
      ((latitudeBundle.stretch G).forms.turn (none : latitudeCover.Index) y).symm
        (tubeForm t R (latitudeCoord t y)) := rfl
  by_cases hx : x ∈ latitudeTube t R
  · set T := latitudeFrame.turn none
    set B := latitudeFrame.derivMatrix latitudeFrame conjugate x
    have h2 {y : ProjectivePlane} (hy : y ∈ latitudeTube t R) (i : Fin 4) :
        latitudeBundle.turn (none : latitudeCover.Index) y (latitudeConnection G t R y i) =
          ∑ m, (T y)ᵀ i m • tubeForm t R (latitudeCoord t y) m := by
      rw [h1, indicator_of_mem hy]
      exact LinearIsometryEquiv.apply_symm_apply _ _
    have h3 : B * (T (conjugate x))ᵀ = (T x)ᵀ * Matrix.diagonal turnedSign := by
      have h4 : (T x)ᵀ * T x = 1 := latitudeFrame.transpose_mul_turn none x
      have h5 : T (conjugate x) * (T (conjugate x))ᵀ = 1 :=
        latitudeFrame.turn_mul_transpose none _
      rw [← Matrix.one_mul B, ← h4, Matrix.mul_assoc (T x)ᵀ, turn_mul_derivMatrix_conjugate hx.1,
        Matrix.mul_assoc, Matrix.mul_assoc, h5, Matrix.mul_one]
    have h4 (v : Fin 4 → ℍ[ℝ]) := sum_mul_smul B (T (conjugate x))ᵀ v i
    refine (latitudeBundle.turn (none : latitudeCover.Index) (conjugate x)).injective ?_
    rw [turn_bundleLift hx.1, h2 hx, map_sum, map_sum]
    simp only [map_smul, h2 (conjugate_mem_latitudeTube.2 hx), ← h4, h3, jTurn_tubeForm,
      latitudeCoord_conjugate t hx.1]
    exact Finset.sum_congr rfl fun m _ => by rw [Matrix.mul_diagonal, mul_smul]
  · rw [h1, indicator_of_notMem hx, indicator_of_notMem (conjugate_mem_latitudeTube.not.2 hx)]
    simp

/-- **Conjugation of the odd bundle.**  Conjugation of the plane has a lift to the odd bundle which
keeps the standard connection and the connections which are flat near the circles of latitude.  In
the gauge of these circles it is a half turn. -/
theorem exists_conjugate_latitudeBundle : ∃ V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, V x (p * q) = V x p * V x q) ∧ (∀ x p, V (conjugate x) (V x p) = p) ∧
    latitudeBundle.IsCovered latitudeBundle.toMetricBundle conjugateHomeomorph V ∧
    (∀ x ∈ latitudeCover.source none, ∀ p,
      latitudeBundle.turn (none : latitudeCover.Index) (conjugate x) (V x p) =
        jTurn (latitudeBundle.turn (none : latitudeCover.Index) x p)) ∧
    ∀ (G : latitudeFrame.Stretch) (t R : ℝ), IsFrozen t R G →
      ∀ (x : ProjectivePlane) (S : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ i, mfderiv (𝓡 4) (𝓡 4) conjugate x ((latitudeFrame.stretch G).frame i x) =
          ∑ l, S i l • (latitudeFrame.stretch G).frame l (conjugate x)) → ∀ i,
        (∀ φ : ProjectivePlane → ℍ[ℝ], (latitudeBundle.stretch G).IsSmoothAt φ (conjugate x) →
          V x ((latitudeBundle.stretch G).deriv i (fun y => (V y).symm (φ (conjugate y))) x) =
            ∑ j, S i j • (latitudeBundle.stretch G).deriv j φ (conjugate x)) ∧
        V x (latitudeConnection G t R x i) =
          ∑ j, S i j • latitudeConnection G t R (conjugate x) j := by
  have hV := isBundleMap_bundleLift
  refine ⟨bundleLift, hV.map_mul, bundleLift_bundleLift, hV.isCovered, fun x => turn_bundleLift,
    fun G t R hG x S hS i => ?_⟩
  have h1 := hG.toFun_mul_derivMatrix
  obtain rfl : S = latitudeFrame.derivMatrix latitudeFrame conjugate x :=
    ((Matrix.isUnit_iff_isUnit_det _).2 (G.det_pos (conjugate x)).ne'.isUnit).mul_left_injective
      ((MetricFrame.mfderiv_stretch_eq_iff.1 hS).symm.trans (h1 x))
  refine ⟨fun φ hφ => ?_, bundleLift_latitudeConnection G t R x i⟩
  have h2 := (hV.stretch G G fun x _ => h1 x).deriv_comp i (mem_univ x) hφ.isDiffAt
  have h3 : G.components (0 : ProjectivePlane → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) x i = 0 := by
    simp [MetricFrame.Stretch.components_apply]
  have h4 (v : ℍ[ℝ]) : ⁅(0 : ℍ[ℝ]), v⁆ = 0 := by
    rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
  exact (congrArg (bundleLift x) (h2.trans (sub_eq_self.2 ((congrArg (⁅·, _⁆) h3).trans
    (h4 _))))).trans (LinearIsometryEquiv.apply_symm_apply _ _)

end FurtherProofs.InstantonKnot
