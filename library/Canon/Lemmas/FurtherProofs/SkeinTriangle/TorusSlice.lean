/-
The quotient of the three-torus by a half turn as a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.FlatTorus
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ActionDerivatives
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.OrbitSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusHolonomy
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusOrientation

/-!
# The quotient of the three-torus as a slice

The half turn of the flat three-torus acts on its flat bundle.  So the product of a circle and a
sphere is an orbifold with a metric and a bundle, the quotients of those of the torus.

## Main definitions

* `FurtherProofs.SkeinTriangle.torusInvolution`: the half turn.
* `FurtherProofs.SkeinTriangle.torusSlice`: the quotient.

## Main results

* `FurtherProofs.SkeinTriangle.exists_isInvolution_torusSlice`: it is the quotient by the half
  turn.
* `FurtherProofs.SkeinTriangle.isIsometry_torusSlice`,
  `FurtherProofs.SkeinTriangle.isOriented_torusSlice`: the frames over the torus.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot Orbifold OrbifoldSpace

/-- The action of a sign on Euclidean space: `-1` acts as half a turn about the first axis. -/
private def turnMap (g : ℤˣ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, (g : ℤ) * y 1, (g : ℤ) * y 2]
      map_add' := fun y z => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c y => by ext i; fin_cases i <;> simp [mul_left_comm] }

private theorem turnMap_apply (g : ℤˣ) (y : EuclideanSpace ℝ (Fin 3)) :
    turnMap g y = !₂[y 0, (g : ℤ) * y 1, (g : ℤ) * y 2] := rfl

private theorem torusTurn_proj' (y : EuclideanSpace ℝ (Fin 3)) :
    torusTurn (FlatTorus.proj y) = FlatTorus.proj (turnMap (-1) y) := by
  rw [torusTurn_proj, turnMap_apply]
  simp

/-- **The half turn** as an involution. -/
def torusInvolution : SmoothInvolution (𝓡 3) (FlatTorus 3) where
  toFun := torusTurn
  contMDiff x := by
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
    rw [← (FlatTorus.isLocalDiffeomorph_proj ∞ y).contMDiffAt_comp_iff,
      show torusTurn ∘ FlatTorus.proj = _ from funext torusTurn_proj']
    exact ((FlatTorus.contMDiff_proj ∞).comp (turnMap (-1)).contDiff.contMDiff).contMDiffAt
  involutive x := by
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
    rw [torusTurn_proj, torusTurn_proj]
    congr 1
    ext i
    fin_cases i <;> simp
  dense := by
    have h1 : Dense {t : ℝ | ∃ m : ℤ, 2 * t = m}ᶜ := by
      refine ((countable_range fun m : ℤ => (m : ℝ) / 2).mono ?_).dense_compl ℝ
      rintro t ⟨m, hm⟩
      exact ⟨m, by simp only; linarith⟩
    have h2 : IsOpenMap fun y : EuclideanSpace ℝ (Fin 3) => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).isOpenMap
        fun t => ⟨EuclideanSpace.single 1 t, by simp⟩
    refine (FlatTorus.proj_surjective.denseRange.dense_image FlatTorus.continuous_proj
      (h1.preimage h2)).mono ?_
    rintro _ ⟨y, hy, rfl⟩ h
    exact hy (torusTurn_proj_eq_iff.1 h).1

/-- The product of a circle and a sphere is the quotient by the half turn. -/
theorem isFiniteQuotient_torusFold : letI := torusInvolution.mulAction
    IsFiniteQuotient (𝓡 3) ℤˣ torusFold :=
  torusInvolution.isFiniteQuotient_of_eq_iff contMDiff_torusFold.continuous surjective_torusFold
    (eq_comm.trans torusFold_eq_iff)

/-- The moves of the quotient. -/
private def signMove (g : ℤˣ) : OpenPartialHomeomorph (FlatTorus 3) (FlatTorus 3) :=
  letI := torusInvolution.mulAction
  isFiniteQuotient_torusFold.move g

private theorem signMove_proj (g : ℤˣ) (y : EuclideanSpace ℝ (Fin 3)) :
    signMove g (FlatTorus.proj y) = FlatTorus.proj (turnMap g y) := by
  obtain rfl | rfl := Int.units_eq_one_or g
  · refine congrArg FlatTorus.proj ?_
    ext i
    fin_cases i <;> simp [turnMap_apply]
  · exact torusTurn_proj' y

private theorem contMDiff_signMove (g : ℤˣ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (signMove g) :=
  letI := torusInvolution.mulAction
  isFiniteQuotient_torusFold.contMDiff_smul g

private theorem mfderiv_signMove (g : ℤˣ) (x : FlatTorus 3) :
    mfderiv (𝓡 3) (𝓡 3) (signMove g) x = turnMap g := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  have h1 := mfderiv_comp y ((contMDiff_signMove g).mdifferentiable (by simp) _)
    ((FlatTorus.contMDiff_proj ∞).mdifferentiable (by simp) y)
  rw [show signMove g ∘ FlatTorus.proj = FlatTorus.proj ∘ turnMap g from funext (signMove_proj g),
    mfderiv_comp y ((FlatTorus.contMDiff_proj ∞).mdifferentiable (by simp) _)
      (turnMap g).differentiableAt.mdifferentiableAt, FlatTorus.mfderiv_proj,
    FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, (turnMap g).fderiv] at h1
  exact h1.symm

private theorem mfderiv_signMove_single (g : ℤˣ) (x : FlatTorus 3) (i : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) (signMove g) x (EuclideanSpace.single i (1 : ℝ)) =
      turnMap g (EuclideanSpace.single i 1) :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    L (EuclideanSpace.single i 1)) (mfderiv_signMove g x)

/-- The half turn keeps the first field of the frame. -/
theorem mfderiv_torusTurn (x : FlatTorus 3) : mfderiv (𝓡 3) (𝓡 3) torusTurn x
    ((flatTorus 3).frame 0 x) = (flatTorus 3).frame 0 (torusTurn x) := by
  refine (mfderiv_signMove_single (-1) x 0).trans ?_
  show turnMap (-1) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 (1 : ℝ)
  rw [turnMap_apply]
  ext i
  fin_cases i <;> simp

private theorem turnMap_single (g : ℤˣ) (i : Fin 3) : turnMap g (EuclideanSpace.single i 1) =
    ∑ l, Matrix.diagonal ![1, ((g : ℤ) : ℝ), (g : ℤ)] i l • EuclideanSpace.single l (1 : ℝ) := by
  rw [turnMap_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]

private theorem diagonal_mem (g : ℤˣ) :
    Matrix.diagonal ![1, ((g : ℤ) : ℝ), (g : ℤ)] ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h0 : ((g : ℤ) : ℝ) * (g : ℤ) = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or g <;> simp
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_three, ← Matrix.diagonal_one]
  refine ⟨congrArg Matrix.diagonal (funext fun i => ?_), by simp [h0]⟩
  fin_cases i <;> simp [h0]

/-- The half turn is an isometry. -/
theorem isIsometry_torusTurn (g : ℤˣ) : letI := torusInvolution.mulAction
    (cubeTorus 3).IsIsometry (cubeTorus 3) (isFiniteQuotient_torusFold.move g) :=
  letI := torusInvolution.mulAction
  ⟨(contMDiff_signMove g).contMDiffOn, (contMDiff_signMove g⁻¹).contMDiffOn, fun x _ =>
    ⟨_, diagonal_mem g, fun i => (mfderiv_signMove_single g x i).trans (turnMap_single g i)⟩⟩

/-- The frames are turned by half a turn about the first one. -/
theorem spin_torusTurn (g : ℤˣ) (x : FlatTorus 3) : letI := torusInvolution.mulAction
    IsFiniteQuotient.spin isIsometry_torusTurn g x =
      Matrix.diagonal ![1, ((g : ℤ) : ℝ), (g : ℤ)] := by
  let _ := torusInvolution.mulAction
  obtain ⟨y, rfl⟩ : ∃ y, signMove g y = x := ⟨_, (signMove g).right_inv (mem_univ x)⟩
  exact (cubeTorus 3).eq_of_sum_smul_frame_eq (x := signMove g y) fun i =>
    (IsFiniteQuotient.mfderiv_smul_frame isIsometry_torusTurn g i y).symm.trans
      ((mfderiv_signMove_single g y i).trans (turnMap_single g i))

private theorem torusHolonomy_symm (g : ℤˣ) (x : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) :
    torusHolonomy x ((signTurn g 1).symm p) =
      (signTurn g 1).symm (torusHolonomy (turnMap g x) p) := by
  rw [LinearIsometryEquiv.eq_symm_apply]
  obtain ⟨q, rfl⟩ := (signTurn g 1).surjective p
  rw [LinearIsometryEquiv.symm_apply_apply]
  obtain rfl | rfl := Int.units_eq_one_or g
  · have h1 : turnMap 1 x = x := by
      ext i
      fin_cases i <;> simp [turnMap_apply]
    rw [signTurn_one, h1]
    rfl
  · have h1 : turnMap (-1) x = !₂[x 0, -x 1, -x 2] := by simp [turnMap_apply]
    rw [h1, torusHolonomy_turn]

/-- Sections which a sign carries. -/
private theorem torusHolonomy_comp (g : ℤˣ) (φ : FlatTorus 3 → ℍ[ℝ]) :
    (fun y => torusHolonomy y ((signTurn g 1).symm (φ (signMove g (FlatTorus.proj y))))) =
      fun y => (signTurn g 1).symm
        (torusHolonomy (turnMap g y) (φ (FlatTorus.proj (turnMap g y)))) := by
  funext y
  rw [torusHolonomy_symm, signMove_proj]

private theorem isSmoothAt_comp {g : ℤˣ} {φ : FlatTorus 3 → ℍ[ℝ]} {x : FlatTorus 3}
    (hφ : isHolonomy_torusHolonomy.bundle.IsSmoothAt φ (signMove g x)) :
    isHolonomy_torusHolonomy.bundle.IsSmoothAt
      (fun y => (signTurn g 1).symm (φ (signMove g y))) x := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  rw [signMove_proj] at hφ
  refine isHolonomy_torusHolonomy.isSmoothAt_iff.2 ?_
  rw [torusHolonomy_comp]
  exact (signTurn g 1).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    ((isHolonomy_torusHolonomy.isSmoothAt_iff.1 hφ).comp y (turnMap g).contDiff.contDiffAt)

private theorem isCovered_signTurn (g : ℤˣ) : isHolonomy_torusHolonomy.bundle.IsCovered
    isHolonomy_torusHolonomy.bundle.toMetricBundle (signMove g) fun _ => signTurn g 1 :=
  MetricBundle.isCovered_of_forall fun _ _ _ => isSmoothAt_comp

/-- **The half turn acts on the flat bundle** by conjugation with `i`. -/
theorem isAction_torusHolonomy : letI := torusInvolution.mulAction
    IsFiniteQuotient.IsAction isIsometry_torusTurn isHolonomy_torusHolonomy.bundle.toMetricBundle
      fun g _ => signTurn g 1 := by
  let _ := torusInvolution.mulAction
  refine ⟨fun g k y v => ?_, isCovered_signTurn, fun {g k l x} i v hk hl =>
    IsFiniteQuotient.readMap_form_of_forall (isCovered_signTurn g) (fun φ hφ => ?_) hk hl v⟩
  · rw [signTurn_signTurn, one_mul]
  · obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
    have h1 := IsFiniteQuotient.mfderiv_smul_frame isIsometry_torusTurn g i (FlatTorus.proj y)
    generalize IsFiniteQuotient.spin isIsometry_torusTurn g _ i = R at h1 ⊢
    have h2 : turnMap g (EuclideanSpace.single i 1) =
        ∑ l, R l • EuclideanSpace.single l (1 : ℝ) :=
      (mfderiv_signMove_single g (FlatTorus.proj y) i).symm.trans h1
    change isHolonomy_torusHolonomy.bundle.IsSmoothAt φ (signMove g (FlatTorus.proj y)) at hφ
    refine (torusHolonomy y).injective ((isHolonomy_torusHolonomy.apply_deriv
      (isSmoothAt_comp hφ) i).trans ?_)
    rw [torusHolonomy_comp, torusHolonomy_symm]
    rw [signMove_proj] at hφ
    have h3 := (isHolonomy_torusHolonomy.isSmoothAt_iff.1 hφ).differentiableAt (by simp)
    have h4 := (signTurn g 1).symm.toContinuousLinearEquiv.hasFDerivAt.comp y
      (h3.hasFDerivAt.comp y (turnMap g).hasFDerivAt)
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] =>
      L (EuclideanSpace.single i 1)) h4.fderiv).trans ?_
    refine congrArg (signTurn g 1).symm ?_
    refine (congrArg (fderiv ℝ _ (turnMap g y)) h2).trans ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← isHolonomy_torusHolonomy.apply_deriv hφ, ← signMove_proj]
    rfl

private theorem isInvolutive_torusFold : letI := torusInvolution.mulAction
    letI := isFiniteQuotient_torusFold.orbifoldSpace
    IsInvolutive (𝓡 3) CircleSphere := by
  let _ := torusInvolution.mulAction
  have h1 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  exact isFiniteQuotient_torusFold.isInvolutive (by omega) (fun g => Int.units_mul_self g) fun y =>
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h1.le

/-- **The slice**: the quotient of the torus and its flat bundle, without a perturbation. -/
def torusSlice : SliceDatum (𝓡 3) :=
  letI := torusInvolution.mulAction
  letI := isFiniteQuotient_torusFold.orbifoldSpace
  { Slice := CircleSphere
    orbifoldSpace := isFiniteQuotient_torusFold.orbifoldSpace
    isNearlyDouble := haveI := isInvolutive_torusFold; inferInstance
    frame := IsFiniteQuotient.metricFrame isIsometry_torusTurn
    bundle := IsFiniteQuotient.quaternionBundle isAction_torusHolonomy
      fun g _ => signTurn_map_mul g 1
    term := 0 }

instance : IsInvolutive (𝓡 3) torusSlice.Slice :=
  isInvolutive_torusFold

theorem isSharp_torusSlice : IsSharp (𝓡 3) torusSlice.Slice :=
  letI := torusInvolution.mulAction
  isFiniteQuotient_torusFold.isSharp

/-- The slice is the quotient of the torus by the half turn. -/
theorem exists_isInvolution_torusSlice :
    ∃ (s : Finset (Move (𝓡 3) torusSlice.Slice)) (m : Move (𝓡 3) torusSlice.Slice),
      IsInvolution s m ∧
        ∀ y : FlatTorus 3, (move m : FlatTorus 3 → FlatTorus 3) y = torusTurn y := by
  let _ := torusInvolution.mulAction
  obtain ⟨s, m, h, h1⟩ := isFiniteQuotient_torusFold.exists_isInvolution
  exact ⟨s, m, h, h1⟩

private theorem single_eq_sum {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    EuclideanSpace.single i (1 : ℝ) =
      ∑ l, R.transpose i l • ∑ m, R l m • EuclideanSpace.single m (1 : ℝ) := by
  rw [← sum_mul_smul, transpose_mul_of_mem hR]
  simp [Matrix.one_apply]

/-- **The metric** is that of the flat torus. -/
theorem isIsometry_torusSlice : (flatTorus 3).IsIsometry torusSlice.frame.cover (.refl _) :=
  letI := torusInvolution.mulAction
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ =>
    have h1 := IsFiniteQuotient.spin_mem isIsometry_torusTurn (isFiniteQuotient_torusFold.base x) x
    ⟨_, transpose_mem h1, fun i => (congrArg
      (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        L (EuclideanSpace.single i 1)) (mfderiv_id (I := 𝓡 3) (x := x))).trans
          (single_eq_sum h1 i)⟩⟩

private theorem frameSign_eq_one {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : FlatTorus 3)
    (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :
    frameSign (V := EuclideanSpace ℝ (Fin 3)) ((FlatTorus.orientation 3).toFun x)
      (fun i => ∑ l, R (Fin.cast hn i) l • EuclideanSpace.single l (1 : ℝ)) = 1 := by
  have h1 := frameSign_basis_of_eq (V := EuclideanSpace ℝ (Fin 3))
    (o := (FlatTorus.orientation 3).toFun x)
    (b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hn.symm))
      (Module.Basis.orientation_reindex _ _)
  have h3 := frameSign_sum_smul h1 (R := R.submatrix (finCongr hn) (finCongr hn)) (by
      rw [Matrix.det_submatrix_equiv_self, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2]
      exact one_pos)
  have h4 (l : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :
      EuclideanSpace.single (Fin.cast hn l) (1 : ℝ) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hn.symm) l := by
    rw [Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  exact (congrArg _ (funext fun i => ((finCongr hn).sum_comp _).symm.trans
    (Finset.sum_congr rfl fun l _ => congrArg (R _ _ • ·) (h4 l)))).trans h3

/-- The frames are positive. -/
theorem isOriented_torusSlice : torusSlice.frame.cover.IsOriented (FlatTorus.orientation 3) :=
  letI := torusInvolution.mulAction
  ⟨finrank_euclideanSpace_fin, fun x => frameSign_eq_one
    (IsFiniteQuotient.spin_mem isIsometry_torusTurn (isFiniteQuotient_torusFold.base x) x) x _⟩

end FurtherProofs.SkeinTriangle
