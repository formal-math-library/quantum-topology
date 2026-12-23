/-
The bundle of quaternion algebras of a bifold bundle with a connection.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Frame

/-!
# The quaternion bundle of a bundle in the sense of bifolds

The changes of frames of a bundle with structure group `SO(3)` act on the quaternions by algebra
automorphisms, which turn the imaginary part and keep the real one, and the potentials of a
connection act by the derivations that belong to them.  This gives a bundle of quaternion algebras
over the frame of the metric.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.quaternionTurn`: the automorphism over a rotation.
* `FurtherProofs.InstantonKnot.Official.quaternionBundle`: the bundle.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- An endomorphism of `ℝ³` acting on the imaginary part of a quaternion. -/
def imAction : End3 →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mk₂ ℝ (fun a p => imQuaternion (a (vecPart p)))
    (fun a b p => by ext <;> simp [im_re, im_imI, im_imJ, im_imK])
    (fun c a p => by ext <;> simp [im_re, im_imI, im_imJ, im_imK])
    (fun a p q => by
      rw [show vecPart (p + q) = vecPart p + vecPart q by
        ext k; fin_cases k <;> simp [vecPart], map_add]
      ext <;> simp [im_re, im_imI, im_imJ, im_imK])
    (fun c a p => by
      rw [show vecPart (c • p) = c • vecPart p by
        ext k; fin_cases k <;> simp [vecPart], map_smul]
      ext <;> simp [im_re, im_imI, im_imJ, im_imK])

theorem imAction_apply (a : End3) (p : ℍ[ℝ]) : imAction a p = imQuaternion (a (vecPart p)) := rfl

/-- A quaternion is its real part and its imaginary part. -/
theorem re_add_imQuaternion_vecPart (p : ℍ[ℝ]) : (p.re : ℍ[ℝ]) + imQuaternion (vecPart p) = p := by
  ext <;> simp [im_re, im_imI, im_imJ, im_imK, vecPart]

/-- Products act one after the other. -/
theorem imAction_mul_apply (a b : End3) (p : ℍ[ℝ]) :
    imAction (a * b) p = imAction a (imAction b p) := by
  rw [imAction_apply, imAction_apply, imAction_apply]
  congr 1
  refine congrArg a (imQuaternion_injective ?_).symm
  exact imQuaternion_vecPart (im_re _)

/-- Real quaternions are killed. -/
theorem imAction_coe (a : End3) (c : ℝ) : imAction a (c : ℍ[ℝ]) = 0 := by
  rw [imAction_apply, show vecPart (c : ℍ[ℝ]) = 0 by ext k; fin_cases k <;> simp [vecPart],
    map_zero]
  ext <;> simp [im_re, im_imI, im_imJ, im_imK]

/-- A skew endomorphism acts by the commutator with its quaternion. -/
theorem imAction_of_skew {a : End3} (ha : star a = -a) (p : ℍ[ℝ]) :
    imAction a p = spinValue a * p - p * spinValue a := by
  rw [imAction_apply, spin_commutator ha]
  conv_rhs => rw [← re_add_imQuaternion_vecPart p]
  rw [mul_add, add_mul, Quaternion.coe_commutes]
  abel

/-- Conjugation by a unit quaternion. -/
def conjugation (q : ℍ[ℝ]) (hq : ‖q‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun p := q * p * star q
  invFun p := star q * p * q
  map_add' p p' := by rw [mul_add, add_mul]
  map_smul' c p := by simp
  left_inv p := by
    simp only [mul_assoc, (unit_mul_star hq).2, mul_one]
    rw [← mul_assoc, (unit_mul_star hq).2, one_mul]
  right_inv p := by
    simp only [mul_assoc, (unit_mul_star hq).1, mul_one]
    rw [← mul_assoc, (unit_mul_star hq).1, one_mul]
  norm_map' p := by
    show ‖q * p * star q‖ = ‖p‖
    rw [norm_mul, norm_mul, norm_star, hq, one_mul, mul_one]

open scoped Classical in
/-- The automorphism of the quaternions over a rotation. -/
def quaternionTurn (h : End3) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  if hh : IsRotation h then conjugation (exists_lifts hh).choose (exists_lifts hh).choose_spec.1
  else LinearIsometryEquiv.refl ℝ ℍ[ℝ]

/-- The automorphism is multiplicative. -/
theorem quaternionTurn_mul (h : End3) (p q : ℍ[ℝ]) :
    quaternionTurn h (p * q) = quaternionTurn h p * quaternionTurn h q := by
  unfold quaternionTurn
  split_ifs with hh
  · set u := (exists_lifts hh).choose
    show u * (p * q) * star u = u * p * star u * (u * q * star u)
    have hu : star u * u = 1 := (unit_mul_star (exists_lifts hh).choose_spec.1).2
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u, hu, one_mul]
  · rfl

/-- The automorphism over a rotation keeps real parts and turns imaginary ones. -/
theorem quaternionTurn_eq {h : End3} (hh : IsRotation h) (p : ℍ[ℝ]) :
    quaternionTurn h p = (p.re : ℍ[ℝ]) + imAction h p := by
  rw [quaternionTurn, dif_pos hh, imAction_apply, (exists_lifts hh).choose_spec.2]
  set u := (exists_lifts hh).choose
  have hu : u * star u = 1 := (unit_mul_star (exists_lifts hh).choose_spec.1).1
  show u * p * star u = _
  conv_lhs => rw [← re_add_imQuaternion_vecPart p]
  rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc _ u, hu, mul_one]

/-- The automorphism over a rotation is conjugation by each quaternion over it. -/
theorem quaternionTurn_of_lifts {h : End3} {q : ℍ[ℝ]} (hh : IsRotation h)
    (hq : LiftsRotation q h) (p : ℍ[ℝ]) : quaternionTurn h p = q * p * star q := by
  rw [quaternionTurn_eq hh, imAction_apply, hq.2]
  conv_rhs => rw [← re_add_imQuaternion_vecPart p]
  rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc _ q, (unit_mul_star hq.1).1, mul_one]

/-- The automorphism over a product. -/
theorem quaternionTurn_mul_apply {g h : End3} (hg : IsRotation g) (hh : IsRotation h) (p : ℍ[ℝ]) :
    quaternionTurn (g * h) p = quaternionTurn g (quaternionTurn h p) := by
  rw [quaternionTurn_eq (isRotation_mul hg hh), quaternionTurn_eq hh, quaternionTurn_eq hg, map_add,
    imAction_coe, zero_add, imAction_mul_apply]
  congr 2
  simp [imAction_apply, im_re]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- The value of a one-form on a tangent vector, in the frame of a chart. -/
def formValue (b : FrameOneForm A) (i : A.Index) (p : M) : TangentSpace I p →ₗ[ℝ] End3 :=
  (∑ μ, (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).toLinearMap.smulRight (b i (inv A i p) μ)) ∘ₗ
    (coordinates A i p).toLinearMap

theorem formValue_apply (b : FrameOneForm A) (i : A.Index) (p : M) (v : TangentSpace I p) :
    formValue b i p v = ∑ μ, coordinates A i p v μ • b i (inv A i p) μ := by
  simp [formValue]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The change of frames between two charts. -/
def change (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i)) (j i : A.Index) : M → End3 :=
  cocycle P (wholeSection (I := I) (hA j)) (wholeSection (I := I) (hA i))

/-- The change of frames is a rotation. -/
theorem isRotation_change (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i)) {i j : A.Index}
    {p : M} (hpj : p ∈ A.chart j '' A.domain j) (hpi : p ∈ A.chart i '' A.domain i) :
    IsRotation (change (I := I) P hA j i p) :=
  isRotation_cocycle (ρ := wholeSection (hA j)) (σ := wholeSection (hA i)) hpj hpi

/-- The change of frames is smooth. -/
theorem contMDiffAt_change (P : BifoldBundle A) (hA : ∀ i, Convex ℝ (A.domain i)) {i j : A.Index}
    {p : M} (hpj : p ∈ A.chart j '' A.domain j) (hpi : p ∈ A.chart i '' A.domain i) :
    ContMDiffAt I 𝓘(ℝ, End3) ∞ (change (I := I) P hA j i) p :=
  contMDiffAt_cocycle (ρ := wholeSection (hA j)) (σ := wholeSection (hA i)) hpj hpi

/-- **The law of a connection** on the manifold: how its potentials change with the frame. -/
theorem change_mul_formValue {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    (hA : ∀ i, Convex ℝ (A.domain i)) {i j : A.Index} {p : M} (hpi : p ∈ A.chart i '' A.domain i)
    (hpj : p ∈ A.chart j '' A.domain j) {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (a : ι) :
    change P hA j i p * formValue B i p (e a p) =
      frameDeriv e a (change P hA j i) p + formValue B j p (e a p) * change P hA j i p := by
  have hr := inv_spec hpi
  have hl : A.IsLift i j _ _ := isLift_chartChange (wholeSection (I := I) (hA j)) i
  have hrU : inv A i p ∈ changeDomain (wholeSection (I := I) (hA j)) i :=
    ⟨hr.1, show A.chart i (inv A i p) ∈ _ by rw [hr.2]; exact hpj⟩
  have hψ : ∀ q ∈ A.chart i '' A.domain i,
      chartChange (wholeSection (I := I) (hA j)) i (inv A i q) = inv A j q := fun q hq =>
    congrArg (inv A j) (inv_spec hq).2
  obtain ⟨h, hh, he⟩ := exists_frameChange P hl hrU (isFree_of_mem_domain hr.1)
  have hσ : ContMDiffAt I 𝓘(ℝ, Coord n) ∞ (inv A i) p :=
    (wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hpi)
  have hc : change P hA j i =ᶠ[𝓝 p] h ∘ inv A i := by
    filter_upwards [hσ.continuousAt.eventually he,
      (wholeSection (I := I) (hA i)).isOpen_baseSet.mem_nhds hpi] with q hq hqi
    rw [Function.comp_apply, hq.2.2, hψ q hqi]
    rfl
  set v := coordinates A i p (e a p)
  have hd : frameDeriv e a (change P hA j i) p = ∑ μ, v μ • pderiv μ h (inv A i p) := by
    have h1 := mfderiv_comp p (hh.contMDiffAt.mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt (by simp))
    rw [frameDeriv, hc.mfderiv_eq, h1, mfderiv_eq_fderiv]
    show fderiv ℝ h (inv A i p) v = _
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp [map_sum, pderiv]
  have hJ : ∑ ν, coordinates A j p (e a p) ν • B j (inv A j p) ν =
      ∑ μ, v μ • ∑ ν, jacobian (chartChange (wholeSection (I := I) (hA j)) i) (inv A i p) ν μ •
        B j (inv A j p) ν := by
    rw [coordinates_apply (hA i) (hA j) hpi hpj]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (coordinates A i p (e a p))]
    simp [map_sum, jacobian, v]
  rw [hd, formValue_apply, formValue_apply, hJ, hc.self_of_nhds, Function.comp_apply,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 := connection_law hB hl he μ
  rw [hψ p hpi] at h1
  rw [smul_mul_end3, h1, mul_smul_end3, smul_sub_end3, add_sub_cancel]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The value of a skew one-form is skew. -/
theorem star_formValue {b : FrameOneForm A} (hb : ∀ i x μ, star (b i x μ) = -b i x μ) (i : A.Index)
    (p : M) (v : TangentSpace I p) : star (formValue b i p v) = -formValue b i p v := by
  rw [formValue_apply, star_sum_end3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hb, smul_neg]

/-- A skew endomorphism acts by a derivation of the quaternions. -/
theorem imAction_mul {a : End3} (ha : star a = -a) (p q : ℍ[ℝ]) :
    imAction a (p * q) = imAction a p * q + p * imAction a q := by
  rw [imAction_of_skew ha, imAction_of_skew ha, imAction_of_skew ha]
  noncomm_ring

/-- A skew endomorphism acts by a skew map of the quaternions. -/
theorem inner_imAction {a : End3} (ha : star a = -a) (p q : ℍ[ℝ]) :
    ⟪imAction a p, q⟫ + ⟪p, imAction a q⟫ = 0 := by
  rw [imAction_of_skew ha, imAction_of_skew ha]
  simp [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, spin_re]
  ring

variable [LindelofSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

omit [LindelofSpace M] in
/-- Near a point of two charts the automorphisms over the changes of frames are given by their
entries. -/
theorem quaternionTurn_change_eq {i j : A.Index} {x : M} (hj : x ∈ A.chart j '' A.domain j)
    (hi : x ∈ A.chart i '' A.domain i) (p : ℍ[ℝ]) :
    (fun y => quaternionTurn (change (I := I) P hA j i y) p) =ᶠ[𝓝 x]
      fun y => (p.re : ℍ[ℝ]) + imAction (change (I := I) P hA j i y) p := by
  filter_upwards [(A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hi,
    (A.isOpen_image j _ (A.isOpen_domain j) Subset.rfl).mem_nhds hj] with y hyi hyj
  exact quaternionTurn_eq (isRotation_change P hA hyj hyi) p

/-- The changes of frames and the potentials, acting on quaternions. -/
def bundleCover (hB : P.IsConnection B) : BundleCover (frameCover (I := I) g ho hA) ℍ[ℝ] where
  change k l x := quaternionTurn (change P hA k.1 l.1 x)
  contMDiffOn_change k l p x hx := by
    refine (ContMDiffAt.congr_of_eventuallyEq ?_
      (quaternionTurn_change_eq hA hx.1 hx.2 p)).contMDiffWithinAt
    exact contMDiffAt_const.add ((imAction.flip p).toContinuousLinearMap.contMDiff.contMDiffAt.comp
      x (contMDiffAt_change P hA hx.1 hx.2))
  change_change k l m x p hk hl hm := by
    rw [← quaternionTurn_mul_apply (isRotation_change P hA hk hl) (isRotation_change P hA hl hm)]
    exact congrArg (fun h => quaternionTurn h p) (cocycle_mul (ρ := wholeSection (hA k.1))
      (σ := wholeSection (hA l.1)) (θ := wholeSection (hA m.1)) hk hl hm)
  potential k x := imAction ∘ₗ formValue B k.1 x
  contMDiffOn_potential k i p x hx := by
    have hσ := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
    have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
    have h : ContMDiffAt I 𝓘(ℝ, End3) ∞
        (fun y => ∑ μ, column g k.1 i (inv A k.1 y) μ • B k.1 (inv A k.1 y) μ) x :=
      (ContDiffAt.sum fun μ _ => (contDiffAt_euclidean.1
        ((contDiffOn_column g k.1 i).contDiffAt hd) μ).smul
        ((hB.1 k.1 μ).contDiffAt hd)).contMDiffAt.comp x hσ
    refine (((imAction.flip p).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      h).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx] with y hy
    show imAction (formValue B k.1 y (chartFrame g k.1 i y)) p = _
    rw [formValue_apply, coordinates_chartFrame g (hA k.1) hy]
    rfl
  inner_potential k x v := inner_imAction (star_formValue hB.2.2.1 _ x v)
  change_potential k l m i x p hk hl hm := by
    set e := (frameCover (I := I) g ho hA).frame m
    have h1 : frameDeriv e i (fun y => quaternionTurn (change P hA k.1 l.1 y) p) x =
        imAction (frameDeriv e i (change P hA k.1 l.1) x) p := by
      have hc := (contMDiffAt_change (I := I) P hA hk hl).mdifferentiableAt (by simp)
      have hL := (imAction.flip p).toContinuousLinearMap.mdifferentiableAt.comp x hc
      rw [frameDeriv, (quaternionTurn_change_eq hA hk hl p).mfderiv_eq]
      exact (frameDeriv_fun_add e i mdifferentiableAt_const hL).trans (by
        rw [frameDeriv_fun_const, zero_add]
        exact frameDeriv_clm_apply e i (imAction.flip p).toContinuousLinearMap hc)
    rw [h1, quaternionTurn_eq (isRotation_change P hA hk hl), quaternionTurn_eq
      (isRotation_change P hA hk hl)]
    show _ + imAction _ (imAction (formValue B l.1 x (e i x)) p) =
      _ + imAction (formValue B k.1 x (e i x)) _
    rw [map_add, imAction_coe, zero_add, ← imAction_mul_apply, ← imAction_mul_apply,
      change_mul_formValue hB hA hl hk e i, map_add, LinearMap.add_apply]
    simp [imAction_apply, im_re]

/-- The bundle of quaternion algebras of a bundle with a connection. -/
def quaternionBundle (hB : P.IsConnection B) :
    QuaternionBundle (frameCover (I := I) g ho hA).toMetricFrame :=
  (bundleCover g ho hA hB).toQuaternionBundle (fun _ _ _ => quaternionTurn_mul _) fun k x v =>
    imAction_mul (star_formValue hB.2.2.1 k.1 x v)

end FurtherProofs.InstantonKnot.Official
