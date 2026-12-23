/-
Connections on the torus ends of a framed four-manifold in flat coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Rotation
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Connections on torus ends

A connection on a framed four-manifold is pulled back to the flat coordinates of a torus end.  The
pull-back is twisted under the translations of the torus by which the group acts, it is
anti-self-dual where the connection is, and its curvature has the same norm.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.coord Φ`: the coordinates in which the metric is standard.
* `FurtherProofs.PropertyP.TorusEnd.form Φ he A`: the pull-back.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.isFlatInstanton_form`: anti-self-dual connections.
* `FurtherProofs.PropertyP.TorusEnd.isTwistedTranslation_form`: the action of the group.
* `FurtherProofs.PropertyP.TorusEnd.covNormSq_form`: the energy density.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- The time of a point of four-space and its coordinates on the torus with sides `ℓ`. -/
def torusCoord (ℓ : Fin 3 → ℝ) : Space 4 →L[ℝ] ℝ × (Fin 3 → ℝ) :=
  (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).prod
    (ContinuousLinearMap.pi fun i => (ℓ i)⁻¹ • (EuclideanSpace.proj i.succ : Space 4 →L[ℝ] ℝ))

/-- The coordinates of the point with given coordinates. -/
theorem torusCoord_torusPoint {ℓ : Fin 3 → ℝ} (hℓ : ∀ i, 0 < ℓ i) (p : ℝ × (Fin 3 → ℝ)) :
    torusCoord ℓ (torusPoint ℓ p) = p := by
  refine Prod.ext (torusPoint_apply_zero p) (funext fun i => ?_)
  show (ℓ i)⁻¹ * torusPoint ℓ p i.succ = p.2 i
  rw [torusPoint_apply_succ, inv_mul_cancel_left₀ (hℓ i).ne']

/-- The coordinate fields of the torus. -/
theorem torusCoord_basisVec (ℓ : Fin 3 → ℝ) (i : Fin 4) :
    torusCoord ℓ (basisVec i) = ((Fin.cons 1 ℓ : Fin 4 → ℝ) i)⁻¹ • endBasis i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Prod.ext ?_ (funext fun j => ?_)
    · simp [torusCoord, endBasis]
    · simp [torusCoord, endBasis]
  · refine Prod.ext ?_ (funext fun j => ?_)
    · simp [torusCoord, endBasis]
    · simp [torusCoord, endBasis, Pi.single_apply]
      aesop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace TorusEnd

/-- The coordinates of an end in which the metric is the standard metric of four-space. -/
def coord (Φ : TorusEnd e G) (y : Space 4) : M :=
  Φ.toFun (torusCoord Φ.length y)

variable (Φ : TorusEnd e G) {y : Space 4}

/-- The coordinates are smooth for positive times. -/
theorem contMDiffOn_coord : ContMDiffOn 𝓘(ℝ, Space 4) I ∞ Φ.coord (slab (Ioi 0)) :=
  Φ.contMDiffOn_toFun.comp (torusCoord Φ.length).contMDiff.contMDiffOn fun _ hy => hy

/-- The coordinates are differentiable for positive times. -/
theorem mdifferentiableAt_coord (hy : 0 < y 0) : MDifferentiableAt 𝓘(ℝ, Space 4) I Φ.coord y :=
  (Φ.contMDiffOn_coord.contMDiffAt ((isOpen_slab isOpen_Ioi).mem_nhds hy)).mdifferentiableAt
    (by simp)

/-- The coordinate fields in the frame of the manifold. -/
theorem mfderiv_coord (hy : 0 < y 0) (i : Fin 4) :
    mfderiv 𝓘(ℝ, Space 4) I Φ.coord y (basisVec i) =
      ∑ j, Φ.turn (torusCoord Φ.length y).2 i j • e j (Φ.coord y) := by
  have ho : IsOpen {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h := mfderiv_comp y ((Φ.contMDiffOn_toFun.contMDiffAt (x := torusCoord Φ.length y)
    (ho.mem_nhds hy)).mdifferentiableAt (by simp)) (torusCoord Φ.length).mdifferentiableAt
  rw [ContinuousLinearMap.mfderiv_eq] at h
  let L : ℝ × (Fin 3 → ℝ) →L[ℝ] TangentSpace I (Φ.coord y) :=
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (torusCoord Φ.length y)
  have h1 : L (endBasis i) = (Fin.cons 1 Φ.length : Fin 4 → ℝ) i •
      ∑ j, Φ.turn (torusCoord Φ.length y).2 i j • e j (Φ.coord y) := Φ.mfderiv_toFun (y 0) _ i hy
  have h2 : (Fin.cons 1 Φ.length : Fin 4 → ℝ) i ≠ 0 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using (Φ.length_pos i).ne'
  refine (DFunLike.congr_fun h (basisVec i)).trans ?_
  refine (congrArg L (torusCoord_basisVec Φ.length i)).trans ?_
  rw [map_smul, h1, inv_smul_smul₀ h2]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The components of the one-form `A` in the coordinates of the end. -/
def form (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (y : Space 4) :
    ℍ[ℝ] :=
  formPullback he Φ.coord A y (basisVec i)

variable {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]} {J : Set ℝ}

omit [FiniteDimensional ℝ E] in
/-- The coefficients of the coordinate fields. -/
theorem coeff_mfderiv_coord (hy : 0 < y 0) (i j : Fin 4) :
    he.coeff j (Φ.coord y) (mfderiv 𝓘(ℝ, Space 4) I Φ.coord y (basisVec i)) =
      Φ.turn (torusCoord Φ.length y).2 i j := by
  have h1 : ∀ k, he.coeff j (Φ.coord y) (e k (Φ.coord y)) = if k = j then 1 else 0 := fun k => by
    have h2 := (he.toBasisAt (mem_univ (Φ.coord y))).repr_self k
    rw [he.toBasisAt_coe] at h2
    rw [he.coeff_apply_of_mem (mem_univ _) (e k), h2, Finsupp.single_apply]
  rw [Φ.mfderiv_coord hy, map_sum]
  simp only [map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The form is the turned form. -/
theorem form_apply (hy : 0 < y 0) (i : Fin 4) : Φ.form he A i y =
    ∑ j, Φ.turn (torusCoord Φ.length y).2 i j • A j (Φ.coord y) := by
  rw [form, formPullback_apply]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· • A j (Φ.coord y)) (Φ.coeff_mfderiv_coord hy i j)

/-- The pull-back of an imaginary form is imaginary. -/
theorem re_form (hA : ∀ i x, (A i x).re = 0) (i : Fin 4) (y : Space 4) :
    (Φ.form he A i y).re = 0 :=
  re_formPullback hA _

/-- The pull-back of a smooth form is smooth. -/
theorem contDiffOn_form [BoundarylessManifold I M] (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (i : Fin 4) : ContDiffOn ℝ ∞ (Φ.form he A i) (slab (Ioi 0)) :=
  (contDiffOn_formPullback (isOpen_slab isOpen_Ioi) Φ.contMDiffOn_coord hA).clm_apply
    contDiffOn_const

/-- **The curvature** in the coordinates is the turned curvature. -/
theorem curv_form [BoundarylessManifold I M] (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hy : 0 < y 0) (i j : Fin 4) : curv quaternionBracket (Φ.form he A) i j y =
      rotated (Φ.turn (torusCoord Φ.length y).2) (fun k l => curvature he A k l (Φ.coord y))
        i j := by
  have hS := isOpen_slab (isOpen_Ioi (a := (0 : ℝ)))
  have h := curvature_formPullback (he := he) hS Φ.contMDiffOn_coord hA hy (basisVec i) (basisVec j)
  simp only [Φ.coeff_mfderiv_coord hy] at h
  refine Eq.trans ?_ h
  have hd : DifferentiableAt ℝ (formPullback he Φ.coord A) y :=
    ((contDiffOn_formPullback hS Φ.contMDiffOn_coord hA).contDiffAt
      (hS.mem_nhds hy)).differentiableAt (by simp)
  have h1 : ∀ k l, pd k (Φ.form he A l) y =
      fderiv ℝ (formPullback he Φ.coord A) y (basisVec k) (basisVec l) := fun k l => by
    have h2 : HasFDerivAt (Φ.form he A l) _ y :=
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec l) y)
    rw [pd, h2.fderiv]
    simp
  rw [curv, h1, h1, quaternionBracket_apply, formCurvature, Ring.lie_def]
  rfl

/-- **Anti-self-dual connections** are instantons in the coordinates. -/
theorem isFlatInstanton_form [BoundarylessManifold I M] (hA : IsConnection I q A) (hJ : J ⊆ Ioi 0)
    (h : ∀ y ∈ slab J, ∀ i, selfDualCurvature he A i (Φ.coord y) = 0) :
    IsFlatInstanton (slab J) (Φ.form he A) where
  contDiffOn i := (Φ.contDiffOn_form (fun i => (hA i).1) i).mono fun _ hy => hJ hy
  re_eq_zero i y _ := Φ.re_form (fun i => (hA i).2.1) i y
  selfDual_eq_zero i y hy := by
    simp only [Φ.curv_form (fun i => (hA i).1) (hJ hy)]
    exact selfDual_rotated (Φ.turn_mem _) (fun k l => curvature_neg he A l k _) (h y hy) i

/-- **The energy density** in the coordinates. -/
theorem covNormSq_form [BoundarylessManifold I M] (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hy : 0 < y 0) : covNormSq quaternionBracket (Φ.form he A) 0 y =
      2 * energyDensity he A (Φ.coord y) := by
  have h1 : covNormSq quaternionBracket (Φ.form he A) 0 y =
      ∑ i, ∑ j, ‖curv quaternionBracket (Φ.form he A) i j y‖ ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ fun _ => rfl
  have h2 : ∀ k l, ‖curvature he A k l (Φ.coord y)‖ = ‖curvature he A l k (Φ.coord y)‖ :=
    fun k l => by rw [curvature_neg, norm_neg]
  have h3 : ∀ k, ‖curvature he A k k (Φ.coord y)‖ = 0 := fun k => by
    simp [curvature, extDeriv, structureFunction, Ring.lie_def]
  rw [h1]
  simp only [Φ.curv_form hA hy]
  rw [sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem _)).1]
  have h4 : energyDensity he A (Φ.coord y) =
      ‖curvature he A 0 1 (Φ.coord y)‖ ^ 2 + ‖curvature he A 2 3 (Φ.coord y)‖ ^ 2 +
      (‖curvature he A 0 2 (Φ.coord y)‖ ^ 2 + ‖curvature he A 3 1 (Φ.coord y)‖ ^ 2) +
      (‖curvature he A 0 3 (Φ.coord y)‖ ^ 2 + ‖curvature he A 1 2 (Φ.coord y)‖ ^ 2) := by
    simp only [energyDensity, Fin.sum_univ_three]
    rfl
  simp only [h4, Fin.sum_univ_four, h3, h2 1 0, h2 2 0, h2 3 0, h2 2 1, h2 3 1, h2 3 2]
  ring

/-- The curvature in the coordinates is bounded by the energy density. -/
theorem norm_curv_form_le [BoundarylessManifold I M] (hA : IsConnection I q A) (hy : 0 < y 0)
    {ρ : ℝ} (hρ : √(energyDensity he A (Φ.coord y)) ≤ ρ) (i j : Fin 4) :
    ‖curv quaternionBracket (Φ.form he A) i j y‖ ≤ 2 * ρ := by
  have h1 := norm_covTensor_le (β := quaternionBracket) (a := Φ.form he A) 0 ![i, j] y
  rw [covTensor_pair, Φ.covNormSq_form (fun i => (hA i).1) hy, Real.sqrt_mul zero_le_two] at h1
  refine h1.trans (mul_le_mul ?_ hρ (Real.sqrt_nonneg _) zero_le_two)
  rw [Real.sqrt_le_left zero_le_two]
  norm_num

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The coordinates are periodic. -/
theorem coord_add_int (hy : 0 < y 0) (n : Fin 3 → ℤ) :
    Φ.coord (y + torusPoint Φ.length (0, fun i => n i)) = Φ.coord y := by
  rw [coord, map_add, torusCoord_torusPoint Φ.length_pos]
  have h : y 0 + 0 = y 0 := add_zero _
  exact (Φ.toFun_eq_iff (y 0 + 0) (y 0) _ _ (by rwa [h]) hy).2 ⟨h, n, fun i => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The action of the group in the coordinates. -/
theorem coord_add (g : G) (hy : 0 < y 0) :
    Φ.coord (y + torusPoint Φ.length (0, Φ.shift g)) = g • Φ.coord y := by
  rw [coord, map_add, torusCoord_torusPoint Φ.length_pos]
  refine Eq.trans ?_ (Φ.smul_toFun g (y 0) (torusCoord Φ.length y).2 hy).symm
  rw [Prod.add_def, add_zero]
  rfl

/-- **The group acts by twisted translations.** -/
theorem isTwistedTranslation_form (ht : IsTwist e q) (hA : IsConnection I q A) (hJ : J ⊆ Ioi 0)
    (g : G) : IsTwistedTranslation J (Φ.form he A) (torusPoint Φ.length (0, Φ.shift g)) (q g) where
  apply_zero := torusPoint_apply_zero _
  norm_eq_one := ht.norm_eq_one g
  apply_add i y hy := by
    have h0 : 0 < y 0 := hJ hy
    set s := torusPoint Φ.length (0, Φ.shift g) with hs
    have h1 : 0 < (y + s) 0 := by simpa [hs, torusPoint_apply_zero] using h0
    have h2 := formPullback_comp (he := he) (A := A) (φ := fun z => z + s) (y := y)
      (Φ.mdifferentiableAt_coord h1) (by fun_prop)
    have h3 : (fun z => g • Φ.coord z) =ᶠ[𝓝 y] Φ.coord ∘ fun z => z + s :=
      Filter.eventually_of_mem ((isOpen_slab isOpen_Ioi).mem_nhds h0) fun z hz =>
        (Φ.coord_add g hz).symm
    rw [← formPullback_congr h3] at h2
    have h4 := DFunLike.congr_fun h2 (basisVec i)
    rw [formPullback_smul ht hA (Φ.mdifferentiableAt_coord h0)] at h4
    rw [form, form, h4]
    simp

/-- The pull-back is periodic. -/
theorem isSlicePeriodic_form (hJ : J ⊆ Ioi 0) (i : Fin 4) :
    IsSlicePeriodic Φ.length J (Φ.form he A i) := fun y hy n => by
  have h0 : 0 < y 0 := hJ hy
  set s := torusPoint Φ.length (0, fun i => (n i : ℝ)) with hs
  have h1 : 0 < (y + s) 0 := by simpa [hs, torusPoint_apply_zero] using h0
  have h2 := formPullback_comp (he := he) (A := A) (φ := fun z => z + s) (y := y)
    (Φ.mdifferentiableAt_coord h1) (by fun_prop)
  have h3 : Φ.coord =ᶠ[𝓝 y] Φ.coord ∘ fun z => z + s :=
    Filter.eventually_of_mem ((isOpen_slab isOpen_Ioi).mem_nhds h0) fun z hz =>
      (Φ.coord_add_int hz n).symm
  rw [← formPullback_congr h3] at h2
  have h4 := DFunLike.congr_fun h2 (basisVec i)
  rw [form, form, h4]
  simp

end TorusEnd

end FurtherProofs.PropertyP
