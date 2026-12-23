/-
The connection forms of equivariant maps and frames of a marked surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.GaugeEquation
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HarmonicVariation

/-!
# Connection forms with values in matrices

The adjoint representation of an irreducible representation preserves the product of matrices, and
only the scalar matrices are invariant.  An equivariant map `w` of the half-plane with equivariant
invertible matrices `u` gives the coefficients `ν` and `u⁻¹ (∂ - ν ∂̄) u` of an equivariant
operator.

## Main definitions

* `FurtherTheory.Faithful.matrixProduct`: the product of matrices, as vectors.

## Main results

* `FurtherTheory.Faithful.isSchurProduct_matrixProduct`: the product is equivariant.
* `FurtherTheory.Faithful.isConnectionForm_of_equivariant`: the coefficients of a map and a frame.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The product of matrices, read as vectors of a Euclidean space. -/
def matrixProduct (n : ℕ) : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ]
    EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin n × Fin n)) (F' := EuclideanSpace ℂ (Fin n × Fin n))).toLinearMap ∘ₗ
      LinearMap.mk₂ ℂ (fun x y => toVec (toVec.symm x * toVec.symm y))
        (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
        (fun _ _ _ => by simp [mul_add]) fun _ _ _ => by simp)

/-- The product of two matrices. -/
theorem matrixProduct_apply {n : ℕ} (x y : EuclideanSpace ℂ (Fin n × Fin n)) :
    matrixProduct n x y = toVec (toVec.symm x * toVec.symm y) :=
  rfl

variable {g n : ℕ} {d : ZMod n}

/-- **The adjoint representation preserves the product**, and by Schur's lemma only the scalars are
invariant. -/
theorem isSchurProduct_matrixProduct (ρ : IrreducibleRep g n d) :
    IsSchurProduct (adjointRep ρ) (matrixProduct n) (toVec 1) where
  assoc x y z := by simp [matrixProduct_apply, mul_assoc]
  one_mul x := by simp [matrixProduct_apply]
  mul_one x := by simp [matrixProduct_apply]
  map_mul γ x y := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    obtain ⟨A, rfl⟩ := toVec.surjective x
    obtain ⟨B, rfl⟩ := toVec.surjective y
    have hU : star (ρ.holonomy w) * ρ.holonomy w = 1 := mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
    simp only [matrixProduct_apply, LinearEquiv.symm_apply_apply, adjointRep_mk]
    simp only [mul_assoc, ← mul_assoc (star (ρ.holonomy w)) (ρ.holonomy w), hU, one_mul]
  map_one γ := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [adjointRep_mk, mul_one, ρ.holonomy_mul_star]
  exists_eq_smul v hv := by
    obtain ⟨A, rfl⟩ := toVec.surjective v
    obtain ⟨c, hc⟩ := exists_eq_smul_one (isIrreducible_tuple ρ) (Y := A) fun x => by
      have h1 := toVec.injective ((adjointRep_mk ρ (FreeGroup.of x) A).symm.trans
        (hv (PresentedGroup.mk _ (FreeGroup.of x))))
      have hU : star (ρ.holonomy (FreeGroup.of x)) * ρ.holonomy (FreeGroup.of x) = 1 :=
        mul_eq_one_comm.1 (ρ.holonomy_mul_star _)
      rw [show (tuple ρ x).1 = ρ.holonomy (FreeGroup.of x) from values_tuple ρ x]
      conv_rhs => rw [← h1, mul_assoc, hU, mul_one]
    exact ⟨c, by rw [hc, map_smul]⟩
  one_ne_zero h := by
    have : Nonempty (Fin n) := ⟨⟨0, (isIrreducible_tuple ρ).1⟩⟩
    exact one_ne_zero (toVec.map_eq_zero_iff.1 h)

section Family

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The derivatives in the plane of a smooth family are smooth families. -/
theorem contDiffOn_dz_family {G : P × ℂ → W} {O : Set (P × ℂ)} (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ G O) :
    ContDiffOn ℝ ∞ (fun x => dz (fun z => G (x.1, z)) x.2) O ∧
      ContDiffOn ℝ ∞ (fun x => dzbar (fun z => G (x.1, z)) x.2) O := by
  have h := hG.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hv : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun z => G (x.1, z)) x.2 v) O := fun v =>
    (h.clm_apply (contDiffOn_const (c := ((0 : P), v)))).congr fun x hx => by
      have h1 := (HasFDerivAt.comp (g := G) (f := fun z => (x.1, z)) x.2
        ((hG.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
        (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
      exact (congrArg (fun T : ℂ →L[ℝ] W => T v) h1).trans (by simp)
  exact ⟨contDiffOn_const.smul ((hv 1).sub (contDiffOn_const.smul (hv I))),
    contDiffOn_const.smul ((hv 1).add (contDiffOn_const.smul (hv I)))⟩

end Family

/-- A map with positive Jacobian has no zeros of `∂w`. -/
theorem dz_ne_zero_of_det_pos {w : ℂ → ℂ} {z : ℂ} (h : 0 < (fderiv ℝ w z).det) : dz w z ≠ 0 :=
  fun h0 => by
    rw [StableMappingClass.Moduli.det_fderiv, ← dz_eq_wirtinger, h0, map_zero, zero_sub,
      neg_pos] at h
    exact absurd h (normSq_nonneg _).not_gt

/-- The derivatives of a map followed by a holomorphic one. -/
theorem dz_holomorphic_comp {m w : ℂ → ℂ} {z : ℂ} (hm : DifferentiableAt ℂ m (w z))
    (hw : DifferentiableAt ℝ w z) :
    dz (fun x => m (w x)) z = deriv m (w z) * dz w z ∧
      dzbar (fun x => m (w x)) z = deriv m (w z) * dzbar w z := by
  refine dz_eq_of_hasFDerivAt ((hm.hasFDerivAt.restrictScalars ℝ).comp z hw.hasFDerivAt) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    fderiv_eq_smul_deriv, fderiv_apply_eq_dz]
  simp only [smul_eq_mul]
  ring

/-- The conjugate of the Beltrami coefficient of an equivariant map. -/
theorem beltrami_moebius {a b : SL(2, ℝ)} {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hwU : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (hwe : ∀ z ∈ upperHalfPlaneSet, w (moebius a z) = moebius b (w z)) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    deriv (moebius a) z * conj (dzbar w (moebius a z) / dz w (moebius a z)) =
      conj (deriv (moebius a) z) * conj (dzbar w z / dz w z) := by
  have hd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ w z := fun z hz =>
    (hw.differentiableOn (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have h1 := dz_comp (hd _ (moebius_mem a hz)) (differentiableAt_moebius a hz)
  have h2 := dz_holomorphic_comp (differentiableAt_moebius b (hwU z hz).1) (hd z hz)
  have h3 := dz_congr (f := w ∘ moebius a) (g := fun x => moebius b (w x)) (z := z)
    (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) hwe)
  rw [h1.1, h1.2, h2.1, h2.2, smul_eq_mul, smul_eq_mul] at h3
  have h4 := dz_ne_zero_of_det_pos (hwU z hz).2
  have h5 := dz_ne_zero_of_det_pos (hwU _ (moebius_mem a hz)).2
  have h6 : conj (deriv (moebius a) z) * (dzbar w (moebius a z) / dz w (moebius a z)) =
      deriv (moebius a) z * (dzbar w z / dz w z) := by
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff h5 h4]
    linear_combination dz w z * h3.2 - dzbar w z * h3.1
  simpa only [map_mul, conj_conj] using congrArg conj h6

open scoped Matrix.Norms.L2Operator

/-- The coefficients of smooth families of maps and frames are smooth. -/
theorem contDiffOn_connectionForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    (hU : IsOpen U) {w : P → ℂ → ℂ} {u : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hw : ContDiffOn ℝ ∞ (fun x : P × ℂ => w x.1 x.2) (U ×ˢ upperHalfPlaneSet))
    (hw0 : ∀ p ∈ U, ∀ z ∈ upperHalfPlaneSet, dz (w p) z ≠ 0)
    (hu : ContDiffOn ℝ ∞ (fun x : P × ℂ => u x.1 x.2) (U ×ˢ upperHalfPlaneSet))
    (hu1 : ∀ p ∈ U, ∀ z ∈ upperHalfPlaneSet, IsUnit (u p z)) :
    ContDiffOn ℝ ∞ (fun x : P × ℂ => conj (dzbar (w x.1) x.2 / dz (w x.1) x.2))
        (U ×ˢ upperHalfPlaneSet) ∧
      ContDiffOn ℝ ∞ (fun x : P × ℂ => toVec ((u x.1 x.2)⁻¹ * dzAlong (w x.1) (u x.1) x.2))
        (U ×ˢ upperHalfPlaneSet) := by
  have hO := hU.prod isOpen_upperHalfPlaneSet
  have hdw := contDiffOn_dz_family hO hw
  have hdu := contDiffOn_dz_family hO hu
  have hq : ContDiffOn ℝ ∞ (fun x : P × ℂ => dzbar (w x.1) x.2 / dz (w x.1) x.2)
      (U ×ˢ upperHalfPlaneSet) := by
    simp only [div_eq_mul_inv]
    exact hdw.2.mul (hdw.1.inv fun x hx => hw0 _ hx.1 _ hx.2)
  have hν := conjCLE.contDiff.comp_contDiffOn hq
  have hui : ContDiffOn ℝ ∞ (fun x : P × ℂ => (u x.1 x.2)⁻¹)
      (U ×ˢ upperHalfPlaneSet) := fun x hx => by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    obtain ⟨A, hA⟩ := hu1 _ hx.1 _ hx.2
    exact ContDiffAt.comp_contDiffWithinAt x (hA ▸ contDiffAt_ringInverse ℝ A) (hu x hx)
  exact ⟨hν, ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Matrix (Fin n) (Fin n) ℂ)
    toVec.toLinearMap).restrictScalars ℝ).contDiff.comp_contDiffOn
      (hui.mul (hdu.1.sub (hν.smul hdu.2)))⟩

/-- The coefficients of a smooth map and frame are smooth. -/
theorem contDiffOn_connectionForm_single {w : ℂ → ℂ} {u : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet) (hw0 : ∀ z ∈ upperHalfPlaneSet, dz w z ≠ 0)
    (hu : ContDiffOn ℝ ∞ u upperHalfPlaneSet) (hu1 : ∀ z ∈ upperHalfPlaneSet, IsUnit (u z)) :
    ContDiffOn ℝ ∞ (fun z => conj (dzbar w z / dz w z)) upperHalfPlaneSet ∧
      ContDiffOn ℝ ∞ (fun z => toVec ((u z)⁻¹ * dzAlong w u z)) upperHalfPlaneSet := by
  have hm : MapsTo (fun z : ℂ => ((0 : ℝ), z)) upperHalfPlaneSet (univ ×ˢ upperHalfPlaneSet) :=
    fun z hz => ⟨trivial, hz⟩
  have hz : ContDiffOn ℝ ∞ (fun z : ℂ => ((0 : ℝ), z)) upperHalfPlaneSet := by fun_prop
  have hw' : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => w x.2) (univ ×ˢ upperHalfPlaneSet) :=
    hw.comp contDiffOn_snd fun x hx => hx.2
  have hu' : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => u x.2) (univ ×ˢ upperHalfPlaneSet) :=
    hu.comp contDiffOn_snd fun x hx => hx.2
  obtain ⟨h1, h2⟩ := contDiffOn_connectionForm isOpen_univ hw' (fun _ _ => hw0) hu' fun _ _ => hu1
  have h3 := h1.comp (f := fun z : ℂ => ((0 : ℝ), z)) hz hm
  have h4 := h2.comp (f := fun z : ℂ => ((0 : ℝ), z)) hz hm
  exact ⟨h3, h4⟩

variable {h h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ ρ₀ : IrreducibleRep g n d}

/-- **The coefficients of an equivariant map and frame**: those of the derivative `∂ - ν ∂̄` along
the map and of the connection form of the frame. -/
theorem isConnectionForm_of_equivariant {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ v, ι (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator h₀) v) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hwU : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (hwe : ∀ v, ∀ z ∈ upperHalfPlaneSet, w (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
      moebius (FreeGroup.lift (markedGenerator h) v) (w z))
    {u : ℂ → Matrix (Fin n) (Fin n) ℂ} (hu : ContDiffOn ℝ ∞ u upperHalfPlaneSet)
    (hu1 : ∀ z ∈ upperHalfPlaneSet, IsUnit (u z))
    (hue : ∀ v, ∀ z ∈ upperHalfPlaneSet, u (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
      ρ.holonomy v * u z * star (ρ₀.holonomy v)) :
    IsConnectionForm ι (adjointRep ρ₀) (fun z => conj (dzbar w z / dz w z))
      fun z => toVec ((u z)⁻¹ * dzAlong w u z) := by
  have hβ : ∀ v, ∀ z ∈ upperHalfPlaneSet, _ := fun v z hz =>
    beltrami_moebius (a := FreeGroup.lift (markedGenerator h₀) v) hw hwU (hwe v) hz
  have hs := contDiffOn_connectionForm_single hw (fun z hz => dz_ne_zero_of_det_pos (hwU z hz).2)
    hu hu1
  refine ⟨hs.1, fun γ z hz => ?_, fun γ z hz => ?_, hs.2⟩
  · obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [hι]
    exact hβ v z hz
  · obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [hι, adjointRep_mk, ← map_smul]
    refine congrArg toVec ?_
    set a := FreeGroup.lift (markedGenerator h₀) v
    have hd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ u z := fun z hz =>
      (hu.differentiableOn (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have h1 := dz_comp (hd _ (moebius_mem a hz)) (differentiableAt_moebius a hz)
    have h2 := dz_clm (ContinuousLinearMap.mulLeftRight ℂ _ (ρ.holonomy v) (star (ρ₀.holonomy v)))
      (hd z hz)
    have h3 := dz_congr (f := u ∘ moebius a)
      (g := fun x => ρ.holonomy v * u x * star (ρ₀.holonomy v)) (z := z)
      (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) (hue v))
    simp only [ContinuousLinearMap.mulLeftRight_apply] at h2
    rw [h1.1, h1.2, h2.1, h2.2] at h3
    have h4 : deriv (moebius a) z • dzAlong w u (moebius a z) =
        ρ.holonomy v * dzAlong w u z * star (ρ₀.holonomy v) := by
      rw [dzAlong, smul_sub, h3.1, smul_smul, hβ v z hz, mul_comm, mul_smul, h3.2, dzAlong, mul_sub,
        sub_mul, mul_smul_comm, smul_mul_assoc]
    have h5 : (u (moebius a z))⁻¹ =
        ρ₀.holonomy v * (u z)⁻¹ * star (ρ.holonomy v) := by
      rw [hue v z hz]
      refine Matrix.inv_eq_right_inv ?_
      have h6 : u z * (u z)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hu1 z hz))
      have h7 : star (ρ₀.holonomy v) * ρ₀.holonomy v = 1 :=
        mul_eq_one_comm.1 (ρ₀.holonomy_mul_star _)
      simp only [mul_assoc]
      rw [← mul_assoc (star (ρ₀.holonomy v)), h7, one_mul, ← mul_assoc (u z), h6, one_mul,
        ρ.holonomy_mul_star]
    have h7 : star (ρ.holonomy v) * ρ.holonomy v = 1 := mul_eq_one_comm.1 (ρ.holonomy_mul_star _)
    rw [← mul_smul_comm, h4, h5]
    simp only [mul_assoc]
    rw [← mul_assoc (star (ρ.holonomy v)), h7, one_mul]

end FurtherTheory.Faithful
