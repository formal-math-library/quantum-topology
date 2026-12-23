/-
The real spheres of one arc have constant phase.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Matching
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-!
# The phase of the real spheres

The volume form of the slice of one arc takes values in one real line of `ℂ` on Hermitian
triples, so the spheres of Hermitian matrices have one constant squared phase in the fibres.

## Main results

* `KhovanovStudies.SymplecticKhovanov.exists_isGrading_realSphere`.
-/

open Set EmbeddedKahler SymplecticKhovanov
open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- The basis of the slice of one arc used by its volume form. -/
abbrev sliceBasis : Module.Basis (Fin (2 * 1 + (2 * 1 - 1))) ℂ (Slice 1) :=
  Module.finBasisOfFinrankEq ℂ (Slice 1) (finrank_slice 1)

theorem adjointMap_adjointMap (v : Slice 1) : adjointMap (adjointMap v) = v := by
  ext p; simp

theorem adjointMap_smul (c : ℂ) (v : Slice 1) : adjointMap (c • v) = conj c • adjointMap v := by
  ext p; simp

theorem inner_smul_slice (x v : Slice 1) (c : ℂ) : ⟪x, c • v⟫_ℂ = c * ⟪x, v⟫_ℂ :=
  inner_smul_right x v c

theorem smul_inner_slice (x v : Slice 1) (c : ℂ) : ⟪c • x, v⟫_ℂ = conj c * ⟪x, v⟫_ℂ :=
  inner_smul_left x v c

theorem inner_real_smul_slice (x v : Slice 1) (c : ℝ) : ⟪x, c • v⟫_ℂ = c * ⟪x, v⟫_ℂ := by
  rw [← Complex.coe_smul]; exact inner_smul_slice x v c

theorem real_smul_inner_slice (x v : Slice 1) (c : ℝ) : ⟪c • x, v⟫_ℂ = c * ⟪x, v⟫_ℂ := by
  rw [← Complex.coe_smul]; exact (smul_inner_slice x v c).trans (by rw [Complex.conj_ofReal])

/-- The conjugate of a volume form at the conjugate vectors. -/
def conjForm {ι : Type*} (f : Slice 1 [⋀^ι]→ₗ[ℂ] ℂ) : Slice 1 [⋀^ι]→ₗ[ℂ] ℂ where
  toFun v := conj (f fun k => adjointMap (v k))
  map_update_add' v i a b := by
    have h : ∀ x, (fun k => adjointMap (Function.update v i x k)) =
        Function.update (fun k => adjointMap (v k)) i (adjointMap x) := fun x => funext fun k =>
      Function.apply_update (fun _ => adjointMap) v i x k
    simp only [h, map_add, AlternatingMap.map_update_add]
  map_update_smul' v i c a := by
    have h : ∀ x, (fun k => adjointMap (Function.update v i x k)) =
        Function.update (fun k => adjointMap (v k)) i (adjointMap x) := fun x => funext fun k =>
      Function.apply_update (fun _ => adjointMap) v i x k
    simp only [h, adjointMap_smul, AlternatingMap.map_update_smul, smul_eq_mul, map_mul,
      RCLike.conj_conj]
  map_eq_zero_of_eq' v i j hv hij := by
    rw [f.map_eq_zero_of_eq _ (congrArg adjointMap hv) hij, map_zero]

/-- On Hermitian triples the squared phases of the determinant agree. -/
theorem exists_squaredPhase : ∃ z : ℂ, ∀ v : Fin (2 * 1 + (2 * 1 - 1)) → Slice 1,
    (∀ k, adjointMap (v k) = v k) → sliceBasis.det v ≠ 0 →
      sliceBasis.det v ^ 2 / (‖sliceBasis.det v‖ : ℂ) ^ 2 = z := by
  refine ⟨(conjForm sliceBasis.det sliceBasis)⁻¹, fun v hv hne => ?_⟩
  have h : conj (sliceBasis.det v) = conjForm sliceBasis.det sliceBasis * sliceBasis.det v := by
    have := DFunLike.congr_fun ((conjForm sliceBasis.det).eq_smul_basis_det sliceBasis) v
    simpa [conjForm, hv] using this
  rw [← Complex.mul_conj', h]
  field_simp

/-- Hermitian vectors that are independent over the reals are so over the complex numbers. -/
theorem linearIndependent_of_real {ι : Type*} [Fintype ι] {v : ι → Slice 1}
    (hv : ∀ k, adjointMap (v k) = v k) (h : LinearIndependent ℝ v) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  have hc' : ∑ k, conj (c k) • v k = 0 := by
    simpa [map_sum, adjointMap_smul, hv] using congrArg adjointMap hc
  intro k
  have h1 := h (fun k => (c k).re) (by
    have : ∑ k, (c k + conj (c k)) • v k = 0 := by
      simp_rw [add_smul, Finset.sum_add_distrib, hc, hc', add_zero]
    simp_rw [Complex.add_conj, Complex.coe_smul, mul_smul, ← Finset.smul_sum] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero) k
  have h2 := h (fun k => (c k).im) (by
    have : ∑ k, (c k - conj (c k)) • v k = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hc, hc', sub_zero]
    simp_rw [Complex.sub_conj, mul_comm _ Complex.I, mul_smul, Complex.coe_smul,
      mul_smul, ← Finset.smul_sum] at this
    exact (smul_eq_zero.1 ((smul_eq_zero.1 this).resolve_left Complex.I_ne_zero)).resolve_left
      two_ne_zero) k
  exact Complex.ext h1 h2

/-- The tangent plane of a real sphere: the Hermitian vectors orthogonal to the point. -/
def spherePlane (y : Slice 1) : Submodule ℝ (Slice 1) where
  carrier := {v | adjointMap v = v ∧ ⟪y, v⟫_ℂ = 0}
  add_mem' := fun ha hb => ⟨by rw [map_add, ha.1, hb.1],
    by rw [inner_add_right, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨map_zero _, inner_zero_right _⟩
  smul_mem' := fun c v hv => by
    refine ⟨?_, ?_⟩
    · rw [← Complex.coe_smul, adjointMap_smul, Complex.conj_ofReal, hv.1]
    · rw [inner_real_smul_slice, hv.2, mul_zero]

variable {r : ℝ} {y : Slice 1}

/-- The tangent space of a real sphere is its plane. -/
theorem tangent_realSphere (hr : 0 < r) (hy : y ∈ realSphere (E := Slice 1) adjointMap r) :
    tangent (realSphere (E := Slice 1) adjointMap r) y = spherePlane y := by
  have hJ := isConjugation_adjointMap
  have hq : ⟪adjointMap y, y⟫_ℂ = r := hy.2
  have hyy : ⟪y, y⟫_ℂ = r := by rw [← hq, hy.1]
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) fun v hv => ?_
  · have hq' := (hJ.hasFDerivAt_quad y).restrictScalars ℝ
    have hacc : ∀ (Z : Type) [inst : TopologicalSpace Z] (a : Z),
        ¬ AccPt a (Filter.principal ({a} : Set Z)) := fun Z _ a hP => by
      obtain ⟨z, hz, hne⟩ := accPt_iff_nhds.1 hP univ Filter.univ_mem
      exact hne hz.2
    have hsub : quad (E := Slice 1) adjointMap '' realSphere (E := Slice 1) adjointMap r ⊆
        {quad (E := Slice 1) adjointMap y} := image_subset_iff.2 fun x hx => hx.2.trans hy.2.symm
    have h1 := tangentConeAt_subset_zero (hacc ℂ _)
      (tangentConeAt_mono hsub (hq'.hasFDerivWithinAt.mapsTo_tangent_cone hv))
    have hsub' : (fun x : Slice 1 => adjointMap x - x) '' realSphere (E := Slice 1) adjointMap r ⊆
        {adjointMap y - y} := image_subset_iff.2 fun x hx => by simp [hx.1, hy.1]
    have h2 := tangentConeAt_subset_zero (hacc (Slice 1) _)
      (tangentConeAt_mono hsub' (((adjointMap.hasFDerivAt (x := y)).sub
        (hasFDerivAt_id y)).hasFDerivWithinAt.mapsTo_tangent_cone hv))
    exact ⟨sub_eq_zero.1 (by simpa using h2), by simpa [hy.1] using h1⟩
  · -- the great circle through the point with this velocity
    have hd : HasDerivAt (fun t : ℝ => ((√(r / (r + t ^ 2 * ‖v‖ ^ 2)) : ℝ) : ℂ) • (y + t • v))
        v 0 := by
      have h0 : r + (0 : ℝ) ^ 2 * ‖v‖ ^ 2 ≠ 0 := by simpa using hr.ne'
      have h1 : HasDerivAt (fun t : ℝ => √(r / (r + t ^ 2 * ‖v‖ ^ 2))) 0 0 := by
        refine (((hasDerivAt_const (0 : ℝ) r).div ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
          (‖v‖ ^ 2)).const_add r) (by simpa using h0)).sqrt (by simp [hr.ne'])).congr_deriv ?_
        simp
      refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).smul
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)).congr_deriv ?_
      simp [hr.ne']
    have hm : ∀ t : ℝ, ((√(r / (r + t ^ 2 * ‖v‖ ^ 2)) : ℝ) : ℂ) • (y + t • v) ∈
        realSphere (E := Slice 1) adjointMap r := fun t => by
      have hJt : adjointMap (y + t • v) = y + t • v := by
        rw [map_add, hy.1, map_smul, hv.1]
      refine ⟨by rw [adjointMap_smul, Complex.conj_ofReal, hJt], ?_⟩
      rw [hJ.quad_smul, quad, hJt]
      rw [inner_add_left, inner_add_right, inner_add_right, real_smul_inner_slice,
        inner_real_smul_slice, real_smul_inner_slice, inner_real_smul_slice, hyy, hv.2,
        show ⟪v, y⟫_ℂ = 0 by rw [← inner_conj_symm, hv.2, map_zero], inner_self_eq,
        ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      have : (r + t ^ 2 * ‖v‖ ^ 2) ≠ 0 := by positivity
      norm_cast
      field_simp
      ring
    have hcone := hd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := univ)
      (show (1 : ℝ) ∈ tangentConeAt ℝ univ (0 : ℝ) by simp)
    refine Submodule.subset_span (tangentConeAt_mono (t := realSphere (E := Slice 1) adjointMap r)
      ?_ (by simpa [hr.ne'] using hcone))
    rintro _ ⟨t, -, rfl⟩
    simpa [smul_add] using hm t

/-- The tangent plane of a real sphere has dimension two. -/
theorem finrank_spherePlane (hr : 0 < r) (hy : y ∈ realSphere (E := Slice 1) adjointMap r) :
    Module.finrank ℝ (spherePlane y) = 2 := by
  let W : Submodule ℝ (Slice 1) := LinearMap.eqLocus adjointMap.toLinearMap LinearMap.id
  let W' : Submodule ℝ (Slice 1) :=
    W.map ((Complex.I • LinearMap.id : Slice 1 →ₗ[ℂ] Slice 1).restrictScalars ℝ)
  have hW : Module.finrank ℝ W = 3 := by
    have hinj : Function.Injective
        ((Complex.I • LinearMap.id : Slice 1 →ₗ[ℂ] Slice 1).restrictScalars ℝ) := fun a b h =>
      smul_right_injective _ Complex.I_ne_zero h
    have h' : Module.finrank ℝ W' = Module.finrank ℝ W :=
      (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
    have hsup : W ⊔ W' = ⊤ := eq_top_iff.2 fun v _ => by
      refine Submodule.mem_sup.2 ⟨(1 / 2 : ℂ) • (v + adjointMap v), ?_,
        (1 / 2 : ℂ) • (v - adjointMap v),
        ⟨(-Complex.I / 2) • (v - adjointMap v), ?_, ?_⟩, by module⟩
      · change adjointMap _ = (1 / 2 : ℂ) • (v + adjointMap v)
        rw [adjointMap_smul, map_add, adjointMap_adjointMap, add_comm v, map_div₀, map_one,
          map_ofNat]
      · change adjointMap _ = (-Complex.I / 2) • (v - adjointMap v)
        rw [adjointMap_smul, map_sub, adjointMap_adjointMap, map_div₀, map_neg, Complex.conj_I,
          map_ofNat]
        module
      · change Complex.I • ((-Complex.I / 2) • (v - adjointMap v)) = _
        rw [smul_smul]
        congr 1
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    have hinf : W ⊓ W' = ⊥ := eq_bot_iff.2 fun v hv => by
      obtain ⟨h1, w, hw, rfl⟩ := hv
      change adjointMap (Complex.I • w) = Complex.I • w at h1
      rw [adjointMap_smul, show adjointMap w = w from hw, Complex.conj_I] at h1
      have h2 : (-Complex.I - Complex.I) • w = 0 := by rw [sub_smul, h1, sub_self]
      simp [(smul_eq_zero.1 h2).resolve_left (by simp [← neg_add', ← two_mul, Complex.I_ne_zero])]
    have h6 : Module.finrank ℝ (Slice 1) = 6 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (Slice 1), finrank_slice, Complex.finrank_real_complex]
    have := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hsup, hinf, finrank_top, finrank_bot, h6, h'] at this
    omega
  have hyy : ⟪y, y⟫_ℂ = r := by
    rw [← show ⟪adjointMap y, y⟫_ℂ = r from hy.2, hy.1]
  have hy0 : y ≠ 0 := fun h => hr.ne' (by simpa [h] using hyy.symm)
  have hsup : spherePlane y ⊔ (ℝ ∙ y) = W := by
    refine le_antisymm
      (sup_le (fun v hv => hv.1) ((Submodule.span_singleton_le_iff_mem _ _).2 hy.1))
      fun v (hv : adjointMap v = v) => ?_
    have hreal : ⟪y, v⟫_ℂ = ((⟪y, v⟫_ℂ).re : ℂ) := by
      refine (Complex.conj_eq_iff_re.1 ?_).symm
      rw [inner_conj_symm, ← isConjugation_adjointMap.inner_map, hy.1, hv]
    refine Submodule.mem_sup.2 ⟨v - ((⟪y, v⟫_ℂ).re / r) • y, ⟨?_, ?_⟩, _,
      Submodule.smul_mem _ ((⟪y, v⟫_ℂ).re / r) (Submodule.mem_span_singleton_self y),
      sub_add_cancel _ _⟩
    · rw [map_sub, map_smul, hv, hy.1]
    · rw [inner_sub_right, inner_real_smul_slice, hyy, Complex.ofReal_div,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), ← hreal, sub_self]
  have hinf : spherePlane y ⊓ (ℝ ∙ y) = ⊥ := eq_bot_iff.2 fun v ⟨h1, h2⟩ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
    have := h1.2
    rw [inner_real_smul_slice, hyy, mul_eq_zero, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_zero] at this
    simp [this.resolve_right hr.ne']
  have := Submodule.finrank_sup_add_finrank_inf_eq (spherePlane y) (ℝ ∙ y)
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hy0, hW] at this
  omega

/-- The derivative of the adjoint quotient of the slice of one arc. -/
theorem fderiv_adjointQuotient_one (y v : Slice 1) :
    fderiv ℂ (adjointQuotient 1) y v = fun _ => -⟪adjointMap y, v⟫_ℂ := by
  let coord : Fin 1 × Fin 2 × Fin 2 → (Slice 1 →L[ℂ] ℂ) := fun p =>
    (EuclideanSpace.proj p).comp (sliceDirection 1).subtypeL
  have hQ : adjointQuotient 1 = fun y : Slice 1 => fun _ =>
      -(coord (0, 0, 0) y ^ 2 + coord (0, 0, 1) y * coord (0, 1, 0) y) := by
    funext z k
    obtain rfl : k = 0 := Fin.ext (by omega)
    simp [adjointQuotient, slAdjointQuotient, charpoly_sliceMatrix, quad_adjointMap, coord,
      Polynomial.coeff_zero_eq_eval_zero]
  have hd : HasFDerivAt (adjointQuotient 1) (ContinuousLinearMap.pi fun _ =>
      -((2 * coord (0, 0, 0) y) • coord (0, 0, 0) + (coord (0, 0, 1) y • coord (0, 1, 0) +
        coord (0, 1, 0) y • coord (0, 0, 1)))) y := by
    rw [hQ]
    refine hasFDerivAt_pi.2 fun k => ?_
    refine ((((coord (0, 0, 0)).hasFDerivAt).pow 2).add
      ((coord (0, 0, 1)).hasFDerivAt.mul (coord (0, 1, 0)).hasFDerivAt)).neg.congr_fderiv ?_
    ext; simp
  rw [hd.fderiv]
  have h1 := eq_neg_of_add_eq_zero_right (y.2 0 rfl)
  have h2 := eq_neg_of_add_eq_zero_right (v.2 0 rfl)
  funext k
  simp [coord, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h1, h2]
  ring

/-- The real spheres of one arc have a constant grading, the same for all radii. -/
theorem exists_isGrading_realSphere : ∃ θ₀ : ℝ, ∀ r : ℝ, 0 < r →
    IsGrading (fibreVolume 1) (realSphere (E := Slice 1) adjointMap r) fun _ => θ₀ := by
  obtain ⟨z, hz⟩ := exists_squaredPhase
  refine ⟨z.arg / (2 * Real.pi), fun r hr => ⟨continuousOn_const, fun y hy => ?_⟩⟩
  have hyy : ⟪y, y⟫_ℂ = r := by
    rw [← show ⟪adjointMap y, y⟫_ℂ = r from hy.2, hy.1]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hsurj : Function.Surjective (fderiv ℂ (adjointQuotient 1) y) := fun w =>
    ⟨(-(w 0) / r) • y, by
      funext k
      obtain rfl : k = 0 := Fin.ext (by omega)
      rw [fderiv_adjointQuotient_one]
      simp only [hy.1, inner_smul_slice, hyy]
      field_simp⟩
  let b : Module.Basis (Fin (2 * 1)) ℝ (tangent (realSphere (E := Slice 1) adjointMap r) y) :=
    Module.finBasisOfFinrankEq ℝ _ (by rw [tangent_realSphere hr hy, finrank_spherePlane hr hy])
  have hb : ∀ i, (b i : Slice 1) ∈ spherePlane y := fun i =>
    tangent_realSphere hr hy ▸ (b i).2
  let w : Fin (2 * 1 - 1) → Slice 1 := fun k => (hsurj (Pi.single k 1)).choose
  let w' : Fin (2 * 1 - 1) → Slice 1 := fun _ => (((-r⁻¹ : ℝ)) : ℂ) • y
  let v₀ : Fin (2 * 1) → Slice 1 := fun i => (b i : Slice 1)
  have hfix : ∀ k, adjointMap (Fin.append v₀ w' k) = Fin.append v₀ w' k := by
    refine fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]; exact (hb i).1
    · simp only [Fin.append_right, w']
      rw [adjointMap_smul, Complex.conj_ofReal, hy.1]
  -- the chosen preimage may be replaced by the multiple of the point
  have hdet : sliceBasis.det (Fin.append v₀ w) = sliceBasis.det (Fin.append v₀ w') := by
    have hupd : ∀ x : Slice 1, Fin.append v₀ (fun _ => x) =
        Function.update (Fin.append v₀ w') (Fin.natAdd (2 * 1) 0) x := fun x => by
      funext k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [Fin.append_left, Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left]
      · obtain rfl : i = 0 := Fin.ext (by omega)
        rw [Fin.append_right, Function.update_self]
    have hker : ∀ x : Slice 1, ⟪y, x⟫_ℂ = 0 → sliceBasis.det (Fin.append v₀ fun _ => x) = 0 := by
      intro x hx
      by_contra hne
      obtain ⟨-, hspan⟩ :=
        (Module.Basis.is_basis_iff_det (e := sliceBasis)).2 (isUnit_iff_ne_zero.2 hne)
      have hle : (⊤ : Submodule ℂ (Slice 1)) ≤ LinearMap.ker (innerSL ℂ y).toLinearMap := by
        rw [← hspan, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simpa using (hb i).2
        · simpa using hx
      exact hr' (hyy ▸ (by simpa using hle (Submodule.mem_top (x := y)) : ⟪y, y⟫_ℂ = 0))
    have hx : ⟪y, w 0 - w' 0⟫_ℂ = 0 := by
      have h1 := congrFun ((fderiv_adjointQuotient_one y (w 0)).symm.trans
        (hsurj (Pi.single 0 1)).choose_spec) 0
      rw [hy.1, Pi.single_eq_same] at h1
      rw [inner_sub_right, show w' 0 = (((-r⁻¹ : ℝ)) : ℂ) • y from rfl, inner_smul_slice, hyy]
      push_cast
      field_simp
      linear_combination -h1
    have hw : w = fun _ => w 0 := funext fun k => congrArg w (Fin.ext (by omega))
    have hadd := sliceBasis.det.map_update_add (Fin.append v₀ w') (Fin.natAdd (2 * 1) 0)
      (w' 0) (w 0 - w' 0)
    rw [add_sub_cancel, ← hupd, ← hupd, ← hupd, hker _ hx, add_zero, ← hw] at hadd
    exact hadd
  have hind : LinearIndependent ℝ (Fin.append v₀ w') := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right, w'] at hg
    have h0 : g (Fin.natAdd (2 * 1) 0) = 0 := by
      have h1 := congrArg (fun u => ⟪y, u⟫_ℂ) hg
      simp only [inner_add_right, inner_sum, inner_zero_right] at h1
      simp only [Complex.coe_smul, inner_real_smul_slice, hyy, v₀, (hb _).2, mul_zero,
        Finset.sum_const_zero, zero_add] at h1
      simpa [hr.ne'] using h1
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have hbi : LinearIndependent ℝ v₀ :=
        b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
      refine Fintype.linearIndependent_iff.1 hbi (fun i => g (Fin.castAdd _ i)) ?_ i
      simpa [Fin.default_eq_zero, show g 2 = 0 from h0] using hg
    · obtain rfl : i = 0 := Fin.ext (by omega)
      exact h0
  have hne : sliceBasis.det (Fin.append v₀ w') ≠ 0 :=
    ((Module.Basis.is_basis_iff_det (e := sliceBasis)).1 ⟨linearIndependent_of_real hfix hind,
      (linearIndependent_of_real hfix hind).span_eq_top_of_card_eq_finrank
        (by simp [finrank_slice])⟩).ne_zero
  have hval : fibreVolume 1 y v₀ = sliceBasis.det (Fin.append v₀ w) := by
    rw [fibreVolume, dif_pos hsurj]; rfl
  have hz' := hz _ hfix hne
  refine ⟨b, by rw [show (fun i => (b i : Slice 1)) = v₀ from rfl, hval, hdet]; exact hne, ?_⟩
  rw [show (fun i => (b i : Slice 1)) = v₀ from rfl, hval, hdet, hz',
    show 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg by field_simp, Circle.coe_exp]
  have hnz : ‖z‖ = 1 := by rw [← hz', norm_div, norm_pow, norm_pow]; simp [hne]
  simpa [hnz] using Complex.norm_mul_exp_arg_mul_I z

end KhovanovStudies.SymplecticKhovanov

end
