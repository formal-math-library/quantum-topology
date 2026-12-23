/-
The punctured line as a complex variety, and the projective line over it.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.Jacobian
import Canon.Lemmas.Grassmannian.ProjectiveLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Pairs
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The punctured line

The punctured line is a complex variety.  The projective line maps to its one-point
compactification, with the two ends over infinity.

## Main definitions

* `FurtherNotions.ComplexVariety.puncturedLine`: the punctured line as a complex variety.
* `FurtherNotions.ComplexVariety.Points n`: the points of a projective space.
* `FurtherNotions.ComplexVariety.hyperplanes e`: coordinate hyperplanes of a projective space.
* `FurtherNotions.ComplexVariety.collapse`: the map of the projective line to the one-point
  compactification of the punctured line.

## Main results

* `FurtherNotions.ComplexVariety.isRegularOver_collapse`
* `FurtherNotions.ComplexVariety.collapse_preimage_infty`: the points over infinity are the two ends.
-/

namespace FurtherNotions.ComplexVariety

open Module Module.Grassmannian MvPolynomial Topology Set Matrix

attribute [local instance] Grassmannian.classicalTopology

/-- The chart `z ↦ (z, 1 / z)` of the punctured line. -/
noncomputable def hyperbola (z : {z : ℂ // z ≠ 0}) : Fin 2 → ℂ := ![z, (z : ℂ)⁻¹]

/-- A polynomial in `z` and `1 / z` is a polynomial in `z` up to a power of `z`. -/
theorem exists_eval_hyperbola (P : MvPolynomial (Fin 2) ℂ) : ∃ (N : ℕ) (P' : Polynomial ℂ),
    ∀ z : {z : ℂ // z ≠ 0}, (z : ℂ) ^ N * eval (hyperbola z) P = P'.eval (z : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, .C a, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨N, P', hP⟩ := hP
    obtain ⟨N', Q', hQ⟩ := hQ
    refine ⟨N + N', .X ^ N' * P' + .X ^ N * Q', fun z => ?_⟩
    simp [← hP, ← hQ]
    ring
  | mul_X P i hP =>
    obtain ⟨N, P', hP⟩ := hP
    fin_cases i
    · refine ⟨N, P' * .X, fun z => ?_⟩
      simp [← hP, hyperbola, mul_assoc]
    · refine ⟨N + 1, P', fun z => ?_⟩
      have := z.2
      simp [← hP, hyperbola, pow_succ]
      field_simp

/-- The function is a quotient of polynomials, the denominator not zero at the point. -/
def IsQuotientNear (f : {z : ℂ // z ≠ 0} → ℂ) (x : {z : ℂ // z ≠ 0}) : Prop :=
  ∃ P Q : Polynomial ℂ, Q.eval (x : ℂ) ≠ 0 ∧
    ∀ y : {z : ℂ // z ≠ 0}, Q.eval (y : ℂ) * f y = P.eval (y : ℂ)

/-- The punctured line, with the quotients of polynomials as regular functions. -/
noncomputable def puncturedLine : ComplexVariety {z : ℂ // z ≠ 0} :=
  .ofRegularAt (R := IsQuotientNear) (by
    refine ⟨{univ}, finite_singleton _, sUnion_singleton _, ?_⟩
    rintro _ rfl
    have hc : Continuous hyperbola := continuous_pi fun i => by
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_subtype_val.inv₀ fun z => z.2
    refine ⟨2, hyperbola, isOpen_univ, ?_, ⟨{X 0 * X 1 - 1}, ?_⟩, fun x _ f => ?_⟩
    · refine (IsEmbedding.of_comp hc (continuous_apply 0) ?_).comp IsEmbedding.subtypeVal
      exact IsEmbedding.subtypeVal
    · ext v
      simp only [image_univ, mem_range, mem_singleton_iff, forall_eq, mem_ofPred_eq, map_sub,
        map_mul, eval_X, map_one, sub_eq_zero]
      constructor
      · rintro ⟨z, rfl⟩
        exact mul_inv_cancel₀ z.2
      · intro h
        refine ⟨⟨v 0, left_ne_zero_of_mul_eq_one h⟩, ?_⟩
        ext i
        fin_cases i
        · rfl
        · exact (eq_inv_of_mul_eq_one_right h).symm
    · constructor
      · rintro ⟨P, Q, hQ, h⟩
        have key (R : Polynomial ℂ) (y : {z : ℂ // z ≠ 0}) :
            eval (hyperbola y) (Polynomial.aeval (X 0) R) = R.eval (y : ℂ) := by
          rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
          simp [hyperbola, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact ⟨Polynomial.aeval (X 0) P, Polynomial.aeval (X 0) Q, by rwa [key],
          fun y _ => by rw [key, key, h]⟩
      · rintro ⟨P, Q, hQ, h⟩
        obtain ⟨N, P', hP⟩ := exists_eval_hyperbola P
        obtain ⟨N', Q', hQ'⟩ := exists_eval_hyperbola Q
        refine ⟨.X ^ N' * P', .X ^ N * Q', ?_, fun y => ?_⟩
        · simp [← hQ', x.2, hQ]
        · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hQ', ← hP,
            ← h y (mem_univ y)]
          ring)

theorem isRegularAt_puncturedLine {f : {z : ℂ // z ≠ 0} → ℂ} {x : {z : ℂ // z ≠ 0}} :
    puncturedLine.IsRegularAt f x ↔ IsQuotientNear f x :=
  isRegularAt_ofRegularAt _

/-! ## The punctured line in the projective line -/

/-- The points of a projective space: the hyperplanes of `ℂ^n`, each with the whole space. -/
abbrev Points (n : ℕ) : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0) := univ

/-- The coframes of the points of a projective space are the nonzero rows. -/
theorem mem_coframeSpace_points_iff {n : ℕ} (A : Fin 1 ⊕ Fin 0 → Fin n → ℂ) :
    A ∈ coframeSpace (Points n) ↔ A (Sum.inl 0) ≠ 0 := by
  have h := FurtherTheory.mem_coframeSpace_hypersurface_iff (isHomogeneous_zero (Fin n) ℂ 0) A
  simpa [FurtherTheory.hypersurface] using h

/-- Some of the coordinate hyperplanes of a projective space. -/
def hyperplanes {n s : ℕ} (e : Fin s → Fin n) : Set (Points n) :=
  {W | ∃ j, Pi.single (e j) 1 ∈ W.1.1.toSubmodule}

/-- The coframes of the points of some coordinate hyperplanes are the nonzero rows with one of the
coordinates zero. -/
theorem mem_coframeSpace_hyperplanes_iff {n s : ℕ} (e : Fin s → Fin n)
    (A : Fin 1 ⊕ Fin 0 → Fin n → ℂ) : A ∈ coframeSpace (Subtype.val '' hyperplanes e) ↔
      A (Sum.inl 0) ≠ 0 ∧ ∏ j, A (Sum.inl 0) (e j) = 0 := by
  have hF : (∏ j, X (e j) : MvPolynomial (Fin n) ℂ).IsHomogeneous s := by
    simpa using IsHomogeneous.prod Finset.univ _ _ fun j _ => isHomogeneous_X ℂ (e j)
  have h : Subtype.val '' hyperplanes e = FurtherTheory.hypersurface (∏ j, X (e j)) := by
    ext W
    obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
    rw [FurtherTheory.mem_hypersurface_iff hF hφ, map_prod]
    simp [hyperplanes, hφ.mem_iff, FurtherTheory.homogeneousCoord, Finset.prod_eq_zero_iff]
  rw [h, FurtherTheory.mem_coframeSpace_hypersurface_iff hF, map_prod]
  simp

/-- The projector with the row `(1, z)`. -/
noncomputable def rowProjector (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + z * star z)⁻¹ : ℂ) • !![1, z; star z, z * star z]

theorem one_add_ne_zero (z : ℂ) : 1 + z * star z ≠ 0 := by
  have : (1 + z * star z : ℂ) = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [this]
  exact_mod_cast (by positivity : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0)

theorem rowProjector_mem (z : ℂ) : rowProjector z ∈ projectorSet 2 1 := by
  have h := one_add_ne_zero z
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rowProjector, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rowProjector, mul_comm]
  · simp [rowProjector, Matrix.trace, Fin.sum_univ_two]
    field_simp
    exact div_self h

theorem ne_zero_of_mem {p : Matrix (Fin 2) (Fin 2) ℂ} (hp : p ∈ projectorSet 2 1) (h : p 0 1 ≠ 0) :
    p 0 0 ≠ 0 := fun h0 => by
  have e00 : p 0 0 * p 0 0 + p 0 1 * p 1 0 = p 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hp.1 0) 0
  rw [h0, zero_mul, zero_add, ← (congrFun (congrFun hp.2.1 1) 0 : star (p 0 1) = p 1 0)] at e00
  exact h (by simpa using e00)

theorem eq_rowProjector {p : Matrix (Fin 2) (Fin 2) ℂ} (hp : p ∈ projectorSet 2 1)
    (h : p 0 1 ≠ 0) : rowProjector (p 0 1 / p 0 0) = p := by
  obtain ⟨h1, h2, h3⟩ := hp
  have e00 : p 0 0 * p 0 0 + p 0 1 * p 1 0 = p 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 0
  have s00 : star (p 0 0) = p 0 0 := congrFun (congrFun h2 0) 0
  have s01 : star (p 0 1) = p 1 0 := congrFun (congrFun h2 1) 0
  have ht : p 0 0 + p 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using h3
  have h0 : p 0 0 ≠ 0 := ne_zero_of_mem ⟨h1, h2, h3⟩ h
  have hz : (1 + p 0 1 / p 0 0 * star (p 0 1 / p 0 0))⁻¹ = p 0 0 := by
    rw [star_div₀, s00, s01]
    have : 1 + p 0 1 / p 0 0 * (p 1 0 / p 0 0) = (p 0 0)⁻¹ := by
      field_simp
      linear_combination e00
    rw [this, inv_inv]
  have hd : p 0 1 * p 1 0 = p 0 0 * p 1 1 := by linear_combination e00 - p 0 0 * ht
  ext i j
  rw [rowProjector, hz, star_div₀, s00, s01]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  exact hd

/-- The projector of a point of the line. -/
noncomputable def proj (W : Points 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 1).choose W.1.1).1

theorem isProjector_proj (W : Points 2) : IsProjector (Pi.basisFun ℂ (Fin 2)) W.1.1 (proj W) :=
  (exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 1).choose_spec W.1.1

theorem proj_mem (W : Points 2) : proj W ∈ projectorSet 2 1 :=
  ((exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 1).choose W.1.1).2

theorem continuous_proj : Continuous proj :=
  continuous_subtype_val.comp
    ((Homeomorph.continuous _).comp (continuous_fst.comp continuous_subtype_val))

/-- The plane, the only second component of a point. -/
theorem exists_plane : ∃ W : Grassmannian ℂ (Fin 2 → ℂ) 0, ∀ W', W' = W := by
  obtain ⟨W, hW⟩ := exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2))
    (A := (Matrix.of fun i : Fin 0 => i.elim0 : Matrix (Fin 0) (Fin 2) ℂ))
      linearIndependent_empty_type
  refine ⟨W, fun W' => Grassmannian.ext ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isCoframe W'
  rw [← hφ, ← hW]
  exact (iInf_of_empty _).trans (iInf_of_empty _).symm

/-- The point with the form `(1, z)`. -/
noncomputable def finitePoint (z : ℂ) : Points 2 :=
  ⟨((exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 1).choose.symm ⟨_, rowProjector_mem z⟩,
    exists_plane.choose), mem_univ _⟩

theorem proj_finitePoint (z : ℂ) : proj (finitePoint z) = rowProjector z := by
  simp [proj, finitePoint]

theorem continuous_finitePoint : Continuous finitePoint := by
  refine Continuous.subtype_mk (Continuous.prodMk ((Homeomorph.continuous _).comp
    (Continuous.subtype_mk ?_ _)) continuous_const) _
  unfold rowProjector
  refine Continuous.smul (Continuous.inv₀ (by fun_prop) one_add_ne_zero) ?_
  exact continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem proj_injective : Function.Injective proj := fun W W' h => by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (exists_homeomorph_projectors (Pi.basisFun ℂ (Fin 2)) 1).choose.injective (Subtype.ext h)
  · exact (exists_plane.choose_spec _).trans (exists_plane.choose_spec _).symm

/-- The point of the projective line over a point of the punctured line. -/
noncomputable abbrev inclusion (z : {z : ℂ // z ≠ 0}) : Points 2 := finitePoint z

theorem mem_range_inclusion {W : Points 2} : W ∈ range inclusion ↔ proj W 0 1 ≠ 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simpa [proj_finitePoint, rowProjector] using ⟨one_add_ne_zero z, z.2⟩
  · intro h
    refine ⟨⟨proj W 0 1 / proj W 0 0, div_ne_zero h (ne_zero_of_mem (proj_mem W) h)⟩,
      proj_injective ?_⟩
    rw [proj_finitePoint, eq_rowProjector (proj_mem W) h]

/-- The punctured line is open in the projective line. -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding inclusion := by
  have h1 (z : ℂ) : proj (finitePoint z) 0 0 = (1 + z * star z)⁻¹ := by
    simp [proj_finitePoint, rowProjector]
  have h2 (z : ℂ) : proj (finitePoint z) 0 1 = (1 + z * star z)⁻¹ * z := by
    simp [proj_finitePoint, rowProjector]
  have h3 (z : ℂ) := inv_ne_zero (one_add_ne_zero z)
  have h4 (W : Points 2) (hW : proj W 0 1 ≠ 0) : proj W 0 0 ≠ 0 := ne_zero_of_mem (proj_mem W) hW
  have hc (i j : Fin 2) : Continuous fun W => proj W i j := continuous_proj.matrix_elem i j
  let U : Set (Points 2) := {W | proj W 0 1 ≠ 0}
  have hmem (z) : inclusion z ∈ U := mem_range_inclusion.1 ⟨z, rfl⟩
  let h : {z : ℂ // z ≠ 0} ≃ₜ U :=
    { toFun z := ⟨inclusion z, hmem z⟩
      invFun W := ⟨proj W 0 1 / proj W 0 0, div_ne_zero W.2 (h4 _ W.2)⟩
      left_inv z := Subtype.ext (by
        simp only [h1, h2]
        exact mul_div_cancel_left₀ _ (h3 _))
      right_inv W := Subtype.ext (proj_injective (by
        simp only [proj_finitePoint]
        exact eq_rowProjector (proj_mem _) W.2))
      continuous_toFun := (continuous_finitePoint.comp continuous_subtype_val).subtype_mk hmem
      continuous_invFun := (((hc 0 1).comp continuous_subtype_val).div₀
        ((hc 0 0).comp continuous_subtype_val) fun W => h4 _ W.2).subtype_mk _ }
  exact (isOpen_ne_fun (hc 0 1) continuous_const).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

/-- An open part of a space has the space over its one-point compactification, with the complement
over infinity. -/
theorem continuous_collapse {Y M : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace M]
    {s : M → Y} (hs : IsOpenEmbedding s) :
    Continuous (Function.extend s ((↑) : M → OnePoint M) fun _ => OnePoint.infty) := by
  set f := Function.extend s ((↑) : M → OnePoint M) fun _ => OnePoint.infty
  have hf (x : M) : f (s x) = x := hs.injective.extend_apply _ _ x
  have key (y : Y) (x : M) : f y = x ↔ s x = y := by
    refine ⟨fun h => ?_, fun h => h ▸ hf x⟩
    by_cases hy : y ∈ range s
    · obtain ⟨x', rfl⟩ := hy
      rw [hf, OnePoint.coe_eq_coe] at h
      rw [h]
    · exact absurd ((Function.extend_apply' _ _ _ hy).symm.trans h) (OnePoint.infty_ne_coe x)
  refine continuous_def.2 fun V hV => ?_
  by_cases h : OnePoint.infty ∈ V
  · have hc := ((OnePoint.isOpen_def.1 hV).1 h).image hs.continuous
    refine isClosed_compl_iff.1 ?_
    convert hc.isClosed using 1
    ext y
    simp only [mem_compl_iff, mem_preimage, mem_image]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 fun h0 : f y = OnePoint.infty => hy (h0 ▸ h)
      exact ⟨x, by rwa [hx], (key y x).1 hx.symm⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [hf]
  · convert hs.isOpenMap _ (OnePoint.isOpen_def.1 hV).2 using 1
    ext y
    simp only [mem_preimage, mem_image]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 fun h0 : f y = OnePoint.infty => h (h0 ▸ hy)
      exact ⟨x, by rwa [hx], (key y x).1 hx.symm⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [hf]

/-- The map of the projective line to the one-point compactification of the punctured line. -/
noncomputable def collapse : C(Points 2, OnePoint {z : ℂ // z ≠ 0}) where
  toFun := Function.extend inclusion OnePoint.some fun _ => OnePoint.infty
  continuous_toFun := by
    have : T2Space (Points 2) := T2Space.of_injective_continuous proj_injective continuous_proj
    exact continuous_collapse isOpenEmbedding_inclusion

theorem collapse_inclusion (z : {z : ℂ // z ≠ 0}) : collapse (inclusion z) = z :=
  isOpenEmbedding_inclusion.injective.extend_apply OnePoint.some (fun _ => OnePoint.infty) z

theorem collapse_eq_coe {W : Points 2} {z : {z : ℂ // z ≠ 0}} :
    collapse W = z ↔ inclusion z = W := by
  refine ⟨fun h => ?_, fun h => h ▸ collapse_inclusion z⟩
  by_cases hW : W ∈ range inclusion
  · obtain ⟨z', rfl⟩ := hW
    rw [collapse_inclusion, OnePoint.coe_eq_coe] at h
    rw [h]
  · have h' : collapse W = OnePoint.infty :=
      Function.extend_apply' OnePoint.some (fun _ => OnePoint.infty) _ hW
    exact absurd (h'.symm.trans h) (OnePoint.infty_ne_coe z)

/-- Membership in a point of the line through the projector. -/
theorem single_mem_iff (W : Points 2) (k : Fin 2) :
    Pi.single k 1 ∈ W.1.1.toSubmodule ↔ ∀ i, proj W i k = 0 := by
  rw [(isProjector_proj W).2.2, funext_iff]
  simp

/-- The points over infinity are the two ends. -/
theorem collapse_preimage_infty : collapse ⁻¹' {OnePoint.infty} = hyperplanes id := by
  ext W
  have h1 : W ∈ collapse ⁻¹' {OnePoint.infty} ↔ proj W 0 1 = 0 := by
    rw [← not_iff_not, ← ne_eq (proj W 0 1), ← mem_range_inclusion, mem_preimage, mem_singleton_iff,
      ← ne_eq, OnePoint.ne_infty_iff_exists]
    exact exists_congr fun z => eq_comm.trans collapse_eq_coe
  obtain ⟨h2, h3, h4⟩ := proj_mem W
  have e00 : proj W 0 0 * proj W 0 0 + proj W 0 1 * proj W 1 0 = proj W 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 0) 0
  have s01 : star (proj W 0 1) = proj W 1 0 := congrFun (congrFun h3 1) 0
  have ht : proj W 0 0 + proj W 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using h4
  rw [h1, hyperplanes, mem_ofPred_eq, Fin.exists_fin_two, id, id, single_mem_iff, single_mem_iff,
    Fin.forall_fin_two, Fin.forall_fin_two]
  constructor
  · intro h
    have h10 : proj W 1 0 = 0 := by rw [← s01, h, star_zero]
    rw [h, zero_mul, add_zero] at e00
    by_cases h0 : proj W 0 0 = 0
    · exact Or.inl ⟨h0, h10⟩
    · refine Or.inr ⟨h, ?_⟩
      rw [mul_left_cancel₀ h0 (e00.trans (mul_one _).symm)] at ht
      simpa using ht
  · rintro (h | h)
    · exact star_eq_zero.1 (s01.trans h.2)
    · exact h.1

/-- The coordinates of a coframe of a point of the punctured line. -/
theorem coframe_inclusion {z : {z : ℂ // z ≠ 0}} {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)}
    (hφ : (inclusion z).1.1.IsCoframe φ) :
    φ 0 (Pi.single 0 1) ≠ 0 ∧ φ 0 (Pi.single 1 1) = z * φ 0 (Pi.single 0 1) := by
  have h1 : φ 0 (Pi.single 1 1 - (z : ℂ) • Pi.single 0 1) = 0 := by
    refine hφ.mem_iff.1 ((isProjector_proj _).2.2 _ |>.2 ?_) 0
    rw [proj_finitePoint]
    ext i
    fin_cases i <;> simp [rowProjector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  refine ⟨fun h0 => hφ.linearIndependent.ne_zero 0 ?_, h1⟩
  rw [h0, mul_zero] at h1
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1

/-- The map is regular over the punctured line. -/
theorem isRegularOver_collapse : puncturedLine.IsRegularOver collapse := by
  intro s x hs z hz
  obtain ⟨P, Q, hQ, h⟩ := isRegularAt_puncturedLine.1 hz
  obtain rfl := collapse_eq_coe.1 hs
  let N := max P.natDegree Q.natDegree
  let k (i : Fin 2) : (Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ) :=
    Sum.inl fun _ => Pi.single (1 - i) 1
  have key (R : Polynomial ℂ) (hR : R.natDegree ≤ N) (y : {z : ℂ // z ≠ 0}) (φ ψ)
      (hφ : (inclusion y).1.1.IsCoframe φ) :
      MvPolynomial.eval (pairCoord φ ψ) (.X (k 0) * .X (k 1) * .rename k (R.homogenize N)) =
        y * φ 0 (Pi.single 0 1) ^ (N + 2) * R.eval (y : ℂ) := by
    obtain ⟨h0, h1⟩ := coframe_inclusion hφ
    have hk0 : pairCoord φ ψ (k 0) = φ 0 (Pi.single 1 1) := by simp [pairCoord, pluckerCoord, k]
    have hk1 : pairCoord φ ψ (k 1) = φ 0 (Pi.single 0 1) := by simp [pairCoord, pluckerCoord, k]
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename,
      Polynomial.eval_homogenize hR _ (by rwa [Function.comp_apply, hk1]), Function.comp_apply,
      Function.comp_apply, hk0, hk1, h1, mul_div_cancel_right₀ _ h0]
    ring
  refine ⟨.X (k 0) * .X (k 1) * .rename k (P.homogenize N),
    .X (k 0) * .X (k 1) * .rename k (Q.homogenize N), fun φ ψ hφ _ => ?_, fun y φ ψ hφ hψ => ?_⟩
  · rw [key Q (le_max_right _ _) x φ ψ hφ]
    exact mul_ne_zero (mul_ne_zero x.2 (pow_ne_zero _ (coframe_inclusion hφ).1)) hQ
  · by_cases hy : y ∈ range inclusion
    · obtain ⟨y, rfl⟩ := hy
      rw [key Q (le_max_right _ _) y φ ψ hφ, key P (le_max_left _ _) y φ ψ hφ, ← h y,
        Function.comp_apply, collapse_inclusion, mul_assoc]
    · have hy' : y ∈ hyperplanes id := by
        rw [← collapse_preimage_infty]
        exact Function.extend_apply' OnePoint.some (fun _ => OnePoint.infty) _ hy
      have h0 : pairCoord φ ψ (k 0) * pairCoord φ ψ (k 1) = 0 := by
        rcases Fin.exists_fin_two.1 hy' with h | h
        · refine mul_eq_zero_of_right _ ?_
          simpa [pairCoord, pluckerCoord, k] using hφ.mem_iff.1 h 0
        · refine mul_eq_zero_of_left ?_ _
          simpa [pairCoord, pluckerCoord, k] using hφ.mem_iff.1 h 0
      simp [h0]

end FurtherNotions.ComplexVariety
