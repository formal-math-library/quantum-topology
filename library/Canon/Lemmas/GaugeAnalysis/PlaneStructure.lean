/-
A positive complex structure on the kernel plane of a contact covector, by an algebraic formula.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Complex structures on the plane of a covector

On a three-dimensional space let a covector `a` and a skew pairing `η` be such that `η` is
nondegenerate on `ker a` and has a kernel vector `R` with `a R = 1`.  An injective linear map `D`
into an inner product space gives the positive pairing `B (v, w) = ⟨D P v, D P w⟩`, `P` the
projection to `ker a` along `R`.  The map `K` with `η (v, K w) + a (K w) a v = B (v, w)` squares
to a negative multiple of `P`; rescaled it is a complex structure on `ker a` that is positive for
`η`.  The formula is smooth in the three data and commutes with changes of coordinates.

## Main results

* `GaugeAnalysis.Plane.structure_spec`: the formula gives a positive complex structure.
* `GaugeAnalysis.Plane.structure_comp`: it commutes with changes of coordinates.
* `GaugeAnalysis.Plane.contDiffOn_structure`: it is smooth in the data.
-/

open Module Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis.Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pairing of two vectors by `η`, in the opposite order, and by their values under `a`. -/
def pairing (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  η.flip + a.smulRight a

/-- A covector `a` and a skew pairing `η` as those of a contact form at a point: `η` is
nondegenerate on `ker a` and has a kernel vector on which `a` is one. -/
structure IsContactPair (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  self (v : E) : η v v = 0
  nondeg (v : E) : a v = 0 → (∀ w, η v w = 0) → v = 0
  exists_reeb : ∃ R, a R = 1 ∧ ∀ w, η R w = 0

/-- The kernel vector of `η` on which `a` is one. -/
def reeb (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) : E :=
  (pairing a η).inverse a

/-- The projection to `ker a` along the kernel vector of `η`. -/
def proj (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - a.smulRight (reeb a η)

/-- The pairing of `ker a` induced by `D`. -/
def metric (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (D.comp (proj a η)) (D.comp (proj a η))

/-- The map that compares the metric with the pairing. -/
def quotientMap (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] V) : E →L[ℝ] E :=
  (pairing a η).inverse.comp (metric a η D)

/-- The factor by which the square of the comparison map differs from minus the projection. -/
def scale (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] V) : ℝ :=
  -LinearMap.trace ℝ E ((quotientMap a η D).toLinearMap ∘ₗ (quotientMap a η D).toLinearMap) / 2

/-- The complex structure on `ker a`, zero on the kernel vector. -/
def complexStructure (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] V) : E →L[ℝ] E :=
  (Real.sqrt (scale a η D))⁻¹ • quotientMap a η D

variable {a : E →L[ℝ] ℝ} {η : E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] V}

omit [FiniteDimensional ℝ E] in
/-- The pairing evaluated on two vectors. -/
theorem pairing_apply (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    pairing a η u v = η v u + a u * a v := rfl

omit [FiniteDimensional ℝ E] in
/-- The second form of a contact pair is skew. -/
theorem IsContactPair.skew (h : IsContactPair a η) (v w : E) : η v w = -η w v := by
  have h1 := h.self (v + w)
  simp only [map_add, add_apply, h.self, zero_add, add_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- The pairing of a contact pair is an isomorphism to the dual space. -/
theorem IsContactPair.isInvertible (h : IsContactPair a η) : (pairing a η).IsInvertible := by
  obtain ⟨R, hR, hη⟩ := h.exists_reeb
  have hinj : Function.Injective (pairing a η) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 (v : E) : η v u + a u * a v = 0 := DFunLike.congr_fun hu v
    have h2 : a u = 0 := by simpa [hη, hR] using h1 R
    exact h.nondeg u h2 fun w => by rw [h.skew, neg_eq_zero]; simpa [h2] using h1 w
  have hdim : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (pairing a η).toLinearMap hinj
    hdim).toContinuousLinearEquiv, rfl⟩

/-- The inverse of the pairing is determined pointwise. -/
theorem IsContactPair.inverse_eq (h : IsContactPair a η) {f : E →L[ℝ] ℝ} {u : E}
    (hu : pairing a η u = f) : (pairing a η).inverse f = u := by
  rw [← hu, h.isInvertible.inverse_apply_self]

/-- The chosen kernel vector is the given one. -/
theorem IsContactPair.reeb_eq (h : IsContactPair a η) {R : E} (hR : a R = 1)
    (hη : ∀ w, η R w = 0) : reeb a η = R :=
  h.inverse_eq (ContinuousLinearMap.ext fun v => by
    rw [pairing_apply, h.skew, hη, hR]; simp)

/-- The kernel vector has value one under the covector and is killed by the pairing. -/
theorem IsContactPair.reeb_spec (h : IsContactPair a η) :
    a (reeb a η) = 1 ∧ ∀ w, η (reeb a η) w = 0 := by
  obtain ⟨R, hR, hη⟩ := h.exists_reeb
  rw [h.reeb_eq hR hη]
  exact ⟨hR, hη⟩

omit [FiniteDimensional ℝ E] in
/-- The projection evaluated on a vector. -/
theorem proj_apply (v : E) : proj a η v = v - a v • reeb a η := by
  simp [proj]

omit [FiniteDimensional ℝ E] in
/-- The metric evaluated on two vectors. -/
theorem metric_apply (v w : E) :
    metric a η D v w = ⟪D (proj a η v), D (proj a η w)⟫ := rfl

/-- The defining equation of the comparison map. -/
theorem IsContactPair.pairing_quotientMap (h : IsContactPair a η) (w : E) :
    pairing a η (quotientMap a η D w) = metric a η D w :=
  h.isInvertible.self_apply_inverse _

/-- The comparison map has values in the plane, where it pairs as the metric. -/
theorem IsContactPair.quotientMap_spec (h : IsContactPair a η) (w : E) :
    a (quotientMap a η D w) = 0 ∧ ∀ v, η v (quotientMap a η D w) = metric a η D w v := by
  have h1 := fun v => ContinuousLinearMap.ext_iff.1 (h.pairing_quotientMap (D := D) w) v
  simp only [pairing_apply] at h1
  obtain ⟨hR, hη⟩ := h.reeb_spec
  have ha : a (quotientMap a η D w) = 0 := by
    have := h1 (reeb a η)
    simpa [hR, hη, metric_apply, proj_apply] using this
  exact ⟨ha, fun v => by simpa [ha] using h1 v⟩

/-- The square of the comparison map is a negative multiple of the projection. -/
theorem IsContactPair.exists_scale (h : IsContactPair a η) (hE : finrank ℝ E = 3)
    (hD : Function.Injective D) :
    ∃ s : ℝ, 0 < s ∧ ∀ w, quotientMap a η D (quotientMap a η D w) = -s • proj a η w := by
  obtain ⟨hR, hη⟩ := h.reeb_spec
  set R := reeb a η with hRdef
  set K := quotientMap a η D with hK
  have hex : ∃ v, a v = 0 ∧ v ≠ 0 := by
    by_contra! hno
    have hspan : Submodule.span ℝ {R} = ⊤ := Submodule.eq_top_iff'.2 fun w => by
      have h0 : w - a w • R = 0 := hno _ (by simp [hR])
      exact Submodule.mem_span_singleton.2 ⟨a w, (sub_eq_zero.1 h0).symm⟩
    have h1 : finrank ℝ E ≤ 1 := finrank_le_one R fun w => by
      have : w ∈ Submodule.span ℝ {R} := hspan ▸ Submodule.mem_top
      exact Submodule.mem_span_singleton.1 this
    omega
  obtain ⟨v, hav, hv0⟩ := hex
  obtain ⟨w₀, hw₀⟩ : ∃ w, η v w ≠ 0 := by
    by_contra! hall
    exact hv0 (h.nondeg v hav hall)
  have hvR : η v R = 0 := by rw [h.skew, hη, neg_zero]
  obtain ⟨e, hae, hve⟩ : ∃ e, a e = 0 ∧ η v e = 1 :=
    ⟨(η v w₀)⁻¹ • (w₀ - a w₀ • R), by simp [hR], by simp [hvR, hw₀]⟩
  have hev : η e v = -1 := by rw [h.skew, hve]
  have hli : LinearIndependent ℝ ![R, v, e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have h0 : g 0 = 0 := by simpa [hR, hav, hae] using congrArg a hg
    have h2 : g 2 = 0 := by simpa [h0, hve, h.self] using congrArg (η v) hg
    have h1 : g 1 = 0 := by simpa [h0, h2, hev, h.self] using congrArg (η e) hg
    intro i
    fin_cases i <;> assumption
  let b : Basis (Fin 3) ℝ E := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hE])
  have hb : (b : Fin 3 → E) = ![R, v, e] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hdec : ∀ u, a u = 0 → u = η u e • v + η v u • e := fun u hu => by
    refine sub_eq_zero.1 (h.nondeg _ (by simp [hu, hav, hae]) fun w => ?_)
    have hb' : (η (u - (η u e • v + η v u • e))).toLinearMap = 0 := by
      refine b.ext fun i => ?_
      rw [hb]
      fin_cases i
      · simp [h.skew _ R, hη]
      · simp [h.self, hev, h.skew u v]
      · simp [h.self, hve]
    exact LinearMap.congr_fun hb' w
  have hKv : ∀ w, K w = η (K w) e • v + η v (K w) • e := fun w =>
    hdec _ (h.quotientMap_spec w).1
  have hKe : ∀ w, η (K w) e = -metric a η D w e := fun w => by
    rw [h.skew, (h.quotientMap_spec (D := D) w).2]
  have hKf : ∀ w, η v (K w) = metric a η D w v := fun w => (h.quotientMap_spec (D := D) w).2 v
  set p := metric a η D v v with hp
  set q := metric a η D e e with hq
  set c := metric a η D v e with hc
  have hce : metric a η D e v = c := real_inner_comm _ _
  have hpv : proj a η v = v := by simp [proj_apply, hav]
  have hpe : proj a η e = e := by simp [proj_apply, hae]
  have hp0 : 0 < p := by
    rw [hp, metric_apply, hpv, real_inner_self_pos]
    exact fun h0 => hv0 (hD (h0.trans (map_zero D).symm))
  have hs : 0 < p * q - c ^ 2 := by
    have hne : p • e - c • v ≠ 0 := fun h0 => by
      have := congrArg (η v) h0
      simp [hve, h.self] at this
      exact hp0.ne' this
    have h1 : (0 : ℝ) < metric a η D (p • e - c • v) (p • e - c • v) := by
      rw [metric_apply, map_sub, map_smul, map_smul, hpv, hpe, real_inner_self_pos]
      exact fun h0 => hne (hD (h0.trans (map_zero D).symm))
    have h2 : metric a η D (p • e - c • v) (p • e - c • v) = p * (p * q - c ^ 2) := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← hp, ← hq, ← hc, hce]
      ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 hp0.le
  have hKv1 : K v = -c • v + p • e := by rw [hKv v, hKe, hKf]
  have hKe1 : K e = -q • v + c • e := by rw [hKv e, hKe, hKf, hce]
  have hKR : K R = 0 := by
    rw [hKv R, hKe, hKf]
    simp [metric_apply, proj_apply, ← hRdef, hR]
  refine ⟨p * q - c ^ 2, hs, fun w => ?_⟩
  refine LinearMap.congr_fun (f := K.toLinearMap ∘ₗ K.toLinearMap)
    (g := -(p * q - c ^ 2) • (proj a η).toLinearMap) (b.ext fun i => ?_) w
  rw [hb]
  fin_cases i
  · simp [hKR, proj_apply, ← hRdef, hR]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.smul_apply, hKv1, map_add,
      map_smul, hKe1, hpv]
    module
  · simp only [Fin.reduceFinMk, Matrix.cons_val, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.smul_apply, hKv1, map_add, map_smul, hKe1, hpe]
    module

/-- The factor is the one of the square. -/
theorem IsContactPair.scale_eq (h : IsContactPair a η) (hE : finrank ℝ E = 3) {s : ℝ}
    (hs : ∀ w, quotientMap a η D (quotientMap a η D w) = -s • proj a η w) :
    scale a η D = s := by
  have h1 : (quotientMap a η D).toLinearMap ∘ₗ (quotientMap a η D).toLinearMap =
      -s • (LinearMap.id - a.toLinearMap.smulRight (reeb a η)) :=
    LinearMap.ext fun w => by simp [hs w, proj_apply]
  rw [scale, h1, map_smul, map_sub, LinearMap.trace_id, LinearMap.trace_smulRight, hE]
  simp [h.reeb_spec.1]
  ring

/-- The factor is positive. -/
theorem IsContactPair.scale_pos (h : IsContactPair a η) (hE : finrank ℝ E = 3)
    (hD : Function.Injective D) : 0 < scale a η D := by
  obtain ⟨s, hs, hsq⟩ := h.exists_scale hE hD
  rwa [h.scale_eq hE hsq]

/-- **A positive complex structure on the plane**: it kills the kernel vector, has values in
`ker a`, squares to minus one there and is positive for `η`. -/
theorem structure_spec (h : IsContactPair a η) (hE : finrank ℝ E = 3)
    (hD : Function.Injective D) :
    complexStructure a η D (reeb a η) = 0 ∧ (∀ w, a (complexStructure a η D w) = 0) ∧
      ∀ v, a v = 0 → complexStructure a η D (complexStructure a η D v) = -v ∧
        (v ≠ 0 → 0 < η v (complexStructure a η D v)) := by
  obtain ⟨s, hs, hsq⟩ := h.exists_scale hE hD
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hJ : ∀ w, complexStructure a η D w = (Real.sqrt s)⁻¹ • quotientMap a η D w := fun w => by
    simp [complexStructure, h.scale_eq hE hsq]
  refine ⟨?_, fun w => by simp [hJ, (h.quotientMap_spec w).1], fun v hv => ⟨?_, fun hv0 => ?_⟩⟩
  · have : metric a η D (reeb a η) = 0 := ContinuousLinearMap.ext fun w => by
      simp [metric_apply, proj_apply, h.reeb_spec.1]
    rw [hJ, show quotientMap a η D (reeb a η) = 0 by simp [quotientMap, this], smul_zero]
  · have hv' : proj a η v = v := by simp [proj_apply, hv]
    rw [hJ, hJ, map_smul, hsq, hv', smul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hs.le, mul_neg, inv_mul_cancel₀ hs.ne', neg_one_smul]
  · rw [hJ, map_smul, (h.quotientMap_spec v).2, smul_eq_mul, metric_apply]
    refine mul_pos (inv_pos.2 hr) (real_inner_self_pos.2 fun h0 => hv0 (hD ?_))
    rw [proj_apply, hv, zero_smul, sub_zero] at h0
    rw [h0, map_zero]

/-- **The structure commutes with changes of coordinates.** -/
theorem structure_comp (h : IsContactPair a η) {S T : E →L[ℝ] E}
    (hTS : ∀ v, T (S v) = v)
    (h' : IsContactPair (a.comp T) (η.bilinearComp T T)) :
    complexStructure (a.comp T) (η.bilinearComp T T) (D.comp T) =
      S.comp ((complexStructure a η D).comp T) := by
  have hR : reeb (a.comp T) (η.bilinearComp T T) = S (reeb a η) :=
    h'.reeb_eq (by simp [hTS, h.reeb_spec.1]) fun w => by simp [hTS, h.reeb_spec.2]
  have hP : ∀ v, T (proj (a.comp T) (η.bilinearComp T T) v) = proj a η (T v) := fun v => by
    simp [proj_apply, hR, hTS]
  have hB : ∀ v w, metric (a.comp T) (η.bilinearComp T T) (D.comp T) v w =
      metric a η D (T v) (T w) := fun v w => by
    simp [metric_apply, hP]
  have hK : quotientMap (a.comp T) (η.bilinearComp T T) (D.comp T) =
      S.comp ((quotientMap a η D).comp T) := by
    refine ContinuousLinearMap.ext fun w => h'.inverse_eq (ContinuousLinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (hB w v).symm
    simp [pairing_apply, hTS, h.quotientMap_spec]
  have hs : scale (a.comp T) (η.bilinearComp T T) (D.comp T) = scale a η D := by
    unfold scale
    rw [hK]
    have e : ((S.comp ((quotientMap a η D).comp T)).toLinearMap ∘ₗ
        (S.comp ((quotientMap a η D).comp T)).toLinearMap) =
        S.toLinearMap ∘ₗ (((quotientMap a η D).toLinearMap ∘ₗ (quotientMap a η D).toLinearMap)
          ∘ₗ T.toLinearMap) := LinearMap.ext fun v => by simp [hTS]
    have hid : T.toLinearMap ∘ₗ S.toLinearMap = LinearMap.id := LinearMap.ext hTS
    rw [e, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hid, LinearMap.comp_id]
  rw [complexStructure, complexStructure, hs, hK]
  ext v
  simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {n : ℕ∞}

/-- **The structure is smooth in the data.** -/
theorem contDiffOn_structure {a : X → E →L[ℝ] ℝ} {η : X → E →L[ℝ] E →L[ℝ] ℝ}
    {D : X → E →L[ℝ] V} (ha : ContDiffOn ℝ n a U) (hη : ContDiffOn ℝ n η U)
    (hD : ContDiffOn ℝ n D U) (hE : finrank ℝ E = 3)
    (h : ∀ x ∈ U, IsContactPair (a x) (η x) ∧ Function.Injective (D x)) :
    ContDiffOn ℝ n (fun x => complexStructure (a x) (η x) (D x)) U := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hL : ContDiffOn ℝ n (fun x => pairing (a x) (η x)) U := by
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    simp only [pairing_apply]
    exact ((hη.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
      ((ha.clm_apply contDiffOn_const).mul (ha.clm_apply contDiffOn_const))
  have hI : ContDiffOn ℝ n (fun x => (pairing (a x) (η x)).inverse) U := fun x hx =>
    (ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse (R := ℝ)) x
      (h x hx).1.isInvertible.contDiffAt_map_inverse (hL x hx):)
  have hR : ContDiffOn ℝ n (fun x => reeb (a x) (η x)) U := hI.clm_apply ha
  have hF : ∀ v : E, ContDiffOn ℝ n (fun x => D x (proj (a x) (η x) v)) U := fun v => by
    simp only [proj_apply]
    exact hD.clm_apply (contDiffOn_const.sub ((ha.clm_apply contDiffOn_const).smul hR))
  have hB : ContDiffOn ℝ n (fun x => metric (a x) (η x) (D x)) U :=
    contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => by
      simp only [metric_apply]
      exact (hF v).inner ℝ (hF w)
  have hK : ContDiffOn ℝ n (fun x => quotientMap (a x) (η x) (D x)) U := hI.clm_comp hB
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp
      (ContinuousLinearMap.coeLM (S := ℝ) (R := ℝ) (M := E) (N₃ := E)))
  have hs : ContDiffOn ℝ n (fun x => scale (a x) (η x) (D x)) U :=
    ((tr.contDiff.comp_contDiffOn (hK.clm_comp hK)).neg.div_const 2).congr fun x _ => rfl
  exact ((hs.sqrt fun x hx => ((h x hx).1.scale_pos hE (h x hx).2).ne').inv fun x hx =>
    (Real.sqrt_pos.2 ((h x hx).1.scale_pos hE (h x hx).2)).ne').smul hK

end GaugeAnalysis.Plane

end
