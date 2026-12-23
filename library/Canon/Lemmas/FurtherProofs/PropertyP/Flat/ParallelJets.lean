/-
Parallel linear maps of the coefficients act on twisted forms.
-/
import Canon.Lemmas.Quaternion.FreeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleBound
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# Parallel maps of twisted forms

Linear maps of the quaternions which are parallel for two bounded connections and compatible with
the twist act on the twisted forms of class `L²_1` and of class `L²`, and carry the deformation
operators of the two connections to each other.  A parallel unit of a connection gives two such
maps: the component along the unit, as a form for the connection zero, and the rest.

## Main definition

* `FurtherProofs.PropertyP.IsParallelMap I e q A A' T`: such maps.

## Main results

* `FurtherProofs.PropertyP.IsParallelMap.deformationOperator_twistedJetMul`: the operators.
* `FurtherProofs.PropertyP.IsParallelUnit.isParallelMap_lineMap`,
  `FurtherProofs.PropertyP.IsParallelUnit.isParallelMap_offLine`: the two parts.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A A' : Fin 4 → M → ℍ[ℝ]} {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The linear maps `T x` of the quaternions are parallel for the connections `A` and `A'`, do not
increase the norm, preserve the imaginary quaternions and are compatible with the twist. -/
structure IsParallelMap (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ])
    (A A' : Fin 4 → M → ℍ[ℝ]) (T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T
  norm_le (x : M) (v : ℍ[ℝ]) : ‖T x v‖ ≤ ‖v‖
  frameDeriv_eq (k : Fin 4) (x : M) (v : ℍ[ℝ]) :
    frameDeriv e k (fun y => T y v) x = T x ⁅A k x, v⁆ - ⁅A' k x, T x v⁆
  re_eq_zero (x : M) {v : ℍ[ℝ]} : v.re = 0 → (T x v).re = 0
  smul (g : G) (x : M) (v : ℍ[ℝ]) : T (g • x) (q g * v * (q g)⁻¹) = q g * T x v * (q g)⁻¹

namespace IsParallelMap

variable (h : IsParallelMap e q A A' T)
include h

/-- The maps of forms are compatible with the twist. -/
theorem isTwistedField : IsTwistedField (fun x => mapForm (T x)) (twistForm q) imaginaryForms
    (twistForm q) imaginaryForms where
  mem x v hv := mem_imaginaryForms.2 fun i => h.re_eq_zero x (mem_imaginaryForms.1 hv i)
  smul g x v := by
    ext i : 1
    exact h.smul g x (v i)

/-- The derivatives of the maps of forms. -/
theorem frameDeriv_mapForm (k : Fin 4) (x : M) (v : FormSpace) :
    frameDeriv e k (fun y => mapForm (T y)) x v =
      mapForm (T x) (mapForm (bracketWith (A k x)) v) -
        mapForm (bracketWith (A' k x)) (mapForm (T x) v) := by
  have hT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T x := h.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ : ∃ L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] FormSpace →L[ℝ] FormSpace,
      ∀ T, L T = mapForm T := ⟨isBoundedLinearMap_mapForm.toContinuousLinearMap, fun _ => rfl⟩
  have h1 : frameDeriv e k (fun y => L (T y)) x = L (frameDeriv e k T x) :=
    frameDeriv_clm_apply (W := FormSpace →L[ℝ] FormSpace) e k L hT
  simp only [hL] at h1
  rw [h1]
  ext i : 1
  have h2 := (frameDeriv_clm_apply e k (ContinuousLinearMap.apply ℝ ℍ[ℝ] (v i)) hT).symm.trans
    (h.frameDeriv_eq k x (v i))
  exact h2

/-- The maps of forms are bounded with their derivatives, if the connections are bounded. -/
theorem isBoundedField (hA : ∃ K, ∀ i x, ‖A i x‖ ≤ K) (hA' : ∃ K, ∀ i x, ‖A' i x‖ ≤ K) :
    IsBoundedField e fun x => mapForm (T x) := by
  obtain ⟨K, hK⟩ := hA
  obtain ⟨K', hK'⟩ := hA'
  have h1 : ∀ x (a : FormSpace), ‖mapForm (T x) a‖ ≤ ‖a‖ := fun x a =>
    ((norm_mapForm_apply_le _ a).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (h.norm_le x v).trans_eq
        (one_mul _).symm) (norm_nonneg a))).trans_eq (one_mul _)
  have h2 : ∀ {b : ℍ[ℝ]} {K : ℝ}, ‖b‖ ≤ K → ∀ a : FormSpace,
      ‖mapForm (bracketWith b) a‖ ≤ 2 * K * ‖a‖ := fun {b K} hb a => by
    refine (norm_mapForm_apply_le _ a).trans (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg b]) fun v => ?_)
        (norm_nonneg a))
    have h2 := norm_sub_le (b * v) (v * b)
    rw [norm_mul, norm_mul] at h2
    exact h2.trans (by nlinarith [norm_nonneg v, norm_nonneg b])
  refine ⟨ContDiff.comp_contMDiff (g := mapForm) isBoundedLinearMap_mapForm.contDiff h.contMDiff,
    1 + |2 * K| + |2 * K'|, fun x => ⟨?_, fun i => ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => (h1 x a).trans ?_
    nlinarith [norm_nonneg a, abs_nonneg (2 * K), abs_nonneg (2 * K'),
      mul_nonneg (abs_nonneg (2 * K)) (norm_nonneg a),
      mul_nonneg (abs_nonneg (2 * K')) (norm_nonneg a)]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    rw [h.frameDeriv_mapForm]
    have h3 := (h1 x _).trans (h2 (hK i x) a)
    have h4 := h2 (hK' i x) (mapForm (T x) a)
    have hK0 : 0 ≤ 2 * K' := by linarith [(norm_nonneg _).trans (hK' i x)]
    have h5 := mul_le_mul_of_nonneg_left (h1 x a) hK0
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self (2 * K)) (norm_nonneg a)
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self (2 * K')) (norm_nonneg a)
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_nonneg a]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [Fintype G] {he : IsLocalFrameOn I E ∞ e univ}

/-- **The deformation operators** of the two connections are carried to each other. -/
theorem deformationOperator_twistedJetMul (ht : IsTwist e q)
    (hb : IsBoundedField e fun x => mapForm (T x)) {hA : IsConnection I q A}
    {hA' : IsConnection I q A'} {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}
    {hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)}
    (hS : MemLp (fun x => mapForm (T x)) ∞ (frameVolume e))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    deformationOperator ht hA' hm' (twistedJetMul he ht hb h.isTwistedField J) =
      twistedField (frameVolume e) _ hS h.isTwistedField (deformationOperator ht hA hm J) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_deformationOperator ht hA' hm' (twistedJetMul he ht hb h.isTwistedField J),
    coeFn_twistedJetMul he ht hb h.isTwistedField J,
    coeFn_twistedField hS h.isTwistedField (deformationOperator ht hA hm J),
    coeFn_deformationOperator ht hA hm J] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2, deformationPotential_eq he A', deformationPotential_eq he A]
  have h5 := deformationPotential_zero_mapForm he x (T x) (J.1.1 x).1
  simp only [_root_.add_apply, h5, map_add, map_sum, formBracket_eq_sum, h.frameDeriv_mapForm,
    map_sub, deformationSymbol_mapForm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end IsParallelMap

namespace IsParallelUnit

variable {B : Fin 4 → M → ℍ[ℝ]} {g : G} {n : M → ℍ[ℝ]} (h : IsParallelUnit e q B univ g n)
  (ht : IsTwist e q) (hgG : ∀ k, ∃ ε : ℝ, q k * q g = ε • (q g * q k))
include h ht hgG

/-- **The component along a parallel unit** as a form for the connection zero. -/
theorem isParallelMap_lineMap (hg : (q g).re = 0) :
    IsParallelMap e q B 0 fun x => lineMap (n x) (q g) where
  contMDiff := (contDiff_lineMap (q g)).comp_contMDiff (contMDiffOn_univ.1 h.contMDiffOn)
  norm_le x v := by
    have h1 := add_le_norm_sq (h.mul_self x (mem_univ x)) (ht.norm_eq_one g) v
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((le_add_of_nonneg_right (sq_nonneg _)).trans h1)
  frameDeriv_eq k x v := frameDeriv_lineMap
    ((contMDiffOn_univ.1 h.contMDiffOn).mdifferentiableAt (by simp))
      (h.covDeriv_eq_zero x (mem_univ x) k) (q g) v
  re_eq_zero x v _ := by simp [hg]
  smul k x v := by
    obtain ⟨ε, hε⟩ := hgG k
    have hk := ht.ne_zero k
    have h1 : ⟪q k * n x * (q k)⁻¹, q k * v * (q k)⁻¹⟫ = ⟪n x, v⟫ := by
      have h1 := inner_conj (u := (q k)⁻¹) (by simp [ht.norm_eq_one]) (n x) v
      simpa using h1
    rw [h.smul k ε hε x (mem_univ x), lineMap_apply, lineMap_apply, real_inner_smul_left, h1,
      mul_smul_comm, smul_mul_assoc, hε, smul_mul_assoc, mul_assoc, mul_inv_cancel₀ hk, mul_one,
      mul_comm, mul_smul]

/-- **The part orthogonal to a parallel unit.** -/
theorem isParallelMap_offLine : IsParallelMap e q B B fun x => offLine (n x) where
  contMDiff := contDiff_offLine.comp_contMDiff (contMDiffOn_univ.1 h.contMDiffOn)
  norm_le x v := by
    have h1 := add_le_norm_sq (h.mul_self x (mem_univ x)) (ht.norm_eq_one g) v
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((le_add_of_nonneg_left (sq_nonneg _)).trans h1)
  frameDeriv_eq k x v := frameDeriv_offLine
    ((contMDiffOn_univ.1 h.contMDiffOn).mdifferentiableAt (by simp))
      (h.covDeriv_eq_zero x (mem_univ x) k) v
  re_eq_zero x v hv := by
    rw [offLine_eq (h.mul_self x (mem_univ x)) hv, Quaternion.re_sub, Quaternion.re_smul, hv,
      Quaternion.re_eq_zero_of_mul_self (h.mul_self x (mem_univ x)), smul_zero, sub_zero]
  smul k x v := by
    obtain ⟨ε, hε⟩ := hgG k
    have hk := ht.ne_zero k
    have h1 : ε * ε = 1 := by
      have h1 := congrArg norm hε
      rw [norm_smul, norm_mul, norm_mul, ht.norm_eq_one, ht.norm_eq_one, mul_one, mul_one,
        Real.norm_eq_abs] at h1
      rw [← abs_mul_abs_self, ← h1, one_mul]
    rw [h.smul k ε hε x (mem_univ x), offLine_apply, offLine_apply, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, h1, one_smul, mul_add, add_mul]
    refine congrArg (fun a : ℍ[ℝ] => (2⁻¹ : ℝ) • (q k * v * (q k)⁻¹ + a)) ?_
    calc _ = q k * n x * ((q k)⁻¹ * q k) * v * ((q k)⁻¹ * q k) * n x * (q k)⁻¹ := by noncomm_ring
      _ = _ := by
        rw [inv_mul_cancel₀ hk]
        noncomm_ring

end IsParallelUnit

end FurtherProofs.PropertyP
