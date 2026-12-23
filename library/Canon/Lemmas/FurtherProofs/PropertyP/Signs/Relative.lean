/-
The relative sign of two invertible operators.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.OneAdd
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The relative sign of two invertible operators

If `S` and `T` are invertible operators whose difference is a limit of operators of finite rank,
`S⁻¹ T` has a determinant up to positive factors.

## Main definitions and results

* `FurtherProofs.PropertyP.relSign S T`: the sign of the determinant of `S⁻¹ T`.
* `FurtherProofs.PropertyP.relSign_mul_relSign`: the cocycle rule.
* `FurtherProofs.PropertyP.relSign_eq_one_of_path`: it is `1` for operators which are joined by a
  path of invertible operators.
* `FurtherProofs.PropertyP.relSign_eq_one_of_complex`: it is `1` for complex linear operators.
* `FurtherProofs.PropertyP.relSign_add_smulRight`: its value for a difference of rank one.
-/

open Filter Topology Set

namespace FurtherProofs.PropertyP

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {S T U : E →L[ℝ] F}

/-- The relative sign of two invertible operators whose difference is a limit of operators of
finite rank: the sign of the determinant of `S⁻¹ T`. -/
noncomputable def relSign (S T : E →L[ℝ] F) : ℤ := signOneAdd (S.inverse ∘L (T - S))

theorem id_add_inverse_comp (hS : S.IsInvertible) (T : E →L[ℝ] F) :
    .id ℝ E + S.inverse ∘L (T - S) = S.inverse ∘L T := by
  rw [ContinuousLinearMap.comp_sub, hS.inverse_comp_self]
  abel

theorem isInvertible_id_add (hS : S.IsInvertible) (hT : T.IsInvertible) :
    (.id ℝ E + S.inverse ∘L (T - S) : E →L[ℝ] E).IsInvertible := by
  rw [id_add_inverse_comp hS]
  exact hS.inverse.comp hT

@[simp]
theorem relSign_self (S : E →L[ℝ] F) : relSign S S = 1 := by simp [relSign]

theorem relSign_eq_one_or (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : T - S ∈ approximable E F) : relSign S T = 1 ∨ relSign S T = -1 :=
  signOneAdd_eq_one_or (comp_mem_approximable _ h) (isInvertible_id_add hS hT)

/-- The cocycle rule for relative signs. -/
theorem relSign_mul_relSign (hS : S.IsInvertible) (hT : T.IsInvertible) (hU : U.IsInvertible)
    (hST : T - S ∈ approximable E F) (hTU : U - T ∈ approximable E F) :
    relSign S T * relSign T U = relSign S U := by
  rw [relSign, relSign, relSign, ← signOneAdd_mul (comp_mem_approximable _ hST)
    (isInvertible_id_add hS hT) (comp_mem_approximable _ hTU) (isInvertible_id_add hT hU)]
  congr 1
  ext x
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, map_sub, hS.inverse_apply_self,
    hT.inverse_apply_self, hT.self_apply_inverse]
  abel

theorem relSign_comm (hS : S.IsInvertible) (hT : T.IsInvertible) (h : T - S ∈ approximable E F) :
    relSign S T = relSign T S := by
  have h' : S - T ∈ approximable E F := neg_sub T S ▸ neg_mem h
  have := relSign_mul_relSign hS hT hS h h'
  rw [relSign_self] at this
  rcases relSign_eq_one_or hS hT h with h1 | h1 <;>
    rcases relSign_eq_one_or hT hS h' with h2 | h2 <;> simp_all

theorem relSign_comp_left {A : F →L[ℝ] G} (hA : A.IsInvertible) (S T : E →L[ℝ] F) :
    relSign (A ∘L S) (A ∘L T) = relSign S T := by
  rw [relSign, relSign, hA.inverse_comp_of_left, ← ContinuousLinearMap.comp_sub]
  congr 1
  ext x
  simp [hA]

theorem relSign_comp_right (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : T - S ∈ approximable E F) {B : G →L[ℝ] E} (hB : B.IsInvertible) :
    relSign (S ∘L B) (T ∘L B) = relSign S T := by
  have h1 : (S ∘L B).inverse ∘L (T ∘L B - S ∘L B) =
      B.inverse ∘L (S.inverse ∘L (T - S) ∘L B) := by
    rw [hB.inverse_comp_of_right, ← ContinuousLinearMap.sub_comp]
    rfl
  have h2 : S.inverse ∘L (T - S) = (S.inverse ∘L (T - S) ∘L B) ∘L B.inverse := by
    ext x
    simp [hB]
  rw [relSign, relSign, h1, h2]
  refine (signOneAdd_comp_comm (comp_mem_approximable _ (mem_approximable_comp h B)) ?_ ?_).symm
  · rw [← h2]
    exact isInvertible_id_add hS hT
  · rw [← h1]
    exact isInvertible_id_add (hS.comp hB) (hT.comp hB)

theorem _root_.ContinuousLinearMap.IsInvertible.prodMap (hS : S.IsInvertible) {S' : G →L[ℝ] H}
    (hS' : S'.IsInvertible) : (S.prodMap S').IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  obtain ⟨e', rfl⟩ := hS'
  exact ⟨e.prodCongr e', rfl⟩

theorem inverse_prodMap (hS : S.IsInvertible) {S' : G →L[ℝ] H} (hS' : S'.IsInvertible) :
    (S.prodMap S').inverse = S.inverse.prodMap S'.inverse :=
  ContinuousLinearMap.inverse_eq (by ext <;> simp [hS, hS']) (by ext <;> simp [hS, hS'])

/-- The relative sign of direct sums. -/
theorem relSign_prodMap (hS : S.IsInvertible) (hT : T.IsInvertible) (h : T - S ∈ approximable E F)
    {S' T' : G →L[ℝ] H} (hS' : S'.IsInvertible) (hT' : T'.IsInvertible)
    (h' : T' - S' ∈ approximable G H) :
    relSign (S.prodMap S') (T.prodMap T') = relSign S T * relSign S' T' := by
  rw [relSign, relSign, relSign, ← signOneAdd_prodMap (comp_mem_approximable _ h)
    (isInvertible_id_add hS hT) (comp_mem_approximable _ h') (isInvertible_id_add hS' hT')]
  rw [inverse_prodMap hS hS']
  congr 1

/-- Complex linear isomorphisms have relative sign `1`. -/
theorem relSign_eq_one_of_complex {J : E →L[ℝ] E} {J' : F →L[ℝ] F} (hJ : J ∘L J = -.id ℝ E)
    (hS : S.IsInvertible) (hT : T.IsInvertible) (h : T - S ∈ approximable E F)
    (hSJ : S ∘L J = J' ∘L S) (hTJ : T ∘L J = J' ∘L T) : relSign S T = 1 := by
  refine signOneAdd_eq_one hJ ?_ (comp_mem_approximable _ h) (isInvertible_id_add hS hT)
  have h1 : J ∘L S.inverse = S.inverse ∘L J' := by
    ext x
    have := DFunLike.congr_fun hSJ (S.inverse x)
    simp only [ContinuousLinearMap.comp_apply, hS.self_apply_inverse] at this
    simp [← this, hS]
  rw [← ContinuousLinearMap.comp_assoc J, h1, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.sub_comp, hSJ, hTJ,
    ← ContinuousLinearMap.comp_sub]

/-- The relative sign of operators which differ by an operator of rank one. -/
theorem relSign_add_smulRight (hS : S.IsInvertible) {φ : E →L[ℝ] ℝ} {v : F}
    (hT : (S + φ.smulRight v).IsInvertible) :
    relSign S (S + φ.smulRight v) = SignType.sign (1 + φ (S.inverse v)) := by
  have h : S.inverse ∘L (S + φ.smulRight v - S) = φ.smulRight (S.inverse v) := by
    ext x
    simp
  rw [relSign, h, signOneAdd_smulRight (h ▸ isInvertible_id_add hS hT)]

theorem norm_inverse_comp_lt_one (hS : S.IsInvertible) {c : ℝ} (hc : ∀ x, c * ‖x‖ ≤ ‖S x‖)
    {U : E →L[ℝ] F} (hU : ‖U‖ < c) : ‖S.inverse ∘L U‖ < 1 := by
  have hc0 : 0 < c := (norm_nonneg _).trans_lt hU
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_).trans_lt
    ((div_lt_one hc0).2 hU)
  have := hc (S.inverse (U x))
  rw [hS.self_apply_inverse] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' hc0]
  exact this.trans (U.le_opNorm x)

theorem isInvertible_of_norm_sub_lt [CompleteSpace E] (hS : S.IsInvertible) {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ≤ ‖S x‖) (hTS : ‖T - S‖ < c) : T.IsInvertible := by
  have h1 := norm_inverse_comp_lt_one hS hc hTS
  rw [← norm_neg] at h1
  have h2 : T = S ∘L (1 - -(S.inverse ∘L (T - S)) : E →L[ℝ] E) := by
    ext x
    simp [hS]
  rw [h2]
  refine hS.comp ?_
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h1
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, by rw [← hu]; rfl⟩

/-- Operators near an invertible operator have relative sign `1` to it. -/
theorem relSign_eq_one_of_norm_lt (hS : S.IsInvertible) (h : T - S ∈ approximable E F) {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ≤ ‖S x‖) (hTS : ‖T - S‖ < c) : relSign S T = 1 := by
  rw [relSign, ← signOneAdd_zero (E := E)]
  exact signOneAdd_eq_of_mem_ball (zero_mem _) (comp_mem_approximable _ h) (c := 1)
    (fun x => by simp) (mem_ball_iff_norm.2 (by simpa using norm_inverse_comp_lt_one hS hc hTS))

theorem _root_.ContinuousLinearMap.IsInvertible.eventually_nhds [CompleteSpace E]
    (hS : S.IsInvertible) : ∀ᶠ T in 𝓝 S, T.IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  exact ContinuousLinearEquiv.nhds e

/-- The relative sign is locally constant. -/
theorem eventually_relSign_eq [CompleteSpace E] (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : T - S ∈ approximable E F) :
    ∀ᶠ p : (E →L[ℝ] F) × (E →L[ℝ] F) in 𝓝 (S, T), p.2 - p.1 ∈ approximable E F →
      relSign p.1 p.2 = relSign S T := by
  obtain ⟨c, hc, hcx⟩ := exists_pos_le_norm (isInvertible_id_add hS hT)
  have hinv : ContinuousAt ContinuousLinearMap.inverse S := by
    obtain ⟨e, rfl⟩ := hS
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  have h1 : ContinuousAt (fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => p.1.inverse ∘L (p.2 - p.1))
      (S, T) :=
    (hinv.comp_of_eq continuousAt_fst rfl).clm_comp (continuousAt_snd.sub continuousAt_fst)
  filter_upwards [h1.eventually (Metric.ball_mem_nhds _ hc)] with p hp hp'
  exact signOneAdd_eq_of_mem_ball (comp_mem_approximable _ h) (comp_mem_approximable _ hp') hcx hp

/-- Operators which are joined by a path of invertible operators have relative sign `1`. -/
theorem relSign_eq_one_of_path {T : ℝ → E →L[ℝ] F} (hT : ContinuousOn T (Icc 0 1))
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, (T t).IsInvertible)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, T t - T 0 ∈ approximable E F) : relSign (T 0) (T 1) = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, T t - T s ∈ approximable E F :=
    fun s hs t ht => by simpa using sub_mem (h t ht) (h s hs)
  have hloc : ContinuousOn (fun t => relSign (T 0) (T t)) (Icc 0 1) := fun s hs => by
    obtain ⟨c, hc, hcs⟩ := exists_pos_le_norm (hinv s hs)
    refine (tendsto_const_nhds (x := relSign (T 0) (T s))).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (hT s hs).eventually (Metric.ball_mem_nhds (T s) hc)] with t ht htc
    rw [← relSign_mul_relSign (hinv 0 h0) (hinv s hs) (hinv t ht) (h s hs) (hdiff s hs t ht),
      relSign_eq_one_of_norm_lt (hinv s hs) (hdiff s hs t ht) hcs (mem_ball_iff_norm.1 htc),
      mul_one]
  rw [← relSign_self (T 0)]
  exact isPreconnected_Icc.constant hloc (right_mem_Icc.2 zero_le_one) h0

end FurtherProofs.PropertyP
