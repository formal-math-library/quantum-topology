/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Seeds
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ChamberRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.SeedCoordinates

/-!
# The chamber of a seed is the cone of its vectors

The chamber of a seed in the cluster complex of Fock and Goncharov is described by coordinates.  It
is the closed cone of the vectors of the seed, and its inside is their open cone.

## Main statements

* `FurtherTheorems.ThetaBases.exists_isChamberVectors_foldl`: the chamber is the cone of the vectors.
* `FurtherTheorems.ThetaBases.interior_subset_chamberCone`: its inside is in the open cone.
-/

namespace FurtherTheorems.ThetaBases

open Cluster SkewSymmetrizableSeed Matrix Finset Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+} {B : Matrix ι ex ℤ}
  {ε : Matrix ι ι ℤ}

omit [DecidableEq ι] in
/-- The shifts of a mutation in the coordinates of the walls. -/
theorem mutationShift_scaledMatrix (hB : B = ε.transpose.submatrix id Subtype.val)
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (k : ex) (f : ℤ)
    (i : ι) : mutationShift (scaledMatrix d B) d k f i = (f * -ε i k).toNat := by
  have h : ((d k : ℕ) : ℤ) * scaledMatrix d B i k = -ε i k * multiplierLcm d := by
    have hD : ((d i : ℕ) : ℤ) * ((multiplierLcm d / d i : ℕ) : ℤ) = (multiplierLcm d : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)
    rw [scaledMatrix, of_apply, dualBasisPoint, hB, submatrix_apply, transpose_apply, id]
    linear_combination ((multiplierLcm d / d i : ℕ) : ℤ) * hε i k k.2 - ε i k * hD
  rw [mutationShift, h, Int.mul_ediv_cancel _ (Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d))]

/-- On each side of its wall the piecewise linear map of a mutation is a shear. -/
theorem eq_shearPoint_mutationShift (hB : B = ε.transpose.submatrix id Subtype.val)
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (k : ex) {f : ℤ}
    (hf : f = 1 ∨ f = -1) {Q : ι → ℝ} (hQ : 0 ≤ (f : ℝ) * Q k) :
    (fun i : ι => if i = k then -Q k else Q i + max (ε i k) 0 * Q k - ε i k * max (Q k) 0) =
      shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k f) Q := by
  funext i
  by_cases hi : i = k
  · rw [if_pos hi, hi, shearPoint_self]
  have h1 : ((max (ε i k) 0 : ℤ) : ℝ) - ((max (-ε i k) 0 : ℤ) : ℝ) = ε i k := by
    exact_mod_cast max_zero_sub_max_neg_zero (ε i k)
  have h2 : (mutationShift (scaledMatrix d B) d k f i : ℝ) = ((max (f * -ε i k) 0 : ℤ) : ℝ) := by
    rw [mutationShift_scaledMatrix hB hε, ← Int.ofNat_toNat, Int.cast_natCast]
  rw [if_neg hi, shearPoint_of_ne hi, h2]
  rcases hf with rfl | rfl
  · rw [max_eq_left (a := Q k) (by simpa using hQ), one_mul]
    linear_combination Q k * h1
  · rw [max_eq_right (a := Q k) (by simpa using hQ), neg_one_mul, neg_neg, mul_zero, sub_zero]

/-- The preimage of the cone of vectors on one side of a wall under the mutation is the cone of the
sheared vectors. -/
theorem mem_cone_shearPoint_iff (hM : HasMultipliers (scaledMatrix d B) d)
    (hB : B = ε.transpose.submatrix id Subtype.val)
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (k : ex) {f : ℤ}
    (hf : f = 1 ∨ f = -1) {v : ι → ι → ℤ} (hsign : ∀ i, f * v i k ≤ 0)
    (hfrozen : ∀ i ∉ ex, v i k = 0) (Q : ι → ℝ) :
    (∃ c : ι → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
      (fun i : ι => if i = k then -Q k else Q i + max (ε i k) 0 * Q k - ε i k * max (Q k) 0) =
        ∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ)) ↔
      ∃ c : ι → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
        Q = ∑ i, c i • fun j =>
          (dualBasisPoint d (shearPoint (k : ι) (exchangeShift B k f) (v i)) j : ℝ) := by
  have hsum : ∀ c : ι → ℝ, shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k f)
      (∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ)) = ∑ i, c i • fun j =>
        (dualBasisPoint d (shearPoint (k : ι) (exchangeShift B k f) (v i)) j : ℝ) := fun c => by
    rw [shearPoint_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [dualBasisPoint_shearPoint_exchangeShift hM, ← shearPoint_intCast]
  have hside : ∀ c : ι → ℝ, (∀ i ∈ ex, 0 ≤ c i) →
      (f : ℝ) * (∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ)) k ≤ 0 := fun c hc => by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, cast_dualBasisPoint]
    by_cases hi : i ∈ ex
    · have h1 : (f : ℝ) * (v i k : ℝ) ≤ 0 := by exact_mod_cast hsign i
      nlinarith [mul_nonneg (hc i hi) (Nat.cast_nonneg (α := ℝ) (multiplierLcm d / d k))]
    · simp [hfrozen i hi]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [← hsum]
  constructor
  · intro h
    have hk := hside c hc
    rw [← h] at hk
    simp only [if_true] at hk
    rw [← h, eq_shearPoint_mutationShift hB hε k hf (by linarith), shearPoint_shearPoint]
  · intro h
    have hk := hside c hc
    rw [eq_shearPoint_mutationShift hB hε k hf, h, shearPoint_shearPoint]
    rw [h, shearPoint_self]
    linarith

/-- **The chamber of a seed is the cone of its vectors**, for every list of mutations. -/
theorem exists_isChamberVectors_foldl {F : Type*} [Field F] {m : ℕ} {exF : Finset (Fin m)}
    (e : Fin m ≃ ι) (he : ∀ i, i ∈ exF ↔ e i ∈ ex) (ks : List exF) :
    ∀ {T : (Fin m → F) × Matrix (Fin m) exF ℤ} {ε : Matrix ι ι ℤ},
      (∀ U, LabelledReachable T U → ∀ i, U.1 i ≠ 0) →
      IsScaledFullRank d (renameMatrix e he T.2) →
      renameMatrix e he T.2 = ε.transpose.submatrix id Subtype.val →
      (∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) →
      ∃ v, IsChamberVectors ((ks.foldl (fun T k => mutationAt k T.1 T.2) T).1 ∘ e.symm)
          (T.1 ∘ e.symm) (renameMatrix e he T.2) v ∧
        ∀ Q, Q ∈ fockGoncharovChamber ε (ks.map (Equiv.subtypeEquiv e he)) ↔
          ∃ c : ι → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
            Q = ∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ) := by
  induction ks with
  | nil =>
    intro T ε _ _ _ _
    refine ⟨_, .refl _, fun Q => ?_⟩
    have hsum : ∀ (c : ι → ℝ) (j : ι),
        (∑ i, c i • fun l => (dualBasisPoint d (Pi.single i 1) l : ℝ)) j =
          c j * ((multiplierLcm d / d j : ℕ) : ℝ) := fun c j => by
      simp [Finset.sum_apply, cast_dualBasisPoint, Pi.single_apply]
    have hL : ∀ j, 0 < ((multiplierLcm d / d j : ℕ) : ℝ) := fun j => lt_of_le_of_ne
      (Nat.cast_nonneg _) (Ne.symm (by exact_mod_cast multiplierLcm_div_ne_zero d j))
    refine ⟨fun h => ⟨fun i => Q i / ((multiplierLcm d / d i : ℕ) : ℝ),
      fun i hi => div_nonneg (h i hi) (hL i).le, funext fun j => ?_⟩, ?_⟩
    · rw [hsum, div_mul_cancel₀ _ (hL j).ne']
    · rintro ⟨c, hc, rfl⟩ i hi
      exact (mul_nonneg (hc i hi) (hL i).le).trans_eq (hsum c i).symm
  | cons k ks ih =>
    intro T ε hne hT hB hε
    set k' := Equiv.subtypeEquiv e he k
    have hT' := hT.matrixMutation k'
    have hB' : renameMatrix e he (mutationAt k T.1 T.2).2 =
        (matrixMutation id ε k').transpose.submatrix id Subtype.val := by
      rw [← matrixMutation_transpose_submatrix, ← hB]
      exact (matrixMutation_renameMatrix e he T.2 k).symm
    rw [matrixMutation_renameMatrix] at hT'
    obtain ⟨v, hv, hcone⟩ := ih (fun U hU => hne U (.head ⟨k, rfl⟩ hU)) hT' hB'
      fun i j hj => mul_matrixMutation_eq_neg hε k'.2 i hj
    obtain ⟨f, hf, hsign⟩ := hv.exists_sign hT' k'
    have hupd : (mutationAt k T.1 T.2).1 ∘ e.symm =
        Function.update (T.1 ∘ e.symm) k' ((mutationAt k T.1 T.2).1 k) := by
      simp only [mutationAt, Function.update_self]
      exact Function.update_comp_equiv _ _ _ _
    refine ⟨_, .step k' f hf (fun i => hne T .refl _) (hne _ (.single ⟨k, rfl⟩) k)
      ((mul_eq_of_renameMatrix e he T.2 k (hne T .refl k)).2 rfl) ?_ hsign, fun Q => ?_⟩
    · rw [matrixMutation_renameMatrix]
      exact hupd ▸ hv
    · exact (hcone _).trans (mem_cone_shearPoint_iff hT.multipliers hB hε k' hf hsign
        (fun i hi => hv.apply_eq_zero hi k') Q)

omit [DecidableEq ι] in
/-- The inside of the closed cone of vectors is in their open cone. -/
theorem interior_subset_chamberCone (ex : Finset ι) (d : ι → ℕ+) (v : ι → ι → ℤ) :
    interior {Q | ∃ c : ι → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
      Q = ∑ i, c i • fun j => (dualBasisPoint d (v i) j : ℝ)} ⊆ chamberCone ex d v := by
  intro Q hQ
  set w : ι → ℝ := ∑ i, fun j => (dualBasisPoint d (v i) j : ℝ)
  have hlim : Filter.Tendsto (fun t : ℝ => Q - t • w) (𝓝[>] 0) (𝓝 Q) := by
    have hcont : Continuous fun t : ℝ => Q - t • w := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨c, hc, hct⟩, ht⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hQ)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  refine ⟨fun i => c i + t, fun i hi => add_pos_of_nonneg_of_pos (hc i hi) ht, ?_⟩
  rw [sub_eq_iff_eq_add.1 hct]
  simp only [add_smul, Finset.sum_add_distrib, w, Finset.smul_sum]

omit [Fintype ι] in
/-- The coordinates at a block that contains all the mutations depend only on this block. -/
theorem seedCoordinates_submatrix {κ : Type*} [DecidableEq κ] {j : κ → ι}
    (hj : Function.Injective j) (ks : List κ) : ∀ (ε : Matrix ι ι ℤ) (Q : ι → ℝ) (i : κ),
      seedCoordinates ε (ks.map j) Q (j i) = seedCoordinates (ε.submatrix j j) ks (Q ∘ j) i := by
  induction ks with
  | nil => exact fun _ _ _ => rfl
  | cons k ks ih =>
    intro ε Q i
    rw [List.map_cons, seedCoordinates, seedCoordinates, ih,
      GarsideBaxter.DonaldsonThomas.submatrix_matrixMutation_comp hj]
    congr 1
    funext i
    simp [hj.eq_iff]

end FurtherTheorems.ThetaBases
