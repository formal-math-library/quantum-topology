import Canon.Published2.Paragroup.StringMatrix

/-!
# Strings as matrices, indexed by their first edges

A string goes to a matrix with one entry, and the unit to the diagonal matrix of the projections
onto the strings from one vertex.

## Main results

* `Published2.Paragroup.StringGraph.toMatrix_string`
* `Published2.Paragroup.StringGraph.toMatrix_one`
* `Published2.Paragroup.StringGraph.star_toMatrix`
* `Published2.Paragroup.StringGraph.injective_toMatrix`
-/

open Matrix

namespace Published2.Paragroup.StringGraph

variable {V : Type} {Γ : StringGraph V} {S : Set V} [Finite S] [Nonempty S]
  (hΓ : ∀ v, Γ.Start v → v ∈ S)

theorem toMatrix_ofLevel {n : ℕ} (x : Γ.Level n) (s t : Σ v, Γ.Start v) :
    toMatrix hΓ (Γ.ofLevel n x) s t = (Γ.strings S).ofLevel n (levelMatrix hΓ n x s t) :=
  rfl

open Classical in
theorem levelMatrix_string {n : ℕ} {v : V} (p q : Γ.Path n v) (s t : Σ v, Γ.Start v) :
    levelMatrix hΓ n (string p q) s t = if (p.split hΓ).1 = s ∧ (q.split hΓ).1 = t then
      string (p.split hΓ).2 (q.split hΓ).2 else 0 := by
  funext w
  change removeStart hΓ s n w * string p q w * (removeStart hΓ t n w)ᴴ = _
  obtain rfl | h := eq_or_ne w v
  · ext a b
    have h1 : (removeStart hΓ s n w * string p q w * (removeStart hΓ t n w)ᴴ) a b =
        removeStart hΓ s n w a p * star (removeStart hΓ t n w b q) := by
      rw [string_apply_self, mul_apply, Finset.sum_eq_single q]
      · rw [mul_apply, Finset.sum_eq_single p]
        · simp
        · exact fun p' _ hp => by rw [single_apply_of_row_ne hp.symm, mul_zero]
        · exact fun hp => absurd (Finset.mem_univ _) hp
      · intro q' _ hq
        rw [mul_apply, Finset.sum_eq_zero, zero_mul]
        exact fun p' _ => by rw [single_apply_of_col_ne _ _ hq.symm, mul_zero]
      · exact fun hq => absurd (Finset.mem_univ _) hq
    rw [h1, removeStart, removeStart, of_apply, of_apply]
    by_cases h2 : (p.split hΓ).1 = s <;> by_cases h3 : (q.split hΓ).1 = t <;>
      simp [Prod.ext_iff, h2, h3, string_apply_self, single_apply, ite_and]
    split_ifs <;> rfl
  · rw [string_apply_ne h, Matrix.mul_zero, Matrix.zero_mul]
    split_ifs
    · rw [string_apply_ne h]
    · rfl

open Classical in
/-- A string goes to the matrix whose only entry has the place given by the first edges of its two
paths. -/
theorem toMatrix_string {n : ℕ} {v : V} (p q : Γ.Path n v) (s t : Σ v, Γ.Start v) :
    toMatrix hΓ (Γ.ofLevel n (string p q)) s t = if (p.split hΓ).1 = s ∧ (q.split hΓ).1 = t then
      (Γ.strings S).ofLevel n (string (p.split hΓ).2 (q.split hΓ).2) else 0 := by
  rw [toMatrix_ofLevel, levelMatrix_string]
  split_ifs
  · rfl
  · exact map_zero _

theorem star_levelMatrix {n : ℕ} (x : Γ.Level n) (s t : Σ v, Γ.Start v) :
    levelMatrix hΓ n (star x) s t = star (levelMatrix hΓ n x t s) := by
  funext v
  change removeStart hΓ s n v * (x v)ᴴ * (removeStart hΓ t n v)ᴴ =
    (removeStart hΓ t n v * x v * (removeStart hΓ s n v)ᴴ)ᴴ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The map to the matrices commutes with the star. -/
theorem star_toMatrix (x : Γ.Alg) : toMatrix hΓ (star x) = star (toMatrix hΓ x) := by
  obtain ⟨n, x, rfl⟩ := Γ.exists_ofLevel x
  ext s t
  rw [← map_star, star_apply, toMatrix_ofLevel, toMatrix_ofLevel, star_levelMatrix, map_star]

theorem injective_levelMatrix (n : ℕ) : Function.Injective (levelMatrix hΓ n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun v => ?_
  have h (s t : Σ v, Γ.Start v) : removeStart hΓ s n v * x v * (removeStart hΓ t n v)ᴴ = 0 :=
    congrFun (congrFun₂ hx s t) v
  calc x v = (∑ s, (removeStart hΓ s n v)ᴴ * removeStart hΓ s n v) * x v *
        ∑ t, (removeStart hΓ t n v)ᴴ * removeStart hΓ t n v := by
        rw [sum_removeStart, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ s, ∑ t, (removeStart hΓ s n v)ᴴ * (removeStart hΓ s n v * x v * (removeStart hΓ t n v)ᴴ) *
        removeStart hΓ t n v := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp only [h, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]

/-- The map to the matrices is injective. -/
theorem injective_toMatrix : Function.Injective (toMatrix hΓ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, x, rfl⟩ := Γ.exists_ofLevel x
  refine (congrArg _ (injective_levelMatrix hΓ n (Matrix.ext fun s t => ?_))).trans (map_zero _)
  rw [map_zero]
  exact (Γ.strings S).injective_ofLevel n ((congrFun₂ hx s t).trans (map_zero _).symm)

open Classical in
/-- The unit goes to the diagonal matrix of the projections onto the strings from one vertex. -/
theorem toMatrix_one (s t : Σ v, Γ.Start v) : toMatrix hΓ 1 s t =
    if s = t then (Γ.strings S).ofLevel 0 ((Γ.strings S).startProj 0 s.1) else 0 := by
  have h : levelMatrix hΓ 0 1 s t = if s = t then (Γ.strings S).startProj 0 s.1 else 0 := by
    funext v
    change removeStart hΓ s 0 v * (1 : Matrix (Γ.Path 0 v) (Γ.Path 0 v) ℂ) *
      (removeStart hΓ t 0 v)ᴴ = _
    ext a b
    rw [Matrix.mul_one, mul_apply]
    have h1 (q : Γ.Path 0 v) : removeStart hΓ s 0 v a q * (removeStart hΓ t 0 v)ᴴ q b =
        if q.split hΓ = (s, a) ∧ q.split hΓ = (t, b) then 1 else 0 := by
      rw [conjTranspose_apply, removeStart, removeStart, of_apply, of_apply]
      by_cases ha : q.split hΓ = (s, a) <;> by_cases hb : q.split hΓ = (t, b) <;> simp [ha, hb]
    simp only [h1]
    cases a with | start a
    cases b with | start b
    by_cases hst : s = t
    · subst hst
      obtain ⟨u, s⟩ := s
      obtain rfl : a = b := Subsingleton.elim (α := PLift (v ∈ S)) a b
      rw [if_pos rfl, startProj]
      refine Eq.trans ?_ (diagonal_apply_eq _ _).symm
      obtain rfl | hu := eq_or_ne v u
      · rw [Finset.sum_eq_single (.start s), if_pos ⟨rfl, rfl⟩]
        · exact (if_pos rfl).symm
        · intro q _ hq
          cases q with | start q
          exact if_neg fun e => hq (congrArg _ (sigma_mk_injective (Prod.mk.inj e.1).1))
        · exact fun hq => absurd (Finset.mem_univ _) hq
      · rw [Finset.sum_eq_zero]
        · exact (if_neg hu).symm
        · intro q _
          cases q with | start q
          exact if_neg fun e => hu (congrArg Sigma.fst (Prod.mk.inj e.1).1)
    · rw [if_neg hst]
      exact Finset.sum_eq_zero fun q _ =>
        if_neg fun e => hst (Prod.mk.inj (e.1.symm.trans e.2)).1
  rw [← map_one (Γ.ofLevel 0), toMatrix_ofLevel, h]
  split_ifs
  · rfl
  · exact map_zero _

end Published2.Paragroup.StringGraph
