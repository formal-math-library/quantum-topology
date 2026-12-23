import Canon.Lemmas.Braid.StrandConjugator
import Canon.Lemmas.Braid.WordPower
import Canon.Lemmas.KnotContact.AugmentationSet
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Characters of the cord algebra from rank-one data

Let `u i` be vectors and `φ i` forms with `φ i (u i) = q - 1` for every strand `i`. The character
`rankOneChar q u φ` sends the cord `a i j` to `- φ i (u j)` for `i < j` and to `q⁻¹ φ i (u j)`
otherwise, so that both matrices of cords at `U = V = 1` and `μ = q` go to `- (φ i (u j))`. Precomposed
with the action of a braid word it is the character of the data moved by the conjugators of the
reversed word, the transformations `x + φ i x • u i` standing for the generators. When the data
move to rescaled data, the character augments the twist of the braid scaled by the same scalars.
-/

noncomputable section

namespace KnotContact

open NgDGA Braid

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {n : ℕ}

/-- The weight of the cord `a i j`: `-1` for `i < j` and `q⁻¹` otherwise. -/
def rankOneWeight (q : Rˣ) (i j : Fin n) : R := if i < j then -1 else ((q⁻¹ : Rˣ) : R)

/-- The character of rank-one data. -/
def rankOneChar (q : Rˣ) (u : Fin n → V) (φ : Fin n → Module.Dual R V) :
    CordAlg R (Fin n) →ₐ[R] R :=
  FreeAlgebra.lift R fun p => rankOneWeight q p.1.1 p.1.2 * φ p.1.1 (u p.1.2)

/-- The character of rank-one data on a cord. -/
@[simp]
theorem rankOneChar_ι (q : Rˣ) (u : Fin n → V) (φ : Fin n → Module.Dual R V)
    (p : OffDiag (Fin n)) :
    rankOneChar q u φ (FreeAlgebra.ι R p) = rankOneWeight q p.1.1 p.1.2 * φ p.1.1 (u p.1.2) := by
  simp [rankOneChar]

section Swap

variable {p p' : Fin n} {u u' : Fin n → V} {φ φ' : Fin n → Module.Dual R V} {q : Rˣ}

/-- The character of rank-one data through the twist of a crossing. -/
theorem rankOneChar_swapTwist (hne : p ≠ p')
    (hadj : p'.val = p.val + 1 ∨ p.val = p'.val + 1) (hδ : φ p (u p) = (q : R) - 1)
    (hu : ∀ i, u' i = u (Equiv.swap p p' i) -
      if i = p then (rankOneWeight q p p' * φ p (u p')) • u p else 0)
    (hφ : ∀ i, φ' i = φ (Equiv.swap p p' i) -
      if i = p then (rankOneWeight q p' p * φ p' (u p)) • φ p else 0) :
    (rankOneChar q u φ).comp (swapTwist R hne).φ = rankOneChar q u' φ' ∧
      (∀ i x, ∑ j, rankOneChar q u φ ((swapTwist R hne).L i j) * φ j x = φ' i x) ∧
      ∀ j, ∑ i, rankOneChar q u φ ((swapTwist R hne).R' i j) • u i = u' j := by
  have hcyc : rankOneWeight q p p' + rankOneWeight q p' p =
      rankOneWeight q p p' * rankOneWeight q p' p * ((q : R) - 1) := by
    rcases hadj with h | h
    · have h1 : p < p' := Fin.lt_def.2 (by omega)
      simp only [rankOneWeight, if_pos h1, if_neg h1.not_gt]
      linear_combination Units.inv_mul q
    · have h1 : p' < p := Fin.lt_def.2 (by omega)
      simp only [rankOneWeight, if_pos h1, if_neg h1.not_gt]
      linear_combination Units.inv_mul q
  have hlt : ∀ i, i ≠ p → i ≠ p' → (p < i ↔ p' < i) ∧ (i < p ↔ i < p') := by
    intro i h1 h2
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h1 h2 ⊢
    omega
  refine ⟨?_, fun i x => ?_, fun j => ?_⟩
  · refine FreeAlgebra.hom_ext (funext fun ⟨⟨i, j⟩, hij⟩ => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, rankOneChar_ι, swapTwist,
      FreeAlgebra.lift_ι_apply, swapVal, hu, hφ]
    simp only at hij
    by_cases h1 : i = p ∧ j = p'
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [and_self, true_or, if_true, map_neg, rankOneChar_ι, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hne.symm, if_false, sub_zero, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hδ]
      linear_combination (-(φ j (u i))) * hcyc
    by_cases h2 : i = p' ∧ j = p
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [and_self, or_true, if_true, map_neg, rankOneChar_ι, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hne.symm, if_false, sub_zero, map_sub, map_smul,
        smul_eq_mul, hδ]
      linear_combination (-(φ j (u i))) * hcyc
    rw [if_neg (not_or.2 ⟨h1, h2⟩), map_sub, rankOneChar_ι]
    by_cases hip : i = p
    · subst hip
      have hj : j ≠ p' := fun h => h1 ⟨rfl, h⟩
      simp only [dite_true, if_true, map_mul, rankOneChar_ι, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) hj, Ne.symm hij, if_false, sub_zero,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      have e : rankOneWeight q p' j = rankOneWeight q i j := by
        simp [rankOneWeight, (hlt j (Ne.symm hij) hj).1]
      rw [e]
      ring
    by_cases hjp : j = p
    · subst hjp
      have hi : i ≠ p' := fun h => h2 ⟨h, rfl⟩
      simp only [hip, dite_false, dite_true, if_true, map_mul, rankOneChar_ι,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hip hi, if_false, sub_zero, map_sub,
        map_smul, smul_eq_mul]
      have e : rankOneWeight q i p' = rankOneWeight q i j := by
        simp [rankOneWeight, (hlt i hip hi).2]
      rw [e]
      ring
    simp only [hip, hjp, dite_false, if_false, map_zero, sub_zero]
    congr 1
    by_cases hiq : i = p'
    · subst hiq
      simp [rankOneWeight, Equiv.swap_apply_of_ne_of_ne hjp (Ne.symm hij),
        (hlt j hjp (Ne.symm hij)).1]
    · by_cases hjq : j = p'
      · subst hjq
        simp [rankOneWeight, Equiv.swap_apply_of_ne_of_ne hip hiq, (hlt i hip hiq).2]
      · simp [rankOneWeight, Equiv.swap_apply_of_ne_of_ne hip hiq,
          Equiv.swap_apply_of_ne_of_ne hjp hjq]
  · rw [hφ i]
    simp only [swapTwist, swapMat, map_sub, apply_ite (rankOneChar q u φ), map_one, map_zero,
      rankOneChar_ι, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and]
    by_cases hi : i = p
    · subst hi
      simp
    · simp [hi]
  · rw [hu j]
    simp only [swapTwist, swapMat, map_sub, apply_ite (rankOneChar q u φ), map_one, map_zero,
      rankOneChar_ι, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    congr 1
    · rw [Finset.sum_eq_single (Equiv.swap p p' j)]
      · simp
      · intro b _ hb
        rw [if_neg]
        rintro rfl
        exact hb (Equiv.swap_apply_self _ _ _).symm
      · simp
    · by_cases hj : j = p
      · subst hj
        simp
      · simp [hj]

end Swap

/-- The transformation `x ↦ x + φ x • u`, for `φ u = q - 1`, is invertible. -/
def rankOneEquiv (q : Rˣ) (u : V) (φ : Module.Dual R V) (h : φ u = (q : R) - 1) : V ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap (LinearMap.id + φ.smulRight u)
    (LinearMap.id - ((q⁻¹ : Rˣ) : R) • φ.smulRight u)
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, map_sub, map_smul, h, smul_smul, sub_smul]
      match_scalars <;> first | ring1 | linear_combination (-(φ x)) * Units.inv_mul q)
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, map_add, map_smul, h, smul_smul]
      match_scalars <;> first | ring1 | linear_combination (-(φ x)) * Units.inv_mul q)

/-- The transformation of rank-one data at a vector. -/
@[simp]
theorem rankOneEquiv_apply (q : Rˣ) (u : V) (φ : Module.Dual R V) (h : φ u = (q : R) - 1)
    (x : V) : rankOneEquiv q u φ h x = x + φ x • u := rfl

/-- The inverse transformation of rank-one data at a vector. -/
@[simp]
theorem rankOneEquiv_symm_apply (q : Rˣ) (u : V) (φ : Module.Dual R V) (h : φ u = (q : R) - 1)
    (x : V) : (rankOneEquiv q u φ h).symm x = x - ((q⁻¹ : Rˣ) : R) • φ x • u := rfl

/-- The vectors moved by a word: by the conjugators along its strands. -/
def movedVec (T : FreeGroup (Fin n) →* (V ≃ₗ[R] V)) (v : List (Fin (n - 1) × Bool))
    (u : Fin n → V) (i : Fin n) : V :=
  T (strandConjugator v i) (u (strandPerm v i))

/-- The forms moved by a word: by the conjugators along its strands. -/
def movedForm (T : FreeGroup (Fin n) →* (V ≃ₗ[R] V)) (v : List (Fin (n - 1) × Bool))
    (φ : Fin n → Module.Dual R V) (i : Fin n) : Module.Dual R V :=
  φ (strandPerm v i) ∘ₗ ((T (strandConjugator v i)).symm : V →ₗ[R] V)

section Moved

variable (q : Rˣ) (T : FreeGroup (Fin n) →* (V ≃ₗ[R] V)) (u : Fin n → V)
  (φ : Fin n → Module.Dual R V) (h : ∀ i, φ i (u i) = (q : R) - 1)
  (hT : ∀ i, T (FreeGroup.of i) = rankOneEquiv q (u i) (φ i) (h i))

include h in
theorem movedForm_movedVec (v : List (Fin (n - 1) × Bool)) (i : Fin n) :
    movedForm T v φ i (movedVec T v u i) = (q : R) - 1 := by
  simp [movedForm, movedVec, h]

include hT in
/-- The moved data give the images of the generators under the automorphism of the word. -/
theorem apply_artinWordEquiv_of (v : List (Fin (n - 1) × Bool)) (i : Fin n) :
    T (artinWordEquiv v (FreeGroup.of i)) =
      rankOneEquiv q (movedVec T v u i) (movedForm T v φ i) (movedForm_movedVec q T u φ h v i) := by
  ext x
  rw [artinWordEquiv_of_eq_strandConjugator, map_mul, map_mul, map_inv, hT]
  show T (strandConjugator v i) (rankOneEquiv q _ _ _ ((T (strandConjugator v i)).symm x)) = _
  simp [movedVec, movedForm]

include h hT in
/-- **The character of rank-one data through the twist of a braid word.** -/
theorem rankOneChar_braidTwist (v : List (Fin (n - 1) × Bool)) :
    (rankOneChar q u φ).comp
        (braidTwist R n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist R (Fin n)).φ =
      rankOneChar q (movedVec T v u) (movedForm T v φ) ∧
    (∀ i x, ∑ j, rankOneChar q u φ
        ((braidTwist R n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist R (Fin n)).L i j) *
        φ j x = movedForm T v φ i x) ∧
    ∀ j, ∑ i, rankOneChar q u φ
        ((braidTwist R n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist R (Fin n)).R' i j) •
        u i = movedVec T v u j := by
  induction v generalizing u φ T with
  | nil =>
    rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one, Units.val_one]
    have eu : movedVec T [] u = u := funext fun i => by simp [movedVec]
    have eφ : movedForm T [] φ = φ := funext fun i => LinearMap.ext fun x => by
      simp [movedForm]
      rfl
    rw [eu, eφ]
    refine ⟨?_, fun i x => ?_, fun j => ?_⟩
    · simp
    · simp [Matrix.one_apply, apply_ite (rankOneChar q u φ)]
    · simp [Matrix.one_apply, apply_ite (rankOneChar q u φ)]
  | cons a v ih =>
    obtain ⟨h1, h2, h3⟩ := ih T u φ h hT
    set t := (braidTwist R n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist R (Fin n))
    set u' := movedVec T v u with hu'
    set φ' := movedForm T v φ with hφ'
    set u'' := movedVec T (a :: v) u
    set φ'' := movedForm T (a :: v) φ
    have hT' : ∀ k, T (artinWordEquiv v (FreeGroup.of k)) =
        rankOneEquiv q (u' k) (φ' k) (movedForm_movedVec q T u φ h v k) :=
      apply_artinWordEquiv_of q T u φ h hT v
    obtain ⟨i, b⟩ := a
    -- the first strand of the crossing, and the second
    obtain ⟨p, p', hne, hadj, htw, hu'', hφ''⟩ : ∃ (p p' : Fin n) (hne : p ≠ p'),
        (p'.val = p.val + 1 ∨ p.val = p'.val + 1) ∧
        (braidTwist R n (BraidGroup.mk n (FreeGroup.mk [(i, b)])) : Twist R (Fin n)) =
          swapTwist R hne ∧
        (∀ j, u'' j = u' (Equiv.swap p p' j) -
          if j = p then (rankOneWeight q p p' * φ' p (u' p')) • u' p else 0) ∧
        ∀ j, φ'' j = φ' (Equiv.swap p p' j) -
          if j = p then (rankOneWeight q p' p * φ' p' (u' p)) • φ' p else 0 := by
      have hi := i.isLt
      let k : Fin n := ⟨i.val, by omega⟩
      let k' : Fin n := ⟨i.val + 1, by omega⟩
      have hk : k ≠ k' := by simp [k, k', Fin.ext_iff]
      have hkk : k < k' := by simp [k, k', Fin.lt_def]
      have hs : ∀ j, BraidGroup.adjSwap n i j = Equiv.swap k k' j := fun j => rfl
      have hinv : ∀ e : V ≃ₗ[R] V, e⁻¹ = e.symm := fun _ => rfl
      have hone : ∀ x : V, (1 : V ≃ₗ[R] V).symm x = x := fun _ => rfl
      have huj : ∀ j, u'' j = T (artinWordEquiv v (letterConjugator (i, b) j))
          (u' (BraidGroup.adjSwap n i j)) := fun j => by
        simp [u'', movedVec, hu', strandConjugator_cons, strandPerm_cons]
      have hφj : ∀ j x, φ'' j x = φ' (BraidGroup.adjSwap n i j)
          ((T (artinWordEquiv v (letterConjugator (i, b) j))).symm x) := fun j x => by
        simp [φ'', movedForm, hφ', strandConjugator_cons, strandPerm_cons]
        rfl
      cases b
      · refine ⟨k', k, hk.symm, Or.inr rfl, ?_, fun j => ?_, fun j => ?_⟩
        · show (braidTwist R n (BraidGroup.mk n (FreeGroup.of i)⁻¹) : Twist R (Fin n)) = _
          rw [map_inv, map_inv, BraidGroup.mk_of, braidTwist, BraidGroup.lift_σ]
          rfl
        · rw [huj, hs, Equiv.swap_comm]
          by_cases hj : j = k'
          · subst hj
            simp [letterConjugator, k', hT', rankOneWeight, hkk.not_gt, hinv,
              smul_smul]
          · have hj' : j.val ≠ i.val + 1 := fun e => hj (Fin.ext e)
            simp [letterConjugator, hj, hj']
        · ext x
          rw [hφj, hs, Equiv.swap_comm]
          by_cases hj : j = k'
          · subst hj
            simp [letterConjugator, k', hT', rankOneWeight, hkk, hinv]
            ring
          · have hj' : j.val ≠ i.val + 1 := fun e => hj (Fin.ext e)
            simp [letterConjugator, hj, hj', hone]
      · refine ⟨k, k', hk, Or.inl rfl, ?_, fun j => ?_, fun j => ?_⟩
        · show (braidTwist R n (BraidGroup.mk n (FreeGroup.of i)) : Twist R (Fin n)) = _
          rw [BraidGroup.mk_of, braidTwist_σ]
        · rw [huj, hs]
          by_cases hj : j = k
          · subst hj
            simp [letterConjugator, k, hT', rankOneWeight, hkk]
          · have hj' : j.val ≠ i.val := fun e => hj (Fin.ext e)
            simp [letterConjugator, hj, hj']
        · ext x
          rw [hφj, hs]
          by_cases hj : j = k
          · subst hj
            simp [letterConjugator, k, hT', rankOneWeight, hkk.not_gt]
            ring
          · have hj' : j.val ≠ i.val := fun e => hj (Fin.ext e)
            simp [letterConjugator, hj, hj', hone]
    obtain ⟨g1, g2, g3⟩ := rankOneChar_swapTwist (u := u') (φ := φ') hne hadj
      (movedForm_movedVec q T u φ h v p) hu'' hφ''
    have e : (braidTwist R n (BraidGroup.mk n (FreeGroup.mk ((i, b) :: v).reverse)) :
        Twist R (Fin n)) = t * swapTwist R hne := by
      rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul, htw]
    rw [e]
    refine ⟨?_, fun j x => ?_, fun j => ?_⟩
    · rw [Twist.mul_φ, ← AlgHom.comp_assoc, h1, g1]
    · simp only [Twist.mul_L, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
        Finset.sum_mul, mul_assoc, ← AlgHom.comp_apply, h1]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h2]
      exact g2 j x
    · simp only [Twist.mul_R', Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
        Finset.sum_smul, ← AlgHom.comp_apply, h1]
      rw [Finset.sum_comm]
      simp only [mul_comm (rankOneChar q u φ _), mul_smul, ← Finset.smul_sum, h3]
      exact g3 j

include h hT in
/-- **An augmentation from rank-one data.** Data that a word moves to rescaled data give a
character that augments the twist of the reversed word scaled by the same scalars. -/
theorem augmentable_of_moved (v : List (Fin (n - 1) × Bool)) (c : Fin n → Rˣ)
    (hu : ∀ i, movedVec T v u i = (c i : R) • u i)
    (hφ : ∀ i, movedForm T v φ i = ((c i)⁻¹ : Rˣ).val • φ i) :
    Augmentable (augWeight (q : R) 1 1 n)
      ((braidTwist R n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist R (Fin n)) *
        scaleTwist c) := by
  obtain ⟨h1, h2, h3⟩ := rankOneChar_braidTwist q T u φ h hT v
  set t := (braidTwist R n (BraidGroup.mk n (FreeGroup.mk v.reverse)) : Twist R (Fin n))
  set ε := rankOneChar q u φ with hε
  have hmat : ∀ α : Fin n → Fin n → R, (∀ i j, α i j = if i < j then 1 else -((1 : R) * q)) →
      (weighted α (1 - (q : R)) (FreeAlgebra.ι R)).map ε =
        -(Matrix.of fun i j => φ i (u j)) := by
    intro α hα
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [h]
    · simp only [Matrix.map_apply, weighted_ne _ _ _ hij, map_smul, hε, rankOneChar_ι, hα,
        rankOneWeight, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs
      · ring
      · linear_combination (-(φ i (u j))) * Units.mul_inv q
  have hA : (augWeight (q : R) 1 1 n).mA.map ε = -(Matrix.of fun i j => φ i (u j)) := by
    rw [Weight.mA, show (augWeight (q : R) 1 1 n).δ = 1 - (q : R) by simp [augWeight]]
    exact hmat _ fun i j => rfl
  have hH : (augWeight (q : R) 1 1 n).mH.map ε = -(Matrix.of fun i j => φ i (u j)) := by
    exact hmat _ fun i j => by simp [augWeight]
  have hS : ∀ f : Fin n → R, ((Matrix.diagonal fun i =>
      algebraMap R (CordAlg R (Fin n)) (f i)).map t.φ).map ε = Matrix.diagonal f := fun f => by
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    simp
  refine ⟨ε, ⟨?_, ?_, ?_⟩⟩
  · refine FreeAlgebra.hom_ext (funext fun p => ?_)
    have e1 : ∀ x, ε (t.φ x) = rankOneChar q (movedVec T v u) (movedForm T v φ) x :=
      fun x => DFunLike.congr_fun h1 x
    simp only [Twist.mul_φ, scaleTwist, Function.comp_apply, AlgHom.comp_apply,
      FreeAlgebra.lift_ι_apply, map_smul, e1, rankOneChar_ι, hu, hφ,
      LinearMap.smul_apply, smul_eq_mul, Units.val_mul]
    simp only [hε, rankOneChar_ι]
    linear_combination (rankOneWeight q p.1.1 p.1.2 * φ p.1.1 (u p.1.2) *
      ((c p.1.2 : R) * ((c p.1.2)⁻¹ : Rˣ).val)) * Units.mul_inv (c p.1.1) +
      (rankOneWeight q p.1.1 p.1.2 * φ p.1.1 (u p.1.2)) * Units.mul_inv (c p.1.2)
  · rw [hA, hH, Twist.mul_L, Matrix.map_mul, scaleTwist, hS, Matrix.mul_assoc,
      Matrix.mul_neg, Matrix.mul_neg, neg_inj]
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h2, hφ,
      LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · rw [hA, hH, Twist.mul_R', Matrix.map_mul, scaleTwist, hS, ← Matrix.mul_assoc,
      Matrix.neg_mul, Matrix.neg_mul, neg_inj]
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    have : ∑ k, φ i (u k) * ε (t.R' k j) = (c j : R) * φ i (u j) := by
      rw [← smul_eq_mul, ← map_smul, ← hu, ← h3, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [this, mul_right_comm, Units.mul_inv, one_mul]

end Moved

end KnotContact
