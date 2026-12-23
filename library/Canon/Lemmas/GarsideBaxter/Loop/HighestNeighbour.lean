/-
A simple root that is not orthogonal to the highest root.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineG2
import Canon.Lemmas.GarsideBaxter.Loop.RootPair
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# The neighbours of the node `0`

A simple root `α_i` with `⟨θ, α_i^∨⟩ ≠ 0`, other than the highest root `θ`, has
`⟨α_i, θ^∨⟩ = 1`; so `δ = θ - α_i` is a root, `2 (θ, δ) = (θ, θ)` and `δ` has the length of
`α_i`.  The weight `-θ - δ` is then conjugate to `α - δ'` for two simple roots `α`, `δ'`, or, with
a triple bond, for `α = α_i` and `δ' = α_i + 3 α_b`.

## Main statements

* `GarsideBaxter.two_mul_form_highestRoot_single`.
* `GarsideBaxter.exists_neighbour_conjugate`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A word in the simple reflections is additive. -/
theorem foldr_rootReflection_sub (w : List I) (β γ : I → ℤ) :
    w.foldr C.rootReflection (β - γ) =
      w.foldr C.rootReflection β - w.foldr C.rootReflection γ := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons, ih, rootReflection_sub, List.foldr_cons, List.foldr_cons]

/-- A word in the simple reflections preserves the square lengths. -/
theorem rootNorm_foldr_rootReflection (w : List I) (β : I → ℤ) :
    C.rootNorm (w.foldr C.rootReflection β) = C.rootNorm β := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons, rootNorm_rootReflection, ih]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
include hC hind

/-- A simple root other than `θ` and not orthogonal to it has `2 (θ, α_i) = (θ, θ)`. -/
theorem two_mul_form_highestRoot_single {i : I} (hi : C.toWeight C.highestRoot i ≠ 0)
    (hne : C.highestRoot ≠ Pi.single i 1) :
    2 * ((C.d i : ℤ) * C.toWeight C.highestRoot i) = C.rootNorm C.highestRoot ∧
      C.corootPairing C.highestRoot (C.toWeight (Pi.single i 1)) = 1 := by
  have hθ := (hC.isGreatest_highestRoot hind).1
  have hL := C.rootNorm_pos_of_mem_roots hθ
  have hP := C.corootPairing_mul_rootNorm hθ (C.toWeight (Pi.single i 1))
  rw [C.form_toWeight_comm, C.form_single_left] at hP
  have hpos : (0 : ℤ) < C.d i * C.toWeight C.highestRoot i :=
    mul_pos (by exact_mod_cast C.d_pos i) (lt_of_le_of_ne
      (IsFiniteType.toWeight_highestRoot_nonneg C hC hind i) (Ne.symm hi))
  have hn : 0 < C.rootNorm (C.highestRoot - Pi.single i 1) := hC _ (sub_ne_zero.2 hne)
  rw [C.rootNorm_sub, C.form_toWeight_comm, C.form_single_left, C.rootNorm_single] at hn
  have hle : 2 * (C.d i : ℤ) ≤ C.rootNorm C.highestRoot := by
    rw [← C.rootNorm_single i]
    exact IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind (C.single_mem_roots i)
  set p := C.corootPairing C.highestRoot (C.toWeight (Pi.single i 1))
  by_cases hp : p = 1
  · exact ⟨by rw [← hP, hp, one_mul], hp⟩
  exfalso
  rcases lt_or_gt_of_ne hp with h | h
  · have := mul_le_mul_of_nonneg_right (show p ≤ 0 by omega) hL.le
    omega
  · have := mul_le_mul_of_nonneg_right (show 2 ≤ p by omega) hL.le
    omega

/-- **The weight `-2θ + α_i` is conjugate to `α - δ` for a long simple root `α`** and a root `δ`
that is another simple root, or `α + 3 α_b` at a triple bond. -/
theorem exists_neighbour_conjugate {i : I} (hi : C.toWeight C.highestRoot i ≠ 0)
    (hne : C.highestRoot ≠ Pi.single i 1) :
    ∃ (w : List I) (a b : I) (δ : I → ℤ), a ≠ b ∧
      C.rootNorm (Pi.single a 1) = C.rootNorm C.highestRoot ∧
      2 * C.form (Pi.single a 1) (C.toWeight δ) = -C.rootNorm (Pi.single a 1) ∧
      w.foldr C.rootReflection (-C.highestRoot - C.highestRoot + Pi.single i 1) =
        Pi.single a 1 - δ ∧
      (δ = Pi.single b 1 ∨
        (C.cartan a b = -1 ∧ C.cartan b a = -3 ∧ δ = Pi.single a 1 + (3 : ℤ) • Pi.single b 1)) := by
  obtain ⟨hP, hp⟩ := two_mul_form_highestRoot_single hC hind hi hne
  have hθ := (hC.isGreatest_highestRoot hind).1
  have hL := C.rootNorm_pos_of_mem_roots hθ
  by_cases h3 : ∃ x ∈ C.roots, 3 * C.rootNorm x = C.rootNorm C.highestRoot
  · obtain ⟨x, hx, hx3⟩ := h3
    obtain ⟨b, hb, hib, hbi, hθe⟩ := exists_triple_bond_node hC hind hx hx3 hi
    have hd : (C.d b : ℤ) * -3 = C.d i * -1 := by rw [← hbi, ← hib, C.symm]
    have hn : C.rootNorm (Pi.single i 1) = C.rootNorm C.highestRoot := by
      have hwi : C.toWeight C.highestRoot i = 1 := by
        rw [hθe, C.toWeight_add, C.toWeight_smul, C.toWeight_smul, C.toWeight_single,
          C.toWeight_single]
        simp [simpleRoot, C.cartan_diag, hib]
      rw [C.rootNorm_single, ← hP, hwi, mul_one]
    refine ⟨[i, b], i, b, Pi.single i 1 + (3 : ℤ) • Pi.single b 1, Ne.symm hb, hn, ?_, ?_,
      Or.inr ⟨hib, hbi, rfl⟩⟩
    · rw [C.toWeight_add, C.toWeight_smul, C.form_add_right, C.form_smul_right, C.form_single_left,
        C.form_single_left, C.toWeight_single, C.toWeight_single, C.rootNorm_single]
      simp only [simpleRoot, C.cartan_diag, hib]
      ring
    · rw [hθe]
      simp only [List.foldr_cons, List.foldr_nil, rootReflection, C.toWeight_add, C.toWeight_sub,
        C.toWeight_neg, C.toWeight_smul, C.toWeight_single, simpleRoot, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, C.cartan_diag, hib, hbi]
      module
  push Not at h3
  set δ := C.highestRoot - Pi.single i 1 with hδdef
  have hδ : δ ∈ C.roots := by
    have h := neg_mem_roots (sub_corootPairing_smul_mem_roots hθ (C.single_mem_roots i))
    rwa [hp, one_smul, neg_sub] at h
  have hang : 2 * C.form (-C.highestRoot) (C.toWeight δ) = -C.rootNorm (-C.highestRoot) := by
    rw [C.rootNorm_neg, C.form_neg_left, hδdef, C.toWeight_sub, C.form_sub_right,
      C.form_toWeight_comm C.highestRoot (Pi.single i 1), C.form_single_left]
    change 2 * -(C.rootNorm C.highestRoot - _) = _
    omega
  obtain ⟨m, hm⟩ := C.exists_rootNorm_eq_of_mem_roots hθ
  have hδn : C.rootNorm δ = 2 * C.d i := by
    rw [hδdef, C.rootNorm_sub, C.form_toWeight_comm, C.form_single_left, C.rootNorm_single]
    omega
  have hlen : C.rootNorm δ = C.rootNorm (-C.highestRoot) ∨
      2 * C.rootNorm δ = C.rootNorm (-C.highestRoot) := by
    have := h3 _ hδ
    rw [C.rootNorm_neg, hδn] at *
    obtain ⟨r, hr, h | h⟩ := hC.exists_d_eq_mul hind i m <;>
      rcases hr with rfl | rfl | rfl <;> first | omega | skip
    all_goals
      have := IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind (C.single_mem_roots i)
      rw [C.rootNorm_single] at this
      omega
  have hmax : ∀ x ∈ C.roots, C.rootNorm x ≤ C.rootNorm (-C.highestRoot) := fun x hx => by
    rw [C.rootNorm_neg]
    exact IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind hx
  have h4 : ∀ x ∈ C.roots, 4 * C.rootNorm x ≠ C.rootNorm (-C.highestRoot) := fun x hx h => by
    rw [C.rootNorm_neg, hm] at h
    obtain ⟨k, hk⟩ := C.exists_rootNorm_eq_of_mem_roots hx
    obtain ⟨r, hr, h' | h'⟩ := hC.exists_d_eq_mul hind k m <;>
      rcases hr with rfl | rfl | rfl <;> · have := C.d_pos k; omega
  obtain ⟨w, a, b, ha, hb⟩ := exists_foldr_rootReflection_pair hC (neg_mem_roots hθ) hδ hang hlen
    hmax (fun x hx => by rw [C.rootNorm_neg]; exact h3 x hx) h4
  have hna : C.rootNorm (Pi.single a 1) = C.rootNorm C.highestRoot := by
    rw [← ha, rootNorm_foldr_rootReflection, C.rootNorm_neg]
  have hdiff := rootNorm_foldr_rootReflection (C := C) w (-C.highestRoot - δ)
  rw [foldr_rootReflection_sub, ha, hb, C.rootNorm_sub, C.rootNorm_sub] at hdiff
  have hnb : C.rootNorm (Pi.single b 1) = C.rootNorm δ := by
    rw [← hb, rootNorm_foldr_rootReflection]
  have hform : 2 * C.form (Pi.single a 1) (C.toWeight (Pi.single b 1)) =
      -C.rootNorm (Pi.single a 1) := by
    rw [hna, hnb, C.rootNorm_neg] at hdiff
    rw [hna]
    rw [C.rootNorm_neg] at hang
    omega
  refine ⟨w, a, b, Pi.single b 1, fun hab => ?_, hna, hform, ?_, Or.inl rfl⟩
  · subst hab
    rw [show C.form (Pi.single a 1) (C.toWeight (Pi.single a 1)) = C.rootNorm (Pi.single a 1)
      from rfl] at hform
    omega
  · rw [← ha, ← hb, ← foldr_rootReflection_sub]
    congr 1
    rw [hδdef]
    abel

end GarsideBaxter
