/-
Conjugating the generators of a free group, seen modulo an integer at the subwords of a word.
-/
import Canon.Lemmas.GroupTheory.MilnorCongruence.Subword

/-!
# Conjugating the generators and the Magnus expansion

An endomorphism `θ` of a free group that sends each generator `x` to a conjugate of `x` changes
the Magnus expansion by substituting for the variable `X_x` a series all whose monomials contain
`X_x` and whose linear term is `X_x`. So the coefficient at a word `u` changes by a combination of
the coefficients at the nonempty proper subwords of `u`.

## Main results

* `FreeGroup.dvd_magnusCoeff_lift_conj_sub`: if the coefficients of `w` at the nonempty proper
  subwords of `u` are divisible by `d`, then the coefficients of `θ w` and of `w` at `u` agree
  modulo `d`.
-/

open GradedCompletion FreeAlgebra MonoidAlgebra
open scoped List

namespace FreeGroup

variable {X : Type*}

/-- The coefficient at a nonempty word without the letter `x` of the expansion of a conjugate of
`x` vanishes, and the coefficient at the word `x` is `1`. -/
theorem magnusCoeff_conj_of (g : FreeGroup X) (x : X) {a : List X} (ha : a ≠ []) :
    (x ∉ a → magnusSubwordCoeff a (g * of x * g⁻¹) = 0) ∧
      (a = [x] → magnusSubwordCoeff a (g * of x * g⁻¹) = 1) := by
  classical
  constructor
  · intro hx
    have h0 : magnusSubwordCoeff a (of x) = 0 := by
      rw [magnusCoeff_of, if_neg ha, if_neg]
      rintro rfl
      exact hx (List.mem_singleton_self x)
    have h := dvd_magnusCoeff_conj_sub (d := 0) (u := a) g (of x) fun v hv hv0 _ => by
      rw [magnusCoeff_of, if_neg hv0, if_neg]
      rintro rfl
      exact hx (hv.subset (List.mem_singleton_self x))
    rw [h0, sub_zero] at h
    exact zero_dvd_iff.mp h
  · rintro rfl
    have h := dvd_magnusCoeff_conj_sub (d := 0) (u := [x]) g (of x) fun v hv hv0 hv1 => by
      exfalso
      rcases List.sublist_singleton.mp hv with h | h
      · exact hv0 h
      · exact hv1 h
    rw [magnusCoeff_of, if_neg ha, if_pos rfl] at h
    exact sub_eq_zero.mp (zero_dvd_iff.mp h)

/-- The extension of the Magnus expansion to the group ring, on a group element. -/
theorem magnusAlg_single_one (g : FreeGroup X) :
    magnusAlg ℤ X (single g 1) = (magnus ℤ X g : GradedCompletion (gradedPart ℤ X)) :=
  (magnusAlg_single ℤ X g 1).trans (one_smul ℤ _)

/-- The extension to the free algebra of the substitution defined by an endomorphism `θ` of the
free group: the variable `X_x` goes to the expansion of `θ x` less `1`. -/
noncomputable def magnusSubst (θ : FreeGroup X →* FreeGroup X) :
    FreeAlgebra ℤ X →ₐ[ℤ] GradedCompletion (gradedPart ℤ X) :=
  ((magnusAlg ℤ X).comp (mapDomainAlgHom ℤ ℤ θ)).comp (taylor ℤ X)

/-- The substitution on a variable. -/
theorem magnusSubst_ι (θ : FreeGroup X →* FreeGroup X) (x : X) :
    magnusSubst θ (FreeAlgebra.ι ℤ x) =
      (magnus ℤ X (θ (of x)) : GradedCompletion (gradedPart ℤ X)) - 1 := by
  rw [magnusSubst, AlgHom.comp_apply, AlgHom.comp_apply, taylor_ι, map_sub, map_sub,
    _root_.map_one, _root_.map_one, mapDomainAlgHom_apply, mapDomain_single,
    magnusAlg_single_one]

/-- The expansion of `θ w` is, below any degree, the substitution applied to the terms of the
expansion of `w`. -/
theorem magnus_sub_sum_magnusSubst_mem_degreeGE (θ : FreeGroup X →* FreeGroup X)
    (w : FreeGroup X) (n : ℕ) :
    (magnus ℤ X (θ w) : GradedCompletion (gradedPart ℤ X)) -
        ∑ k ∈ Finset.range n, magnusSubst θ (component (gradedPart ℤ X) k
          (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))) ∈
      degreeGE (gradedPart ℤ X) n := by
  have h1 := truncTaylor_magnusAlg ℤ X n (single w (1 : ℤ))
  rw [magnusAlg_single_one, truncTaylor, truncEval_apply] at h1
  have h2 : single w (1 : ℤ) - ∑ k ∈ Finset.range n, taylor ℤ X
      (component (gradedPart ℤ X) k (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))) ∈
      GroupAlgebra.augPow ℤ (FreeGroup X) n := by
    rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars, Submodule.restrictScalars_mem,
      ← Ideal.Quotient.eq, map_sum]
    exact h1.symm
  have h3 := magnusAlg_mem_degreeGE ℤ X (GroupAlgebra.mapDomain_mem_augPow θ h2)
  rw [map_sub, map_sub, map_sum, map_sum, mapDomainAlgHom_apply, mapDomain_single,
    magnusAlg_single_one] at h3
  exact h3

/-- When every generator goes to a conjugate of itself, the substitution of a word has a nonzero
coefficient only at the words containing it as a subword, and the coefficient `1` at itself. -/
theorem wordCoeffL_magnusSubst (h : X → FreeGroup X) (v : List X) (a : List X) :
    (¬v <+ a → wordCoeffL ℤ (FreeMonoid.ofList a)
        (magnusSubst (lift fun x => h x * of x * (h x)⁻¹)
          (basisFreeMonoid ℤ X (FreeMonoid.ofList v))) = 0) ∧
      (a = v → wordCoeffL ℤ (FreeMonoid.ofList a)
        (magnusSubst (lift fun x => h x * of x * (h x)⁻¹)
          (basisFreeMonoid ℤ X (FreeMonoid.ofList v))) = 1) := by
  classical
  induction v generalizing a with
  | nil =>
    refine ⟨fun h0 => absurd (List.nil_sublist a) h0, ?_⟩
    rintro rfl
    rw [FreeMonoid.ofList_nil, basisFreeMonoid_apply, _root_.map_one, _root_.map_one,
      wordCoeffL_one, if_pos rfl]
  | cons x v ih =>
    set θ := lift fun x => h x * of x * (h x)⁻¹ with hθ
    have hfac : magnusSubst θ (basisFreeMonoid ℤ X (FreeMonoid.ofList (x :: v))) =
        ((magnus ℤ X (θ (of x)) : GradedCompletion (gradedPart ℤ X)) - 1) *
          magnusSubst θ (basisFreeMonoid ℤ X (FreeMonoid.ofList v)) := by
      rw [FreeMonoid.ofList_cons, ← basisFreeMonoid_mul, _root_.map_mul, ← magnusSubst_ι]
      congr 2
      rw [basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
    have hterm : ∀ b : List X,
        wordCoeffL ℤ (FreeMonoid.ofList b)
            ((magnus ℤ X (θ (of x)) : GradedCompletion (gradedPart ℤ X)) - 1) =
          if b = [] then 0 else magnusSubwordCoeff b (h x * of x * (h x)⁻¹) := by
      intro b
      have hb : magnusSubwordCoeff b (θ (of x)) = magnusSubwordCoeff b (h x * of x * (h x)⁻¹) := by
        rw [hθ, lift_apply_of]
      change wordCoeffL ℤ (FreeMonoid.ofList b) _ = _
      rw [map_sub, wordCoeffL_one]
      by_cases hb0 : b = []
      · subst hb0
        rw [if_pos rfl, if_pos FreeMonoid.ofList_nil]
        exact sub_eq_zero.mpr (magnusCoeff_nil (θ (of x)))
      · have hb1 : FreeMonoid.ofList b ≠ 1 := fun h0 => hb0 (FreeMonoid.ofList.injective h0)
        rw [if_neg hb0, if_neg hb1, sub_zero, ← hb]
        rfl
    rw [hfac, wordCoeffL_mul]
    constructor
    · intro hv
      refine Finset.sum_eq_zero fun i _ => ?_
      change wordCoeffL ℤ (FreeMonoid.ofList (a.take i)) _ *
        wordCoeffL ℤ (FreeMonoid.ofList (a.drop i)) _ = 0
      by_cases hd : v <+ a.drop i
      · rw [hterm]
        split_ifs with h0
        · rw [zero_mul]
        · rw [(magnusCoeff_conj_of (h x) x h0).1, zero_mul]
          intro hx
          apply hv
          have := (List.singleton_sublist.mpr hx).append hd
          rwa [List.take_append_drop] at this
      · rw [(ih (a.drop i)).1 hd, mul_zero]
    · rintro rfl
      rw [Finset.sum_eq_single_of_mem 1 (by simp)]
      · change wordCoeffL ℤ (FreeMonoid.ofList ([x] : List X)) _ *
          wordCoeffL ℤ (FreeMonoid.ofList v) _ = 1
        rw [(ih v).2 rfl, mul_one, hterm, if_neg (List.cons_ne_nil x []),
          (magnusCoeff_conj_of (h x) x (List.cons_ne_nil x [])).2 rfl]
      · intro i hi hi1
        change wordCoeffL ℤ (FreeMonoid.ofList ((x :: v).take i)) _ *
          wordCoeffL ℤ (FreeMonoid.ofList ((x :: v).drop i)) _ = 0
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hterm, List.take_zero, if_pos rfl, zero_mul]
        · rw [(ih _).1, mul_zero]
          intro hs
          have h1 := hs.length_le
          simp only [List.length_drop, List.length_cons] at h1
          have h2 : i < v.length + 2 := by
            have := Finset.mem_range.mp hi
            change i < (x :: v).length + 1 at this
            rw [List.length_cons] at this
            omega
          omega

/-- **Substitution.** If the coefficients of `w` at the nonempty proper subwords of `u` are
divisible by `d`, then conjugating each generator does not change the coefficient at `u`
modulo `d`. -/
theorem dvd_magnusCoeff_lift_conj_sub {d : ℤ} {u : List X} (h : X → FreeGroup X)
    (w : FreeGroup X) (hw : ∀ v, v <+ u → v ≠ [] → v ≠ u → d ∣ magnusSubwordCoeff v w) :
    d ∣ magnusSubwordCoeff u (lift (fun x => h x * of x * (h x)⁻¹) w) - magnusSubwordCoeff u w := by
  classical
  set θ := lift fun x => h x * of x * (h x)⁻¹
  rcases eq_or_ne u [] with rfl | hu
  · simp [magnusCoeff_nil]
  set L := (wordCoeffL ℤ (FreeMonoid.ofList u)).comp (magnusSubst θ).toLinearMap
  set B := basisFreeMonoid ℤ X
  have hexp : magnusSubwordCoeff u (θ w) = ∑ k ∈ Finset.range (u.length + 1),
      L (component (gradedPart ℤ X) k (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))) := by
    have h1 := mem_degreeGE_iff.mp (magnus_sub_sum_magnusSubst_mem_degreeGE θ w (u.length + 1))
      (FreeMonoid.ofList u) (Nat.lt_succ_self _)
    rw [map_sub, map_sum, sub_eq_zero] at h1
    exact h1
  have hterm : ∀ k, d ∣
      L (component (gradedPart ℤ X) k (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))) -
        if k = u.length then magnusSubwordCoeff u w else 0 := by
    intro k
    set a := component (gradedPart ℤ X) k (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))
      with ha
    have hu' : (if k = u.length then magnusSubwordCoeff u w else 0) = B.repr a (FreeMonoid.ofList u) := by
      split_ifs with hk
      · subst hk
        rfl
      · exact (repr_component_eq_zero (fun h0 => hk h0.symm) _).symm
    have hsum : L a = ∑ v ∈ insert (FreeMonoid.ofList u) (B.repr a).support,
        B.repr a v * L (B v) := by
      conv_lhs => rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, map_finsuppSum]
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_insert _ _) _ (by simp)]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
    rw [hu', hsum]
    have hdiag : L (B (FreeMonoid.ofList u)) = 1 := (wordCoeffL_magnusSubst h u u).2 rfl
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_insert_self _ _), hdiag, mul_one,
      add_sub_cancel_left]
    refine Finset.dvd_sum fun v hv => ?_
    have hvne : FreeMonoid.toList v ≠ u := by
      intro h0
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr (by rw [← h0]; rfl))
    by_cases hsub : FreeMonoid.toList v <+ u
    · rcases eq_or_ne (FreeMonoid.toList v) [] with hnil | hnil
      · obtain rfl : v = 1 := FreeMonoid.toList.injective hnil
        have : L (B 1) = 0 := by
          change wordCoeffL ℤ (FreeMonoid.ofList u) (magnusSubst θ (B 1)) = 0
          rw [basisFreeMonoid_apply, _root_.map_one, _root_.map_one, wordCoeffL_one, if_neg]
          exact fun h0 => hu (FreeMonoid.ofList.injective h0)
        rw [this, mul_zero]
        exact dvd_zero d
      · refine Dvd.dvd.mul_right ?_ _
        by_cases hlen : v.length = k
        · rw [ha, ← wordCoeffL_apply_of_length hlen]
          exact hw _ hsub hnil hvne
        · rw [ha, repr_component_eq_zero hlen]
          exact dvd_zero d
    · have : L (B v) = 0 := (wordCoeffL_magnusSubst h (FreeMonoid.toList v) u).1 hsub
      rw [this, mul_zero]
      exact dvd_zero d
  rw [hexp]
  have hmain := Finset.dvd_sum fun k (_ : k ∈ Finset.range (u.length + 1)) => hterm k
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr
    (Nat.lt_succ_self _))] at hmain
  exact hmain

end FreeGroup
