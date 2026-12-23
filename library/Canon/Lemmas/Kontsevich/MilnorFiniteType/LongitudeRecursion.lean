/-
Longitude words from the meridians of the bottom face: degrees on the cube, and uniqueness.
-/
import Canon.Lemmas.GroupTheory.MagnusCompare
import Canon.Lemmas.Kontsevich.Milnor.MilnorCompareAlgebra
import Canon.Lemmas.Kontsevich.MilnorFiniteType.SeriesDegree

/-!
# The recursion for the longitudes

Let `top i` be series with constant term `1` and linear term `X_i`, `P` the value on a word `W`
of the homomorphism that sends the generator `i` to `top i`, and suppose that
`top j * P - P * B` has no term of degree less than `r + 2`, for a series `B` with constant term
`1` and linear term `X_j`.  In the degree `n + 1` this congruence gives the commutator of `X_j`
with the term of degree `n` of `P` from terms of lower degree and those of `B`; so, `X_j` having
exponent sum zero in `W`, it determines the Magnus expansion of `W` up to the degree `r`, and for
families on a cube it bounds the degrees of its coefficients.

## Main results

* `FreeGroup.wordCoeffL_sub_magnus_eq_sum`: an expansion minus the Magnus expansion.
* `FreeGroup.magnus_sub_mem_degreeGE_of_congruence`: uniqueness.
* `CubeFunction.coeff_magnus_mem_of_congruence`: the degrees of the Magnus coefficients.
-/

open GradedCompletion Filter

noncomputable section

namespace FreeAlgebra

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X]

/-- A homogeneous element of degree `d` is the combination of the words of length `d` by its
coefficients. -/
theorem eq_sum_repr_ofFn {d : ℕ} {a : FreeAlgebra R X} (ha : a ∈ gradedPart R X d) :
    a = ∑ f : Fin d → X, (basisFreeMonoid R X).repr a (FreeMonoid.ofList (List.ofFn f)) •
      basisFreeMonoid R X (FreeMonoid.ofList (List.ofFn f)) := by
  classical
  refine (basisFreeMonoid R X).repr.injective (Finsupp.ext fun w => ?_)
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hw : w.length = d
  · subst hw
    set f₀ : Fin w.length → X := fun i => (FreeMonoid.toList w).get i with hf₀
    have e : FreeMonoid.ofList (List.ofFn f₀) = w :=
      FreeMonoid.toList.injective (List.ofFn_get _)
    rw [Finset.sum_eq_single f₀ (fun f _ hf => if_neg fun e' => hf
      (List.ofFn_injective (FreeMonoid.ofList.injective (e'.trans e.symm)))) (by simp), e,
      if_pos rfl]
  · rw [repr_eq_zero_of_mem_gradedPart ha hw]
    refine (Finset.sum_eq_zero fun f _ => if_neg ?_).symm
    intro e
    apply hw
    rw [← e]
    exact List.length_ofFn

omit [Fintype X] in
/-- The coefficient on a letter of a series whose linear term is a variable. -/
theorem wordCoeffL_of_eq_of_component_one {x : X} {u : GradedCompletion (gradedPart R X)}
    (h : component (gradedPart R X) 1 u = ι R x) (y : X) [Decidable (y = x)] :
    wordCoeffL R (FreeMonoid.of y) u = if y = x then 1 else 0 := by
  classical
  have e : ι R x = basisFreeMonoid R X (FreeMonoid.of x) := by
    rw [basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [wordCoeffL_apply_of_length (FreeMonoid.length_of y), h, e, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp only [FreeMonoid.of_injective.eq_iff, eq_comm]

end FreeAlgebra

namespace FreeGroup

variable {R : Type*} [CommRing R] {X : Type*}
  {φ : FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ}
  (h0 : ∀ x, component (FreeAlgebra.gradedPart R X) 0
    (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart R X)) = 1)
  (h1 : ∀ x, component (FreeAlgebra.gradedPart R X) 1
    (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart R X)) = FreeAlgebra.ι R x)

include h0 h1

/-- On a word `v` of length `n` an expansion differs from the Magnus expansion by a combination,
with coefficients that do not depend on the element, of the Magnus coefficients on the words
shorter than `n`. -/
theorem wordCoeffL_sub_magnus_eq_sum [Fintype X] (v : FreeMonoid X) :
    ∃ a : List X → R, ∀ g,
      FreeAlgebra.wordCoeffL R v (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) -
          FreeAlgebra.wordCoeffL R v
            (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) =
        ∑ d ∈ Finset.range v.length, ∑ f : Fin d → X, a (List.ofFn f) *
          FreeAlgebra.wordCoeffL R (FreeMonoid.ofList (List.ofFn f))
            (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) := by
  classical
  set F : FreeAlgebra R X →ₗ[R] R := FreeAlgebra.wordCoeffL R v ∘ₗ
    ((expansionAlg φ).toLinearMap - (magnusAlg R X).toLinearMap) ∘ₗ (taylor R X).toLinearMap
    with hF
  refine ⟨fun u => F (FreeAlgebra.basisFreeMonoid R X (FreeMonoid.ofList u)), fun g => ?_⟩
  set M : GradedCompletion (FreeAlgebra.gradedPart R X) := ↑(magnus R X g) with hM
  set S : MonoidAlgebra R (FreeGroup X) := ∑ d ∈ Finset.range (v.length + 1),
    taylor R X (component (FreeAlgebra.gradedPart R X) d M) with hS
  -- the Taylor formula
  have hy : MonoidAlgebra.single g 1 - S ∈ GroupAlgebra.augPow R (FreeGroup X) (v.length + 1) := by
    have key := truncTaylor_magnusAlg R X (v.length + 1) (MonoidAlgebra.single g 1)
    rw [magnusAlg_single, one_smul, truncTaylor, truncEval_apply] at key
    rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars, Submodule.restrictScalars_mem,
      ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← key, hS, map_sum]
    rfl
  have hφ := mem_degreeGE.mp (expansionAlg_augPow h0 h1 hy).1 v.length v.length.lt_succ_self
  have hM' := mem_degreeGE.mp (magnusAlg_mem_degreeGE R X hy) v.length v.length.lt_succ_self
  rw [map_sub, map_sub, expansionAlg_single, one_smul, sub_eq_zero] at hφ
  rw [map_sub, map_sub, magnusAlg_single, one_smul, sub_eq_zero] at hM'
  rw [FreeAlgebra.wordCoeffL_apply_of_length rfl, FreeAlgebra.wordCoeffL_apply_of_length rfl, hM,
    hφ, hM', ← FreeAlgebra.wordCoeffL_apply_of_length rfl,
    ← FreeAlgebra.wordCoeffL_apply_of_length rfl, ← map_sub, hS, map_sum, map_sum,
    ← Finset.sum_sub_distrib, map_sum, Finset.sum_range_succ]
  have hd : FreeAlgebra.wordCoeffL R v
      (expansionAlg φ (taylor R X (component (FreeAlgebra.gradedPart R X) v.length M)) -
        magnusAlg R X (taylor R X (component (FreeAlgebra.gradedPart R X) v.length M))) = 0 := by
    rw [FreeAlgebra.wordCoeffL_apply_of_length rfl, map_sub,
      (expansionAlg_augPow h0 h1 (taylor_mem_augPow R X (component_mem v.length M))).2, sub_self,
      map_zero, Finsupp.zero_apply]
  rw [hd, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  change F (component (FreeAlgebra.gradedPart R X) d M) = _
  conv_lhs => rw [FreeAlgebra.eq_sum_repr_ofFn (component_mem d M)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm,
    FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList (List.ofFn f)) List.length_ofFn]

/-- **Uniqueness.**  Two words in which the generator `j` has exponent sum zero, whose values `P`,
`P'` satisfy the congruences `φ j * P ≡ P * B` and `φ j * P' ≡ P' * B'` below the degree `r + 2`
for series `B`, `B'` that agree below that degree, have the same Magnus coefficients up to the
degree `r`. -/
theorem magnus_sub_mem_degreeGE_of_congruence [DecidableEq X] {j : X} {r : ℕ}
    {g g' : FreeGroup X}
    (hg : lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) g = 1)
    (hg' : lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) g' = 1)
    {B B' : GradedCompletion (FreeAlgebra.gradedPart R X)}
    (hB0 : component (FreeAlgebra.gradedPart R X) 0 B = 1)
    (hB1 : component (FreeAlgebra.gradedPart R X) 1 B = FreeAlgebra.ι R j)
    (hBB : B - B' ∈ degreeGE (FreeAlgebra.gradedPart R X) (r + 2))
    (h : (φ (of j) : GradedCompletion (FreeAlgebra.gradedPart R X)) * φ g - φ g * B ∈
      degreeGE (FreeAlgebra.gradedPart R X) (r + 2))
    (h' : (φ (of j) : GradedCompletion (FreeAlgebra.gradedPart R X)) * φ g' - φ g' * B' ∈
      degreeGE (FreeAlgebra.gradedPart R X) (r + 2)) :
    (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - magnus R X g' ∈
      degreeGE (FreeAlgebra.gradedPart R X) (r + 1) := by
  have hm : ∀ n, n ≤ r + 1 →
      (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - magnus R X g' ∈
        degreeGE (FreeAlgebra.gradedPart R X) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hmn := ih (by omega)
      refine mem_degreeGE_succ hmn ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rw [map_sub, component_zero_eq_one (fun x => by rw [component_magnus_of, if_pos rfl]) g,
          component_zero_eq_one (fun x => by rw [component_magnus_of, if_pos rfl]) g', sub_self]
      obtain ⟨hd, hdn⟩ := component_sub_eq_magnus h0 h1 hmn
      rw [← hdn]
      set E := (φ (of j) : GradedCompletion (FreeAlgebra.gradedPart R X)) with hE
      set P := (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) with hP
      set P' := (φ g' : GradedCompletion (FreeAlgebra.gradedPart R X)) with hP'
      have hone : ∀ x : GradedCompletion (FreeAlgebra.gradedPart R X),
          component (FreeAlgebra.gradedPart R X) 0 x = 1 →
          x - 1 ∈ degreeGE (FreeAlgebra.gradedPart R X) 1 := fun x hx =>
        sub_one_mem_degreeGE_of_component hx fun d h0 h1 => absurd h1 (by omega)
      have e : (E * P - P * B) - (E * P' - P' * B') =
          (E - 1) * (P - P') - (P - P') * (B - 1) - P' * (B - B') := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      have key := mem_degreeGE.mp (sub_mem h h') (n + 1) (by omega)
      rw [e, map_sub, map_sub] at key
      have k1 := component_add_mul_of_mem_degreeGE (hone E (h0 j)) hd
      rw [add_comm 1 n] at k1
      have k2 := component_add_mul_of_mem_degreeGE hd (hone B hB0)
      have hP0 : P' ∈ degreeGE (FreeAlgebra.gradedPart R X) 0 := by simp
      have k3 := mem_degreeGE.mp (mul_mem_degreeGE hP0 hBB) (n + 1) (by omega)
      have h11 : ∀ x : GradedCompletion (FreeAlgebra.gradedPart R X),
          component (FreeAlgebra.gradedPart R X) 1 (x - 1) =
            component (FreeAlgebra.gradedPart R X) 1 x := fun x => by
        rw [map_sub, component_one, if_neg one_ne_zero, sub_zero]
      rw [k1, k2, k3, h11, h11, h1 j, hB1, sub_zero, sub_eq_zero] at key
      refine FreeAlgebra.eq_zero_of_ι_mul_eq_of_repr_pow (component_mem n _) key ?_
      rw [hdn, map_sub, map_sub, Finsupp.sub_apply,
        ← FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList (List.replicate n j))
          List.length_replicate,
        ← FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList (List.replicate n j))
          List.length_replicate,
        wordCoeff_magnus_pow_eq_zero hg hn1, wordCoeff_magnus_pow_eq_zero hg' hn1, sub_zero]
  exact hm (r + 1) le_rfl

end FreeGroup

namespace CubeFunction

open FreeAlgebra

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} {Z : Type*}
  {l : Filter Z} {φ : FreeGroup X →* (GradedCompletion (gradedPart R X))ˣ}
  (h0 : ∀ x, component (gradedPart R X) 0
    (φ (FreeGroup.of x) : GradedCompletion (gradedPart R X)) = 1)
  (h1 : ∀ x, component (gradedPart R X) 1
    (φ (FreeGroup.of x) : GradedCompletion (gradedPart R X)) = ι R x)
  {W : Z → (Fin k → Bool) → FreeGroup X}

include h0 h1

omit [DecidableEq X] in
/-- If the Magnus coefficients of a family of elements on the words shorter than a word `v` have
degree at most their length, the coefficient on `v` of an expansion differs from the Magnus
coefficient by a family of degree at most one less than the length of `v`. -/
theorem coeff_sub_coeff_magnus_mem {v : FreeMonoid X}
    (h : ∀ u : FreeMonoid X, u.length < v.length →
      coeff u (fun z ε => (FreeGroup.magnus R X (W z ε) : GradedCompletion (gradedPart R X))) ∈
        evDegreeLE l k R u.length) :
    coeff v (fun z ε => (φ (W z ε) : GradedCompletion (gradedPart R X))) -
        coeff v (fun z ε => (FreeGroup.magnus R X (W z ε) : GradedCompletion (gradedPart R X))) ∈
      evDegreeLE l k R (v.length - 1) := by
  obtain ⟨a, ha⟩ := FreeGroup.wordCoeffL_sub_magnus_eq_sum h0 h1 v
  have e : coeff v (fun z ε => (φ (W z ε) : GradedCompletion (gradedPart R X))) -
      coeff v (fun z ε => (FreeGroup.magnus R X (W z ε) : GradedCompletion (gradedPart R X))) =
      ∑ d ∈ Finset.range v.length, ∑ f : Fin d → X, a (List.ofFn f) •
        coeff (FreeMonoid.ofList (List.ofFn f))
          (fun z ε => (FreeGroup.magnus R X (W z ε) : GradedCompletion (gradedPart R X))) := by
    funext z ε
    simp only [Pi.sub_apply, coeff, ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine Submodule.sum_mem _ fun d hd => Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ ?_
  have hlen : (FreeMonoid.ofList (List.ofFn f)).length = d := List.length_ofFn
  have hdv := Finset.mem_range.mp hd
  exact evDegreeLE_mono (by omega) (h _ (by omega))

/-- **The degrees of the longitude.**  For a family of words `W` in which the generator `j` has
exponent sum zero and series `B` with constant term `1` and linear term `X_j` such that
`φ j * φ W ≡ φ W * B` below the degree `r + 2`, if the coefficients of `B` on the words of length
`e`, `1 ≤ e ≤ r + 1`, have degree at most `e - 1`, then the Magnus coefficients of `W` on the
words of length `e ≤ r` have degree at most `e`. -/
theorem coeff_magnus_mem_of_congruence {j : X} {r : ℕ}
    {B : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X)}
    (hW : ∀ z ε, FreeGroup.lift
      (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) (W z ε) = 1)
    (hB : ∀ᶠ z in l, ∀ ε, component (gradedPart R X) 0 (B z ε) = 1 ∧
      component (gradedPart R X) 1 (B z ε) = ι R j ∧
      (φ (FreeGroup.of j) : GradedCompletion (gradedPart R X)) * φ (W z ε) - φ (W z ε) * B z ε ∈
        degreeGE (gradedPart R X) (r + 2))
    (hBdeg : ∀ u : FreeMonoid X, 1 ≤ u.length → u.length ≤ r + 1 →
      coeff u B ∈ evDegreeLE l k R (u.length - 1))
    (v : FreeMonoid X) (hv : v.length ≤ r) :
    coeff v (fun z ε => (FreeGroup.magnus R X (W z ε) : GradedCompletion (gradedPart R X))) ∈
      evDegreeLE l k R v.length := by
  classical
  set M : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X) :=
    fun z ε => (FreeGroup.magnus R X (W z ε) : GradedCompletion (gradedPart R X)) with hM
  set P : Z → (Fin k → Bool) → GradedCompletion (gradedPart R X) :=
    fun z ε => (φ (W z ε) : GradedCompletion (gradedPart R X)) with hP
  set t : GradedCompletion (gradedPart R X) := ↑(φ (FreeGroup.of j)) with ht
  have hP1 : ∀ z ε, wordCoeffL R 1 (P z ε) = 1 := fun z ε => by
    rw [wordCoeffL_apply_of_length FreeMonoid.length_one, hP,
      FreeGroup.component_zero_eq_one h0 (W z ε)]
    exact repr_one_nil R
  have hM1 : ∀ z ε, wordCoeffL R 1 (M z ε) = 1 := fun z ε => by
    rw [wordCoeffL_apply_of_length FreeMonoid.length_one, hM, FreeGroup.component_zero_eq_one
      (fun x => by rw [FreeGroup.component_magnus_of, if_pos rfl]) (W z ε)]
    exact repr_one_nil R
  have ht1 : wordCoeffL R 1 t = 1 := by
    rw [wordCoeffL_apply_of_length FreeMonoid.length_one, ht, h0]
    exact repr_one_nil R
  suffices key : ∀ n, n ≤ r → ∀ v : FreeMonoid X, v.length = n →
      coeff v M ∈ evDegreeLE l k R n ∧ coeff v P ∈ evDegreeLE l k R n from
    (key v.length hv v rfl).1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn v hvn
    have hlow : ∀ u : FreeMonoid X, u.length < n → coeff u M ∈ evDegreeLE l k R u.length :=
      fun u hu => (ih u.length hu (by omega) u rfl).1
    have hdiff : coeff v P - coeff v M ∈ evDegreeLE l k R n :=
      evDegreeLE_mono (by omega) (coeff_sub_coeff_magnus_mem h0 h1 fun u hu => hlow u (hvn ▸ hu))
    suffices hor : coeff v M ∈ evDegreeLE l k R n ∨ coeff v P ∈ evDegreeLE l k R n by
      rcases hor with h | h
      · exact ⟨h, by simpa using add_mem hdiff h⟩
      · exact ⟨by simpa using sub_mem h hdiff, h⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · obtain rfl := FreeMonoid.length_eq_zero.mp hvn
      refine Or.inl (evDegreeLE_congr (Eventually.of_forall fun z => funext fun ε => ?_)
        (evDegreeLE_of_mem (const_mem_degreeLE (1 : R) 0)))
      exact (hM1 z ε).symm
    by_cases hall : ∀ x ∈ FreeMonoid.toList v, x = j
    · refine Or.inl (evDegreeLE_congr (Eventually.of_forall fun z => funext fun ε => ?_)
        (zero_mem (evDegreeLE l k R n)))
      have e : v = FreeMonoid.ofList (List.replicate n j) :=
        FreeMonoid.toList.injective (List.eq_replicate_iff.mpr ⟨hvn, hall⟩)
      rw [e]
      exact (FreeGroup.wordCoeff_magnus_pow_eq_zero (hW z ε) hn0).symm
    refine Or.inr ?_
    -- the commutator of the variable with the terms of degree `n`
    have comm : ∀ (x y : X) (s : List X), s.length + 1 = n →
        (fun z ε => (if x = j then 1 else 0) *
              coeff (FreeMonoid.ofList (s ++ [y])) P z ε -
            coeff (FreeMonoid.ofList (x :: s)) P z ε * (if y = j then 1 else 0)) ∈
          evDegreeLE l k R n := by
      intro x y s hs
      set u := FreeMonoid.ofList (x :: (s ++ [y])) with hu
      have hul : u.length = n + 1 := by
        change (x :: (s ++ [y])).length = n + 1
        simp; omega
      set tail : Z → (Fin k → Bool) → R := fun z ε => ∑ i ∈ Finset.Ico 2 (n + 1),
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList u).take i)) t *
          wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList u).drop i)) (P z ε) with htail
      set init : Z → (Fin k → Bool) → R := fun z ε => ∑ i ∈ Finset.Ico 1 n,
        wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList u).take i)) (P z ε) *
          wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList u).drop i)) (B z ε) with hinit
      have htailmem : tail ∈ evDegreeLE l k R n := by
        have e : tail = ∑ i ∈ Finset.Ico 2 (n + 1),
            wordCoeffL R (FreeMonoid.ofList ((FreeMonoid.toList u).take i)) t •
              coeff (FreeMonoid.ofList ((FreeMonoid.toList u).drop i)) P := by
          funext z ε
          simp [htail, coeff, Finset.sum_apply]
        rw [e]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        have hl := length_ofList_drop u i
        exact evDegreeLE_mono (by omega)
          (ih _ (by omega) (by omega) _ rfl).2
      have hinitmem : init ∈ evDegreeLE l k R n := by
        have e : init = ∑ i ∈ Finset.Ico 1 n,
            coeff (FreeMonoid.ofList ((FreeMonoid.toList u).take i)) P *
              coeff (FreeMonoid.ofList ((FreeMonoid.toList u).drop i)) B := by
          funext z ε
          simp [hinit, coeff, Finset.sum_apply]
        rw [e]
        refine Submodule.sum_mem _ fun i hi => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        have hl := length_ofList_drop u i
        have hl' := length_ofList_take (w := u) (i := i) (by omega)
        exact evDegreeLE_mono (by omega) (mul_mem_evDegreeLE
          (ih i (by omega) (by omega) _ hl').2 (hBdeg _ (by omega) (by omega)))
      have htop : (fun (_ : Z) (_ : Fin k → Bool) => wordCoeffL R u t) ∈ evDegreeLE l k R n :=
        evDegreeLE_of_mem (const_mem_degreeLE _ _)
      have hBu : coeff u B ∈ evDegreeLE l k R n :=
        evDegreeLE_mono (by omega) (hBdeg u (by omega) (by omega))
      refine evDegreeLE_congr ?_ (add_mem (sub_mem hBu htop) (sub_mem hinitmem htailmem))
      filter_upwards [hB] with z hz
      funext ε
      obtain ⟨hb0, hb1, hb⟩ := hz ε
      have hne : u ≠ 1 := fun e => by
        rw [e, FreeMonoid.length_one] at hul
        omega
      have hBone : wordCoeffL R 1 (B z ε) = 1 := by
        rw [wordCoeffL_apply_of_length FreeMonoid.length_one, hb0]
        exact repr_one_nil R
      have key : wordCoeffL R u (t * P z ε) = wordCoeffL R u (P z ε * B z ε) := by
        rw [← sub_eq_zero, ← map_sub, wordCoeffL_apply_of_length hul,
          mem_degreeGE.mp hb (n + 1) (by omega), map_zero, Finsupp.zero_apply]
      rw [wordCoeffL_mul_eq hne ht1 (hP1 z ε), wordCoeffL_mul_eq hne (hP1 z ε) hBone, hul,
        Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
        at key
      have e1 : FreeMonoid.ofList ((FreeMonoid.toList u).take 1) = FreeMonoid.of x := rfl
      have e2 : FreeMonoid.ofList ((FreeMonoid.toList u).drop 1) =
          FreeMonoid.ofList (s ++ [y]) := rfl
      have e3 : FreeMonoid.ofList ((FreeMonoid.toList u).take n) = FreeMonoid.ofList (x :: s) := by
        change FreeMonoid.ofList ((x :: (s ++ [y])).take n) = _
        rw [← List.cons_append, List.take_left' (by simpa using hs)]
      have e4 : FreeMonoid.ofList ((FreeMonoid.toList u).drop n) = FreeMonoid.of y := by
        change FreeMonoid.ofList ((x :: (s ++ [y])).drop n) = _
        rw [← List.cons_append, List.drop_left' (by simpa using hs)]
        rfl
      rw [e1, e2, e3, e4, wordCoeffL_of_eq_of_component_one (h1 j) x,
        wordCoeffL_of_eq_of_component_one hb1 y] at key
      simp only [Pi.add_apply, Pi.sub_apply, htail, hinit, coeff]
      linear_combination -key
    -- a word with a letter other than `j`
    have rot : ∀ s s' : List X, (∃ x ∈ s, x ≠ j) → s.length + s'.length = n →
        coeff (FreeMonoid.ofList (s ++ s')) P ∈ evDegreeLE l k R n := by
      intro s
      induction s with
      | nil => exact fun _ h => absurd h (by simp)
      | cons x s ihs =>
        intro s' hex hlen
        have hlen' : (s ++ s').length + 1 = n := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hc := comm x j (s ++ s') hlen'
        by_cases hx : x = j
        · have hex' : ∃ y ∈ s, y ≠ j := by
            obtain ⟨y, hy, hyj⟩ := hex
            rcases List.mem_cons.mp hy with rfl | hy
            · exact absurd hx hyj
            · exact ⟨y, hy, hyj⟩
          have hnext := ihs (s' ++ [j]) hex' (by
            simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
            omega)
          refine evDegreeLE_congr (Eventually.of_forall fun z => funext fun ε => ?_)
            (sub_mem hnext hc)
          simp [coeff, hx, List.append_assoc]
        · refine evDegreeLE_congr (Eventually.of_forall fun z => funext fun ε => ?_) (neg_mem hc)
          simp [coeff, hx]
    push Not at hall
    simpa using rot (FreeMonoid.toList v) [] hall (by rw [List.length_nil, add_zero]; exact hvn)

end CubeFunction

end
