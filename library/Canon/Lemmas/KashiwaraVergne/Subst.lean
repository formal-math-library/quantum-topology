import Canon.Lemmas.KashiwaraVergne.Cosimplicial
import Canon.Lemmas.KashiwaraVergne.Associator

/-!
# Substitution of noncommutative formal series

Lemmas on `KV.Ass.subst`, the substitution of series for the variables of a noncommutative
formal series, used in the proof of the existence of solutions of the Kashiwara–Vergne problem.

## Main results

* `KV.Ass.subst_subst`, `KV.Ass.subst_gen_self`, `KV.IsFilteredAlgHom.map_subst`:
  substitution is functorial and commutes with filtered algebra maps.
* `KV.Ass.subst_mem_lie`, `KV.tanExp_mem_lie`: substitution of Lie series and tangential
  automorphisms of tuples of Lie series preserve Lie series.
* `KV.Ass.subst_sub_subst_mem_degreeGE`: substituting series that agree up to degree `m`
  gives series that agree up to a degree that grows with `m`.
* `KV.Ass.coeff_subst_strandSum`: the coefficients of a series after the variables are
  replaced by sums of new variables.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X Y Z : Type*}

/-! ### Functoriality -/

/-- The identity map of series is a filtered algebra map. -/
theorem Ass.isFilteredAlgHom_id : IsFilteredAlgHom (LinearMap.id : Ass K X →ₗ[K] Ass K X) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ hf => hf⟩

/-- Substituting twice is substituting the substituted series. -/
theorem Ass.subst_subst (b : X → Ass K Y) (c : Y → Ass K Z) (hb : ∀ x, coeff [] (b x) = 0)
    (f : Ass K X) : subst c (subst b f) = subst (fun x => subst c (b x)) f := by
  have h : subst c ∘ₗ subst b = subst fun x => subst c (b x) := by
    refine IsFilteredAlgHom.ext_gen ((isFilteredAlgHom_subst c).comp (isFilteredAlgHom_subst b))
      (isFilteredAlgHom_subst _) fun x => ?_
    rw [LinearMap.comp_apply, subst_gen_of_coeff_nil (hb x)]
    exact (subst_gen_of_coeff_nil (b := fun x => subst c (b x))
      ((isFilteredAlgHom_subst c).coeff_nil (hb x))).symm
  exact LinearMap.congr_fun h f

/-- Substituting the variables for themselves changes nothing. -/
theorem Ass.subst_gen_self (f : Ass K X) : subst (gen : X → Ass K X) f = f := by
  have h : subst (gen : X → Ass K X) = LinearMap.id := by
    refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_subst _) isFilteredAlgHom_id fun x => ?_
    rw [subst_gen_of_coeff_nil (mem_degreeGE_one_iff.mp (gen_mem_degreeGE_one x)),
      LinearMap.id_apply]
  exact LinearMap.congr_fun h f

/-- A filtered algebra map commutes with substitution: the image of a substituted series is
the series with the images substituted. -/
theorem IsFilteredAlgHom.map_subst {T : Ass K Y →ₗ[K] Ass K Z} (hT : IsFilteredAlgHom T)
    (b : X → Ass K Y) (hb : ∀ x, coeff [] (b x) = 0) (f : Ass K X) :
    T (subst b f) = subst (fun x => T (b x)) f := by
  have h : T ∘ₗ subst b = subst fun x => T (b x) := by
    refine IsFilteredAlgHom.ext_gen (hT.comp (isFilteredAlgHom_subst b))
      (isFilteredAlgHom_subst _) fun x => ?_
    rw [LinearMap.comp_apply, subst_gen_of_coeff_nil (hb x)]
    exact (subst_gen_of_coeff_nil (b := fun x => T (b x)) (hT.coeff_nil (hb x))).symm
  exact LinearMap.congr_fun h f

/-! ### Lie series -/

/-- An algebra map from polynomials to series that sends every letter to a Lie series sends Lie
polynomials to Lie series. -/
theorem lift_mem_lie {c : X → Ass K Y} (hc : ∀ x, c x ∈ lie K Y) {p : FreeAlgebra K X}
    (hp : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K))) :
    FreeAlgebra.lift K c p ∈ lie K Y := by
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨y, rfl⟩ := hp
    rw [FreeAlgebra.lift_ι_apply]
    exact hc y
  | zero => rw [map_zero]; exact (lie K Y).zero_mem
  | add p q _ _ hp hq => rw [map_add]; exact (lie K Y).add_mem hp hq
  | smul r p _ hp => rw [map_smul]; exact (lie K Y).smul_mem r hp
  | lie p q _ _ hp hq =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul]
    exact mul_sub_mul_mem_lie hp hq

/-- Substituting Lie series for the variables of a Lie series gives a Lie series. -/
theorem Ass.subst_mem_lie {b : X → Ass K Y} (hb : ∀ x, b x ∈ lie K Y) {f : Ass K X}
    (hf : f ∈ lie K X) : subst b f ∈ lie K Y := by
  have h : subst b f = Ass.sum fun j =>
      FreeAlgebra.lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x)))
        (component (gradedPart K X) j f) := rfl
  rw [h]
  refine sum_mem_lie fun j => lift_mem_lie (fun x => ?_) (mem_lie_iff.mp hf j)
  rw [coeff_nil_of_mem_lie (hb x), map_zero, sub_zero]
  exact hb x

/-- The tangential automorphism of a tuple of Lie series sends Lie series to Lie series. -/
theorem tanExp_mem_lie [CharZero K] {n : ℕ} {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) {f : Ass K (Fin n)} (hf : f ∈ lie K (Fin n)) :
    tanExp a f ∈ lie K (Fin n) := by
  have h : tanExp a f = Ass.sum fun k => (k.factorial : K)⁻¹ • (tupleDer a ^ k) f := rfl
  rw [h]
  refine sum_mem_lie fun k => (lie K (Fin n)).smul_mem _ ?_
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact tupleDer_mem_lie ha ih

/-! ### Substitution of series that agree up to a degree -/

/-- Two algebra maps from polynomials to series whose values on the letters have no constant
term and agree up to degree `m` agree up to degree `w.length - 1 + m` on a word `w`. -/
theorem lift_basis_sub_lift_basis_mem_degreeGE {c c' : X → Ass K Y}
    (hc : ∀ x, c x ∈ degreeGE (gradedPart K Y) 1)
    (hc' : ∀ x, c' x ∈ degreeGE (gradedPart K Y) 1) {m : ℕ}
    (h : ∀ x, c x - c' x ∈ degreeGE (gradedPart K Y) m) (w : FreeMonoid X) :
    FreeAlgebra.lift K c (basisFreeMonoid K X w) -
        FreeAlgebra.lift K c' (basisFreeMonoid K X w) ∈
      degreeGE (gradedPart K Y) (w.length - 1 + m) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    have e : basisFreeMonoid K X (1 : FreeMonoid X) = 1 := by
      rw [basisFreeMonoid_apply, map_one]
    rw [e, map_one, map_one, sub_self]
    exact Submodule.zero_mem _
  | of_mul x w ih =>
    rw [← basisFreeMonoid_mul, map_mul, map_mul, FreeMonoid.length_mul, FreeMonoid.length_of,
      basisFreeMonoid_apply K X (FreeMonoid.of x), FreeMonoid.lift_eval_of,
      FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    have e : c x * FreeAlgebra.lift K c (basisFreeMonoid K X w) -
        c' x * FreeAlgebra.lift K c' (basisFreeMonoid K X w) =
        c x * (FreeAlgebra.lift K c (basisFreeMonoid K X w) -
          FreeAlgebra.lift K c' (basisFreeMonoid K X w)) +
        (c x - c' x) * FreeAlgebra.lift K c' (basisFreeMonoid K X w) := by
      rw [mul_sub, sub_mul]
      abel
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · exact Ass.degreeGE_antitone (by omega) (Ass.mul_mem_degreeGE (hc x) ih)
    · exact Ass.degreeGE_antitone (by omega)
        (Ass.mul_mem_degreeGE (h x) (lift_basis_mem_degreeGE hc' w))

/-- Two algebra maps from polynomials to series whose values on the letters have no constant
term and agree up to degree `m` agree up to degree `d + m` on the polynomials that are
homogeneous of degree `d + 1`. -/
theorem lift_sub_lift_mem_degreeGE {c c' : X → Ass K Y}
    (hc : ∀ x, c x ∈ degreeGE (gradedPart K Y) 1)
    (hc' : ∀ x, c' x ∈ degreeGE (gradedPart K Y) 1) {m : ℕ}
    (h : ∀ x, c x - c' x ∈ degreeGE (gradedPart K Y) m) {d : ℕ} {a : FreeAlgebra K X}
    (ha : a ∈ gradedPart K X (d + 1)) :
    FreeAlgebra.lift K c a - FreeAlgebra.lift K c' a ∈ degreeGE (gradedPart K Y) (d + m) := by
  rw [gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    have hw : w.length = d + 1 := hw
    have h1 := lift_basis_sub_lift_basis_mem_degreeGE hc hc' h w
    rwa [hw, Nat.add_sub_cancel] at h1
  | zero => simp
  | add a b _ _ iha ihb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ iha ihb
  | smul r a _ iha =>
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r iha

/-- Substituting series that agree up to degree `m` in a series that starts in degree `d + 1`
gives series that agree up to degree `d + m`. -/
theorem Ass.subst_sub_subst_mem_degreeGE {b b' : X → Ass K Y} (hb : ∀ x, coeff [] (b x) = 0)
    (hb' : ∀ x, coeff [] (b' x) = 0) {m : ℕ}
    (h : ∀ x, b x - b' x ∈ degreeGE (gradedPart K Y) m) {f : Ass K X} {d : ℕ}
    (hf : f ∈ degreeGE (gradedPart K X) (d + 1)) :
    subst b f - subst b' f ∈ degreeGE (gradedPart K Y) (d + m) := by
  have e : subst b f - subst b' f = Ass.sum fun j =>
      FreeAlgebra.lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x)))
          (component (gradedPart K X) j f) -
        FreeAlgebra.lift K (fun x => b' x - algebraMap K (Ass K Y) (coeff [] (b' x)))
          (component (gradedPart K X) j f) := by
    rw [← Pi.sub_def, map_sub]
    rfl
  rw [e, mem_degreeGE_iff]
  intro i hi
  rw [component_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases Nat.lt_or_ge j (d + 1) with hj | hj
  · rw [mem_degreeGE_iff.mp hf j hj, map_zero, map_zero, sub_zero, map_zero]
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
      (Nat.zero_lt_succ d) hj))
    have h1 := lift_sub_lift_mem_degreeGE (c := fun x => b x - algebraMap K (Ass K Y)
      (coeff [] (b x))) (c' := fun x => b' x - algebraMap K (Ass K Y) (coeff [] (b' x)))
      (fun x => sub_algebraMap_coeff_nil_mem (b x)) (fun x => sub_algebraMap_coeff_nil_mem (b' x))
      (m := m) (fun x => by simpa [hb x, hb' x] using h x) (component_mem (j' + 1) f)
    exact mem_degreeGE_iff.mp (Ass.degreeGE_antitone (by omega) h1) i hi

/-! ### Sums of new variables -/

/-- A partial map sends a list, member by member, to the list of the values `some` of a second
list exactly when it is defined on all members of the first list and its values there form
the second list. -/
theorem _root_.List.map_eq_map_some_iff {α β : Type*} (s : α → Option β) (v : List α)
    (u : List β) :
    v.map s = u.map some ↔ (∀ i ∈ v, (s i).isSome) ∧ v.filterMap s = u := by
  induction v generalizing u with
  | nil => cases u <;> simp
  | cons j v ih =>
    cases hj : s j with
    | none => cases u <;> simp [hj]
    | some y =>
      cases u with
      | nil => simp [hj]
      | cons x u =>
        rw [List.map_cons, List.map_cons, List.cons.injEq, ih, hj, Option.some.injEq,
          List.filterMap_cons_some hj, List.cons.injEq]
        simp only [List.mem_cons, forall_eq_or_imp, hj, Option.isSome_some, true_and]
        tauto

/-- Substitution sends a word to the product of the series substituted for its letters. -/
theorem Ass.subst_prod_map_gen {b : X → Ass K Y} (hb : ∀ x, coeff [] (b x) = 0) (u : List X) :
    subst b ((u.map gen).prod) = (u.map b).prod := by
  induction u with
  | nil => rw [List.map_nil, List.prod_nil, subst_one, List.map_nil, List.prod_nil]
  | cons x u ih =>
    rw [List.map_cons, List.prod_cons, subst_mul, ih, subst_gen_of_coeff_nil (hb x),
      List.map_cons, List.prod_cons]

/-- The coefficients of the product, along a word `u`, of the sums of new variables: the words
that occur are those sent to `u` letter by letter, each with coefficient one. -/
theorem Ass.coeff_prod_map_strandSum {m n : ℕ} (s : Fin n → Option (Fin m)) (u : List (Fin m))
    (v : List (Fin n)) :
    coeff v ((u.map (strandSum K s)).prod) = if v.map s = u.map some then 1 else 0 := by
  induction u generalizing v with
  | nil =>
    rw [List.map_nil, List.prod_nil, coeff_one, List.map_nil]
    simp only [List.map_eq_nil_iff]
  | cons x u ih =>
    rw [List.map_cons, List.prod_cons, strandSum, Finset.sum_mul, map_sum]
    simp only [coeff_gen_mul]
    cases v with
    | nil => simp
    | cons j v =>
      simp only [List.head?_cons, List.tail_cons, List.map_cons, List.cons.injEq,
        Option.some.injEq]
      rw [ih, Finset.sum_ite_eq]
      by_cases hj : s j = some x
      · simp [hj]
      · simp [hj]

/-- The coefficients of a series after the substitution that replaces the variable `x_l` by the
sum of the variables `x_i` with `s i = l`. -/
theorem Ass.coeff_subst_strandSum {m n : ℕ} (s : Fin n → Option (Fin m)) (f : Ass K (Fin m))
    (v : List (Fin n)) :
    coeff v (subst (strandSum K s) f) =
      if ∀ i ∈ v, (s i).isSome then coeff (v.filterMap s) f else 0 := by
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f (v.length + 1)
  have h1 : coeff v (subst (strandSum K s) f) =
      coeff v (subst (strandSum K s) (FreeAlgebra.lift K gen a)) := by
    refine Ass.coeff_eq_of_sub_mem_degreeGE (N := v.length + 1) ?_ (Nat.lt_succ_self _)
    rw [← map_sub]
    exact subst_mem_degreeGE _ ha
  have h2 : coeff (v.filterMap s) f = coeff (v.filterMap s) (FreeAlgebra.lift K gen a) :=
    Ass.coeff_eq_of_sub_mem_degreeGE ha (Nat.lt_succ_of_le (List.length_filterMap_le s v))
  rw [h1, h2]
  have key : ∀ w : FreeMonoid (Fin m),
      coeff v (subst (strandSum K s) (FreeAlgebra.lift K gen (basisFreeMonoid K (Fin m) w))) =
        if ∀ i ∈ v, (s i).isSome then
          coeff (v.filterMap s) (FreeAlgebra.lift K gen (basisFreeMonoid K (Fin m) w)) else 0 := by
    intro w
    rw [lift_basisFreeMonoid, subst_prod_map_gen (coeff_nil_strandSum s),
      coeff_prod_map_strandSum, coeff_prod_map_gen]
    simp only [List.map_eq_map_some_iff]
    by_cases hv : ∀ i ∈ v, (s i).isSome
    · rw [if_pos hv]
      exact if_congr (and_iff_right hv) rfl rfl
    · rw [if_neg hv, if_neg fun h => hv h.1]
  by_cases hv : ∀ i ∈ v, (s i).isSome
  · rw [if_pos hv]
    have e : (coeff v ∘ₗ subst (strandSum K s)) ∘ₗ
        (FreeAlgebra.lift K (gen : Fin m → Ass K (Fin m))).toLinearMap =
        coeff (v.filterMap s) ∘ₗ
          (FreeAlgebra.lift K (gen : Fin m → Ass K (Fin m))).toLinearMap :=
      (basisFreeMonoid K (Fin m)).ext fun w => by
        simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, if_pos hv] using key w
    exact LinearMap.congr_fun e a
  · rw [if_neg hv]
    have e : (coeff v ∘ₗ subst (strandSum K s)) ∘ₗ
        (FreeAlgebra.lift K (gen : Fin m → Ass K (Fin m))).toLinearMap = 0 :=
      (basisFreeMonoid K (Fin m)).ext fun w => by
        simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, if_neg hv,
          LinearMap.zero_apply] using key w
    exact LinearMap.congr_fun e a

end KV
