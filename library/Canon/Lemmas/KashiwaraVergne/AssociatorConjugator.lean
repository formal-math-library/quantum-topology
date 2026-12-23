import Canon.Lemmas.KashiwaraVergne.SolutionOfAssociator
import Canon.Lemmas.KashiwaraVergne.TanConj

/-!
# The conjugating series of the Kashiwara–Vergne solution of an associator

Let `Φ` be a Drinfeld associator with coefficients in a field of characteristic zero and
`F = exp u` the tangential automorphism with `Φ_F = Φ^{1,2,3}` and `u = r / 2 + ⋯` that the
theorem of Alekseev and Torossian provides (`KV.exists_pentagonSolution_eq`). Alekseev, Enriquez
and Torossian computed `F` in terms of `Φ`. This file proves their formula in the form

* `KV.exists_solution_conj_of_isDrinfeldAssociator`: the automorphism `e^{t/2} F⁻¹`, `t = (y, x)`,
  sends `x` to `g₁ x g₁⁻¹` and `y` to `g₂ y g₂⁻¹` for `g₁ = Φ(-(x + y), x)` and
  `g₂ = e^{-(x + y)/2} Φ(-(x + y), y)`.

A tangential automorphism `exp a` sends `x_k` to `G⁻¹ x_k G` for the conjugating series
`G = exp L (1)`, `L f = a f + a_k f` (`KV.conjExp`, `KV.conjOp`). A series that conjugates a given
series into `x_k` is unique up to a left factor that commutes with `x_k`, and such a factor
disappears when `x_k` is set to zero (`KV.Ass.IsFilteredAlgHom.apply_eq_of_conj`). The formula
is obtained by comparing the conjugating series of the two sides of the twist equation
`F^{2,3} F^{1,23} = F^{1,2} F^{12,3} Φ^{1,2,3}` at the third strand for `z = 0`
(`KV.conjExp_one_eq_tanExp_subst`) and at the first strand for `x = 0`
(`KV.exp_ch_eq_mul_conjExp`). The ingredients are:

* the operators `L` of the tuples form a representation of the Lie algebra of tuples
  (`KV.conjOp_tbr`), so the operator of the value of a Lie series at tuples is the value of
  the series at the operators (`KV.conjOp_lieEval`);
* for `ψ = (log Φ)(t^{1,2}, t^{2,3})`, whose exponential is `Φ^{1,2,3}`, the operators of
  `t^{1,2}` and `t^{2,3}` become left multiplications, up to commuting right multiplications,
  when a variable is killed; hence the conjugating series of `ψ` become `Φ(-(x + y), y)` and
  `Φ(x, -(x + y))` (`KV.apply_conjExp_assoc_two`, `KV.apply_conjExp_assoc_zero`);
* a Lie series without linear term dies when commuting series are substituted
  (`KV.subst_eq_zero_of_commute`), which gives the cofaces of `F` after a variable is killed.
-/

open GradedCompletion (degreeGE component)
open FreeAlgebra (gradedPart)

namespace KV

open Ass

variable {K : Type*} [Field K]

/-! ### Filtered maps, sums and conjugating series -/

section General

variable {X Y : Type*}

/-- Every series starts in degree zero. -/
private theorem mem_degreeGE_zero (f : Ass K X) : f ∈ degreeGE (gradedPart K X) 0 :=
  mem_degreeGE_iff.2 fun d hd => by omega

/-- A linear map that keeps starting degrees commutes with the sum of a sequence of series whose
`d`-th member starts in degree `d`. -/
private theorem map_sum_of_filtered {T : Ass K X →ₗ[K] Ass K Y}
    (hT : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, T f ∈ degreeGE (gradedPart K Y) m)
    {s : ℕ → Ass K X} (hs : ∀ d, s d ∈ degreeGE (gradedPart K X) d) :
    T (Ass.sum s) = Ass.sum fun d => T (s d) := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := hT N _ (sum_sub_partial_mem_degreeGE hs N)
  have h2 := sum_sub_partial_mem_degreeGE (s := fun d => T (s d)) (fun d => hT d _ (hs d)) N
  rw [map_sub, map_sum] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- The constant term of a product is the product of the constant terms. -/
private theorem coeff_nil_mul (f g : Ass K X) : coeff [] (f * g) = coeff [] f * coeff [] g := by
  rw [coeff_mul]
  simp

/-- A series with constant term `1` has a two-sided inverse, with constant term `1`. -/
private theorem exists_inverse_of_coeff_nil {C : Ass K X} (hC : coeff [] C = 1) :
    ∃ D : Ass K X, C * D = 1 ∧ D * C = 1 ∧ coeff [] D = 1 := by
  have hu : IsUnit C := by
    apply GradedCompletion.isUnit_of_component_zero_eq_one
    have h1 : coeff [] (C - 1) = 0 := by
      rw [map_sub, hC, coeff_one, if_pos rfl, sub_self]
    have h2 := Ass.component_zero_eq_zero_iff.mpr h1
    rw [map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at h2
    exact h2
  obtain ⟨U, rfl⟩ := hu
  refine ⟨((U⁻¹ : (Ass K X)ˣ) : Ass K X), U.mul_inv, U.inv_mul, ?_⟩
  have h := congrArg (coeff []) U.mul_inv
  rwa [coeff_nil_mul, hC, one_mul, coeff_one, if_pos rfl] at h

variable {n : ℕ}

/-- A series that commutes with the generator `x_k` is sent to its constant term by every
filtered algebra map that kills `x_k`. -/
theorem Ass.IsFilteredAlgHom.apply_eq_of_commute_gen {ρ : Ass K (Fin n) →ₗ[K] Ass K Y}
    (hρ : IsFilteredAlgHom ρ) {k : Fin n} (hk : ρ (gen k) = 0) {z : Ass K (Fin n)}
    (hz : z * gen k = gen k * z) : ρ z = coeff [] z • (1 : Ass K Y) := by
  have h0 : ∀ j, j ≠ k → partialDeriv j z = 0 := by
    intro j hj
    refine Ass.ext fun w => ?_
    rw [coeff_partialDeriv, map_zero]
    have h := congrArg (coeff (k :: (w ++ [j]))) hz
    rw [coeff_mul_gen, coeff_gen_mul] at h
    have hl : (k :: (w ++ [j])).getLast? = some j := by
      rw [← List.cons_append, List.getLast?_append]
      simp
    rw [hl, if_neg (fun h' => hj (Option.some.inj h')), List.head?_cons, if_pos rfl,
      List.tail_cons] at h
    exact h.symm
  have h1 := Ass.eq_algebraMap_add_sum_partialDeriv z
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [h0 j hj, zero_mul])
    (fun h => absurd (Finset.mem_univ k) h)] at h1
  calc ρ z = ρ (algebraMap K (Ass K (Fin n)) (coeff [] z) + partialDeriv k z * gen k) := by
        rw [← h1]
    _ = coeff [] z • (1 : Ass K Y) := by
        rw [map_add, hρ.2.1, hk, mul_zero, add_zero, Algebra.algebraMap_eq_smul_one, map_smul,
          hρ.1]

/-- Two series with constant term `1` that conjugate the same series into the generator `x_k`
have the same image under every filtered algebra map that kills `x_k`. -/
theorem Ass.IsFilteredAlgHom.apply_eq_of_conj {ρ : Ass K (Fin n) →ₗ[K] Ass K Y}
    (hρ : IsFilteredAlgHom ρ) {k : Fin n} (hk : ρ (gen k) = 0) {C C' v : Ass K (Fin n)}
    (hC : C * v = gen k * C) (hC' : C' * v = gen k * C') (h1 : coeff [] C = 1)
    (h1' : coeff [] C' = 1) : ρ C = ρ C' := by
  obtain ⟨D, hD1, hD2, hD⟩ := exists_inverse_of_coeff_nil h1'
  have hv : v * D = D * gen k := by
    calc v * D = D * (C' * v) * D := by rw [← mul_assoc D, hD2, one_mul]
      _ = D * gen k * (C' * D) := by rw [hC']; simp only [mul_assoc]
      _ = D * gen k := by rw [hD1, mul_one]
  have hz : (C * D) * gen k = gen k * (C * D) := by
    rw [mul_assoc, ← hv, ← mul_assoc, hC, mul_assoc]
  have h := hρ.apply_eq_of_commute_gen hk hz
  rw [coeff_nil_mul, h1, hD, one_mul, one_smul] at h
  calc ρ C = ρ (C * D * C') := by rw [mul_assoc, hD2, mul_one]
    _ = ρ C' := by rw [hρ.2.1, h, one_mul]

/-- The conjugating series of a composite: if `C` conjugates `S (x_k)` into `x_k` and `C'`
conjugates `T (x_k)` into `x_k`, then `C * S C'` conjugates `S (T (x_k))` into `x_k`, for a
multiplicative map `S`. -/
theorem conj_comp {S : Ass K (Fin n) →ₗ[K] Ass K (Fin n)} (hS : IsFilteredAlgHom S)
    {k : Fin n} {C C' v : Ass K (Fin n)} (hC : C * S (gen k) = gen k * C)
    (hC' : C' * v = gen k * C') : (C * S C') * S v = gen k * (C * S C') := by
  rw [mul_assoc, ← hS.2.1, hC', hS.2.1, ← mul_assoc, hC, mul_assoc]

/-- A filtered algebra map intertwines two tangential derivations as soon as it does so on the
generators. -/
theorem Ass.IsFilteredAlgHom.apply_tupleDer {m : ℕ} {ρ : Ass K (Fin n) →ₗ[K] Ass K (Fin m)}
    (hρ : IsFilteredAlgHom ρ) (a : Fin n → Ass K (Fin n)) (b : Fin m → Ass K (Fin m))
    (h : ∀ k, ρ (tupleDer a (gen k)) = tupleDer b (ρ (gen k))) (f : Ass K (Fin n)) :
    ρ (tupleDer a f) = tupleDer b (ρ f) := by
  have key : ρ ∘ₗ tupleDer a = tupleDer b ∘ₗ ρ := by
    refine linearMap_ext_of_lift_gen ?_ ?_ fun p => ?_
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact hρ.2.2 _ _ (tupleDer_mem_degreeGE _ hg)
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact tupleDer_mem_degreeGE _ (hρ.2.2 _ _ hg)
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply,
        LinearMap.comp_apply, map_smul, map_smul, map_smul, map_smul, hρ.1, tupleDer_one,
        tupleDer_one, map_zero]
    | grade1 l =>
      simp only [FreeAlgebra.lift_ι_apply, LinearMap.comp_apply]
      exact h l
    | mul p q hp hq =>
      simp only [LinearMap.comp_apply, map_mul] at hp hq ⊢
      rw [tupleDer_mul, map_add, hρ.2.1, hρ.2.1, hp, hq, hρ.2.1, tupleDer_mul]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  exact LinearMap.congr_fun key f

variable [CharZero K]

omit [CharZero K] in
/-- A filtered algebra map that intertwines two tangential derivations intertwines their
tangential automorphisms. -/
theorem Ass.IsFilteredAlgHom.apply_tanExp {m : ℕ} {ρ : Ass K (Fin n) →ₗ[K] Ass K (Fin m)}
    (hρ : IsFilteredAlgHom ρ) {a : Fin n → Ass K (Fin n)} {b : Fin m → Ass K (Fin m)}
    (h : ∀ f, ρ (tupleDer a f) = tupleDer b (ρ f)) (f : Ass K (Fin n)) :
    ρ (tanExp a f) = tanExp b (ρ f) := by
  have hpow : ∀ k : ℕ, ρ ((tupleDer a ^ k) f) = (tupleDer b ^ k) (ρ f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := hρ.2.2 N _ (tanExp_sub_sum_mem_degreeGE a f N)
  have h2 := tanExp_sub_sum_mem_degreeGE b (ρ f) N
  rw [map_sub, map_sum] at h1
  simp only [map_smul, hpow] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- If a filtered algebra map `ρ` turns the operator `f ↦ u f + a_k f` into the left
multiplication by a series `l` without constant term, it sends the conjugating series
`exp L (1)` of `a` at the place `k` to `exp l`. -/
theorem Ass.IsFilteredAlgHom.apply_conjExp_one {m : ℕ} {ρ : Ass K (Fin n) →ₗ[K] Ass K (Fin m)}
    (hρ : IsFilteredAlgHom ρ) {a : Fin n → Ass K (Fin n)} {k : Fin n}
    (hk : coeff [] (a k) = 0) {l : Ass K (Fin m)} (hl : coeff [] l = 0)
    (h : ∀ f, ρ (conjOp a k f) = l * ρ f) :
    ρ (conjExp a k 1) = GradedCompletion.exp l := by
  have hpow : ∀ j : ℕ, ρ ((conjOp a k ^ j) 1) = l ^ j := by
    intro j
    induction j with
    | zero => simp [hρ.1]
    | succ j ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ']
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := hρ.2.2 N _ (conjExp_sub_sum_mem_degreeGE a hk 1 N)
  have h2 := exp_sub_sum_mem_degreeGE hl N
  rw [map_sub, map_sum] at h1
  simp only [map_smul, hpow] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- The conjugating series `G = exp L (1)` of a tuple at the place `k` satisfies
`G · exp u (x_k) = x_k · G`. -/
theorem conjExp_one_mul_tanExp_gen (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) : conjExp a k 1 * tanExp a (gen k) = gen k * conjExp a k 1 := by
  have h1 := conjExp_mul a hk 1 (gen k)
  have h2 := conjExp_gen_mul a hk 1
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [← h1, h2]

omit [CharZero K] in
/-- The conjugating series of the tuple `ins s u` at a strand `i` with `s i = j` is the
conjugating series of `u` at `j`, with the sums of new variables substituted for the old
variables. -/
theorem conjExp_ins_subst {m : ℕ} (s : Fin n → Option (Fin m)) (u : Fin m → Ass K (Fin m))
    {i : Fin n} {j : Fin m} (hs : s i = some j) (hj : coeff [] (u j) = 0) (f : Ass K (Fin m)) :
    conjExp (ins s u) i (subst (strandSum K s) f) = subst (strandSum K s) (conjExp u j f) := by
  have hi : coeff [] (ins s u i) = 0 := by
    rw [ins_apply_of_eq_some u hs]
    exact (isFilteredAlgHom_subst _).coeff_nil hj
  have hop : ∀ g : Ass K (Fin m), conjOp (ins s u) i (subst (strandSum K s) g) =
      subst (strandSum K s) (conjOp u j g) := by
    intro g
    simp only [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, subst_mul,
      tupleDer_ins_subst, ins_apply_of_eq_some u hs]
  have hpow : ∀ k : ℕ, (conjOp (ins s u) i ^ k) (subst (strandSum K s) f) =
      subst (strandSum K s) ((conjOp u j ^ k) f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hop, pow_succ', Module.End.mul_apply]
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := conjExp_sub_sum_mem_degreeGE (ins s u) hi (subst (strandSum K s) f) N
  have h2 := subst_mem_degreeGE (strandSum K s) (conjExp_sub_sum_mem_degreeGE u hj f N)
  rw [map_sub, map_sum] at h2
  simp only [map_smul, ← hpow] at h2
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

end General

/-! ### The operators `u + a_k ·` and Lie series of tuples -/

section LieEval

open GradedCompletion FreeAlgebra

variable {n : ℕ} {Y : Type*}

/-- The operator `f ↦ u f + a_k f` attached to a bracket of tuples is the commutator of the
operators of the two tuples. -/
theorem conjOp_tbr (a b : Fin n → Ass K (Fin n)) (k : Fin n) :
    conjOp (tbr a b) k = conjOp a k * conjOp b k - conjOp b k * conjOp a k := by
  refine LinearMap.ext fun f => ?_
  simp only [conjOp, tupleDer_tbr, tbr, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, LinearMap.mulLeft_apply, map_add, tupleDer_mul, add_mul, sub_mul,
    mul_assoc]
  abel

/-- The operator `f ↦ u f + a_k f`, as a linear map of the tuple. -/
private noncomputable def conjOpLin (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    (Fin n → Ass K (Fin n)) →ₗ[K] Module.End K (Ass K (Fin n)) where
  toFun a := conjOp a k
  map_add' a b := by
    refine LinearMap.ext fun f => ?_
    simp only [conjOp, tupleDer_add, Pi.add_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      add_mul]
    abel
  map_smul' c a := by
    refine LinearMap.ext fun f => ?_
    simp only [conjOp, tupleDer_smul, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, smul_mul_assoc, RingHom.id_apply, smul_add]

/-- The operator of the zero tuple is zero. -/
private theorem conjOp_zero (k : Fin n) : conjOp (0 : Fin n → Ass K (Fin n)) k = 0 :=
  (conjOpLin K n k).map_zero

/-- The operator `f ↦ u f + a_k f` of an iterated bracket of tuples is the iterated commutator
of the operators of the tuples. -/
theorem conjOp_bracketWord (c : Y → Fin n → Ass K (Fin n)) (k : Fin n) (w : List Y) :
    conjOp (bracketWord c w) k = commWord (fun y => conjOp (c y) k) w := by
  cases w with
  | nil => exact conjOp_zero k
  | cons y w =>
    have key : ∀ (a : Fin n → Ass K (Fin n)) (A : Module.End K (Ass K (Fin n))),
        conjOp a k = A →
        conjOp (w.foldl (fun acc z => tbr acc (c z)) a) k =
          w.foldl (fun acc z => acc * conjOp (c z) k - conjOp (c z) k * acc) A := by
      induction w with
      | nil => intro a A h; exact h
      | cons z w ih =>
        intro a A h
        rw [List.foldl_cons, List.foldl_cons]
        exact ih _ _ (by rw [conjOp_tbr, h])
    exact key _ _ rfl

/-- The operator `f ↦ u f + a_k f` raises degrees when `a_k` has no constant term. -/
theorem raisesDegree_conjOp (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) : RaisesDegree (conjOp a k) :=
  fun _ _ hf => conjOp_mem_degreeGE_succ a hk hf

variable [Fintype Y]

/-- The term of degree `d` of the value of a series at a family of tuples. -/
private noncomputable def lieTerm (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) (d : ℕ) :
    Fin n → Ass K (Fin n) :=
  (d : K)⁻¹ • ∑ w : Fin d → Y, coeff (List.ofFn w) Λ • bracketWord c (List.ofFn w)

/-- The members of the value of a series at tuples are the sums of the members of its terms. -/
private theorem lieEval_apply (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) (k : Fin n) :
    lieEval Λ c k = Ass.sum fun d => lieTerm Λ c d k := by
  simp only [lieEval, lieTerm, Pi.smul_apply, Finset.sum_apply]

/-- The term of degree `d` of the value at tuples that start in degree one starts in degree
`d`. -/
private theorem lieTerm_mem_tupleDegGE (Λ : Ass K Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) (d : ℕ) : lieTerm Λ c d ∈ tupleDegGE K n d := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_)
  have h := bracketWord_mem_tupleDegGE hc (List.ofFn w)
  rwa [List.length_ofFn] at h

/-- The value of a series at tuples that start in degree one differs from the sum of its terms
of degree below `N` by a tuple that starts in degree `N`. -/
private theorem lieEval_sub_sum_mem_tupleDegGE (Λ : Ass K Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) (N : ℕ) :
    lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d ∈ tupleDegGE K n N := by
  rw [mem_tupleDegGE_iff]
  intro k
  rw [Pi.sub_apply, Finset.sum_apply, lieEval_apply]
  exact sum_sub_partial_mem_degreeGE
    (fun d => mem_tupleDegGE_iff.1 (lieTerm_mem_tupleDegGE Λ hc d) k) N

/-- The operator `f ↦ u f + a_k f` of the term of degree `d` of the value of a Lie series is
the value of the part of degree `d` of the series at the operators of the tuples. -/
private theorem conjOp_lieTerm [CharZero K] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    (c : Y → Fin n → Ass K (Fin n)) (k : Fin n) (d : ℕ) :
    conjOp (lieTerm Λ c d) k =
      FreeAlgebra.lift K (fun y => conjOp (c y) k) (component (gradedPart K Y) d Λ) := by
  rw [lift_eq_sum_commWord (fun y => conjOp (c y) k) (mem_lie_iff.1 hΛ d)
    (Ass.component_mem d Λ)]
  change conjOpLin K n k (lieTerm Λ c d) = _
  rw [lieTerm, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul]
  change _ • conjOp (bracketWord c (List.ofFn w)) k = _
  rw [conjOp_bracketWord, coeff_eq_repr_component, List.length_ofFn]

/-- The operator `f ↦ u f + a_k f` of the value of a Lie series at tuples is the value of the
series at the operators of the tuples. -/
theorem conjOp_lieEval [CharZero K] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tupleDegGE K n 1) (k : Fin n) :
    conjOp (lieEval Λ c) k = opEval Λ fun y => conjOp (c y) k := by
  have hck : ∀ y, coeff [] (c y k) = 0 := fun y =>
    mem_degreeGE_one_iff.1 (mem_tupleDegGE_iff.1 (hc y) k)
  refine LinearMap.ext fun f => eq_of_forall_sub_mem_degreeGE fun N => ?_
  have hf : f ∈ degreeGE (gradedPart K (Fin n)) 0 := mem_degreeGE_zero f
  -- the partial sums on the side of the tuples
  have h1 : conjOp (lieEval Λ c) k f - ∑ d ∈ Finset.range N, conjOp (lieTerm Λ c d) k f ∈
      degreeGE (gradedPart K (Fin n)) N := by
    have hmem := mem_tupleDegGE_iff.1 (lieEval_sub_sum_mem_tupleDegGE Λ hc N)
    have h := tupleDer_mem_degreeGE_add (lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d)
      hmem hf
    rw [zero_add] at h
    have h' := mul_mem_degreeGE_left (hmem k) f
    have e : conjOp (lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d) k f =
        conjOp (lieEval Λ c) k f - ∑ d ∈ Finset.range N, conjOp (lieTerm Λ c d) k f := by
      change conjOpLin K n k (lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d) f = _
      rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
      rfl
    rw [← e]
    exact Submodule.add_mem _ h h'
  -- the partial sums on the side of the operators
  have h2 : opEval Λ (fun y => conjOp (c y) k) f -
      ∑ d ∈ Finset.range N, conjOp (lieTerm Λ c d) k f ∈
        degreeGE (gradedPart K (Fin n)) N := by
    rw [opEval_apply (fun y => raisesDegree_conjOp (c y) (hck y))]
    have h := sum_sub_partial_mem_degreeGE (s := fun d =>
      FreeAlgebra.lift K (fun y => conjOp (c y) k) (component (gradedPart K Y) d Λ) f)
      (fun d => by
        have := lift_apply_mem_degreeGE (fun y => raisesDegree_conjOp (c y) (hck y))
          (Ass.component_mem d Λ) hf
        rwa [zero_add] at this) N
    simpa only [conjOp_lieTerm hΛ] using h
  have := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at this

end LieEval

/-! ### Values of series at operators -/

section OpEval

open GradedCompletion FreeAlgebra

variable {X X' Y : Type*}

/-- A linear map that keeps starting degrees and intertwines two families of operators
intertwines the values of every series at the two families. -/
theorem apply_opEval {ρ : Ass K X →ₗ[K] Ass K X'}
    (hρ : ∀ m, ∀ f ∈ degreeGE (gradedPart K X) m, ρ f ∈ degreeGE (gradedPart K X') m)
    {N : Y → Module.End K (Ass K X)} {N' : Y → Module.End K (Ass K X')}
    (hN : ∀ y, RaisesDegree (N y)) (h : ∀ y f, ρ (N y f) = N' y (ρ f)) {Λ : Ass K Y}
    (hN' : ∀ d g, FreeAlgebra.lift K N' (component (gradedPart K Y) d Λ) g ∈
      degreeGE (gradedPart K X') d)
    (f : Ass K X) : ρ (opEval Λ N f) = opEval Λ N' (ρ f) := by
  have hpoly : ∀ (P : FreeAlgebra K Y) (g : Ass K X),
      ρ (FreeAlgebra.lift K N P g) = FreeAlgebra.lift K N' P (ρ g) := by
    intro P
    induction P using FreeAlgebra.induction with
    | grade0 r =>
      intro g
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
        Module.End.one_apply, Module.End.one_apply, map_smul]
    | grade1 y => intro g; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h]
    | mul P Q hP hQ =>
      intro g
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hP, hQ]
    | add P Q hP hQ =>
      intro g
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hP, hQ]
  rw [opEval_apply hN, opEval_apply_of_mem_degreeGE hN', map_sum_of_filtered hρ (fun d => by
    have := lift_apply_mem_degreeGE hN (Ass.component_mem d Λ) (mem_degreeGE_zero f)
    rwa [zero_add] at this)]
  congr 1
  funext d
  exact hpoly _ _

/-- An iterated commutator along a word of length at least two does not change when a family
of elements that commute with each other and with the given family is added to the family. -/
private theorem commWord_add_of_commute {R : Type*} [Ring R] (N Z : Y → R)
    (hZN : ∀ y y', Commute (Z y) (N y')) (hZZ : ∀ y y', Commute (Z y) (Z y')) (y z : Y)
    (w : List Y) :
    commWord (fun y => N y + Z y) (y :: z :: w) = commWord N (y :: z :: w) := by
  have key : ∀ (w : List Y) (A : R), (∀ y, Commute (Z y) A) →
      w.foldl (fun acc z => acc * (N z + Z z) - (N z + Z z) * acc) A =
        w.foldl (fun acc z => acc * N z - N z * acc) A := by
    intro w
    induction w with
    | nil => intro A _; rfl
    | cons x w ih =>
      intro A hA
      rw [List.foldl_cons, List.foldl_cons]
      have e : A * (N x + Z x) - (N x + Z x) * A = A * N x - N x * A := by
        rw [mul_add, add_mul, (hA x).eq]
        abel
      rw [e]
      exact ih _ fun y' =>
        ((hA y').mul_right (hZN y' x)).sub_right ((hZN y' x).mul_right (hA y'))
  simp only [commWord, List.foldl_cons]
  have e : (N y + Z y) * (N z + Z z) - (N z + Z z) * (N y + Z y) = N y * N z - N z * N y := by
    simp only [mul_add, add_mul, (hZN y z).eq, (hZN z y).eq, (hZZ y z).eq]
    abel
  rw [e]
  exact key w _ fun y' =>
    ((hZN y' y).mul_right (hZN y' z)).sub_right ((hZN y' z).mul_right (hZN y' y))

/-- An iterated commutator of commuting elements along a word of length at least two
vanishes. -/
private theorem commWord_eq_zero_of_commute {R : Type*} [Ring R] (Z : Y → R)
    (hZZ : ∀ y y', Commute (Z y) (Z y')) (y z : Y) (w : List Y) :
    commWord Z (y :: z :: w) = 0 := by
  have key : ∀ w : List Y, w.foldl (fun acc z => acc * Z z - Z z * acc) (0 : R) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.foldl_cons, zero_mul, mul_zero, sub_zero]; exact ih
  simp only [commWord, List.foldl_cons]
  rw [(hZZ y z).eq, sub_self]
  exact key w

/-- The values of the parts of a Lie series without linear term at a family of operators do not
change when a family of operators that commute with each other and with the given family is
added. -/
theorem lift_component_add_of_commute [CharZero K] [Fintype Y] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    (h2 : Λ ∈ degreeGE (gradedPart K Y) 2) (N Z : Y → Module.End K (Ass K X))
    (hZN : ∀ y y', Commute (Z y) (N y')) (hZZ : ∀ y y', Commute (Z y) (Z y')) (d : ℕ) :
    FreeAlgebra.lift K (fun y => N y + Z y) (component (gradedPart K Y) d Λ) =
      FreeAlgebra.lift K N (component (gradedPart K Y) d Λ) := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rw [mem_degreeGE_iff.1 h2 d hd, map_zero, map_zero]
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    rw [lift_eq_sum_commWord (fun y => N y + Z y) (mem_lie_iff.1 hΛ (d' + 2))
        (Ass.component_mem (d' + 2) Λ),
      lift_eq_sum_commWord N (mem_lie_iff.1 hΛ (d' + 2)) (Ass.component_mem (d' + 2) Λ)]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [List.ofFn_succ, List.ofFn_succ]
    exact commWord_add_of_commute N Z hZN hZZ _ _ _

/-- The value of a Lie series without linear term at a family of operators does not change when
a family of operators that commute with each other and with the given family is added. -/
theorem opEval_add_of_commute [CharZero K] [Fintype Y] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    (h2 : Λ ∈ degreeGE (gradedPart K Y) 2) (N Z : Y → Module.End K (Ass K X))
    (hZN : ∀ y y', Commute (Z y) (N y')) (hZZ : ∀ y y', Commute (Z y) (Z y')) :
    opEval Λ (fun y => N y + Z y) = opEval Λ N := by
  unfold opEval
  congr 1
  funext e
  congr 1
  funext d
  rw [lift_component_add_of_commute hΛ h2 N Z hZN hZZ]

/-- A Lie series without linear term vanishes when commuting series without constant term are
substituted for its variables. -/
theorem subst_eq_zero_of_commute [CharZero K] [Fintype X] {f : Ass K X} (hf : f ∈ lie K X)
    (h2 : f ∈ degreeGE (gradedPart K X) 2) (b : X → Ass K Y) (hb0 : ∀ x, coeff [] (b x) = 0)
    (hb : ∀ x x', Commute (b x) (b x')) : subst b f = 0 := by
  have hb' : (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x))) = b := by
    funext x
    rw [hb0, map_zero, sub_zero]
  have key : ∀ d, FreeAlgebra.lift K b (component (gradedPart K X) d f) = 0 := by
    intro d
    rcases Nat.lt_or_ge d 2 with hd | hd
    · rw [mem_degreeGE_iff.1 h2 d hd, map_zero]
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      rw [lift_eq_sum_commWord b (mem_lie_iff.1 hf _) (Ass.component_mem _ f),
        Finset.sum_eq_zero, smul_zero]
      intro w _
      rw [List.ofFn_succ, List.ofFn_succ, commWord_eq_zero_of_commute b hb, smul_zero]
  have e : subst b f = Ass.sum fun d =>
      FreeAlgebra.lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x)))
        (component (gradedPart K X) d f) := rfl
  rw [e, hb']
  simp only [key]
  exact map_zero Ass.sum

/-- The value of a series at the left multiplications by the generators is the left
multiplication by the series. -/
theorem opEval_mulLeft_gen (f : Ass K Y) :
    opEval f (fun y => LinearMap.mulLeft K (gen y : Ass K Y)) = LinearMap.mulLeft K f := by
  have hN : ∀ y, RaisesDegree (LinearMap.mulLeft K (gen y : Ass K Y)) := fun y m g hg => by
    have h := Ass.mul_mem_degreeGE (gen_mem_degreeGE_one y) hg
    rwa [add_comm] at h
  have hpoly : ∀ (P : FreeAlgebra K Y) (g : Ass K Y),
      FreeAlgebra.lift K (fun y => LinearMap.mulLeft K (gen y : Ass K Y)) P g =
        FreeAlgebra.lift K (gen : Y → Ass K Y) P * g := by
    intro P
    induction P using FreeAlgebra.induction with
    | grade0 r =>
      intro g
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
        smul_mul_assoc, one_mul]
    | grade1 y =>
      intro g
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, LinearMap.mulLeft_apply]
    | mul P Q hP hQ => intro g; rw [map_mul, map_mul, Module.End.mul_apply, hQ, hP, mul_assoc]
    | add P Q hP hQ => intro g; rw [map_add, map_add, LinearMap.add_apply, hP, hQ, add_mul]
  refine LinearMap.ext fun g => ?_
  have key : opEvalApply hN g =
      LinearMap.mulRight K g := by
    refine linearMap_ext_of_lift_gen (fun n Φ hΦ => ?_) (fun n Φ hΦ => ?_) (fun P => ?_)
    · rw [opEvalApply_apply]
      exact opEval_apply_mem_degreeGE_left hΦ hN g
    · rw [LinearMap.mulRight_apply]
      exact mul_mem_degreeGE_left hΦ g
    · rw [opEvalApply_apply, opEval_lift_gen, hpoly, LinearMap.mulRight_apply]
  have h := LinearMap.congr_fun key f
  rwa [opEvalApply_apply, LinearMap.mulRight_apply] at h

/-- The value of a series at the left multiplications by series without constant term is the
left multiplication by the series with these substituted for the variables. -/
theorem opEval_mulLeft {Z : Type*} (b : Z → Ass K Y) (hb : ∀ z, coeff [] (b z) = 0)
    (Λ : Ass K Z) :
    opEval Λ (fun z => LinearMap.mulLeft K (b z)) = LinearMap.mulLeft K (subst b Λ) := by
  have hN : ∀ y, RaisesDegree (LinearMap.mulLeft K (gen y : Ass K Y)) := fun y m g hg => by
    have h := Ass.mul_mem_degreeGE (gen_mem_degreeGE_one y) hg
    rwa [add_comm] at h
  have h := Ass.opEval_subst b hb hN Λ
  rw [opEval_mulLeft_gen] at h
  rw [h]
  congr 1
  funext z
  exact (opEval_mulLeft_gen (b z)).symm

end OpEval

/-! ### The conjugating series of the associator -/

section Associator

open GradedCompletion FreeAlgebra

variable [CharZero K]

/-- Let `ψ = (log Φ)(c)` be the value of the logarithm of a group-like series `Φ` without linear
term at a pair `c` of tuples. If a filtered algebra map `ρ` turns the operators `f ↦ u f + a_k f`
of the two tuples into left multiplications by series `b`, up to operators `Z` that commute with
these and with each other, then `ρ` sends the conjugating series of `ψ` at the place `k` to
`Φ(b)`. -/
private theorem apply_conjExp_lieEval_log {Φ : Ass K (Fin 2)}
    (h0 : component (gradedPart K (Fin 2)) 0 Φ = 1)
    (hlie : GradedCompletion.log Φ ∈ lie K (Fin 2))
    (h2 : GradedCompletion.log Φ ∈ degreeGE (gradedPart K (Fin 2)) 2)
    {n m : ℕ} {c : Fin 2 → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tupleDegGE K n 1)
    {ρ : Ass K (Fin n) →ₗ[K] Ass K (Fin m)} (hρ : IsFilteredAlgHom ρ) (k : Fin n)
    (b : Fin 2 → Ass K (Fin m)) (hb : ∀ y, coeff [] (b y) = 0)
    (Z : Fin 2 → Module.End K (Ass K (Fin m)))
    (hZN : ∀ y y', Commute (Z y) (LinearMap.mulLeft K (b y')))
    (hZZ : ∀ y y', Commute (Z y) (Z y'))
    (hint : ∀ y f, ρ (conjOp (c y) k f) = b y * ρ f + Z y (ρ f)) :
    ρ (conjExp (lieEval (GradedCompletion.log Φ) c) k 1) = subst b Φ := by
  have hck : ∀ y, coeff [] (c y k) = 0 := fun y =>
    mem_degreeGE_one_iff.1 (mem_tupleDegGE_iff.1 (hc y) k)
  have hψk : coeff [] (lieEval (GradedCompletion.log Φ) c k) = 0 :=
    mem_degreeGE_one_iff.1 (Ass.degreeGE_antitone (by norm_num)
      (mem_tupleDegGE_iff.1 (lieEval_mem_tupleDegGE _ h2 hc) k))
  have hl0 : coeff [] (subst b (GradedCompletion.log Φ)) = 0 :=
    (isFilteredAlgHom_subst b).coeff_nil (coeff_nil_of_mem_lie hlie)
  have hN' : ∀ d g, FreeAlgebra.lift K (fun y => LinearMap.mulLeft K (b y) + Z y)
      (component (gradedPart K (Fin 2)) d (GradedCompletion.log Φ)) g ∈
        degreeGE (gradedPart K (Fin m)) d := fun d g => by
    rw [lift_component_add_of_commute hlie h2 _ Z hZN hZZ]
    have hr : ∀ y, RaisesDegree (LinearMap.mulLeft K (b y)) := fun y j g hg => by
      have h := Ass.mul_mem_degreeGE (mem_degreeGE_one_iff.mpr (hb y)) hg
      rwa [add_comm] at h
    have h := lift_apply_mem_degreeGE hr (Ass.component_mem d (GradedCompletion.log Φ))
      (Ass.mem_degreeGE_zero g)
    rwa [zero_add] at h
  have key : ∀ f, ρ (conjOp (lieEval (GradedCompletion.log Φ) c) k f) =
      subst b (GradedCompletion.log Φ) * ρ f := by
    intro f
    rw [conjOp_lieEval hlie hc k,
      apply_opEval hρ.2.2 (fun y => raisesDegree_conjOp (c y) (hck y))
        (N' := fun y => LinearMap.mulLeft K (b y) + Z y) (fun y f => by rw [hint]; rfl) hN' f,
      opEval_add_of_commute hlie h2 _ Z hZN hZZ, opEval_mulLeft b hb, LinearMap.mulLeft_apply]
  rw [hρ.apply_conjExp_one hψk hl0 key,
    ← (isFilteredAlgHom_subst b).map_exp (coeff_nil_of_mem_lie hlie), GradedCompletion.exp_log h0]

omit [CharZero K] in
/-- The generators have no constant term. -/
private theorem coeff_nil_gen {X : Type*} (x : X) : coeff [] (gen x : Ass K X) = 0 :=
  mem_degreeGE_one_iff.1 (gen_mem_degreeGE_one x)

omit [CharZero K] in
/-- Left and right multiplications commute. -/
private theorem commute_mulRight_mulLeft {X : Type*} (a b : Ass K X) :
    Commute (LinearMap.mulRight K a) (LinearMap.mulLeft K b) := by
  refine LinearMap.ext fun f => ?_
  simp [mul_assoc]

omit [CharZero K] in
/-- The infinitesimal braids of two distinct strands start in degree one. -/
private theorem infBraid_pair_mem (i j i' j' : Fin 3) (h : i ≠ j) (h' : i' ≠ j') (y : Fin 2) :
    (![infBraid K 3 i j, infBraid K 3 i' j'] : Fin 2 → Fin 3 → Ass K (Fin 3)) y ∈
      tupleDegGE K 3 1 := by
  fin_cases y
  exacts [tder_le_tupleDegGE_one _ (infBraid_mem_tder h),
    tder_le_tupleDegGE_one _ (infBraid_mem_tder h')]

/-- **The third conjugating series of the associator at `z = 0`.** For a Drinfeld associator
`Φ` let `ψ = (log Φ)(t^{1,2}, t^{2,3})`, so that `exp ψ = Φ^{1,2,3}`. A filtered algebra map
that sends `x`, `y`, `z` to `x`, `y`, `0` sends the conjugating series of `ψ` at the third
strand to `Φ(-(x + y), y)`. -/
theorem apply_conjExp_assoc_two {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ)
    {ρ : Ass K (Fin 3) →ₗ[K] Ass K (Fin 2)} (hρ : IsFilteredAlgHom ρ)
    (hg0 : ρ (gen 0) = gen 0) (hg1 : ρ (gen 1) = gen 1) (hg2 : ρ (gen 2) = 0) :
    ρ (conjExp (lieEval (GradedCompletion.log Φ) ![infBraid K 3 0 1, infBraid K 3 1 2]) 2 1) =
      subst ![-(gen 0 + gen 1), gen 1] Φ := by
  obtain ⟨h0, hlie⟩ := h.log_mem_lie
  have hD12 : ∀ f : Ass K (Fin 3), ρ (tupleDer (infBraid K 3 0 1) f) =
      tupleDer ![gen 1, gen 0] (ρ f) := by
    refine hρ.apply_tupleDer _ _ fun k => ?_
    rw [tupleDer_infBraid_gen]
    fin_cases k
    · simp [hρ.2.1, hg0, hg1, tupleDer_gen]
    · simp [hρ.2.1, hg0, hg1, tupleDer_gen]
    · simp [hg2]
  have hD23 : ∀ f : Ass K (Fin 3), ρ (tupleDer (infBraid K 3 1 2) f) =
      tupleDer (0 : Fin 2 → Ass K (Fin 2)) (ρ f) := by
    refine hρ.apply_tupleDer _ _ fun k => ?_
    rw [tupleDer_infBraid_gen]
    fin_cases k
    · simp [tupleDer_zero]
    · simp [hρ.2.1, hg1, hg2, tupleDer_zero]
    · simp [hρ.2.1, hg1, hg2, tupleDer_zero]
  have hint0 : ∀ f : Ass K (Fin 3), ρ (conjOp (infBraid K 3 0 1) 2 f) =
      -(gen 0 + gen 1) * ρ f + LinearMap.mulRight K (gen 0 + gen 1 : Ass K (Fin 2)) (ρ f) := by
    intro f
    have e : infBraid K 3 0 1 2 = 0 := by simp [infBraid]
    have hn := neg_mul (gen 0 + gen 1 : Ass K (Fin 2)) (ρ f)
    rw [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, hD12, tupleDer_t_apply,
      hρ.2.1, LinearMap.mulRight_apply, e, map_zero, zero_mul, add_zero, hn]
    abel
  have hint1 : ∀ f : Ass K (Fin 3), ρ (conjOp (infBraid K 3 1 2) 2 f) =
      gen 1 * ρ f + (0 : Module.End K (Ass K (Fin 2))) (ρ f) := by
    intro f
    have e : infBraid K 3 1 2 2 = gen 1 := by simp [infBraid]
    rw [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, hD23, tupleDer_zero,
      LinearMap.zero_apply, hρ.2.1, e, hg1, zero_add, add_zero]
  refine apply_conjExp_lieEval_log h0 hlie (log_mem_degreeGE_two h.coeff_letter)
    (infBraid_pair_mem 0 1 1 2 (by decide) (by decide)) hρ 2 ![-(gen 0 + gen 1), gen 1] ?_
    ![LinearMap.mulRight K (gen 0 + gen 1), 0] ?_ ?_ ?_
  · intro y
    fin_cases y <;> simp [coeff_nil_gen]
  · intro y y'
    fin_cases y
    · exact commute_mulRight_mulLeft _ _
    · exact Commute.zero_left _
  · intro y y'
    fin_cases y <;> fin_cases y'
    · exact Commute.refl _
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.refl _
  · intro y f
    fin_cases y
    · exact hint0 f
    · exact hint1 f

/-- **The first conjugating series of the associator at `x = 0`.** For a Drinfeld associator
`Φ` let `ψ = (log Φ)(t^{1,2}, t^{2,3})`, so that `exp ψ = Φ^{1,2,3}`. A filtered algebra map
that sends `x`, `y`, `z` to `0`, `x`, `y` sends the conjugating series of `ψ` at the first
strand to `Φ(x, -(x + y))`. -/
theorem apply_conjExp_assoc_zero {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ)
    {ρ : Ass K (Fin 3) →ₗ[K] Ass K (Fin 2)} (hρ : IsFilteredAlgHom ρ)
    (hg0 : ρ (gen 0) = 0) (hg1 : ρ (gen 1) = gen 0) (hg2 : ρ (gen 2) = gen 1) :
    ρ (conjExp (lieEval (GradedCompletion.log Φ) ![infBraid K 3 0 1, infBraid K 3 1 2]) 0 1) =
      subst ![gen 0, -(gen 0 + gen 1)] Φ := by
  obtain ⟨h0, hlie⟩ := h.log_mem_lie
  have hD12 : ∀ f : Ass K (Fin 3), ρ (tupleDer (infBraid K 3 0 1) f) =
      tupleDer (0 : Fin 2 → Ass K (Fin 2)) (ρ f) := by
    refine hρ.apply_tupleDer _ _ fun k => ?_
    rw [tupleDer_infBraid_gen]
    fin_cases k
    · simp [hρ.2.1, hg0, hg1, tupleDer_zero]
    · simp [hρ.2.1, hg0, hg1, tupleDer_zero]
    · simp [tupleDer_zero]
  have hD23 : ∀ f : Ass K (Fin 3), ρ (tupleDer (infBraid K 3 1 2) f) =
      tupleDer ![gen 1, gen 0] (ρ f) := by
    refine hρ.apply_tupleDer _ _ fun k => ?_
    rw [tupleDer_infBraid_gen]
    fin_cases k
    · simp [hg0]
    · simp [hρ.2.1, hg1, hg2, tupleDer_gen]
    · simp [hρ.2.1, hg1, hg2, tupleDer_gen]
  have hint0 : ∀ f : Ass K (Fin 3), ρ (conjOp (infBraid K 3 0 1) 0 f) =
      gen 0 * ρ f + (0 : Module.End K (Ass K (Fin 2))) (ρ f) := by
    intro f
    have e : infBraid K 3 0 1 0 = gen 1 := by simp [infBraid]
    rw [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, hD12, tupleDer_zero,
      LinearMap.zero_apply, hρ.2.1, e, hg1, zero_add, add_zero]
  have hint1 : ∀ f : Ass K (Fin 3), ρ (conjOp (infBraid K 3 1 2) 0 f) =
      -(gen 0 + gen 1) * ρ f + LinearMap.mulRight K (gen 0 + gen 1 : Ass K (Fin 2)) (ρ f) := by
    intro f
    have e : infBraid K 3 1 2 0 = 0 := by simp [infBraid]
    have hn := neg_mul (gen 0 + gen 1 : Ass K (Fin 2)) (ρ f)
    rw [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, hD23, tupleDer_t_apply,
      hρ.2.1, LinearMap.mulRight_apply, e, map_zero, zero_mul, add_zero, hn]
    abel
  refine apply_conjExp_lieEval_log h0 hlie (log_mem_degreeGE_two h.coeff_letter)
    (infBraid_pair_mem 0 1 1 2 (by decide) (by decide)) hρ 0 ![gen 0, -(gen 0 + gen 1)] ?_
    ![0, LinearMap.mulRight K (gen 0 + gen 1)] ?_ ?_ ?_
  · intro y
    fin_cases y <;> simp [coeff_nil_gen]
  · intro y y'
    fin_cases y
    · exact Commute.zero_left _
    · exact commute_mulRight_mulLeft _ _
  · intro y y'
    fin_cases y <;> fin_cases y'
    · exact Commute.refl _
    · exact Commute.zero_left _
    · exact Commute.zero_right _
    · exact Commute.refl _
  · intro y f
    fin_cases y
    · exact hint0 f
    · exact hint1 f

end Associator

/-! ### The cofaces of a solution under the maps that kill a variable -/

section Assembly

open GradedCompletion FreeAlgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- A filtered algebra map keeps constant terms. -/
private theorem coeff_nil_apply {X Y : Type*} {T : Ass K X →ₗ[K] Ass K Y}
    (hT : IsFilteredAlgHom T) (f : Ass K X) : coeff [] (T f) = coeff [] f := by
  have h := hT.coeff_nil (f := f - algebraMap K (Ass K X) (coeff [] f))
    (by rw [map_sub, coeff_nil_algebraMap, sub_self])
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hT.1, map_sub, map_smul, coeff_one,
    if_pos rfl, smul_eq_mul, mul_one, sub_eq_zero] at h
  exact h

variable [CharZero K]

omit [CharZero K] in
/-- A filtered algebra map `ρ` intertwines the tangential automorphisms of two tuples `a`, `b`
as soon as `[ρ x_k, ρ a_k]` is the value at `ρ x_k` of the derivation of `b`, for every `k`. -/
theorem Ass.IsFilteredAlgHom.apply_tanExp_of_gen {m n : ℕ}
    {ρ : Ass K (Fin n) →ₗ[K] Ass K (Fin m)} (hρ : IsFilteredAlgHom ρ)
    (a : Fin n → Ass K (Fin n)) (b : Fin m → Ass K (Fin m))
    (h : ∀ k, ρ (gen k) * ρ (a k) - ρ (a k) * ρ (gen k) = tupleDer b (ρ (gen k)))
    (f : Ass K (Fin n)) : ρ (tanExp a f) = tanExp b (ρ f) :=
  hρ.apply_tanExp (hρ.apply_tupleDer a b fun k => by
    rw [tupleDer_gen, map_sub, hρ.2.1, hρ.2.1, h]) f

/-- A filtered algebra map whose values on the two generators commute kills the Lie series in
two variables without linear term. -/
private theorem apply_eq_zero_of_commute {Y : Type*} {ε : Ass K (Fin 2) →ₗ[K] Ass K Y}
    (hε : IsFilteredAlgHom ε) (hc : Commute (ε (gen 0)) (ε (gen 1))) {l : Ass K (Fin 2)}
    (hl : l ∈ lie K (Fin 2)) (h2 : l ∈ degreeGE (gradedPart K (Fin 2)) 2) : ε l = 0 := by
  have h := IsFilteredAlgHom.map_subst hε (gen : Fin 2 → Ass K (Fin 2))
    (fun x => coeff_nil_gen x) l
  rw [subst_gen_self] at h
  rw [h]
  refine subst_eq_zero_of_commute hl h2 _ (fun x => hε.coeff_nil (coeff_nil_gen x))
    fun x x' => ?_
  fin_cases x <;> fin_cases x'
  exacts [Commute.refl _, hc, hc.symm, Commute.refl _]

omit [CharZero K] in
/-- The members of a tangential derivation `u = r / 2 + ⋯`, `r = (y, 0)`: up to Lie series
without linear term, they are `y / 2` and `0`. -/
private theorem tuple_sub_mem {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) :
    (u 0 - (2 : K)⁻¹ • gen 1 ∈ lie K (Fin 2) ∧
      u 0 - (2 : K)⁻¹ • gen 1 ∈ degreeGE (gradedPart K (Fin 2)) 2) ∧
    u 1 ∈ lie K (Fin 2) ∧ u 1 ∈ degreeGE (gradedPart K (Fin 2)) 2 := by
  have h0 := mem_tupleDegGE_iff.1 h1 0
  have h1' := mem_tupleDegGE_iff.1 h1 1
  simp only [rTuple, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_zero, sub_zero] at h0 h1'
  exact ⟨⟨(lie K (Fin 2)).sub_mem (mem_tder_iff.1 hu 0).1
    ((lie K (Fin 2)).smul_mem _ (gen_mem_lie 1)), h0⟩, (mem_tder_iff.1 hu 1).1, h1'⟩

/-- The values on the members of `u = r / 2 + ⋯` of a filtered algebra map whose values on the
two generators commute. -/
private theorem apply_tuple_of_commute {Y : Type*} {ε : Ass K (Fin 2) →ₗ[K] Ass K Y}
    (hε : IsFilteredAlgHom ε) (hc : Commute (ε (gen 0)) (ε (gen 1)))
    {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) :
    ε (u 0) = (2 : K)⁻¹ • ε (gen 1) ∧ ε (u 1) = 0 := by
  obtain ⟨⟨ha, ha2⟩, hb, hb2⟩ := tuple_sub_mem hu h1
  have h0 := apply_eq_zero_of_commute hε hc ha ha2
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact ⟨h0, apply_eq_zero_of_commute hε hc hb hb2⟩

omit [CharZero K] in
/-- The members of a coface of a tuple of series without constant term have no constant
term. -/
private theorem coeff_nil_ins {m n : ℕ} (s : Fin n → Option (Fin m))
    {u : Fin m → Ass K (Fin m)} (hu : ∀ j, coeff [] (u j) = 0) (k : Fin n) :
    coeff [] (ins s u k) = 0 := by
  cases hs : s k with
  | none => rw [ins_apply_of_eq_none u hs, map_zero]
  | some j =>
    rw [ins_apply_of_eq_some u hs]
    exact (isFilteredAlgHom_subst _).coeff_nil (hu j)

/-- A coface `u^s` of `u = r / 2 + ⋯` under a filtered algebra map `ρ` for which the images of
the two sums of new variables commute: `ρ ∘ exp (u^s) = ρ`, and `ρ` sends the conjugating
series of `u^s` to `1` at the strands over the second variable and to `exp (ρ(y^s) / 2)` at
the strands over the first variable. -/
private theorem coface_of_commute {ρ : Ass K (Fin 3) →ₗ[K] Ass K (Fin 2)}
    (hρ : IsFilteredAlgHom ρ) (s : Fin 3 → Option (Fin 2)) {u : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tder K 2) (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2)
    (hc : Commute (ρ (strandSum K s 0)) (ρ (strandSum K s 1)))
    (hk : ∀ k, s k = some 0 → Commute (ρ (gen k)) (ρ (strandSum K s 1))) :
    (∀ f, ρ (tanExp (ins s u) f) = ρ f) ∧
      (∀ i, s i = some 1 → ρ (conjExp (ins s u) i 1) = 1) ∧
      ∀ i, s i = some 0 →
        ρ (conjExp (ins s u) i 1) = GradedCompletion.exp ((2 : K)⁻¹ • ρ (strandSum K s 1)) := by
  have hu0 : ∀ j, coeff [] (u j) = 0 := coeff_nil_of_mem_tder hu
  have hε : IsFilteredAlgHom (ρ ∘ₗ subst (strandSum K s)) :=
    hρ.comp (isFilteredAlgHom_subst _)
  have hεg : ∀ j, (ρ ∘ₗ subst (strandSum K s)) (gen j) = ρ (strandSum K s j) := fun j => by
    rw [LinearMap.comp_apply, subst_gen_of_coeff_nil (coeff_nil_strandSum s j)]
  have hc' : Commute ((ρ ∘ₗ subst (strandSum K s)) (gen 0))
      ((ρ ∘ₗ subst (strandSum K s)) (gen 1)) := by
    rw [hεg, hεg]
    exact hc
  obtain ⟨e0, e1⟩ := apply_tuple_of_commute hε hc' hu h1
  rw [hεg] at e0
  rw [LinearMap.comp_apply] at e0 e1
  -- the derivation of `u` dies under `ρ ∘ subst`
  have hder : ∀ f, (ρ ∘ₗ subst (strandSum K s)) (tupleDer u f) =
      tupleDer (0 : Fin 2 → Ass K (Fin 2)) ((ρ ∘ₗ subst (strandSum K s)) f) := by
    refine hε.apply_tupleDer u 0 fun k => ?_
    rw [tupleDer_zero, LinearMap.zero_apply, tupleDer_gen, map_sub, hε.2.1, hε.2.1]
    fin_cases k
    · change (ρ ∘ₗ subst (strandSum K s)) (gen 0) * ρ (subst (strandSum K s) (u 0)) -
        ρ (subst (strandSum K s) (u 0)) * (ρ ∘ₗ subst (strandSum K s)) (gen 0) = 0
      rw [e0, hεg, mul_smul_comm, smul_mul_assoc, hc.eq, sub_self]
    · change (ρ ∘ₗ subst (strandSum K s)) (gen 1) * ρ (subst (strandSum K s) (u 1)) -
        ρ (subst (strandSum K s) (u 1)) * (ρ ∘ₗ subst (strandSum K s)) (gen 1) = 0
      rw [e1, mul_zero, zero_mul, sub_self]
  refine ⟨fun f => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h := hρ.apply_tanExp_of_gen (ins s u) (0 : Fin 2 → Ass K (Fin 2)) (fun k => ?_) f
    · rwa [tanExp_zero, Module.End.one_apply] at h
    · rw [tupleDer_zero, LinearMap.zero_apply]
      cases hs : s k with
      | none => rw [ins_apply_of_eq_none u hs, map_zero, mul_zero, zero_mul, sub_self]
      | some j =>
        rw [ins_apply_of_eq_some u hs]
        fin_cases j
        · change ρ (gen k) * ρ (subst (strandSum K s) (u 0)) -
            ρ (subst (strandSum K s) (u 0)) * ρ (gen k) = 0
          rw [e0, mul_smul_comm, smul_mul_assoc, (hk k hs).eq, sub_self]
        · change ρ (gen k) * ρ (subst (strandSum K s) (u 1)) -
            ρ (subst (strandSum K s) (u 1)) * ρ (gen k) = 0
          rw [e1, mul_zero, zero_mul, sub_self]
  · have h := conjExp_ins_subst s u hi (hu0 1) 1
    rw [subst_one] at h
    rw [h]
    have h' := hε.apply_conjExp_one (a := u) (k := 1) (hu0 1) (l := 0) (map_zero _) (fun f => by
      rw [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, hder, tupleDer_zero,
        LinearMap.zero_apply, hε.2.1, LinearMap.comp_apply (f := ρ) (x := u 1), e1, zero_mul,
        add_zero])
    rwa [GradedCompletion.exp_zero] at h'
  · have h := conjExp_ins_subst s u hi (hu0 0) 1
    rw [subst_one] at h
    rw [h]
    refine hε.apply_conjExp_one (a := u) (k := 0) (hu0 0)
      (l := (2 : K)⁻¹ • ρ (strandSum K s 1)) ?_ (fun f => ?_)
    · rw [map_smul, hρ.coeff_nil (coeff_nil_strandSum s 1), smul_zero]
    · rw [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, hder, tupleDer_zero,
        LinearMap.zero_apply, hε.2.1, LinearMap.comp_apply (f := ρ) (x := u 0), e0, zero_add]

omit [CharZero K] in
/-- A coface `u^s` of a tuple `u` under a filtered algebra map `ρ` that sends the sums of new
variables to the old variables, and each new variable to zero or to the old variable of its
strand: `ρ ∘ exp (u^s) = exp u ∘ ρ`, and `ρ` sends the conjugating series of `u^s` to those of
`u`. -/
private theorem coface_of_id {ρ : Ass K (Fin 3) →ₗ[K] Ass K (Fin 2)}
    (hρ : IsFilteredAlgHom ρ) (s : Fin 3 → Option (Fin 2)) {u : Fin 2 → Ass K (Fin 2)}
    (hu0 : ∀ j, coeff [] (u j) = 0) (hσ : ∀ j, ρ (strandSum K s j) = gen j)
    (hk : ∀ k, ρ (gen k) = 0 ∨ ∃ j, s k = some j ∧ ρ (gen k) = gen j) :
    (∀ f, ρ (tanExp (ins s u) f) = tanExp u (ρ f)) ∧
      ∀ i j, s i = some j → ρ (conjExp (ins s u) i 1) = conjExp u j 1 := by
  have hε : ρ ∘ₗ subst (strandSum K s) = LinearMap.id :=
    IsFilteredAlgHom.ext_gen (hρ.comp (isFilteredAlgHom_subst _)) isFilteredAlgHom_id fun j => by
      rw [LinearMap.comp_apply, subst_gen_of_coeff_nil (coeff_nil_strandSum s j), hσ,
        LinearMap.id_apply]
  have hε' : ∀ f, ρ (subst (strandSum K s) f) = f := fun f => LinearMap.congr_fun hε f
  refine ⟨fun f => hρ.apply_tanExp_of_gen (ins s u) u (fun k => ?_) f, fun i j hi => ?_⟩
  · rcases hk k with h0 | ⟨j, hs, hj⟩
    · rw [h0, zero_mul, mul_zero, sub_self, map_zero]
    · rw [ins_apply_of_eq_some u hs, hε', hj, tupleDer_gen]
  · have h := conjExp_ins_subst s u hi (hu0 j) 1
    rw [subst_one] at h
    rw [h, hε']

omit [CharZero K] in
/-- The constant term of `C * S C'` is `1` when those of `C` and `C'` are, for a filtered
algebra map `S`. -/
private theorem coeff_nil_mul_apply {X : Type*} {S : Ass K X →ₗ[K] Ass K X}
    (hS : IsFilteredAlgHom S) {C C' : Ass K X} (h : coeff [] C = 1) (h' : coeff [] C' = 1) :
    coeff [] (C * S C') = 1 := by
  rw [coeff_nil_mul, h, coeff_nil_apply hS, h', one_mul]

/-- The twist equation `F^{2,3} F^{1,23} = F^{1,2} F^{12,3} Φ_F`, applied to a series. -/
private theorem twist_apply {u : Fin 2 → Ass K (Fin 2)} {P : Module.End K (Ass K (Fin 3))}
    (hpu : pentagonSolution u = P) (f : Ass K (Fin 3)) :
    tanExp (ins ![none, some 0, some 1] u) (tanExp (ins ![some 0, some 1, some 1] u) f) =
      tanExp (ins ![some 0, some 1, none] u)
        (tanExp (ins ![some 0, some 0, some 1] u) (P f)) := by
  have hD : ∀ g, tanExp (ins ![some 0, some 0, some 1] u)
      (tanExp (-ins ![some 0, some 0, some 1] u) g) = g := fun g => by
    rw [← Module.End.mul_apply, tanExp_mul_tanExp_neg, Module.End.one_apply]
  have hC : ∀ g, tanExp (ins ![some 0, some 1, none] u)
      (tanExp (-ins ![some 0, some 1, none] u) g) = g := fun g => by
    rw [← Module.End.mul_apply, tanExp_mul_tanExp_neg, Module.End.one_apply]
  rw [← hpu]
  unfold pentagonSolution
  simp only [Module.End.mul_apply]
  rw [hD, hC]

/-- The tangential automorphism of `ψ = (log Φ)(t^{1,2}, t^{2,3})` is `Φ^{1,2,3}`, and the
members of `ψ` have no constant term. -/
private theorem assoc_tuple_facts {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ) :
    tanExp (lieEval (GradedCompletion.log Φ) ![infBraid K 3 0 1, infBraid K 3 1 2]) =
        assocAut Φ 0 1 2 ∧
      ∀ k, coeff [] (lieEval (GradedCompletion.log Φ)
        ![infBraid K 3 0 1, infBraid K 3 1 2] k) = 0 := by
  obtain ⟨h0, hlie⟩ := h.log_mem_lie
  have ht := infBraid_pair_mem (K := K) 0 1 1 2 (by decide) (by decide)
  refine ⟨?_, fun k => ?_⟩
  · have ha : infBraid K 3 0 1 ∈ tupleDegGE K 3 1 := ht 0
    have hb : infBraid K 3 1 2 ∈ tupleDegGE K 3 1 := ht 1
    rw [tanExp_lieEval_log h0 hlie ha hb]
    rfl
  · exact mem_degreeGE_one_iff.1 (Ass.degreeGE_antitone (by norm_num)
      (mem_tupleDegGE_iff.1
        (lieEval_mem_tupleDegGE _ (log_mem_degreeGE_two h.coeff_letter) ht) k))

/-- **The second conjugating series of the solution of an associator.** Let `Φ` be a Drinfeld
associator and `F = exp u`, with `u = r / 2 + ⋯`, a tangential automorphism with
`Φ_F = Φ^{1,2,3}`. The conjugating series of `u` at `y`, for which `F(y) = G⁻¹ y G`, is
`G = F(Φ(-(x + y), y))`. -/
theorem conjExp_one_eq_tanExp_subst {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ)
    {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2)
    (hpu : pentagonSolution u = assocAut Φ 0 1 2) :
    conjExp u 1 1 = tanExp u (subst ![-(gen 0 + gen 1), gen 1] Φ) := by
  obtain ⟨hP, hψ0⟩ := assoc_tuple_facts h
  have hu0 : ∀ j, coeff [] (u j) = 0 := coeff_nil_of_mem_tder hu
  have htw := twist_apply (hpu.trans hP.symm)
  -- the map that kills `z`
  have hb3 : ∀ x : Fin 3, coeff [] ((![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2)) x) = 0 := by
    intro x
    fin_cases x <;> simp [coeff_nil_gen]
  have hρ : IsFilteredAlgHom (subst (![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2))) :=
    isFilteredAlgHom_subst _
  have hg0 : subst (![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2)) (gen 0) = gen 0 :=
    subst_gen_of_coeff_nil (hb3 0)
  have hg1 : subst (![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2)) (gen 1) = gen 1 :=
    subst_gen_of_coeff_nil (hb3 1)
  have hg2 : subst (![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2)) (gen 2) = 0 :=
    subst_gen_of_coeff_nil (hb3 2)
  -- the four cofaces
  obtain ⟨hA, hA1, -⟩ := coface_of_commute hρ ![none, some 0, some 1] hu h1
    (by rw [strandSum_none_zero_one]; simp [hg2])
    (fun k _ => by rw [strandSum_none_zero_one]; simp [hg2])
  obtain ⟨-, hBc⟩ := coface_of_id hρ ![some 0, some 1, some 1] hu0
    (fun j => by rw [strandSum_zero_one_one]; fin_cases j <;> simp [hg0, hg1, hg2])
    (fun k => by
      fin_cases k
      exacts [Or.inr ⟨0, rfl, hg0⟩, Or.inr ⟨1, rfl, hg1⟩, Or.inl hg2])
  obtain ⟨hC, -⟩ := coface_of_id hρ ![some 0, some 1, none] hu0
    (fun j => by rw [strandSum_zero_one_none]; fin_cases j <;> simp [hg0, hg1])
    (fun k => by
      fin_cases k
      exacts [Or.inr ⟨0, rfl, hg0⟩, Or.inr ⟨1, rfl, hg1⟩, Or.inl hg2])
  obtain ⟨hD, hD1, -⟩ := coface_of_commute hρ ![some 0, some 0, some 1] hu h1
    (by rw [strandSum_zero_zero_one]; simp [hg2])
    (fun k _ => by rw [strandSum_zero_zero_one]; simp [hg2])
  -- the conjugating series at the third strand
  have cA := conjExp_one_mul_tanExp_gen (ins ![none, some 0, some 1] u) (k := 2)
    (coeff_nil_ins _ hu0 2)
  have cB := conjExp_one_mul_tanExp_gen (ins ![some 0, some 1, some 1] u) (k := 2)
    (coeff_nil_ins _ hu0 2)
  have cC : (1 : Ass K (Fin 3)) * tanExp (ins ![some 0, some 1, none] u) (gen 2) =
      gen 2 * 1 := by
    rw [one_mul, mul_one, tanExp_ins_gen_of_eq_none u rfl]
  have cD := conjExp_one_mul_tanExp_gen (ins ![some 0, some 0, some 1] u) (k := 2)
    (coeff_nil_ins _ hu0 2)
  have cP := conjExp_one_mul_tanExp_gen _ (k := 2) (hψ0 2)
  have hL := conj_comp (isFilteredAlgHom_tanExp _) cA cB
  have hR := conj_comp (isFilteredAlgHom_tanExp _) cC
    (conj_comp (isFilteredAlgHom_tanExp _) cD cP)
  rw [← htw (gen 2)] at hR
  have k1 := coeff_nil_mul_apply (isFilteredAlgHom_tanExp (ins ![none, some 0, some 1] u))
    (coeff_nil_conjExp_one (ins ![none, some 0, some 1] u) (k := 2) (coeff_nil_ins _ hu0 2))
    (coeff_nil_conjExp_one (ins ![some 0, some 1, some 1] u) (k := 2) (coeff_nil_ins _ hu0 2))
  have k2 := coeff_nil_mul_apply (isFilteredAlgHom_tanExp (ins ![some 0, some 1, none] u))
    (show coeff [] (1 : Ass K (Fin 3)) = 1 by rw [coeff_one, if_pos rfl])
    (coeff_nil_mul_apply (isFilteredAlgHom_tanExp (ins ![some 0, some 0, some 1] u))
      (coeff_nil_conjExp_one (ins ![some 0, some 0, some 1] u) (k := 2) (coeff_nil_ins _ hu0 2))
      (coeff_nil_conjExp_one _ (hψ0 2)))
  have key := hρ.apply_eq_of_conj hg2 hL hR k1 k2
  rw [hρ.2.1, hA1 2 rfl, hA, hBc 2 1 rfl, one_mul, one_mul, hC, hρ.2.1, hD1 2 rfl, hD, one_mul,
    apply_conjExp_assoc_two h hρ hg0 hg1 hg2] at key
  exact key

/-- **The first conjugating series of the solution of an associator.** Let `Φ` be a Drinfeld
associator and `F = exp u`, with `u = r / 2 + ⋯`, a tangential automorphism with
`Φ_F = Φ^{1,2,3}` and `F(x + y) = ch(x, y)`. The conjugating series `G` of `u` at `x`, for which
`F(x) = G⁻¹ x G`, satisfies `e^{ch(x, y) / 2} = e^{x / 2} G F(Φ(x, -(x + y)))`. -/
theorem exp_ch_eq_mul_conjExp {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ)
    {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2)
    (hpu : pentagonSolution u = assocAut Φ 0 1 2)
    (hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    GradedCompletion.exp ((2 : K)⁻¹ • ch (gen 0) (gen 1)) =
      GradedCompletion.exp ((2 : K)⁻¹ • gen 0) *
        (conjExp u 0 1 * tanExp u (subst ![gen 0, -(gen 0 + gen 1)] Φ)) := by
  obtain ⟨hP, hψ0⟩ := assoc_tuple_facts h
  have hu0 : ∀ j, coeff [] (u j) = 0 := coeff_nil_of_mem_tder hu
  have htw := twist_apply (hpu.trans hP.symm)
  -- the map that kills `x`
  have hb3 : ∀ x : Fin 3, coeff [] ((![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2)) x) = 0 := by
    intro x
    fin_cases x <;> simp [coeff_nil_gen]
  have hρ : IsFilteredAlgHom (subst (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2))) :=
    isFilteredAlgHom_subst _
  have hg0 : subst (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2)) (gen 0) = 0 :=
    subst_gen_of_coeff_nil (hb3 0)
  have hg1 : subst (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2)) (gen 1) = gen 0 :=
    subst_gen_of_coeff_nil (hb3 1)
  have hg2 : subst (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2)) (gen 2) = gen 1 :=
    subst_gen_of_coeff_nil (hb3 2)
  -- the four cofaces
  obtain ⟨hA, -⟩ := coface_of_id hρ ![none, some 0, some 1] hu0
    (fun j => by rw [strandSum_none_zero_one]; fin_cases j <;> simp [hg1, hg2])
    (fun k => by
      fin_cases k
      exacts [Or.inl hg0, Or.inr ⟨0, rfl, hg1⟩, Or.inr ⟨1, rfl, hg2⟩])
  obtain ⟨-, -, hB0⟩ := coface_of_commute hρ ![some 0, some 1, some 1] hu h1
    (by rw [strandSum_zero_one_one]; simp [hg0])
    (fun k hk => by
      fin_cases k
      · simp [hg0]
      · exact absurd hk (by decide)
      · exact absurd hk (by decide))
  obtain ⟨hC, -, hC0⟩ := coface_of_commute hρ ![some 0, some 1, none] hu h1
    (by rw [strandSum_zero_one_none]; simp [hg0])
    (fun k hk => by
      fin_cases k
      · simp [hg0]
      · exact absurd hk (by decide)
      · exact absurd hk (by decide))
  obtain ⟨hD, hDc⟩ := coface_of_id hρ ![some 0, some 0, some 1] hu0
    (fun j => by rw [strandSum_zero_zero_one]; fin_cases j <;> simp [hg0, hg1, hg2])
    (fun k => by
      fin_cases k
      exacts [Or.inl hg0, Or.inr ⟨0, rfl, hg1⟩, Or.inr ⟨1, rfl, hg2⟩])
  -- the conjugating series at the first strand
  have cA : (1 : Ass K (Fin 3)) * tanExp (ins ![none, some 0, some 1] u) (gen 0) =
      gen 0 * 1 := by
    rw [one_mul, mul_one, tanExp_ins_gen_of_eq_none u rfl]
  have cB := conjExp_one_mul_tanExp_gen (ins ![some 0, some 1, some 1] u) (k := 0)
    (coeff_nil_ins _ hu0 0)
  have cC := conjExp_one_mul_tanExp_gen (ins ![some 0, some 1, none] u) (k := 0)
    (coeff_nil_ins _ hu0 0)
  have cD := conjExp_one_mul_tanExp_gen (ins ![some 0, some 0, some 1] u) (k := 0)
    (coeff_nil_ins _ hu0 0)
  have cP := conjExp_one_mul_tanExp_gen _ (k := 0) (hψ0 0)
  have hL := conj_comp (isFilteredAlgHom_tanExp _) cA cB
  have hR := conj_comp (isFilteredAlgHom_tanExp _) cC
    (conj_comp (isFilteredAlgHom_tanExp _) cD cP)
  rw [← htw (gen 0)] at hR
  have k1 := coeff_nil_mul_apply (isFilteredAlgHom_tanExp (ins ![none, some 0, some 1] u))
    (show coeff [] (1 : Ass K (Fin 3)) = 1 by rw [coeff_one, if_pos rfl])
    (coeff_nil_conjExp_one (ins ![some 0, some 1, some 1] u) (k := 0) (coeff_nil_ins _ hu0 0))
  have k2 := coeff_nil_mul_apply (isFilteredAlgHom_tanExp (ins ![some 0, some 1, none] u))
    (coeff_nil_conjExp_one (ins ![some 0, some 1, none] u) (k := 0) (coeff_nil_ins _ hu0 0))
    (coeff_nil_mul_apply (isFilteredAlgHom_tanExp (ins ![some 0, some 0, some 1] u))
      (coeff_nil_conjExp_one (ins ![some 0, some 0, some 1] u) (k := 0) (coeff_nil_ins _ hu0 0))
      (coeff_nil_conjExp_one _ (hψ0 0)))
  have key := hρ.apply_eq_of_conj hg0 hL hR k1 k2
  have e1 : subst (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2))
      (strandSum K (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) 1) = gen 0 + gen 1 := by
    rw [strandSum_zero_one_one]
    simp [hg1, hg2]
  have e2 : subst (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2))
      (strandSum K (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) 1) = gen 0 := by
    rw [strandSum_zero_one_none]
    simp [hg1]
  have e3 : coeff [] ((2 : K)⁻¹ • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    simp [coeff_nil_gen]
  rw [one_mul, hA, hB0 0 rfl, e1, (isFilteredAlgHom_tanExp u).map_exp e3, map_smul, hkv,
    hρ.2.1, hC0 0 rfl, e2, hC, hρ.2.1, hDc 0 0 rfl, hD,
    apply_conjExp_assoc_zero h hρ hg0 hg1 hg2] at key
  exact key

/-- From the two conjugating series of `F = exp u` to the conjugations of
`e^{t/2} F⁻¹`, `t = (y, x)`: if `e^{ch(x, y)/2} = e^{x/2} G₀ F(Θ₁)` and `G₁ = F(Θ₃)` for the
conjugating series `G₀`, `G₁` of `u`, and `g₁` is a right inverse of `Θ₁`, then `e^{t/2} F⁻¹`
sends `x` to `g₁ x g₁⁻¹` and `y` to `g₂ y g₂⁻¹` with `g₂ = e^{-(x + y)/2} Θ₃`. -/
private theorem conj_of_relations {u : Fin 2 → Ass K (Fin 2)} {Θ₁ g₁ Θ₃ : Ass K (Fin 2)}
    (hu0 : ∀ j, coeff [] (u j) = 0)
    (hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1))
    (R1 : GradedCompletion.exp ((2 : K)⁻¹ • ch (gen 0) (gen 1)) =
      GradedCompletion.exp ((2 : K)⁻¹ • gen 0) * (conjExp u 0 1 * tanExp u Θ₁))
    (R3 : conjExp u 1 1 = tanExp u Θ₃) (hinv : Θ₁ * g₁ = 1) :
    tanExp ((2 : K)⁻¹ • ![gen 1, gen 0]) (tanExp (-u) (gen 0)) * g₁ = g₁ * gen 0 ∧
      tanExp ((2 : K)⁻¹ • ![gen 1, gen 0]) (tanExp (-u) (gen 1)) *
          (GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) * Θ₃) =
        GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) * Θ₃ * gen 1 := by
  have hS0 : coeff [] ((2 : K)⁻¹ • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    simp [coeff_nil_gen]
  have hGi : ∀ f, tanExp (-u) (tanExp u f) = f := fun f => by
    rw [← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply]
  have hI := isFilteredAlgHom_tanExp (-u)
  have hT : ∀ f : Ass K (Fin 2),
      tanExp ((2 : K)⁻¹ • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) f =
      GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
        (f * GradedCompletion.exp ((2 : K)⁻¹ • (gen 0 + gen 1))) := by
    have key := IsFilteredAlgHom.ext_gen
      (isFilteredAlgHom_tanExp ((2 : K)⁻¹ • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))))
      (isFilteredAlgHom_conj (exp_neg_mul_exp hS0) (exp_mul_exp_neg hS0)) (fun k => by
        rw [tanExp_smul_t_gen, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, mul_assoc])
    intro f
    rw [key]
    rfl
  have hEE := exp_mul_exp_neg hS0
  have hEE' := exp_neg_mul_exp hS0
  constructor
  · have hx0 : coeff [] ((2 : K)⁻¹ • gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_nil_gen]
    have hch0 : coeff [] ((2 : K)⁻¹ • ch (gen 0) (gen 1) : Ass K (Fin 2)) = 0 := by
      rw [map_smul, coeff_nil_ch, smul_zero]
    -- `x` commutes with `e^{x/2}`
    have hcomm : (gen 0 : Ass K (Fin 2)) * GradedCompletion.exp ((2 : K)⁻¹ • gen 0) =
        GradedCompletion.exp ((2 : K)⁻¹ • gen 0) * gen 0 := by
      have e := congrArg (fun t => GradedCompletion.exp ((2 : K)⁻¹ • gen 0 : Ass K (Fin 2)) * t)
        (exp_neg_mul_self_mul_exp hx0)
      rw [← mul_assoc, ← mul_assoc, exp_mul_exp_neg hx0, one_mul, smul_mul_assoc,
        mul_smul_comm] at e
      exact smul_right_injective _ (inv_ne_zero (two_ne_zero' K)) e
    have hc0 := conjExp_one_mul_tanExp_gen u (k := 0) (hu0 0)
    have h1 := congrArg (tanExp (-u)) R1
    rw [hI.map_exp hch0, map_smul, ← hkv, hGi, hI.2.1, hI.map_exp hx0, map_smul, hI.2.1,
      hGi] at h1
    have h2 := congrArg (tanExp (-u)) hc0
    rw [hI.2.1, hGi, hI.2.1] at h2
    have h3 := congrArg (tanExp (-u)) hcomm
    rw [hI.2.1, hI.2.1, hI.map_exp hx0, map_smul] at h3
    have h4 : GradedCompletion.exp ((2 : K)⁻¹ • (gen 0 + gen 1)) * g₁ =
        GradedCompletion.exp ((2 : K)⁻¹ • tanExp (-u) (gen 0)) *
          tanExp (-u) (conjExp u 0 1) := by
      rw [h1, mul_assoc, mul_assoc, hinv, mul_one]
    rw [hT]
    calc GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (tanExp (-u) (gen 0) * GradedCompletion.exp ((2 : K)⁻¹ • (gen 0 + gen 1))) * g₁
        = GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (tanExp (-u) (gen 0) *
            (GradedCompletion.exp ((2 : K)⁻¹ • (gen 0 + gen 1)) * g₁)) := by
          simp only [mul_assoc]
      _ = GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (GradedCompletion.exp ((2 : K)⁻¹ • tanExp (-u) (gen 0)) *
            (tanExp (-u) (gen 0) * tanExp (-u) (conjExp u 0 1))) := by
          rw [h4, ← mul_assoc (tanExp (-u) (gen 0)), h3, mul_assoc]
      _ = GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (GradedCompletion.exp ((2 : K)⁻¹ • tanExp (-u) (gen 0)) *
            tanExp (-u) (conjExp u 0 1) * gen 0) := by
          rw [← h2, mul_assoc]
      _ = g₁ * gen 0 := by
          rw [← h4, ← mul_assoc, ← mul_assoc, hEE', one_mul]
  · have hc1 := conjExp_one_mul_tanExp_gen u (k := 1) (hu0 1)
    rw [R3] at hc1
    have h2 := congrArg (tanExp (-u)) hc1
    rw [hI.2.1, hGi, hGi, hI.2.1, hGi] at h2
    rw [hT]
    calc GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (tanExp (-u) (gen 1) * GradedCompletion.exp ((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) * Θ₃)
        = GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) *
          (tanExp (-u) (gen 1) * (GradedCompletion.exp ((2 : K)⁻¹ • (gen 0 + gen 1)) *
            GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1)))) * Θ₃) := by
          simp only [mul_assoc]
      _ = GradedCompletion.exp (-((2 : K)⁻¹ • (gen 0 + gen 1))) * Θ₃ * gen 1 := by
          rw [hEE, mul_one, ← h2, mul_assoc]

/-- **The Kashiwara–Vergne solution of an associator, with its conjugating series** (Alekseev,
Enriquez and Torossian). For a Drinfeld associator `Φ` with coefficients in a field of
characteristic zero there are a tangential derivation `u` and a power series `b` such that
`F = exp u` solves the generalized Kashiwara–Vergne problem with the Duflo function `b`, and
the tangential automorphism `e^{t/2} F⁻¹`, `t = (y, x)`, is given by the series
`g₁ = Φ(-(x + y), x)` and `g₂ = e^{-(x + y)/2} Φ(-(x + y), y)`: it sends `x` to `g₁ x g₁⁻¹` and
`y` to `g₂ y g₂⁻¹`. -/
theorem exists_solution_conj_of_isDrinfeldAssociator (Φ : Ass K (Fin 2))
    (h : IsDrinfeldAssociator Φ) :
    ∃ (u : tder K 2) (b : PowerSeries K), IsSolution u ∧ IsDufloFunction u b ∧
      tanExp ((1 / 2 : K) • ![gen 1, gen 0]) (tanExp (-(u : Fin 2 → Ass K (Fin 2))) (gen 0)) *
          subst ![-(gen 0 + gen 1), gen 0] Φ = subst ![-(gen 0 + gen 1), gen 0] Φ * gen 0 ∧
      tanExp ((1 / 2 : K) • ![gen 1, gen 0]) (tanExp (-(u : Fin 2 → Ass K (Fin 2))) (gen 1)) *
          (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
            subst ![-(gen 0 + gen 1), gen 1] Φ) =
        GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![-(gen 0 + gen 1), gen 1] Φ * gen 1 := by
  obtain ⟨ψ, hψ, hΨ, h2, hsp, hj, hπ, -, hpent⟩ := exists_tder_assocAut h
  obtain ⟨u, hu, h1, hpu⟩ := exists_pentagonSolution_eq hψ h2 hsp hπ hpent
  have hsp' : pentagonSolution u (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 := by
    rw [hpu]
    exact tanExp_apply_of_tupleDer_eq_zero ψ hsp
  have hkv := tanExp_apply_add_eq_ch hu h1 hsp'
  obtain ⟨b, hb⟩ := exists_isDufloFunction (u := ⟨u, hu⟩) hψ hpu hj hkv
  have hpu' : pentagonSolution u = assocAut Φ 0 1 2 := hpu.trans hΨ
  have R3 := conjExp_one_eq_tanExp_subst h hu h1 hpu'
  have R1 := exp_ch_eq_mul_conjExp h hu h1 hpu' hkv
  -- the inversion relation at `(x, -(x + y))`
  have hb2 : ∀ x : Fin 2, coeff [] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x) = 0 := by
    intro x
    fin_cases x <;> simp [coeff_nil_gen]
  have hc2 : ∀ x : Fin 2,
      coeff [] ((![-(gen 0 + gen 1), gen 0] : Fin 2 → Ass K (Fin 2)) x) = 0 := by
    intro x
    fin_cases x <;> simp [coeff_nil_gen]
  have hinv : subst (![gen 0, -(gen 0 + gen 1)] : Fin 2 → Ass K (Fin 2)) Φ *
      subst (![-(gen 0 + gen 1), gen 0] : Fin 2 → Ass K (Fin 2)) Φ = 1 := by
    have e := congrArg (subst (![-(gen 0 + gen 1), gen 0] : Fin 2 → Ass K (Fin 2))) h.2.1
    rw [subst_mul, subst_one, Ass.subst_subst _ _ hb2] at e
    have e' : (fun x => subst (![-(gen 0 + gen 1), gen 0] : Fin 2 → Ass K (Fin 2))
        ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x)) = ![gen 0, -(gen 0 + gen 1)] := by
      funext x
      fin_cases x
      · exact subst_gen_of_coeff_nil (hc2 1)
      · exact subst_gen_of_coeff_nil (hc2 0)
    rwa [e'] at e
  obtain ⟨F0, F1⟩ := conj_of_relations (coeff_nil_of_mem_tder hu) hkv R1 R3 hinv
  refine ⟨⟨u, hu⟩, b, ⟨hkv, b, hb⟩, hb, ?_, ?_⟩
  · rw [one_div]
    exact F0
  · rw [one_div, neg_smul]
    exact F1

end Assembly

end KV
