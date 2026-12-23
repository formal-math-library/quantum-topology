import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Terms of low degree of Lie series and of tangential automorphisms

Coefficients of words of length at most three that enter the first steps of the
Kashiwara–Vergne problem:

* in a Lie series the words `x y` and `y x` have opposite coefficients;
* the Campbell–Hausdorff series `ch(x, y)` has the coefficient `1 / 12` on the words `x x y` and
  `x y y`, from its term `([x, [x, y]] + [y, [y, x]]) / 12` of degree three;
* the terms of degree at most two of `u(f)`, for a tangential derivation `u`, only depend on the
  terms of degree one of `f`;
* the coefficients of `x x y` and `x y y` in `exp u (x + y)`;
* operators up to operators that raise degrees by three: the terms of first and second order
  of a composite, of a tangential automorphism and of the value of a series at two operators.
-/

open GradedCompletion (degreeGE)
open FreeAlgebra (gradedPart)

namespace KV

open Ass

section Lie

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X : Type*}

/-- In a Lie polynomial the coefficients of the words `x y` and `y x` are opposite. -/
theorem repr_pair_add_repr_swap_of_mem_lieSpan {p : FreeAlgebra K X}
    (hp : p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K)))
    (x y : X) :
    (FreeAlgebra.basisFreeMonoid K X).repr p (FreeMonoid.ofList [x, y]) +
      (FreeAlgebra.basisFreeMonoid K X).repr p (FreeMonoid.ofList [y, x]) = 0 := by
  classical
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨z, rfl⟩ := hp
    have hz : FreeAlgebra.ι K z = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.of z) := by
      simp [FreeAlgebra.basisFreeMonoid_apply]
    have hne : ∀ a b : X, FreeMonoid.of z ≠ FreeMonoid.ofList [a, b] := by
      intro a b h
      have := congrArg FreeMonoid.length h
      simp [FreeMonoid.length] at this
    rw [hz, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply, if_neg (hne _ _),
      if_neg (hne _ _), add_zero]
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply]
    linear_combination hp + hq
  | smul a p _ hp =>
    rw [map_smul, Finsupp.smul_apply, Finsupp.smul_apply, ← smul_add, hp, smul_zero]
  | lie p q hp' hq' _ _ =>
    have hp1 := repr_one_of_mem_lieSpan hp'
    have hq1 := repr_one_of_mem_lieSpan hq'
    have h1 : FreeMonoid.ofList ([] : List X) = 1 := rfl
    have hlen : ∀ a b : X, (FreeMonoid.ofList [a, b]).length = 2 := fun a b => rfl
    rw [Ring.lie_def, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, FreeAlgebra.repr_mul,
      FreeAlgebra.repr_mul, FreeAlgebra.repr_mul, FreeAlgebra.repr_mul, hlen, hlen]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, FreeMonoid.toList_ofList,
      List.take, List.drop, h1, hp1, hq1]
    ring

/-- In a Lie series the coefficients of the words `x y` and `y x` are opposite: the term of
degree two is a combination of commutators of letters. -/
theorem coeff_pair_add_coeff_swap_of_mem_lie {f : Ass K X} (hf : f ∈ lie K X) (x y : X) :
    coeff [x, y] f + coeff [y, x] f = 0 := by
  have h := repr_pair_add_repr_swap_of_mem_lieSpan (mem_lie_iff.mp hf 2) x y
  rw [coeff_eq_repr_component, coeff_eq_repr_component]
  exact h

end Lie

variable {K : Type*} [Field K]

/-! ### The Campbell–Hausdorff series in degree three -/

section

variable [CharZero K]

/-- The coefficient of `x x y` in the Campbell–Hausdorff series `ch(x, y)` is `1 / 12`: the term
of degree three is `([x, [x, y]] + [y, [y, x]]) / 12`. -/
theorem coeff_ch_xxy : coeff [0, 0, 1] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 / 12 := by
  have h := congrArg (coeff [0, 0, 1]) (exp_ch (gen 0 : Ass K (Fin 2)) (gen 1))
  have hc : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  have h0 := hc [] (by simp)
  have h1 := hc [0] (by simp)
  have h2 := hc [1] (by simp)
  have h3 := hc [0, 0] (by simp)
  have h4 := hc [0, 1] (by simp)
  simp [coeff_gen, coeff_gen_mul] at h0 h1 h2 h3 h4
  rw [Ass.coeff_exp] at h
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, coeff_one, Ass.coeff_exp_gen, h0, h1, h2, h3,
    h4, Nat.factorial] at h
  linear_combination h

/-- The coefficient of `x y y` in the Campbell–Hausdorff series `ch(x, y)` is `1 / 12`. -/
theorem coeff_ch_xyy : coeff [0, 1, 1] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 / 12 := by
  have h := congrArg (coeff [0, 1, 1]) (exp_ch (gen 0 : Ass K (Fin 2)) (gen 1))
  have hc : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  have h0 := hc [] (by simp)
  have h1 := hc [0] (by simp)
  have h2 := hc [1] (by simp)
  have h3 := hc [1, 1] (by simp)
  have h4 := hc [0, 1] (by simp)
  simp [coeff_gen, coeff_gen_mul] at h0 h1 h2 h3 h4
  rw [Ass.coeff_exp] at h
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, coeff_one, Ass.coeff_exp_gen, h0, h1, h2, h3,
    h4, Nat.factorial] at h
  linear_combination h

end

/-! ### Tangential derivations and automorphisms in low degree -/

/-- The terms of degree at most two of the image of a series `f` under the tangential
derivation `u` of a tuple of series without constant term only depend on the terms of degree
one of `f`: for a word `w` of length at most two, the coefficient of `w` in `u(f)` is the sum
over the letters `x_k` of the coefficient of `x_k` in `f` times the coefficient of `w` in
`u(x_k)`. -/
theorem coeff_tupleDer_of_length_lt_three {n : ℕ} (a : Fin n → Ass K (Fin n))
    (ha : ∀ k, coeff [] (a k) = 0) (f : Ass K (Fin n)) {w : List (Fin n)} (hw : w.length < 3) :
    coeff w (tupleDer a f) = ∑ k, coeff [k] f * coeff w (tupleDer a (gen k)) := by
  classical
  have hg : f - (algebraMap K (Ass K (Fin n)) (coeff [] f) + ∑ k, coeff [k] f • gen k) ∈
      degreeGE (gradedPart K (Fin n)) 2 := by
    rw [mem_degreeGE_iff_coeff]
    intro v hv
    match v, hv with
    | [], _ => simp [coeff_nil_algebraMap, coeff_gen]
    | [z], _ => simp [Algebra.algebraMap_eq_smul_one, coeff_one, coeff_gen]
  have h3 := tupleDer_mem_degreeGE_add a (fun k => mem_degreeGE_one_iff.mpr (ha k)) hg
  have h4 := mem_degreeGE_iff_coeff.mp h3 w (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h4
  rw [h4, map_add, Algebra.algebraMap_eq_smul_one, map_smul, tupleDer_one, smul_zero, zero_add,
    map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

variable [CharZero K]

/-- The coefficient of `x x y` in `exp u (x + y)`, for the tangential derivation `u` of a pair
`(A, B)` of series without constant term such that `x` and `x x` have coefficient zero in `A`
and `x x` has coefficient zero in `B`: with `p` the coefficient of `y` in `A` and `q` that of
`x` in `B`, it is the coefficient of `x y` in `A` plus `(q ^ 2 - p q) / 2`. -/
theorem coeff_tanExp_add_xxy {v : Fin 2 → Ass K (Fin 2)} (hA0 : coeff [] (v 0) = 0)
    (hB0 : coeff [] (v 1) = 0) (hAx : coeff [0] (v 0) = 0) (hAxx : coeff [0, 0] (v 0) = 0)
    (hBxx : coeff [0, 0] (v 1) = 0) :
    coeff [0, 0, 1] (tanExp v (gen 0 + gen 1)) = coeff [0, 1] (v 0) +
      2⁻¹ * (coeff [0] (v 1) * coeff [0] (v 1) - coeff [1] (v 0) * coeff [0] (v 1)) := by
  have hv0 : ∀ k, coeff [] (v k) = 0 := fun k => by fin_cases k <;> assumption
  have hx : (gen 0 + gen 1 : Ass K (Fin 2)) ∈ degreeGE (gradedPart K (Fin 2)) 1 :=
    Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1)
  have h3 : coeff [0, 0, 1] ((tupleDer v ^ 3) (gen 0 + gen 1)) = 0 :=
    mem_degreeGE_iff_coeff.mp
      (tupleDer_pow_mem_degreeGE_mul v (fun k => mem_degreeGE_one_iff.mpr (hv0 k)) 3 hx) _ (by simp)
  have hT : ∀ (f : Ass K (Fin 2)) (w : List (Fin 2)), w.length < 3 →
      coeff w (tupleDer v f) = ∑ k, coeff [k] f * coeff w (tupleDer v (gen k)) :=
    fun f w hw => coeff_tupleDer_of_length_lt_three v hv0 f hw
  rw [coeff_tanExp]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, h3]
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, Module.End.one_apply, map_add,
    tupleDer_gen, map_sub, tupleDer_mul]
  simp [Finset.sum_range_succ, hA0, hB0, hAx, hAxx, hBxx, coeff_mul, coeff_gen]
  rw [hT _ [0, 1] (by simp), hT _ [0, 0] (by simp)]
  simp [Finset.sum_range_succ, hAx, coeff_mul, coeff_gen, tupleDer_gen]
  ring

/-- The coefficient of `x y y` in `exp u (x + y)`, for the tangential derivation `u` of a pair
`(A, B)` of series without constant term such that `y` and `y y` have coefficient zero in `B`
and `y y` has coefficient zero in `A`: with `p` the coefficient of `y` in `A` and `q` that of
`x` in `B`, it is `(p ^ 2 - p q) / 2` minus the coefficient of `x y` in `B`. -/
theorem coeff_tanExp_add_xyy {v : Fin 2 → Ass K (Fin 2)} (hA0 : coeff [] (v 0) = 0)
    (hB0 : coeff [] (v 1) = 0) (hBy : coeff [1] (v 1) = 0) (hAyy : coeff [1, 1] (v 0) = 0)
    (hByy : coeff [1, 1] (v 1) = 0) :
    coeff [0, 1, 1] (tanExp v (gen 0 + gen 1)) = -coeff [0, 1] (v 1) +
      2⁻¹ * (coeff [1] (v 0) * coeff [1] (v 0) - coeff [1] (v 0) * coeff [0] (v 1)) := by
  have hv0 : ∀ k, coeff [] (v k) = 0 := fun k => by fin_cases k <;> assumption
  have hx : (gen 0 + gen 1 : Ass K (Fin 2)) ∈ degreeGE (gradedPart K (Fin 2)) 1 :=
    Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1)
  have h3 : coeff [0, 1, 1] ((tupleDer v ^ 3) (gen 0 + gen 1)) = 0 :=
    mem_degreeGE_iff_coeff.mp
      (tupleDer_pow_mem_degreeGE_mul v (fun k => mem_degreeGE_one_iff.mpr (hv0 k)) 3 hx) _ (by simp)
  have hT : ∀ (f : Ass K (Fin 2)) (w : List (Fin 2)), w.length < 3 →
      coeff w (tupleDer v f) = ∑ k, coeff [k] f * coeff w (tupleDer v (gen k)) :=
    fun f w hw => coeff_tupleDer_of_length_lt_three v hv0 f hw
  rw [coeff_tanExp]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, h3]
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, Module.End.one_apply, map_add,
    tupleDer_gen, map_sub, tupleDer_mul]
  simp [Finset.sum_range_succ, hA0, hB0, hBy, hAyy, hByy, coeff_mul, coeff_gen]
  rw [hT _ [1, 1] (by simp), hT _ [0, 1] (by simp)]
  simp [Finset.sum_range_succ, hBy, coeff_mul, coeff_gen, tupleDer_gen]
  ring

end KV

/-! ### Operators up to terms of third order -/

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X Y : Type*}

/-- An operator on series raises degrees by `d` when it sends a series starting in degree `m` to
a series starting in degree `m + d`, for every `m`. -/
def RaisesDegreeBy (d : ℕ) (T : Module.End K (Ass K X)) : Prop :=
  ∀ (m : ℕ) (f : Ass K X), f ∈ degreeGE (gradedPart K X) m →
    T f ∈ degreeGE (gradedPart K X) (m + d)

/-- Raising degrees by one is raising degrees. -/
theorem raisesDegreeBy_one_iff_raisesDegree {T : Module.End K (Ass K X)} :
    RaisesDegreeBy 1 T ↔ RaisesDegree T :=
  Iff.rfl

/-- An operator that raises degrees by `e` raises degrees by every `d ≤ e`. -/
theorem RaisesDegreeBy.mono {d e : ℕ} (hde : d ≤ e) {T : Module.End K (Ass K X)}
    (h : RaisesDegreeBy e T) : RaisesDegreeBy d T := fun m f hf =>
  degreeGE_antitone (by omega) (h m f hf)

/-- Sums of operators that raise degrees by `d` raise degrees by `d`. -/
theorem RaisesDegreeBy.add {d : ℕ} {S T : Module.End K (Ass K X)} (hS : RaisesDegreeBy d S)
    (hT : RaisesDegreeBy d T) : RaisesDegreeBy d (S + T) := fun m f hf =>
  Submodule.add_mem _ (hS m f hf) (hT m f hf)

/-- Differences of operators that raise degrees by `d` raise degrees by `d`. -/
theorem RaisesDegreeBy.sub {d : ℕ} {S T : Module.End K (Ass K X)} (hS : RaisesDegreeBy d S)
    (hT : RaisesDegreeBy d T) : RaisesDegreeBy d (S - T) := fun m f hf =>
  Submodule.sub_mem _ (hS m f hf) (hT m f hf)

/-- Scalar multiples of operators that raise degrees by `d` raise degrees by `d`. -/
theorem RaisesDegreeBy.smul {d : ℕ} {T : Module.End K (Ass K X)} (c : K)
    (hT : RaisesDegreeBy d T) : RaisesDegreeBy d (c • T) := fun m f hf =>
  Submodule.smul_mem _ c (hT m f hf)

/-- The composite of operators that raise degrees by `d` and by `e` raises degrees by
`d + e`. -/
theorem RaisesDegreeBy.mul {d e : ℕ} {S T : Module.End K (Ass K X)} (hS : RaisesDegreeBy d S)
    (hT : RaisesDegreeBy e T) : RaisesDegreeBy (d + e) (S * T) := fun m f hf => by
  have h := hS _ _ (hT m f hf)
  rwa [show m + e + d = m + (d + e) by omega] at h

/-- The identity raises degrees by zero. -/
theorem raisesDegreeBy_one : RaisesDegreeBy 0 (1 : Module.End K (Ass K X)) := fun _ _ hf => hf

/-- The zero operator raises degrees by any amount. -/
theorem raisesDegreeBy_zero (d : ℕ) : RaisesDegreeBy d (0 : Module.End K (Ass K X)) :=
  fun _ _ _ => Submodule.zero_mem _

/-- If `Φ` starts in degree `d`, its value at operators that raise degrees raises degrees by
`d`. -/
theorem raisesDegreeBy_opEval {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    {Φ : Ass K Y} {d : ℕ} (hΦ : Φ ∈ degreeGE (gradedPart K Y) d) :
    RaisesDegreeBy d (opEval Φ N) := by
  intro m f hf
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [coeff_opEval hN]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : e < d
  · rw [(mem_degreeGE_iff.mp hΦ) e he, map_zero, LinearMap.zero_apply, map_zero]
  · have h := lift_apply_mem_degreeGE hN (Ass.component_mem e Φ) hf
    rw [mem_degreeGE_iff_coeff] at h
    exact h w (by omega)

/-- The operator `T` is `1 + a + b` up to an operator that raises degrees by three, where `a`
raises degrees by one and `b` by two: `a` and `b` are the terms of first and second order of
`T`. -/
def HasExpansion (T a b : Module.End K (Ass K X)) : Prop :=
  RaisesDegreeBy 1 a ∧ RaisesDegreeBy 2 b ∧ RaisesDegreeBy 3 (T - (1 + a + b))

/-- The terms of first and second order of a composite: `a + a'` and `b + b' + a a'`. -/
theorem HasExpansion.mul {T a b T' a' b' : Module.End K (Ass K X)} (h : HasExpansion T a b)
    (h' : HasExpansion T' a' b') : HasExpansion (T * T') (a + a') (b + b' + a * a') := by
  obtain ⟨ha, hb, hT⟩ := h
  obtain ⟨ha', hb', hT'⟩ := h'
  have hP : RaisesDegreeBy 0 (1 + a + b) :=
    (raisesDegreeBy_one.add (ha.mono (by omega))).add (hb.mono (by omega))
  have hT'0 : RaisesDegreeBy 0 T' := by
    have h1 := (hT'.mono (Nat.zero_le 3)).add
      ((raisesDegreeBy_one.add (ha'.mono (by omega))).add (hb'.mono (by omega)))
    have e : T' - (1 + a' + b') + (1 + a' + b') = T' := LinearMap.ext fun f => by simp
    rwa [e] at h1
  have haa : RaisesDegreeBy 2 (a * a') := (ha.mul ha' :)
  refine ⟨ha.add ha', (hb.add hb').add haa, ?_⟩
  have e : T * T' - (1 + (a + a') + (b + b' + a * a')) =
      (T - (1 + a + b)) * T' + (1 + a + b) * (T' - (1 + a' + b')) +
        (a * b' + b * a' + b * b') := LinearMap.ext fun f => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply, map_add, map_sub]
    abel
  rw [e]
  have h1 : RaisesDegreeBy 3 ((T - (1 + a + b)) * T') := (hT.mul hT'0 :)
  have h2 : RaisesDegreeBy 3 ((1 + a + b) * (T' - (1 + a' + b'))) := (hP.mul hT' :)
  have h3 : RaisesDegreeBy 3 (a * b') := (ha.mul hb' :)
  have h4 : RaisesDegreeBy 3 (b * a') := (hb.mul ha' :)
  have h5 : RaisesDegreeBy 3 (b * b') := RaisesDegreeBy.mono (by omega) (hb.mul hb' :)
  exact ((h1.add h2).add ((h3.add h4).add h5))

/-- Up to degree three, an operator acts on a generator through its terms of first and second
order. -/
theorem HasExpansion.coeff_apply_gen {T a b : Module.End K (Ass K X)} (h : HasExpansion T a b)
    (x : X) {w : List X} (hw : w.length < 4) :
    coeff w (T (gen x)) = coeff w (gen x) + coeff w (a (gen x)) + coeff w (b (gen x)) := by
  have h3 := mem_degreeGE_iff_coeff.mp (h.2.2 1 (gen x) (gen_mem_degreeGE_one x)) w (by omega)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, map_sub, map_add]
    at h3
  linear_combination h3

/-- Up to degree two, an operator acts on a generator through its term of first order. -/
theorem HasExpansion.coeff_apply_gen_of_length_lt_three {T a b : Module.End K (Ass K X)}
    (h : HasExpansion T a b) (x : X) {w : List X} (hw : w.length < 3) :
    coeff w (T (gen x)) = coeff w (gen x) + coeff w (a (gen x)) := by
  have h2 := mem_degreeGE_iff_coeff.mp (h.2.1 1 (gen x) (gen_mem_degreeGE_one x)) w (by omega)
  rw [h.coeff_apply_gen x (by omega), h2, add_zero]

/-- The terms of first and second order of the tangential automorphism `exp u` are `u` and
`u ^ 2 / 2`. -/
theorem hasExpansion_tanExp {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    HasExpansion (tanExp a) (tupleDer a) ((2 : K)⁻¹ • (tupleDer a * tupleDer a)) := by
  have hu : RaisesDegreeBy 1 (tupleDer a) := raisesDegree_tupleDer a
  have huu : RaisesDegreeBy 2 (tupleDer a * tupleDer a) := (hu.mul hu :)
  refine ⟨hu, huu.smul _, fun m f hf => ?_⟩
  have h1 := tanExp_sub_sum_mem_degreeGE a f (3 + m)
  rw [Finset.sum_range_add] at h1
  have h2 : ∑ k ∈ Finset.range m, ((3 + k).factorial : K)⁻¹ • (tupleDer a ^ (3 + k)) f ∈
      degreeGE (gradedPart K (Fin n)) (3 + m) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (degreeGE_antitone (by omega) (tupleDer_pow_mem_degreeGE a (3 + k) hf))
  have h3 := Submodule.add_mem _ h1 h2
  rw [show 3 + m = m + 3 by omega] at h3
  convert h3 using 1
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.smul_apply, Module.End.mul_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_succ, pow_zero, one_mul, Nat.factorial, Nat.cast_one, inv_one, one_smul, zero_add,
    mul_one]
  abel

/-- The term of first order of the value of a series `Φ(A, B)` with constant term `1` at two
operators that raise degrees: the coefficients of `A` and `B` times the two operators. The
term of second order is not made explicit. -/
theorem hasExpansion_opEval {N : Fin 2 → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    {Φ : Ass K (Fin 2)} (h0 : coeff [] Φ = 1) :
    HasExpansion (opEval Φ N) (coeff [0] Φ • N 0 + coeff [1] Φ • N 1)
      (opEval Φ N - (1 + (coeff [0] Φ • N 0 + coeff [1] Φ • N 1))) := by
  have ha : RaisesDegreeBy 1 (coeff [0] Φ • N 0 + coeff [1] Φ • N 1) :=
    RaisesDegreeBy.add (RaisesDegreeBy.smul _ (hN 0)) (RaisesDegreeBy.smul _ (hN 1))
  refine ⟨ha, ?_, ?_⟩
  · have hΨ : Φ - (1 + (coeff [0] Φ • gen 0 + coeff [1] Φ • gen 1)) ∈
        degreeGE (gradedPart K (Fin 2)) 2 := by
      rw [mem_degreeGE_iff_coeff]
      intro w hw
      match w, hw with
      | [], _ => simp [coeff_one, coeff_gen, h0]
      | [z], _ => fin_cases z <;> simp [coeff_one, coeff_gen]
    have h := raisesDegreeBy_opEval hN hΨ
    rwa [opEval_sub hN, opEval_add hN, opEval_one, opEval_add hN, opEval_smul, opEval_smul,
      opEval_gen, opEval_gen] at h
  · have e : opEval Φ N - (1 + (coeff [0] Φ • N 0 + coeff [1] Φ • N 1) +
        (opEval Φ N - (1 + (coeff [0] Φ • N 0 + coeff [1] Φ • N 1)))) = 0 :=
      LinearMap.ext fun f => by simp
    rw [e]
    exact raisesDegreeBy_zero 3

/-- The terms of first and second order of the value at two operators that raise degrees of a
series `Φ(A, B) = 1 + c (A B - B A) + ⋯` without terms of degree one, whose term of degree two is
a multiple of the commutator: the first vanishes, the second is `c` times the commutator of the
operators. -/
theorem hasExpansion_opEval_of_coeff {N : Fin 2 → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) {Φ : Ass K (Fin 2)} (h0 : coeff [] Φ = 1)
    (hA : coeff [0] Φ = 0) (hB : coeff [1] Φ = 0) (hAA : coeff [0, 0] Φ = 0)
    (hBB : coeff [1, 1] Φ = 0) (hBA : coeff [1, 0] Φ = -coeff [0, 1] Φ) :
    HasExpansion (opEval Φ N) 0 (coeff [0, 1] Φ • (N 0 * N 1 - N 1 * N 0)) := by
  have h01 : RaisesDegreeBy 2 (N 0 * N 1) := (RaisesDegreeBy.mul (hN 0) (hN 1) :)
  have h10 : RaisesDegreeBy 2 (N 1 * N 0) := (RaisesDegreeBy.mul (hN 1) (hN 0) :)
  refine ⟨raisesDegreeBy_zero 1, (h01.sub h10).smul _, ?_⟩
  have hΨ : Φ - (1 + coeff [0, 1] Φ • (gen 0 * gen 1 - gen 1 * gen 0)) ∈
      degreeGE (gradedPart K (Fin 2)) 3 := by
    rw [mem_degreeGE_iff_coeff]
    intro w hw
    match w, hw with
    | [], _ => simp [coeff_one, coeff_gen_mul, h0]
    | [z], _ => fin_cases z <;> simp [coeff_one, coeff_gen_mul, coeff_gen, hA, hB]
    | [z, z'], _ =>
      fin_cases z <;> fin_cases z' <;>
        simp [coeff_one, coeff_gen_mul, coeff_gen, hAA, hBB, hBA]
  have h := raisesDegreeBy_opEval hN hΨ
  rw [opEval_sub hN, opEval_add hN, opEval_one, opEval_smul, opEval_sub hN, opEval_mul hN,
    opEval_mul hN, opEval_gen, opEval_gen] at h
  have e : opEval Φ N - (1 + 0 + coeff [0, 1] Φ • (N 0 * N 1 - N 1 * N 0)) =
      opEval Φ N - (1 + coeff [0, 1] Φ • (N 0 * N 1 - N 1 * N 0)) :=
    LinearMap.ext fun f => by simp
  rw [e]
  exact h

/-- If two operators agree, their terms of first order agree on the generators up to degree
two. -/
theorem HasExpansion.coeff_eq_of_sub_eq_zero {L a b R a' b' : Module.End K (Ass K X)}
    (hL : HasExpansion L a b) (hR : HasExpansion R a' b') (h : L - R = 0) (x : X) {w : List X}
    (hw : w.length < 3) : coeff w (a (gen x)) = coeff w (a' (gen x)) := by
  have h1 := congrArg (fun T : Module.End K (Ass K X) => coeff w (T (gen x))) h
  simp only [LinearMap.sub_apply, map_sub, LinearMap.zero_apply, map_zero,
    hL.coeff_apply_gen_of_length_lt_three x hw, hR.coeff_apply_gen_of_length_lt_three x hw] at h1
  linear_combination h1

/-- If two operators agree, their terms of first and second order agree on the generators up to
degree three. -/
theorem HasExpansion.coeff_add_eq_of_sub_eq_zero {L a b R a' b' : Module.End K (Ass K X)}
    (hL : HasExpansion L a b) (hR : HasExpansion R a' b') (h : L - R = 0) (x : X) {w : List X}
    (hw : w.length < 4) :
    coeff w (a (gen x)) + coeff w (b (gen x)) = coeff w (a' (gen x)) + coeff w (b' (gen x)) := by
  have h1 := congrArg (fun T : Module.End K (Ass K X) => coeff w (T (gen x))) h
  simp only [LinearMap.sub_apply, map_sub, LinearMap.zero_apply, map_zero,
    hL.coeff_apply_gen x hw, hR.coeff_apply_gen x hw] at h1
  linear_combination h1

end Ass

end KV
