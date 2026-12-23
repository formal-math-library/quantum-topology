import Canon.Lemmas.KashiwaraVergne.MapCoeffBasic
import Canon.Lemmas.KashiwaraVergne.BaseChange
import Canon.Lemmas.KashiwaraVergne.StrandSum

/-!
# Tuples of series, the cocycle `j` and the operator `τ` under maps of the coefficients

An additive map `φ` between two fields acts on the coefficients of the members of a tuple of
noncommutative formal series (`KV.mapTuple φ`). This file shows that this action

* is additive and keeps `KV.tder`, the starting degrees and the homogeneous tuples
  (`KV.mapTuple_mem_tder`, `KV.mapTuple_mem_tupleDegGE`, `KV.mapTuple_mem_tupleHom`);
* commutes with the maps of tuples attached to partial maps of strands (`KV.mapTuple_ins`),
  with the series of the divergence (`KV.mapCoeff_divRep`) and with the differential
  `KV.deltaTwo` (`KV.mapCoeff_deltaTwo`);
* for a homomorphism of fields, commutes with the series of the cocycle `j`
  (`KV.mapCoeff_jacRep`), with the Campbell–Hausdorff variant of the differential
  (`KV.mapCoeff_chDeltaTwo`) and with the operator `τ(exp u)` (`KV.mapCoeff_tau_tanExp`).

It also records that `τ(exp u)` is a filtered algebra map (`KV.isFilteredAlgHom_tau_tanExp`).
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [Field L] {m n : ℕ}

/-- The coefficientwise map of tuples is additive. -/
theorem mapTuple_add (φ : K →+ L) (a b : Fin n → Ass K (Fin n)) :
    mapTuple φ (a + b) = mapTuple φ a + mapTuple φ b :=
  funext fun k => map_add (mapCoeff φ) (a k) (b k)

/-- The coefficientwise map of tuples commutes with differences. -/
theorem mapTuple_sub (φ : K →+ L) (a b : Fin n → Ass K (Fin n)) :
    mapTuple φ (a - b) = mapTuple φ a - mapTuple φ b :=
  funext fun k => map_sub (mapCoeff φ) (a k) (b k)

/-- Additive maps of the coefficients send `KV.tder K n` to `KV.tder L n`. -/
theorem mapTuple_mem_tder [CharZero K] [CharZero L] (φ : K →+ L) {a : Fin n → Ass K (Fin n)}
    (ha : a ∈ tder K n) : mapTuple φ a ∈ tder L n := by
  refine mem_tder_iff.mpr fun k => ⟨Ass.mapCoeff_mem_lie φ (mem_tder_iff.mp ha k).1, ?_⟩
  rw [mapTuple_apply, Ass.coeff_mapCoeff, (mem_tder_iff.mp ha k).2, map_zero]

/-- Additive maps of the coefficients keep the starting degrees of the members of a tuple. -/
theorem mapTuple_mem_tupleDegGE (φ : K →+ L) {a : Fin n → Ass K (Fin n)} {d : ℕ}
    (ha : a ∈ tupleDegGE K n d) : mapTuple φ a ∈ tupleDegGE L n d :=
  mem_tupleDegGE_iff.mpr fun k => Ass.mapCoeff_mem_degreeGE φ (mem_tupleDegGE_iff.mp ha k)

/-- Additive maps of the coefficients send tuples of homogeneous series of degree `d` to
tuples of homogeneous series of degree `d`. -/
theorem mapTuple_mem_tupleHom (φ : K →+ L) {a : Fin n → Ass K (Fin n)} {d : ℕ}
    (ha : a ∈ tupleHom K n d) : mapTuple φ a ∈ tupleHom L n d :=
  mem_tupleHom_iff.mpr fun k => Ass.mapCoeff_mem_homPart φ (mem_tupleHom_iff.mp ha k)

/-- Additive maps of the coefficients commute with the maps of tuples attached to partial maps
of strands. -/
theorem mapTuple_ins (φ : K →+ L) (s : Fin n → Option (Fin m)) (a : Fin m → Ass K (Fin m)) :
    mapTuple φ (ins s a) = ins s (mapTuple φ a) := by
  funext i
  rw [mapTuple_apply]
  cases h : s i with
  | none => rw [ins_apply_of_eq_none a h, ins_apply_of_eq_none _ h, map_zero]
  | some j =>
    rw [ins_apply_of_eq_some a h, ins_apply_of_eq_some _ h, Ass.mapCoeff_subst_strandSum,
      mapTuple_apply]

/-- Additive maps of the coefficients commute with the series `∑ k, x_k (∂_k a_k)` of a
tuple. -/
theorem mapCoeff_divRep (φ : K →+ L) (a : Fin n → Ass K (Fin n)) :
    mapCoeff φ (divRep a) = divRep (mapTuple φ a) := by
  rw [divRep_apply, divRep_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ass.mapCoeff_gen_mul, Ass.mapCoeff_partialDeriv, mapTuple_apply]

/-- Additive maps of the coefficients commute with the differential
`f ↦ f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y)`. -/
theorem mapCoeff_deltaTwo (φ : K →+ L) (f : Ass K (Fin 2)) :
    mapCoeff φ (deltaTwo f) = deltaTwo (mapCoeff φ f) := by
  rw [deltaTwo_apply, deltaTwo_apply, ← strandSum_none_zero_one (K := K),
    ← strandSum_zero_zero_one (K := K), ← strandSum_zero_one_one (K := K),
    ← strandSum_zero_one_none (K := K), ← strandSum_none_zero_one (K := L),
    ← strandSum_zero_zero_one (K := L), ← strandSum_zero_one_one (K := L),
    ← strandSum_zero_one_none (K := L), map_sub, map_add, map_sub, Ass.mapCoeff_subst_strandSum,
    Ass.mapCoeff_subst_strandSum, Ass.mapCoeff_subst_strandSum, Ass.mapCoeff_subst_strandSum]

/-- The coefficientwise map of a pair of series, member by member. -/
private theorem mapCoeff_pair {X : Type*} [Finite X] (φ : K →+ L) (u v : Ass K X) :
    (fun x => mapCoeff φ ((![u, v] : Fin 2 → Ass K X) x)) = ![mapCoeff φ u, mapCoeff φ v] := by
  funext l
  fin_cases l <;> rfl

variable [CharZero K] [CharZero L]

/-- Ring homomorphisms of the coefficients commute with the series
`∑ m, u ^ m (∑ k, x_k (∂_k a_k)) / (m + 1)!` of a tuple. -/
theorem mapCoeff_jacRep (ι : K →+* L) (a : Fin n → Ass K (Fin n)) :
    mapCoeff ι.toAddMonoidHom (jacRep a) = jacRep (mapTuple ι.toAddMonoidHom a) := by
  rw [jacRep, jacRep, Ass.mapCoeff_sum]
  congr 1
  funext j
  rw [Ass.mapCoeff_smul, mapCoeff_tupleDer_pow, mapCoeff_divRep, map_inv₀, map_natCast]

/-- Ring homomorphisms of the coefficients commute with the map
`f ↦ f(y, z) - f(ch(x, y), z) + f(x, ch(y, z)) - f(x, y)`. -/
theorem mapCoeff_chDeltaTwo (ι : K →+* L) (f : Ass K (Fin 2)) :
    mapCoeff ι.toAddMonoidHom (chDeltaTwo f) = chDeltaTwo (mapCoeff ι.toAddMonoidHom f) := by
  have hg : ∀ k : Fin 3, mapCoeff ι.toAddMonoidHom (gen k : Ass K (Fin 3)) = gen k :=
    fun k => Ass.mapCoeff_gen (map_one ι) k
  have h0 : ∀ k : Fin 3, coeff [] (gen k : Ass K (Fin 3)) = 0 :=
    fun k => coeff_nil_of_mem_lie (gen_mem_lie k)
  rw [chDeltaTwo_apply, chDeltaTwo_apply, map_sub, map_add, map_sub, Ass.mapCoeff_subst,
    Ass.mapCoeff_subst, Ass.mapCoeff_subst, Ass.mapCoeff_subst, mapCoeff_pair, mapCoeff_pair,
    mapCoeff_pair, mapCoeff_pair, Ass.mapCoeff_ch ι (h0 0) (h0 1),
    Ass.mapCoeff_ch ι (h0 1) (h0 2), hg, hg, hg]

/-- Ring homomorphisms of the coefficients commute with the operator `τ(exp u)`. -/
theorem mapCoeff_tau_tanExp (ι : K →+* L) (a : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)) :
    mapCoeff ι.toAddMonoidHom (tau (tanExp a) f) =
      tau (tanExp (mapTuple ι.toAddMonoidHom a)) (mapCoeff ι.toAddMonoidHom f) := by
  have hg : ∀ k : Fin 2, mapCoeff ι.toAddMonoidHom (gen k : Ass K (Fin 2)) = gen k :=
    fun k => Ass.mapCoeff_gen (map_one ι) k
  have er : mapTuple ι.toAddMonoidHom (![gen 1, 0] : Fin 2 → Ass K (Fin 2)) = ![gen 1, 0] :=
    (mapCoeff_pair ι.toAddMonoidHom (gen 1) 0).trans (by rw [hg, map_zero])
  have et : mapTuple ι.toAddMonoidHom (-(1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) =
      -(1 / 2 : L) • ![gen 1, gen 0] := by
    have hc : ι.toAddMonoidHom (-(1 / 2 : K)) = -(1 / 2 : L) := by
      change ι (-(1 / 2 : K)) = -(1 / 2 : L)
      rw [map_neg, map_div₀, map_one, map_ofNat]
    funext l
    fin_cases l
    · exact (Ass.mapCoeff_smul ι _ (gen 1)).trans (by rw [hg]; exact congrArg (· • gen 1) hc)
    · exact (Ass.mapCoeff_smul ι _ (gen 0)).trans (by rw [hg]; exact congrArg (· • gen 0) hc)
  simp only [tau, Module.End.mul_apply]
  rw [mapCoeff_tanExp, Ass.mapCoeff_subst, mapCoeff_tanExp, Ass.mapCoeff_subst, mapCoeff_tanExp,
    er, et, mapCoeff_pair, hg, hg]

/-- The operator `τ(exp u)` is a filtered algebra map. -/
theorem isFilteredAlgHom_tau_tanExp (a : Fin 2 → Ass K (Fin 2)) :
    IsFilteredAlgHom (tau (tanExp a)) :=
  ((isFilteredAlgHom_tanExp _).comp (((isFilteredAlgHom_subst _).comp
    (isFilteredAlgHom_tanExp a)).comp (isFilteredAlgHom_subst _))).comp
    (isFilteredAlgHom_tanExp _)

end KV
