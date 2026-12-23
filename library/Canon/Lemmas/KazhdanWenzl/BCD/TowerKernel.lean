/-
The generators of a tower with the relations of Tuba and Wenzl: the map from the algebra of
Birman, Wenzl and Murakami, the values of the trace on it, and its kernel.
-/
import Canon.Lemmas.BMW.MinusSpan
import Canon.Lemmas.KazhdanWenzl.BCD.Tower
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The kernels of the generators of two towers

* `TubaWenzl.Tower.genHom`: for a tower `T` with the parameters `P`, the algebra map from
  `BWMAlgebra k P.r P.d (-P.eta) n` that carries the generators to the crossings and cups over
  caps of the tower, with its values `genHom_incl`, `genHom_gLast`, `genHom_eLast`.
* `TubaWenzl.Tower.exists_trace_genHom`: the trace takes the same values on the generators of any
  two towers with the same parameters, so that (`TubaWenzl.Tower.genHom_eq_zero_of_eq_zero`) a
  relation between the generators of one tower holds in every nondegenerate tower in which they
  generate.
* `TubaWenzl.Tower.genHom_surjective_of_finrank_le`: a tower whose levels have at most the
  dimensions of a nondegenerate generated tower with the same parameters is generated.
* `TubaWenzl.Tower.genHom_eq_zero_iff`: two nondegenerate generated towers with the same
  parameters have generators with the same kernels.
-/

namespace TubaWenzl

open BWMAlgebra (gLast gLastInv eLast)

universe u v v'

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

namespace Tower

/-- The crossing of the strands `i`, `i + 1` at the level `n`, and `1` when there is no such
crossing. -/
def gAt : ∀ n, ℕ → (A n)ˣ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, i => if i = n then T.g n
      else Units.map (T.incl (n + 1) : A (n + 1) →* A (n + 2)) (gAt (n + 1) i)

/-- The cup over a cap of the strands `i`, `i + 1` at the level `n`, and `1` when there is no such
element. -/
def eAt : ∀ n, ℕ → A n
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, i => if i = n then T.e n else T.incl (n + 1) (eAt (n + 1) i)

/-- The crossing on the last two strands. -/
theorem gAt_last (n : ℕ) : T.gAt (n + 2) n = T.g n := if_pos rfl

/-- The cup over a cap on the last two strands. -/
theorem eAt_last (n : ℕ) : T.eAt (n + 2) n = T.e n := if_pos rfl

/-- Away from the last two strands the crossings come from the level below. -/
theorem coe_gAt_succ {n i : ℕ} (h : i + 2 ≤ n) :
    (T.gAt (n + 1) i : A (n + 1)) = T.incl n (T.gAt n i) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gAt, if_neg (by omega)]
  rfl

/-- Away from the last two strands the inverse crossings come from the level below. -/
theorem coe_gAt_inv_succ {n i : ℕ} (h : i + 2 ≤ n) :
    (((T.gAt (n + 1) i)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) =
      T.incl n ((T.gAt n i)⁻¹ : (A n)ˣ) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gAt, if_neg (by omega)]
  rfl

/-- Away from the last two strands the cups over caps come from the level below. -/
theorem eAt_succ {n i : ℕ} (h : i + 2 ≤ n) : T.eAt (n + 1) i = T.incl n (T.eAt n i) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [eAt, if_neg (by omega)]

/-- The last crossing and cup over a cap commute with the generators two levels below. -/
theorem commute_last {n i : ℕ} (h : i + 2 ≤ n) :
    Commute (T.gAt (n + 2) i : A (n + 2)) (T.g n : A (n + 2)) ∧
      Commute (T.gAt (n + 2) i : A (n + 2)) (T.e n) ∧
      Commute (T.eAt (n + 2) i) (T.g n : A (n + 2)) ∧ Commute (T.eAt (n + 2) i) (T.e n) := by
  rw [T.coe_gAt_succ (by omega), T.coe_gAt_succ h, T.eAt_succ (by omega), T.eAt_succ h]
  exact ⟨(T.commute_g n _).symm, (T.commute_e n _).symm, (T.commute_g n _).symm,
    (T.commute_e n _).symm⟩

/-- The relations of two neighbouring generators. -/
theorem neighbour_relations {n : ℕ} : ∀ {i : ℕ}, i + 3 ≤ n →
    (T.gAt n i : A n) * T.gAt n (i + 1) * T.gAt n i =
        T.gAt n (i + 1) * T.gAt n i * T.gAt n (i + 1) ∧
      T.eAt n i * T.eAt n (i + 1) * T.eAt n i = T.eAt n i ∧
      T.eAt n (i + 1) * T.eAt n i * T.eAt n (i + 1) = T.eAt n (i + 1) ∧
      (T.gAt n i : A n) * T.gAt n (i + 1) * T.eAt n i = T.eAt n (i + 1) * T.eAt n i ∧
      (T.gAt n (i + 1) : A n) * T.gAt n i * T.eAt n (i + 1) = T.eAt n i * T.eAt n (i + 1) ∧
      T.eAt n i * T.gAt n (i + 1) * T.gAt n i = T.eAt n i * T.eAt n (i + 1) ∧
      T.eAt n (i + 1) * T.gAt n i * T.gAt n (i + 1) = T.eAt n (i + 1) * T.eAt n i ∧
      T.eAt n i * T.gAt n (i + 1) * T.eAt n i = (P.r : k) • T.eAt n i ∧
      T.eAt n (i + 1) * T.gAt n i * T.eAt n (i + 1) = (P.r : k) • T.eAt n (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    by_cases h : i + 2 = n
    · subst h
      have hg : (T.gAt (i + 2 + 1) (i + 1) : A (i + 2 + 1)) = T.g (i + 1) :=
        congrArg Units.val (T.gAt_last (i + 1))
      have he : T.eAt (i + 2 + 1) (i + 1) = T.e (i + 1) := T.eAt_last (i + 1)
      rw [T.coe_gAt_succ le_rfl, T.eAt_succ le_rfl, gAt_last, eAt_last, hg, he]
      exact ⟨T.braid i, T.e_e_e' i, T.e_e_e i, T.g_g_e i, T.g_g_e' i, T.e_g_g i, T.e_g_g' i,
        T.e_g_e' i, T.e_g_e i⟩
    · rw [T.coe_gAt_succ (i := i) (by omega), T.eAt_succ (i := i) (by omega),
        T.coe_gAt_succ (i := i + 1) (by omega), T.eAt_succ (i := i + 1) (by omega)]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih (i := i) (by omega)
      simp only [← map_mul, ← map_smul, h1, h2, h3, h4, h5, h6, h7, h8, h9, and_self]

/-- The relations of one generator. -/
theorem single_relations {n : ℕ} : ∀ {i : ℕ}, i + 2 ≤ n →
    T.eAt n i * T.eAt n i = P.d • T.eAt n i ∧
      (T.gAt n i : A n) - ((T.gAt n i)⁻¹ : (A n)ˣ) = -P.eta • (T.eAt n i - 1) ∧
      (T.gAt n i : A n) * T.eAt n i = (P.r : k)⁻¹ • T.eAt n i ∧
      T.eAt n i * T.gAt n i = (P.r : k)⁻¹ • T.eAt n i := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    by_cases h : i + 1 = n
    · subst h
      rw [gAt_last, eAt_last]
      exact ⟨T.e_mul_e i, by rw [T.skein, neg_smul, ← smul_neg, neg_sub], T.g_mul_e i,
        T.e_mul_g i⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih (i := i) (by omega)
      rw [T.coe_gAt_succ (i := i) (by omega), T.eAt_succ (i := i) (by omega),
        T.coe_gAt_inv_succ (i := i) (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← map_mul, h1, map_smul]
      · rw [← map_sub, h2, map_smul, map_sub, map_one]
      · rw [← map_mul, h3, map_smul]
      · rw [← map_mul, h4, map_smul]

/-- Distant generators commute. -/
theorem distant_relations {n : ℕ} : ∀ {i j : ℕ}, i + 2 ≤ j → j + 2 ≤ n →
    Commute (T.gAt n i : A n) (T.gAt n j : A n) ∧ Commute (T.gAt n i : A n) (T.eAt n j) ∧
      Commute (T.eAt n i) (T.gAt n j : A n) ∧ Commute (T.eAt n i) (T.eAt n j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i j hij hj
    by_cases h : j + 1 = n
    · subst h
      rw [gAt_last, eAt_last]
      exact T.commute_last hij
    · obtain ⟨h1, h2, h3, h4⟩ := ih (i := i) hij (show j + 2 ≤ n by omega)
      rw [T.coe_gAt_succ (i := i) (by omega), T.eAt_succ (i := i) (by omega),
        T.coe_gAt_succ (i := j) (by omega), T.eAt_succ (i := j) (by omega)]
      exact ⟨h1.map _, h2.map _, h3.map _, h4.map _⟩

/-- The generators of a tower satisfy the relations of the algebra of Birman, Wenzl and
Murakami. -/
theorem relations (n : ℕ) : BWMAlgebra.Relations P.r P.d (-P.eta)
    (fun i : Fin (n - 1) => T.gAt n i) (fun i : Fin (n - 1) => T.eAt n i) := by
  have hlt : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ n := fun i => by omega
  have hinv : ((P.r⁻¹ : kˣ) : k) = (P.r : k)⁻¹ := Units.val_inv_eq_inv_val P.r
  have hdist : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 →
      (i.val + 3 ≤ n ∧ j.val = i.val + 1) ∨ (j.val + 3 ≤ n ∧ i.val = j.val + 1) := fun i j h => by
    have := hlt i
    have := hlt j
    rcases le_total i.val j.val with h' | h'
    · rw [Nat.dist_eq_sub_of_le h'] at h
      omega
    · rw [Nat.dist_eq_sub_of_le_right h'] at h
      omega
  refine ⟨fun i => (T.single_relations (hlt i)).1, fun i j hij => ?_,
    fun i j hij => (T.distant_relations hij (hlt j)).1, fun i j hij => ?_,
    fun i j hij => (T.distant_relations hij (hlt j)).2.2.2, fun i j hij => ?_, fun i j hij => ?_,
    fun i j hij => ?_, fun i => (T.single_relations (hlt i)).2.1, fun i => ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · have h := hlt j
    simp only [← hij]
    exact (T.neighbour_relations (show (i : ℕ) + 3 ≤ n by omega)).1
  · rcases le_total i.val j.val with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hij
      exact (T.distant_relations (show (i : ℕ) + 2 ≤ j by omega) (hlt j)).2.1
    · rw [Nat.dist_eq_sub_of_le_right h] at hij
      exact (T.distant_relations (show (j : ℕ) + 2 ≤ i by omega) (hlt i)).2.2.1.symm
  · rcases hdist i j hij with ⟨h, e⟩ | ⟨h, e⟩ <;> simp only [e]
    exacts [(T.neighbour_relations h).2.1, (T.neighbour_relations h).2.2.1]
  · rcases hdist i j hij with ⟨h, e⟩ | ⟨h, e⟩ <;> simp only [e]
    exacts [(T.neighbour_relations h).2.2.2.1, (T.neighbour_relations h).2.2.2.2.1]
  · rcases hdist i j hij with ⟨h, e⟩ | ⟨h, e⟩ <;> simp only [e]
    exacts [(T.neighbour_relations h).2.2.2.2.2.1, (T.neighbour_relations h).2.2.2.2.2.2.1]
  · rw [hinv]
    exact (T.single_relations (hlt i)).2.2.1
  · rw [hinv]
    exact (T.single_relations (hlt i)).2.2.2
  · rcases hdist i j hij with ⟨h, e⟩ | ⟨h, e⟩ <;> simp only [e]
    exacts [(T.neighbour_relations h).2.2.2.2.2.2.2.1, (T.neighbour_relations h).2.2.2.2.2.2.2.2]

/-- The algebra map from the algebra of Birman, Wenzl and Murakami on `n` strands to the level
`n` of a tower. -/
def genHom (n : ℕ) : BWMAlgebra k P.r P.d (-P.eta) n →ₐ[k] A n :=
  BWMAlgebra.lift (T.relations n)

/-- The value of `genHom` on a crossing. -/
theorem genHom_g (n : ℕ) (i : Fin (n - 1)) :
    T.genHom n (BWMAlgebra.g P.r P.d (-P.eta) i : BWMAlgebra k P.r P.d (-P.eta) n) =
      T.gAt n i :=
  BWMAlgebra.lift_g _ i

/-- The value of `genHom` on a cup over a cap. -/
theorem genHom_e (n : ℕ) (i : Fin (n - 1)) :
    T.genHom n (BWMAlgebra.e P.r P.d (-P.eta) i) = T.eAt n i :=
  BWMAlgebra.lift_e _ i

/-- `genHom` carries the maps of the tower of algebras to the maps of the tower. -/
theorem genHom_incl (n : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) n) :
    T.genHom (n + 1) (BWMAlgebra.ι x) = T.incl n (T.genHom n x) := by
  have key : (T.genHom (n + 1)).comp BWMAlgebra.ι = (T.incl n).comp (T.genHom n) := by
    refine BWMAlgebra.algHom_ext (fun i => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, BWMAlgebra.incl_g, genHom_g, genHom_g,
        Fin.val_castLE, T.coe_gAt_succ (show (i : ℕ) + 2 ≤ n by omega)]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, BWMAlgebra.incl_e, genHom_e, genHom_e,
        Fin.val_castLE, T.eAt_succ (show (i : ℕ) + 2 ≤ n by omega)]
  exact DFunLike.congr_fun key x

/-- `genHom` carries the last crossing to the last crossing. -/
theorem genHom_gLast (n : ℕ) : T.genHom (n + 2) (gLast P.r P.d (-P.eta) n) = T.g n := by
  rw [gLast, genHom_g]
  exact congrArg Units.val (T.gAt_last n)

/-- `genHom` carries the last cup over a cap to the last cup over a cap. -/
theorem genHom_eLast (n : ℕ) : T.genHom (n + 2) (eLast P.r P.d (-P.eta) n) = T.e n := by
  rw [eLast, genHom_e]
  exact T.eAt_last n

variable {A' : ℕ → Type v'} [∀ n, Ring (A' n)] [∀ n, Algebra k (A' n)] (T' : Tower P A')

/-- The traces of two towers with the same parameters take the same values on the generators. -/
theorem exists_trace_genHom : ∀ (n : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) n),
    ∃ c : k, T.trace n (T.genHom n x) = algebraMap k (A 0) c ∧
      T'.trace n (T'.genHom n x) = algebraMap k (A' 0) c
  | 0, x => by
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) zero_le_one x
    exact ⟨c, by simp [Tower.trace], by simp [Tower.trace]⟩
  | 1, x => by
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl x
    refine ⟨P.d * c, ?_, ?_⟩
    · change T.cond 0 (T.genHom 1 (algebraMap k _ c)) = _
      rw [AlgHom.commutes, ← (T.incl 0).commutes, cond_incl, map_mul, ← Algebra.smul_def]
    · change T'.cond 0 (T'.genHom 1 (algebraMap k _ c)) = _
      rw [AlgHom.commutes, ← (T'.incl 0).commutes, cond_incl, map_mul, ← Algebra.smul_def]
  | n + 2, x => by
    induction x using BWMAlgebra.induction_last with
    | hone u v =>
      obtain ⟨c, h, h'⟩ := exists_trace_genHom (n + 1) (u * v)
      refine ⟨P.d * c, ?_, ?_⟩
      · change T.trace (n + 1) (T.cond (n + 1) _) = _
        rw [← map_mul, genHom_incl, cond_incl, map_smul, h, map_mul, ← Algebra.smul_def]
      · change T'.trace (n + 1) (T'.cond (n + 1) _) = _
        rw [← map_mul, genHom_incl, cond_incl, map_smul, h', map_mul, ← Algebra.smul_def]
    | hg u v =>
      obtain ⟨c, h, h'⟩ := exists_trace_genHom (n + 1) (u * v)
      refine ⟨(P.r : k) * c, ?_, ?_⟩
      · change T.trace (n + 1) (T.cond (n + 1) _) = _
        rw [map_mul (T.genHom (n + 2)), map_mul (T.genHom (n + 2)), genHom_incl, genHom_incl,
          genHom_gLast, mul_assoc, cond_mul_left,
          cond_mul_right, cond_g, smul_one_mul, mul_smul_comm, ← map_mul, map_smul, h, map_mul,
          ← Algebra.smul_def]
      · change T'.trace (n + 1) (T'.cond (n + 1) _) = _
        rw [map_mul (T'.genHom (n + 2)), map_mul (T'.genHom (n + 2)), genHom_incl, genHom_incl,
          genHom_gLast, mul_assoc, cond_mul_left,
          cond_mul_right, cond_g, smul_one_mul, mul_smul_comm, ← map_mul, map_smul, h', map_mul,
          ← Algebra.smul_def]
    | he u v =>
      obtain ⟨c, h, h'⟩ := exists_trace_genHom (n + 1) (u * v)
      refine ⟨c, ?_, ?_⟩
      · change T.trace (n + 1) (T.cond (n + 1) _) = _
        rw [map_mul (T.genHom (n + 2)), map_mul (T.genHom (n + 2)), genHom_incl, genHom_incl,
          genHom_eLast, mul_assoc, cond_mul_left,
          cond_mul_right, cond_e, one_mul, ← map_mul, h]
      · change T'.trace (n + 1) (T'.cond (n + 1) _) = _
        rw [map_mul (T'.genHom (n + 2)), map_mul (T'.genHom (n + 2)), genHom_incl, genHom_incl,
          genHom_eLast, mul_assoc, cond_mul_left,
          cond_mul_right, cond_e, one_mul, ← map_mul, h']
    | hadd x y hx hy =>
      obtain ⟨c, h, h'⟩ := hx
      obtain ⟨c₁, h₁, h₁'⟩ := hy
      exact ⟨c + c₁, by rw [map_add, map_add, h, h₁, map_add],
        by rw [map_add, map_add, h', h₁', map_add]⟩
    | hsmul s x hx =>
      obtain ⟨c, h, h'⟩ := hx
      exact ⟨s * c, by rw [map_smul, map_smul, h, map_mul, ← Algebra.smul_def],
        by rw [map_smul, map_smul, h', map_mul, ← Algebra.smul_def]⟩

/-- A relation between the generators of a tower holds in every nondegenerate tower with the same
parameters that is generated by them, when the bottom level of the first is not zero. -/
theorem genHom_eq_zero_of_eq_zero (hinj : Function.Injective (algebraMap k (A 0)))
    (hnd : T'.IsNondegenerate) (hgen : ∀ n, Function.Surjective (T'.genHom n)) {n : ℕ}
    {x : BWMAlgebra k P.r P.d (-P.eta) n} (hx : T.genHom n x = 0) : T'.genHom n x = 0 := by
  refine hnd.2.2 n _ fun b => ?_
  obtain ⟨y, rfl⟩ := hgen n b
  obtain ⟨c, h, h'⟩ := T.exists_trace_genHom T' n (x * y)
  rw [map_mul, hx, zero_mul, map_zero, eq_comm, map_eq_zero_iff _ hinj] at h
  rw [← map_mul, h', h, map_zero]

/-- Two nondegenerate towers with the same parameters, generated by their generators, have
generators with the same kernels. -/
theorem genHom_eq_zero_iff (hnd : T.IsNondegenerate) (hnd' : T'.IsNondegenerate)
    (hgen : ∀ n, Function.Surjective (T.genHom n))
    (hgen' : ∀ n, Function.Surjective (T'.genHom n)) (n : ℕ)
    (x : BWMAlgebra k P.r P.d (-P.eta) n) : T.genHom n x = 0 ↔ T'.genHom n x = 0 :=
  ⟨T.genHom_eq_zero_of_eq_zero T' hnd.1.injective hnd' hgen',
    T'.genHom_eq_zero_of_eq_zero T hnd'.1.injective hnd hgen⟩

/-- A tower whose levels are at most as large as those of a nondegenerate tower with the same
parameters that is generated by its generators is generated by its generators. -/
theorem genHom_surjective_of_finrank_le [∀ n, Module.Finite k (A n)]
    (hinj : Function.Injective (algebraMap k (A 0))) (hnd : T'.IsNondegenerate)
    (hgen : ∀ n, Function.Surjective (T'.genHom n))
    (hle : ∀ n, Module.finrank k (A n) ≤ Module.finrank k (A' n)) (n : ℕ) :
    Function.Surjective (T.genHom n) := by
  have hker : LinearMap.ker (T.genHom n).toLinearMap ≤ LinearMap.ker (T'.genHom n).toLinearMap :=
    fun x hx => T.genHom_eq_zero_of_eq_zero T' hinj hnd hgen hx
  let f : LinearMap.range (T.genHom n).toLinearMap →ₗ[k] A' n :=
    (Submodule.liftQ _ (T'.genHom n).toLinearMap hker).comp
      (T.genHom n).toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hf : Function.Surjective f := fun b => by
    obtain ⟨y, rfl⟩ := hgen n b
    exact ⟨(T.genHom n).toLinearMap.quotKerEquivRange (Submodule.Quotient.mk y), by simp [f]⟩
  have : LinearMap.range (T.genHom n).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      ((hle n).trans (LinearMap.finrank_le_finrank_of_surjective hf)))
  exact LinearMap.range_eq_top.mp this

/-- The levels of a generated tower are reached by the algebras of Birman, Wenzl and Murakami. -/
theorem genHom_surjective_of_isGenerated (h : T.IsGenerated)
    (h0 : Function.Surjective (algebraMap k (A 0))) : ∀ n, Function.Surjective (T.genHom n)
  | 0, a => by
    obtain ⟨c, rfl⟩ := h0 a
    exact ⟨algebraMap k _ c, AlgHom.commutes _ c⟩
  | 1, a => by
    obtain ⟨b, rfl⟩ := h.1 a
    obtain ⟨c, rfl⟩ := h0 b
    exact ⟨algebraMap k _ c, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | n + 2, a => by
    have ha : a ∈ LinearMap.range (T.genHom (n + 2)).toLinearMap := by
      refine (Submodule.span_le.mpr ?_) ((h.2 n).symm ▸ Submodule.mem_top (x := a))
      rintro x ⟨u, v, hx⟩
      obtain ⟨u, rfl⟩ := genHom_surjective_of_isGenerated h h0 (n + 1) u
      obtain ⟨v, rfl⟩ := genHom_surjective_of_isGenerated h h0 (n + 1) v
      rcases hx with rfl | rfl | rfl
      · exact ⟨BWMAlgebra.ι u * BWMAlgebra.ι v, by simp [genHom_incl]⟩
      · exact ⟨BWMAlgebra.ι u * gLast P.r P.d (-P.eta) n * BWMAlgebra.ι v,
          by simp [genHom_incl, genHom_g, gAt_last]⟩
      · exact ⟨BWMAlgebra.ι u * eLast P.r P.d (-P.eta) n * BWMAlgebra.ι v,
          by simp [genHom_incl, genHom_e, eAt_last]⟩
    exact ha

end Tower

end TubaWenzl
