/-
The levels of the spin model.
-/
import Canon.Lemmas.FurtherTheory.SpinModel.Local
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The levels of the spin model

An element of the level `k` is a function of `k` spins: those of the shaded regions that meet the
top edge, and those of the other ones that meet the bottom edge.  So the level `2 m` is the algebra
of all matrices on the `m`-tuples of spins, and the level `2 m + 1` is its tensor product with the
functions on the spins.

## Main definitions

* `FurtherTheory.SpinModel.kernelOp`: the operator with a given function of spins.

## Main results

* `FurtherTheory.SpinModel.range_kernelOp`: these operators are the level.
* `FurtherTheory.SpinModel.finrank_level`: the dimension of the level `k`.
-/

open PlanarAlgebraB

noncomputable section

namespace FurtherTheory.SpinModel

variable {K : Type*} [CommRing K] {I : Type*}

/-- The first entries of a sequence replaced by a tuple. -/
def fill {m : ℕ} (β : Fin m → I) (r : ℕ → I) : ℕ → I :=
  fun n => if h : n < m then β ⟨n, h⟩ else r n

/-- The operator given by a function `x` of the spins of `M` regions above and of `m` regions below:
the first `m` regions change their spins. -/
def kernelOp [Fintype I] {M m : ℕ} :
    ((Fin M → I) × (Fin m → I) → K) →ₗ[K] Module.End K ((ℕ → I) → K) where
  toFun x :=
    { toFun := fun f r => ∑ β : Fin m → I, x (fun i => r i, β) * f (fill β r)
      map_add' := fun f g => funext fun r => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => funext fun r => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, RingHom.id_apply] }
  map_add' x y := LinearMap.ext fun f => funext fun r => by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun f => funext fun r => by
    simp [Finset.mul_sum, mul_assoc]

theorem kernelOp_apply [Fintype I] {M m : ℕ} (x : (Fin M → I) × (Fin m → I) → K)
    (f : (ℕ → I) → K) (r : ℕ → I) :
    kernelOp x f r = ∑ β : Fin m → I, x (fun i => r i, β) * f (fill β r) :=
  rfl

theorem fill_eq_glue {m : ℕ} (u r : ℕ → I) :
    fill (fun i : Fin m => u i) r = glue m u (tail m r) := by
  funext n
  simp only [fill, glue, tail]
  split_ifs <;> first | rfl | exact congrArg r (by omega)

theorem glue_tail (m : ℕ) (r : ℕ → I) : glue m r (tail m r) = r := by
  funext n
  simp only [glue, tail]
  split_ifs <;> first | rfl | exact congrArg r (by omega)

/-- The function that tells whether a sequence begins with a tuple. -/
def mark [DecidableEq I] {m : ℕ} (β : Fin m → I) (u : ℕ → I) : K :=
  if (fun i : Fin m => u i) = β then 1 else 0

/-- An operator that keeps an entry only sees the functions at sequences with this entry. -/
theorem KeepsLast.congr {m : ℕ} {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K} (hT : KeepsLast m m T)
    {f g : (ℕ → I) → K} {r : ℕ → I} (h : ∀ u : ℕ → I, u m = r m → f u = g u) : T f r = T g r := by
  classical
  have hf : ∀ f : (ℕ → I) → K, T f r = T (fun u => (if u m = r m then 1 else 0) * f u) r :=
    fun f => by rw [hT (fun c => if c = r m then 1 else 0) f r, if_pos rfl, one_mul]
  rw [hf f, hf g]
  refine congrArg (T · r) (funext fun u => ?_)
  split_ifs with hu
  · rw [h u hu]
  · rw [zero_mul, zero_mul]

/-- A local operator that keeps the last entry does not change the entries from `m` on. -/
theorem apply_glue {M m : ℕ} (hM : M = m ∨ M = m + 1) {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K}
    (h : IsLocal M M T) (h' : KeepsLast m m T) (f : (ℕ → I) → K) (r : ℕ → I) :
    T (fun u => f (glue m u (tail m r))) r = T f r := by
  rcases hM with rfl | rfl
  · rw [h, glue_tail]
  · refine Eq.trans ?_ ((h f r (tail (m + 1) r)).trans (congrArg (T f) (glue_tail _ r)))
    refine h'.congr fun u hu => congrArg f (funext fun n => ?_)
    simp only [glue, tail]
    split_ifs <;> first | rfl | omega | exact congrArg r (by omega) | skip
    obtain rfl : n = m := by omega
    rw [hu]
    exact congrArg r (by omega)

variable [Fintype I] [DecidableEq I]

/-- The function of spins of a local operator. -/
theorem exists_kernelOp_eq [Nonempty I] {M m : ℕ} (hM : M = m ∨ M = m + 1)
    {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K} (h : IsLocal M M T) (h' : KeepsLast m m T) :
    ∃ x : (Fin M → I) × (Fin m → I) → K, kernelOp x = T := by
  let c : ℕ → I := fun _ => Classical.arbitrary I
  refine ⟨fun p => T (mark p.2) (fill p.1 c), LinearMap.ext fun f => funext fun r => ?_⟩
  have hx (β : Fin m → I) : T (mark β) (fill (fun i : Fin M => r i) c) = T (mark β) r := by
    rw [fill_eq_glue, ← h]
    refine congrArg (T · r) (funext fun u => ?_)
    have hu : (fun i : Fin m => glue M u (tail M c) i) = fun i : Fin m => u i :=
      funext fun i => if_pos (by have := i.2; omega)
    rw [mark, mark, hu]
  have hf : (fun u => f (glue m u (tail m r))) = ∑ β : Fin m → I, f (fill β r) • mark β := by
    funext u
    rw [Finset.sum_apply, ← fill_eq_glue]
    simp [mark]
  rw [kernelOp_apply, ← apply_glue hM h h' f r, hf, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg (f (fill β r) * ·) (hx β)

/-- Different functions of spins give different operators. -/
theorem kernelOp_injective [Nonempty I] {M m : ℕ} :
    Function.Injective (kernelOp (K := K) (I := I) (M := M) (m := m)) := by
  let c : ℕ → I := fun _ => Classical.arbitrary I
  have key : ∀ (x : (Fin M → I) × (Fin m → I) → K) (p : (Fin M → I) × (Fin m → I)),
      kernelOp x (mark p.2) (fill p.1 c) = x p := fun x p => by
    have h₁ : (fun i : Fin M => fill p.1 c i) = p.1 := funext fun i => dif_pos i.2
    have h₂ : ∀ β : Fin m → I, (fun i : Fin m => fill β (fill p.1 c) i) = β := fun β =>
      funext fun i => dif_pos i.2
    rw [kernelOp_apply, h₁]
    simp [mark, h₂]
  exact fun x y h => funext fun p => by rw [← key x p, h, key y p]

variable {t t' : K}

/-- The state sum of a tangle lies in the level. -/
theorem wordOp_mem_level (htt : t * t' = 1) {k : ℕ} {w : List (Slice (Label K I))}
    (hw : Valid false k w k) : wordOp t t' false w ∈ level I htt k :=
  ⟨MonoidAlgebra.of K _ (TangleB.ofWord w hw), evalAlg_of htt _⟩

/-- A box on a string lies in the level. -/
theorem boxOp_mem_level (htt : t * t' = 1) {k j : ℕ} (hj : j + j + 1 ≤ k) (x : I → K) :
    boxOp x j ∈ level I htt k := by
  have hs : shade false (j + j) = false := by
    rw [shade_false]
    exact decide_eq_false (by omega)
  have h : Valid false k [(Slice.box (j + j) (⟨x, rfl⟩ : Label K I 1) : Slice (Label K I))] k :=
    ⟨⟨hj, hs⟩, show k - 1 + 1 = k by omega⟩
  have e : before false (j + j + 1) = j := by
    change (j + j + 1) / 2 = j
    omega
  have := wordOp_mem_level htt h
  change boxOp x (before false (j + j + 1)) ∈ _ at this
  rwa [e] at this

/-- The end of a region and the start of a new one in its place lie in the level. -/
theorem endOp_comp_startOp_mem_level (htt : t * t' = 1) {k j : ℕ} (hj : j + j + 2 ≤ k) :
    endOp t j ∘ₗ startOp t j ∈ level I htt k := by
  have hs : shade false (j + j) = false := by
    rw [shade_false]
    exact decide_eq_false (by omega)
  have h := valid_cup_cap (L := Label K I) false hj
  have e : before false (j + j) = j := by
    change (j + j) / 2 = j
    omega
  have := wordOp_mem_level htt h
  change (if shade false (j + j) then _ else _) ∘ₗ (if shade false (j + j) then _ else _) ∈ _
    at this
  rw [hs, e] at this
  exact this

/-- A new spin in the region `m`: a function is evaluated with the spin changed from `a` to `b`. -/
theorem exists_site_mem_level (htt : t * t' = 1) {k m : ℕ} (hm : m + m + 2 ≤ k) (a b : I) :
    ∃ T ∈ level I htt k, ∀ (f : (ℕ → I) → K) (r : ℕ → I),
      T f r = (if r m = a then 1 else 0) * f (put m b (drop m r)) := by
  let T : Module.End K ((ℕ → I) → K) := boxOp (fun c => if c = a then 1 else 0) m *
    (endOp t m ∘ₗ startOp t m) * boxOp (fun c => if c = b then 1 else 0) m
  have hT : T ∈ level I htt k := mul_mem (mul_mem (boxOp_mem_level htt (by omega) _)
    (endOp_comp_startOp_mem_level htt hm)) (boxOp_mem_level htt (by omega) _)
  refine ⟨(t' * t') • T, Subalgebra.smul_mem _ hT _, fun f r => ?_⟩
  have h : ∀ c, put m c (drop m r) m = c := fun c => (if_neg (lt_irrefl m)).trans (if_pos rfl)
  have e : T f r = (if r m = a then 1 else 0) * (t * (t * f (put m b (drop m r)))) := by
    simp only [T, Module.End.mul_apply, LinearMap.comp_apply, boxOp_apply, endOp_apply,
      startOp_apply, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [LinearMap.smul_apply, Pi.smul_apply, e, smul_eq_mul]
  linear_combination (if r m = a then (1 : K) else 0) * f (put m b (drop m r)) *
    (t * t' + 1) * htt

/-- The matrix units: a function is evaluated with the first `m` spins changed from `α` to `β`. -/
theorem exists_unit_mem_level (htt : t * t' = 1) {k m : ℕ} (hm : m + m ≤ k) (α β : ℕ → I) :
    ∃ T ∈ level I htt k, ∀ (f : (ℕ → I) → K) (r : ℕ → I),
      T f r = (if ∀ i < m, r i = α i then 1 else 0) * f (glue m β (tail m r)) := by
  induction m with
  | zero =>
    refine ⟨1, one_mem _, fun f r => ?_⟩
    have h : glue 0 β (tail 0 r) = r := funext fun n => congrArg r (Nat.zero_add n)
    simp [h]
  | succ m ih =>
    obtain ⟨T, hT, h⟩ := ih (by omega)
    obtain ⟨T', hT', h'⟩ := exists_site_mem_level (k := k) (m := m) htt (by omega) (α m) (β m)
    refine ⟨T * T', mul_mem hT hT', fun f r => ?_⟩
    have h₁ : glue m β (tail m r) m = r m := (if_neg (lt_irrefl m)).trans (congrArg r (by omega))
    have h₂ : put m (β m) (drop m (glue m β (tail m r))) = glue (m + 1) β (tail (m + 1) r) :=
      funext fun n => by
        simp only [put, drop, glue, tail]
        split_ifs <;>
          first | rfl | omega | exact congrArg r (by omega) | exact congrArg β (by omega)
    have h₃ : (∀ i < m + 1, r i = α i) ↔ (∀ i < m, r i = α i) ∧ r m = α m := by
      simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
    rw [Module.End.mul_apply, h, h', h₁, h₂, if_congr h₃ rfl rfl, ← mul_assoc]
    by_cases h₄ : ∀ i < m, r i = α i
    · rw [if_pos h₄, one_mul, if_congr (and_iff_right h₄) rfl rfl]
    · rw [if_neg h₄, zero_mul, zero_mul, if_neg fun h => h₄ h.1, zero_mul]

/-- The operator of a single tuple of spins. -/
theorem kernelOp_single {M m : ℕ} (p : (Fin M → I) × (Fin m → I)) (f : (ℕ → I) → K) (r : ℕ → I) :
    kernelOp (Pi.single p 1) f r =
      (if (fun i : Fin M => r i) = p.1 then 1 else 0) * f (fill p.2 r) := by
  rw [kernelOp_apply, Finset.sum_eq_single p.2]
  · simp [Pi.single_apply, Prod.ext_iff]
  · intro β _ hβ
    rw [Pi.single_eq_of_ne (fun h => hβ (congrArg Prod.snd h)), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype I] [DecidableEq I] in
/-- A sequence begins with a tuple exactly when its entries are those of the tuple. -/
theorem eq_tuple_iff {M : ℕ} (α : Fin M → I) (c r : ℕ → I) :
    (fun i : Fin M => r i) = α ↔ ∀ i < M, r i = fill α c i := by
  have hα : ∀ i (hi : i < M), fill α c i = α ⟨i, hi⟩ := fun i hi => dif_pos hi
  exact funext_iff.trans ⟨fun h i hi => (h ⟨i, hi⟩).trans (hα i hi).symm,
    fun h i => (h i i.2).trans (hα i i.2)⟩

/-- Each operator given by a function of spins lies in the level. -/
theorem kernelOp_mem_level [Nonempty I] (htt : t * t' = 1) {k M m : ℕ} (hM : M = m ∨ M = m + 1)
    (hk : M + m = k) (x : (Fin M → I) × (Fin m → I) → K) : kernelOp x ∈ level I htt k := by
  have hx : x = ∑ p, x p • Pi.single p 1 := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  refine sum_mem fun p _ => ?_
  rw [map_smul]
  refine Subalgebra.smul_mem _ ?_ _
  let c : ℕ → I := fun _ => Classical.arbitrary I
  obtain ⟨T, hT, h⟩ :=
    exists_unit_mem_level (k := k) (m := m) htt (by omega) (fill p.1 c) (fill p.2 c)
  have hf : ∀ r : ℕ → I, glue m (fill p.2 c) (tail m r) = fill p.2 r := fun r => by
    funext n
    simp only [glue, fill, tail]
    split_ifs <;> first | rfl | exact congrArg r (by omega)
  rcases hM with rfl | rfl
  · convert hT
    refine LinearMap.ext fun f => funext fun r => ?_
    rw [kernelOp_single, h, hf, if_congr (eq_tuple_iff p.1 c r) rfl rfl]
  · convert mul_mem hT (boxOp_mem_level (k := k) (j := m) htt (by omega)
      fun a => if a = fill p.1 c m then 1 else 0)
    refine LinearMap.ext fun f => funext fun r => ?_
    have h₁ : fill p.2 r m = r m := dif_neg (lt_irrefl m)
    have h₂ : (fun i : Fin (m + 1) => r i) = p.1 ↔
        (∀ i < m, r i = fill p.1 c i) ∧ r m = fill p.1 c m := by
      rw [eq_tuple_iff p.1 c r]
      simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
    rw [kernelOp_single, Module.End.mul_apply, h, hf, boxOp_apply, h₁, if_congr h₂ rfl rfl]
    by_cases h₃ : ∀ i < m, r i = fill p.1 c i
    · rw [if_pos h₃, one_mul, if_congr (and_iff_right h₃) rfl rfl]
    · rw [if_neg h₃, zero_mul, if_neg fun h => h₃ h.1, zero_mul]

/-- **The levels of the spin model**: the level `k` consists of the operators given by the functions
of `k` spins. -/
theorem range_kernelOp [Nonempty I] (htt : t * t' = 1) (k : ℕ) :
    LinearMap.range (kernelOp (K := K) (I := I) (M := (k + 1) / 2) (m := k / 2)) =
      Subalgebra.toSubmodule (level I htt k) := by
  have hM : (k + 1) / 2 = k / 2 ∨ (k + 1) / 2 = k / 2 + 1 := by omega
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact kernelOp_mem_level htt hM (by omega) x
  · rintro _ ⟨y, rfl⟩
    change evalAlg htt k y ∈ _
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact (map_zero (evalAlg (I := I) htt k)) ▸ zero_mem _
    | add f g hf hg => exact (map_add (evalAlg (I := I) htt k) f g) ▸ add_mem hf hg
    | single T c =>
      have e : evalAlg htt k (MonoidAlgebra.single T c) = c • eval htt false k T :=
        MonoidAlgebra.lift_single _ _ _
      rw [e]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨w, hw⟩ := T
      exact exists_kernelOp_eq hM (isLocal_wordOp t t' false hw) (keepsLast_wordOp t t' false hw)

/-- **The dimension of the levels**: with `Q` spins the level `k` has dimension `Q ^ k`. -/
theorem finrank_level {K : Type*} [Field K] [Nonempty I] {t t' : K} (htt : t * t' = 1) (k : ℕ) :
    Module.finrank K (level I htt k) = Fintype.card I ^ k := by
  have h : Module.finrank K (Subalgebra.toSubmodule (level I htt k)) = Fintype.card I ^ k := by
    rw [← range_kernelOp, LinearMap.finrank_range_of_inj kernelOp_injective,
      Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  exact h

end FurtherTheory.SpinModel

end
