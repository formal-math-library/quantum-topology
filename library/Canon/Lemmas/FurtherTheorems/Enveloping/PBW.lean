/-
The Poincaré–Birkhoff–Witt theorem over rings that contain the rational numbers.
-/
import Canon.Algebra.Lie.UniversalEnveloping.Symmetrization
import Canon.Lemmas.Coxeter.SymmetricGroup
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The Poincaré–Birkhoff–Witt theorem in characteristic zero

Let `L` be a Lie algebra over a commutative ring `R` that contains the rational numbers; `L` may
be any module.  The symmetrisation map from the symmetric algebra of `L` to the enveloping algebra
is bijective.

## Main results

* `FurtherTheorems.Enveloping.exists_leftInverse_symmetrization`: the symmetrisation has a linear left
  inverse.
* `FurtherTheorems.Enveloping.symmetrization_bijective`: the symmetrisation is bijective.

## Proof

A linear map from the enveloping algebra to a module `M` is a sequence of multilinear maps `φ n`
in `n` arguments of `L` with `φ (… x y …) = φ (… y x …) + φ (… [x, y] …)` for any two neighbours
(`sequences`, `evalEnveloping`).  For a given `φ (n + 1)` the right-hand side is an affine
involution of the multilinear maps in `n + 2` arguments (`act`).  By the Jacobi identity these
involutions satisfy the relations of the symmetric group, so they have a common fixed point, the
mean value of an orbit, and it can be chosen with any given symmetric part (`exists_rel`).  With
the products of the symmetric algebra as symmetric parts this gives the left inverse.
-/

namespace FurtherTheorems.Enveloping

open MultilinearMap Equiv

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- The vector `v` with the two entries at `k` and `k + 1` replaced by their bracket. -/
def merge {n : ℕ} (k : Fin (n + 1)) (v : Fin (n + 2) → L) : Fin (n + 1) → L :=
  Function.update (fun i => v (k.succ.succAbove i)) k ⁅v k.castSucc, v k.succ⁆

theorem merge_zero {n : ℕ} (x y : L) (v : Fin n → L) :
    merge 0 (Fin.cons x (Fin.cons y v : Fin (n + 1) → L)) = Fin.cons ⁅x, y⁆ v := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [merge]
  · simp only [merge, Fin.cons_succ]
    rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    rw [Fin.succ_succAbove_succ]
    simp

theorem merge_succ {n : ℕ} (k : Fin (n + 1)) (x : L) (v : Fin (n + 2) → L) :
    merge k.succ (Fin.cons x v) = Fin.cons x (merge k v) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [merge, Function.update_of_ne (Fin.succ_ne_zero k).symm]
  · simp only [merge, Fin.cons_succ]
    by_cases h : i = k
    · subst h
      rw [Function.update_self, Function.update_self, Fin.castSucc_succ, Fin.cons_succ]
    · rw [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective _ |>.ne h),
        Fin.succ_succAbove_succ, Fin.cons_succ]


/-- Changing an entry of `v` away from `k + 1` changes an entry of `merge k v`. -/
theorem merge_update {n : ℕ} (k : Fin (n + 1)) (v : Fin (n + 2) → L) (i : Fin (n + 1)) (x : L) :
    merge k (Function.update v (k.succ.succAbove i) x) =
      Function.update (merge k v) i (if i = k then ⁅x, v k.succ⁆ else x) := by
  have h0 : (fun j => Function.update v (k.succ.succAbove i) x (k.succ.succAbove j)) =
      Function.update (fun j => v (k.succ.succAbove j)) i x :=
    Function.update_comp_eq_of_injective v Fin.succAbove_right_injective i x
  have h1 : k.succ.succAbove k = k.castSucc := by simp
  rw [merge, h0, Function.update_of_ne (Fin.ne_succAbove k.succ i)]
  split_ifs with h
  · subst h
    rw [h1, Function.update_self, merge, Function.update_idem, Function.update_idem]
  · rw [merge, Function.update_of_ne, Function.update_comm h]
    rw [← h1]
    exact fun h' => h (Fin.succAbove_right_injective h').symm

/-- Changing the entry of `v` at `k + 1`. -/
theorem merge_update_succ {n : ℕ} (k : Fin (n + 1)) (v : Fin (n + 2) → L) (x : L) :
    merge k (Function.update v k.succ x) =
      Function.update (merge k v) k ⁅v k.castSucc, x⁆ := by
  have h0 : (fun j => Function.update v k.succ x (k.succ.succAbove j)) =
      fun j => v (k.succ.succAbove j) :=
    funext fun j => Function.update_of_ne (Fin.succAbove_ne k.succ j) _ _
  rw [merge, h0, Function.update_self, Function.update_of_ne, merge, Function.update_idem]
  exact Fin.castSucc_lt_succ.ne

/-- The multilinear map `c` with the bracket of two consecutive arguments inserted. -/
def contract {n : ℕ} (k : Fin (n + 1)) (c : MultilinearMap R (fun _ : Fin (n + 1) => L) M) :
    MultilinearMap R (fun _ : Fin (n + 2) => L) M :=
  .mk' (fun v => c (merge k v))
    (fun v i x y => by
      rcases Fin.eq_self_or_eq_succAbove k.succ i with rfl | ⟨i, rfl⟩
      · simp only [merge_update_succ, lie_add, MultilinearMap.map_update_add]
      · simp only [merge_update]
        split_ifs <;> simp only [add_lie, MultilinearMap.map_update_add])
    (fun v i r x => by
      rcases Fin.eq_self_or_eq_succAbove k.succ i with rfl | ⟨i, rfl⟩
      · simp only [merge_update_succ, lie_smul, MultilinearMap.map_update_smul]
      · simp only [merge_update]
        split_ifs <;> simp only [smul_lie, MultilinearMap.map_update_smul])


variable (R L M) in
/-- The multilinear maps in `n` arguments of `L` with values in `M`. -/
abbrev Form (n : ℕ) : Type _ := MultilinearMap R (fun _ : Fin n => L) M

/-- The affine operator on the multilinear maps in `n + 2` arguments that exchanges two consecutive
arguments and adds the value of `c` at their bracket. -/
def act {n : ℕ} (c : Form R L M (n + 1)) (k : Fin (n + 1)) (f : Form R L M (n + 2)) :
    Form R L M (n + 2) :=
  f.domDomCongr (swap k.castSucc k.succ) + contract k c

/-- The value of the affine operator. -/
theorem act_apply {n : ℕ} (c : Form R L M (n + 1)) (k : Fin (n + 1)) (f : Form R L M (n + 2))
    (v : Fin (n + 2) → L) :
    act c k f v = f (v ∘ swap k.castSucc k.succ) + c (merge k v) :=
  rfl

/-- The operator at the first two arguments. -/
theorem act_zero_cons {n : ℕ} (c : Form R L M (n + 1)) (f : Form R L M (n + 2)) (x y : L)
    (v : Fin n → L) :
    act c 0 f (Fin.cons x (Fin.cons y v : Fin (n + 1) → L)) =
      f (Fin.cons y (Fin.cons x v : Fin (n + 1) → L)) + c (Fin.cons ⁅x, y⁆ v) := by
  rw [act_apply, merge_zero]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp
  · simp [Fin.succ_zero_eq_one]
  · simp only [Function.comp_apply, Fin.castSucc_zero, Fin.cons_succ]
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))]
    simp

/-- The operator at two further arguments. -/
theorem curryLeft_act_succ {n : ℕ} (c : Form R L M (n + 2)) (k : Fin (n + 1))
    (f : Form R L M (n + 3)) (x : L) :
    (act c k.succ f).curryLeft x = act (c.curryLeft x) k (f.curryLeft x) := by
  ext v
  simp only [curryLeft_apply, act_apply, merge_succ]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Function.comp_apply, Fin.cons_zero]
    rw [swap_apply_of_ne_of_ne]
    · simp
    · rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm
    · exact (Fin.succ_ne_zero _).symm
  · simp only [Function.comp_apply, Fin.cons_succ, Fin.castSucc_succ]
    rw [← (Fin.succ_injective _).map_swap, Fin.cons_succ]


/-- Two multilinear maps are equal if they are equal after each first argument. -/
theorem ext_curryLeft {n : ℕ} {f f' : Form R L M (n + 1)}
    (h : ∀ x, f.curryLeft x = f'.curryLeft x) : f = f' :=
  MultilinearMap.ext fun v => by
    have := congr($(h (v 0)) (Fin.tail v))
    rwa [curryLeft_apply, curryLeft_apply, Fin.cons_self_tail] at this

/-- Two multilinear maps are equal if they are equal on all vectors with two first entries. -/
theorem ext_cons_cons {n : ℕ} {f f' : Form R L M (n + 2)}
    (h : ∀ x y (v : Fin n → L), f (Fin.cons x (Fin.cons y v : Fin (n + 1) → L)) =
      f' (Fin.cons x (Fin.cons y v : Fin (n + 1) → L))) : f = f' :=
  ext_curryLeft fun x => ext_curryLeft fun y => MultilinearMap.ext fun v => h x y v

/-- The operators are involutions. -/
theorem act_act {n : ℕ} (c : Form R L M (n + 1)) (k : Fin (n + 1)) (f : Form R L M (n + 2)) :
    act c k (act c k f) = f := by
  have hzero {n : ℕ} (c : Form R L M (n + 1)) (f : Form R L M (n + 2)) :
      act c 0 (act c 0 f) = f := ext_cons_cons fun x y v => by
    have h : c (Fin.cons ⁅y, x⁆ v) = - c (Fin.cons ⁅x, y⁆ v) := by
      rw [← lie_skew, ← curryLeft_apply, map_neg]; rfl
    rw [act_zero_cons, act_zero_cons, h, neg_add_cancel_right]
  induction n with
  | zero => rw [Fin.fin_one_eq_zero k, hzero]
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact hzero _ _
    | succ k => exact ext_curryLeft fun x => by rw [curryLeft_act_succ, curryLeft_act_succ, ih]

/-- The operator at the second and the third argument. -/
theorem act_one_cons {n : ℕ} (c : Form R L M (n + 2)) (f : Form R L M (n + 3)) (x y z : L)
    (v : Fin n → L) :
    act c (Fin.succ 0) f
        (Fin.cons x (Fin.cons y (Fin.cons z v : Fin (n + 1) → L) : Fin (n + 2) → L)) =
      f (Fin.cons x (Fin.cons z (Fin.cons y v : Fin (n + 1) → L) : Fin (n + 2) → L)) +
        c (Fin.cons x (Fin.cons ⁅y, z⁆ v : Fin (n + 1) → L)) := by
  rw [← curryLeft_apply, curryLeft_act_succ, act_zero_cons]
  rfl

/-- The braid relation at the first three arguments. -/
theorem act_braid_zero {n : ℕ} {c : Form R L M (n + 2)} {d : Form R L M (n + 1)}
    (h : act d 0 c = c) (f : Form R L M (n + 3)) :
    act c 0 (act c (Fin.succ 0) (act c 0 f)) =
      act c (Fin.succ 0) (act c 0 (act c (Fin.succ 0) f)) := by
  have hc (x y : L) (v : Fin n → L) : c (Fin.cons x (Fin.cons y v : Fin (n + 1) → L)) =
      c (Fin.cons y (Fin.cons x v : Fin (n + 1) → L)) + d (Fin.cons ⁅x, y⁆ v) := by
    rw [← act_zero_cons, h]
  refine ext_curryLeft fun x => ext_cons_cons fun y z v => ?_
  have h4 : d (Fin.cons ⁅x, ⁅y, z⁆⁆ v) =
      d (Fin.cons ⁅⁅x, y⁆, z⁆ v) + d (Fin.cons ⁅y, ⁅x, z⁆⁆ v) := by
    rw [leibniz_lie, ← curryLeft_apply, map_add]; rfl
  simp only [curryLeft_apply, act_zero_cons, act_one_cons]
  linear_combination (norm := module) hc y ⁅x, z⁆ v + hc ⁅x, y⁆ z v - hc x ⁅y, z⁆ v - h4


/-- The relations of a multilinear map `f` in `n + 2` arguments over one in `n + 1` arguments: the
exchange of two consecutive arguments changes `f` by `c` at their bracket. -/
def Rel {n : ℕ} (f : Form R L M (n + 2)) (c : Form R L M (n + 1)) : Prop :=
  ∀ k, act c k f = f

/-- The relations pass to the values at a first argument. -/
theorem Rel.curryLeft {n : ℕ} {f : Form R L M (n + 3)} {c : Form R L M (n + 2)} (h : Rel f c)
    (x : L) : Rel (f.curryLeft x) (c.curryLeft x) := fun k => by
  rw [← curryLeft_act_succ, h]

/-- The operator at the first two arguments commutes with those at the further arguments. -/
theorem act_comm_zero {n : ℕ} {c : Form R L M (n + 3)} {d : Form R L M (n + 2)} (l : Fin (n + 1))
    (h : act d 0 c = c) (hl : act d l.succ c = c) (f : Form R L M (n + 4)) :
    act c 0 (act c l.succ.succ f) = act c l.succ.succ (act c 0 f) := by
  refine ext_cons_cons fun x y v => ?_
  have h1 (w : Fin (n + 1) → L) : c (Fin.cons x (Fin.cons y w : Fin (n + 2) → L)) =
      c (Fin.cons y (Fin.cons x w : Fin (n + 2) → L)) + d (Fin.cons ⁅x, y⁆ w) := by
    rw [← act_zero_cons, h]
  have h2 : (c.curryLeft ⁅x, y⁆) v = act (d.curryLeft ⁅x, y⁆) l (c.curryLeft ⁅x, y⁆) v := by
    rw [← curryLeft_act_succ, hl]
  have key (x y : L) (v : Fin (n + 2) → L) (f : Form R L M (n + 4)) :
      act c l.succ.succ f (Fin.cons x (Fin.cons y v : Fin (n + 3) → L)) =
      f (Fin.cons x (Fin.cons y (v ∘ swap l.castSucc l.succ) : Fin (n + 3) → L)) +
        c (Fin.cons x (Fin.cons y (merge l v) : Fin (n + 2) → L)) := by
    rw [← curryLeft_apply, curryLeft_act_succ, ← curryLeft_apply, curryLeft_act_succ]
    rfl
  rw [act_apply] at h2
  simp only [curryLeft_apply] at h2
  rw [act_zero_cons, key, key, act_zero_cons, h1, h2]
  abel

/-- Operators at distant arguments commute. -/
theorem Rel.act_comm {n : ℕ} {c : Form R L M (n + 2)} {d : Form R L M (n + 1)} (h : Rel c d)
    (k l : Fin (n + 2)) (hkl : (k : ℕ) + 1 < l) (f : Form R L M (n + 3)) :
    act c k (act c l f) = act c l (act c k f) := by
  induction n with
  | zero => omega
  | succ n ih =>
    induction l using Fin.cases with
    | zero => simp at hkl
    | succ l =>
      induction k using Fin.cases with
      | zero =>
        induction l using Fin.cases with
        | zero => simp at hkl
        | succ l => exact act_comm_zero l (h 0) (h l.succ) f
      | succ k =>
        refine ext_curryLeft fun x => ?_
        simp only [curryLeft_act_succ]
        exact ih (h.curryLeft x) k l (by simpa using hkl) _

/-- Operators at neighbouring arguments satisfy the braid relation. -/
theorem Rel.act_braid {n : ℕ} {c : Form R L M (n + 2)} {d : Form R L M (n + 1)} (h : Rel c d)
    (k l : Fin (n + 2)) (hkl : (k : ℕ) + 1 = l) (f : Form R L M (n + 3)) :
    act c k (act c l (act c k f)) = act c l (act c k (act c l f)) := by
  have h0 {m : ℕ} {c : Form R L M (m + 2)} {d : Form R L M (m + 1)} (h : Rel c d)
      (l : Fin (m + 2)) (hl : 1 = (l : ℕ)) (f : Form R L M (m + 3)) :
      act c 0 (act c l (act c 0 f)) = act c l (act c 0 (act c l f)) := by
    rw [show l = Fin.succ 0 from Fin.ext hl.symm]
    exact act_braid_zero (h 0) f
  induction n with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact h0 h l (by simpa using hkl) f
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact h0 h l (by simpa using hkl) f
    | succ k =>
      induction l using Fin.cases with
      | zero => simp at hkl
      | succ l =>
        refine ext_curryLeft fun x => ?_
        simp only [curryLeft_act_succ]
        exact ih (h.curryLeft x) k l (by simpa using hkl) _

/-- The mean value of a multilinear map over all orders of its arguments. -/
noncomputable def mean [Algebra ℚ R] {n : ℕ} (f : Form R L M n) : Form R L M n :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ • ∑ σ : Perm (Fin n), f.domDomCongr σ

/-- The mean value is symmetric. -/
theorem mean_domDomCongr [Algebra ℚ R] {n : ℕ} (f : Form R L M n) (τ : Perm (Fin n)) :
    (mean f).domDomCongr τ = mean f := by
  have h : ∑ σ : Perm (Fin n), (f.domDomCongr σ).domDomCongr τ = ∑ σ, f.domDomCongr σ :=
    Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => (f.domDomCongr_mul σ τ).symm
  conv_rhs => rw [mean, ← h]
  ext v
  simp [mean]

/-- The mean value of a symmetric multilinear map. -/
theorem mean_eq_self [Algebra ℚ R] {n : ℕ} {f : Form R L M n}
    (h : ∀ τ : Perm (Fin n), f.domDomCongr τ = f) : mean f = f := by
  rw [mean, Finset.sum_congr rfl fun τ _ => h τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one, one_smul]

/-- If the operators satisfy the relations of the symmetric group, then they have a common fixed
point, the mean value of an orbit; it can be chosen with any given symmetric mean value. -/
theorem exists_rel [Algebra ℚ R] {n : ℕ} (c : Form R L M (n + 1))
    (hcomm : ∀ k l : Fin (n + 1), (k : ℕ) + 1 < l → ∀ f,
      act c k (act c l f) = act c l (act c k f))
    (hbraid : ∀ k l : Fin (n + 1), (k : ℕ) + 1 = l → ∀ f,
      act c k (act c l (act c k f)) = act c l (act c k (act c l f)))
    (p : Form R L M (n + 2)) (hp : ∀ τ : Perm (Fin (n + 2)), p.domDomCongr τ = p) :
    ∃ f, Rel f c ∧ mean f = p := by
  let T (k : Fin (n + 1)) : Perm (Form R L M (n + 2)) :=
    ⟨act c k, act c k, act_act c k, act_act c k⟩
  obtain ⟨φ, hφ⟩ := Perm.exists_lift_of_coxeter_relations T
    (fun k => Equiv.ext (act_act c k)) (fun k l h => Equiv.ext (hcomm k l h))
    (fun k l h => Equiv.ext (hbraid k l h))
  have hr : algebraMap ℚ R (Fintype.card (Perm (Fin (n + 2))) : ℚ)⁻¹ *
      (Fintype.card (Perm (Fin (n + 2))) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by simp), map_one]
  obtain ⟨f, hf⟩ : ∃ f, Rel f c := by
    refine ⟨algebraMap ℚ R (Fintype.card (Perm (Fin (n + 2))) : ℚ)⁻¹ • ∑ σ, φ σ 0, fun k => ?_⟩
    have h1 : ∑ σ, act c k (φ σ 0) = ∑ σ, φ σ 0 :=
      Fintype.sum_equiv (Equiv.mulLeft (swap k.castSucc k.succ)) _ _ fun σ => by
        rw [Equiv.coe_mulLeft, map_mul, hφ]
        rfl
    have h2 : (∑ σ, φ σ 0).domDomCongr (swap k.castSucc k.succ) +
        (Fintype.card (Perm (Fin (n + 2))) : R) • contract k c = ∑ σ, φ σ 0 := by
      refine Eq.trans ?_ h1
      simp only [act, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul R]
      congr 1
      exact _root_.map_sum (domDomCongrLinearEquiv R R L M (swap k.castSucc k.succ)) _ _
    conv_rhs => rw [← h2, smul_add, smul_smul, hr, one_smul]
    rfl
  have hadd (g g' : Form R L M (n + 2)) : mean (g + g') = mean g + mean g' := by
    have : ∀ σ : Perm (Fin (n + 2)), (g + g').domDomCongr σ = g.domDomCongr σ + g'.domDomCongr σ :=
      fun σ => rfl
    rw [mean, mean, mean, ← smul_add, ← Finset.sum_add_distrib]
    simp only [this]
  refine ⟨f + (p - mean f), fun k => ?_, ?_⟩
  · have h := hf k
    have h' : (f + (p - mean f)).domDomCongr (swap k.castSucc k.succ) =
        f.domDomCongr (swap k.castSucc k.succ) + (p.domDomCongr (swap k.castSucc k.succ) -
          (mean f).domDomCongr (swap k.castSucc k.succ)) := rfl
    rw [act] at h ⊢
    rw [h', hp, mean_domDomCongr, add_right_comm, h]
  · have h' : ∀ τ : Perm (Fin (n + 2)), (p - mean f).domDomCongr τ = p - mean f := fun τ => by
      have : (p - mean f).domDomCongr τ = p.domDomCongr τ - (mean f).domDomCongr τ := rfl
      rw [this, hp, mean_domDomCongr]
    rw [hadd, mean_eq_self h']
    abel


/-- For a symmetric multilinear map `p n` in each number `n` of arguments there are multilinear maps
with these mean values that satisfy the relations. -/
theorem exists_forms [Algebra ℚ R] (p : ∀ n, Form R L M n)
    (hp : ∀ n (τ : Perm (Fin n)), (p n).domDomCongr τ = p n) :
    ∃ φ : ∀ n, Form R L M n, (∀ n, Rel (φ (n + 2)) (φ (n + 1))) ∧ ∀ n, mean (φ n) = p n := by
  obtain ⟨f, hf, hf'⟩ := exists_rel (n := 0) (p 1) (fun k l h => by omega) (fun k l h => by omega)
    (p 2) (hp 2)
  let P (n : ℕ) := {q : Form R L M (n + 1) × Form R L M (n + 2) //
    Rel q.2 q.1 ∧ mean q.1 = p (n + 1) ∧ mean q.2 = p (n + 2)}
  have step (n : ℕ) (q : P n) : ∃ q' : P (n + 1), q'.1.1 = q.1.2 := by
    obtain ⟨f, hf, hf'⟩ := exists_rel q.1.2 q.2.1.act_comm q.2.1.act_braid (p (n + 3)) (hp _)
    exact ⟨⟨(q.1.2, f), hf, q.2.2.2, hf'⟩, rfl⟩
  choose s hs using step
  let q (n : ℕ) : P n := Nat.rec ⟨(p 1, f), hf, mean_eq_self (hp 1), hf'⟩ s n
  refine ⟨fun n => Nat.casesOn n (p 0) fun n => (q n).1.1, fun n => ?_, fun n => ?_⟩
  · have h := (q n).2.1
    rw [← hs] at h
    exact h
  · cases n with
    | zero => exact mean_eq_self (hp 0)
    | succ n => exact (q n).2.2.1

variable (R L M) in
/-- The sequences of multilinear maps, one in each number of arguments, that satisfy the
relations. -/
def sequences : Submodule R (∀ n, Form R L M n) where
  carrier := {φ | ∀ n, Rel (φ (n + 2)) (φ (n + 1))}
  zero_mem' n k := by ext; simp [act_apply]
  add_mem' {φ ψ} hφ hψ n k := by
    ext v
    have h1 := congr($(hφ n k) v)
    have h2 := congr($(hψ n k) v)
    simp only [act_apply] at h1 h2
    simp only [act_apply, Pi.add_apply, _root_.add_apply, ← h1, ← h2]
    abel
  smul_mem' r φ hφ n k := by
    ext v
    have h1 := congr($(hφ n k) v)
    simp only [act_apply] at h1
    simp only [act_apply, Pi.smul_apply, _root_.smul_apply, ← h1, smul_add]

/-- The operator on the sequences that puts `x` as the first argument. -/
def translate : L →ₗ[R] Module.End R (sequences R L M) where
  toFun x :=
    { toFun φ := ⟨fun n => (φ.1 (n + 1)).curryLeft x, fun n => (φ.2 (n + 1)).curryLeft x⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' x y := LinearMap.ext fun φ => Subtype.ext <| funext fun n =>
    map_add (φ.1 (n + 1)).curryLeft x y
  map_smul' r x := LinearMap.ext fun φ => Subtype.ext <| funext fun n =>
    map_smul (φ.1 (n + 1)).curryLeft r x


/-- The representation of the opposite Lie algebra on the sequences. -/
def translateLieHom : L →ₗ⁅R⁆ (Module.End R (sequences R L M))ᵐᵒᵖ where
  toLinearMap := (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ translate
  map_lie' {x y} := MulOpposite.unop_injective <| LinearMap.ext fun φ => Subtype.ext <|
    funext fun n => MultilinearMap.ext fun v => by
      have h := congr($(φ.2 n 0) (Fin.cons x (Fin.cons y v : Fin (n + 1) → L)))
      rw [act_zero_cons] at h
      exact eq_sub_of_add_eq' h

/-- A sequence of multilinear maps that satisfies the relations is a linear map on the enveloping
algebra. -/
def evalEnveloping (φ : sequences R L M) : UniversalEnvelopingAlgebra R L →ₗ[R] M where
  toFun u := ((UniversalEnvelopingAlgebra.lift R translateLieHom u).unop φ).1 0 Fin.elim0
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

/-- The value of the linear map at a product with an element of the Lie algebra on the left. -/
theorem evalEnveloping_ι_mul (φ : sequences R L M) (x : L) (u : UniversalEnvelopingAlgebra R L) :
    evalEnveloping φ (UniversalEnvelopingAlgebra.ι R x * u) =
      evalEnveloping (translate x φ) u := by
  change ((UniversalEnvelopingAlgebra.lift R translateLieHom (_ * u)).unop φ).1 0 Fin.elim0 = _
  rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The value of the linear map at a product of elements of the Lie algebra. -/
theorem evalEnveloping_prod (φ : sequences R L M) {n : ℕ} (v : Fin n → L) :
    evalEnveloping φ (List.ofFn fun i => UniversalEnvelopingAlgebra.ι R (v i)).prod = φ.1 n v := by
  induction n generalizing φ with
  | zero =>
    change ((UniversalEnvelopingAlgebra.lift R translateLieHom _).unop φ).1 0 Fin.elim0 = _
    rw [List.ofFn_zero, List.prod_nil, map_one, Subsingleton.elim v Fin.elim0]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, evalEnveloping_ι_mul, ih]
    exact congrArg (φ.1 (n + 1)) (Fin.cons_self_tail v)

/-- Linear maps on the tensor algebra are equal if they agree on all products of vectors. -/
theorem tensorAlgebra_ext {f g : TensorAlgebra R L →ₗ[R] M}
    (h : ∀ n (v : Fin n → L), f (TensorAlgebra.tprod R L n v) = g (TensorAlgebra.tprod R L n v)) :
    f = g := by
  have h1 : f ∘ₗ TensorAlgebra.ofDirectSum.toLinearMap =
      g ∘ₗ TensorAlgebra.ofDirectSum.toLinearMap :=
    DirectSum.linearMap_ext R fun n => PiTensorProduct.ext <| MultilinearMap.ext fun v => by
      simpa [DirectSum.lof_eq_of] using h n v
  ext t
  have h2 := LinearMap.congr_fun h1 (TensorAlgebra.toDirectSum t)
  simpa using h2

section Symmetrization

open UniversalEnvelopingAlgebra (symmetrization symmetrizationTensor symmetrizedProduct)

variable (R L) [Algebra ℚ R]

/-- The symmetrised product of `n` elements of the Lie algebra is the mean value of the product. -/
theorem symmetrizedProduct_eq_mean (n : ℕ) : symmetrizedProduct R L n =
    mean ((MultilinearMap.mkPiAlgebraFin R n _).compLinearMap
      fun _ => (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap) :=
  rfl

/-- The symmetrisation on the image of a product of vectors. -/
theorem symmetrization_algHom_tprod {n : ℕ} (v : Fin n → L) :
    symmetrization R L (SymmetricAlgebra.algHom R L (TensorAlgebra.tprod R L n v)) =
      symmetrizedProduct R L n v := by
  have h : (SymmetricAlgebra.lift ((RingCon.mkₐ R
      (UniversalEnvelopingAlgebra.symmetrizationCon R L)).toLinearMap ∘ₗ
      TensorAlgebra.ι R)).comp (SymmetricAlgebra.algHom R L) = RingCon.mkₐ R _ :=
    TensorAlgebra.hom_ext (LinearMap.ext fun x => SymmetricAlgebra.lift_ι_apply _ x)
  have h1 : symmetrization R L (SymmetricAlgebra.algHom R L (TensorAlgebra.tprod R L n v)) =
      symmetrizationTensor R L (TensorAlgebra.tprod R L n v) := by
    simp only [symmetrization, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply, h]
    rfl
  rw [h1]
  simp only [symmetrizationTensor, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, TensorAlgebra.toDirectSum_tensorPower_tprod]
  exact (DirectSum.toModule_lof R n _).trans (PiTensorProduct.lift.tprod _)

/-- **The Poincaré–Birkhoff–Witt theorem** over a commutative ring that contains the rational
numbers: the symmetrisation map from the symmetric algebra of a Lie algebra to its enveloping
algebra is injective. -/
theorem exists_leftInverse_symmetrization :
    ∃ Φ : UniversalEnvelopingAlgebra R L →ₗ[R] SymmetricAlgebra R L,
      Φ ∘ₗ symmetrization R L = LinearMap.id := by
  let p (n : ℕ) : Form R L (SymmetricAlgebra R L) n :=
    (MultilinearMap.mkPiAlgebra R (Fin n) _).compLinearMap fun _ => SymmetricAlgebra.ι R L
  obtain ⟨φ, hφ, hφ'⟩ := exists_forms p fun n τ => MultilinearMap.ext fun v =>
    Equiv.prod_comp τ fun i => SymmetricAlgebra.ι R L (v i)
  refine ⟨evalEnveloping ⟨φ, hφ⟩, ?_⟩
  have h : (evalEnveloping ⟨φ, hφ⟩ ∘ₗ symmetrization R L) ∘ₗ
      (SymmetricAlgebra.algHom R L).toLinearMap = (SymmetricAlgebra.algHom R L).toLinearMap :=
    tensorAlgebra_ext fun n v => by
      have h1 : evalEnveloping ⟨φ, hφ⟩ (symmetrizedProduct R L n v) = p n v := by
        rw [← hφ', symmetrizedProduct_eq_mean, mean, mean]
        simp only [_root_.smul_apply, _root_.sum_apply, map_smul, _root_.map_sum, domDomCongr_apply,
          compLinearMap_apply, mkPiAlgebraFin_apply]
        congr 2
        funext σ
        exact evalEnveloping_prod ⟨φ, hφ⟩ fun i => v (σ i)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [symmetrization_algHom_tprod, h1, TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn,
        List.prod_ofFn]
      rfl
  refine LinearMap.ext fun s => ?_
  obtain ⟨t, rfl⟩ := SymmetricAlgebra.algHom_surjective R L s
  exact LinearMap.congr_fun h t

/-- The products of `n` elements of the Lie algebra in the enveloping algebra. -/
noncomputable def product (n : ℕ) : Form R L (UniversalEnvelopingAlgebra R L) n :=
  (MultilinearMap.mkPiAlgebraFin R n _).compLinearMap
    fun _ => (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _).toLinearMap

omit [Algebra ℚ R] in
/-- A product with a given first factor. -/
theorem product_cons {n : ℕ} (x : L) (v : Fin n → L) : product R L (n + 1) (Fin.cons x v) =
    UniversalEnvelopingAlgebra.ι R x * product R L n v := by
  simp [product, List.ofFn_succ]

omit [Algebra ℚ R] in
/-- Exchanging two neighbours in a product changes it by the product with their bracket. -/
theorem rel_product (n : ℕ) : Rel (product R L (n + 2)) (product R L (n + 1)) := by
  have hzero (n : ℕ) : act (product R L (n + 1)) 0 (product R L (n + 2)) = product R L (n + 2) :=
    ext_cons_cons fun x y v => by
      rw [act_zero_cons, product_cons, product_cons, product_cons, product_cons, product_cons,
        LieHom.map_lie, LieRing.of_associative_ring_bracket]
      noncomm_ring
  intro k
  induction n with
  | zero => rw [Fin.fin_one_eq_zero k, hzero]
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact hzero _
    | succ k =>
      have hc (m : ℕ) (x : L) : (product R L (m + 1)).curryLeft x = (LinearMap.mulLeft R
          (UniversalEnvelopingAlgebra.ι R x)).compMultilinearMap (product R L m) :=
        MultilinearMap.ext fun v => product_cons R L x v
      refine ext_curryLeft fun x => ?_
      rw [curryLeft_act_succ, hc, hc]
      conv_rhs => rw [← ih k]
      ext v
      exact (mul_add (UniversalEnvelopingAlgebra.ι R x) _ _).symm

/-- The symmetrisation map is onto the enveloping algebra. -/
theorem symmetrization_surjective : Function.Surjective (symmetrization R L) := by
  let π := (LinearMap.range (symmetrization R L)).mkQ
  have hπ (n : ℕ) : π.compMultilinearMap (symmetrizedProduct R L n) = 0 :=
    MultilinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨_, symmetrization_algHom_tprod R L v⟩
  have hmean (n : ℕ) (h : ∀ τ : Perm (Fin n), (π.compMultilinearMap (product R L n)).domDomCongr τ =
      π.compMultilinearMap (product R L n)) : π.compMultilinearMap (product R L n) = 0 := by
    rw [← hπ, ← mean_eq_self h]
    ext v
    simp [mean, symmetrizedProduct, product]
  have h (n : ℕ) : π.compMultilinearMap (product R L n) = 0 := by
    induction n with
    | zero => exact hmean 0 fun τ => by rw [Subsingleton.elim τ 1]; rfl
    | succ n ih =>
      refine hmean _ fun τ => ?_
      cases n with
      | zero =>
        have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        rw [Subsingleton.elim τ 1]
        rfl
      | succ n =>
        have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin (n + 1) => swap i.castSucc i.succ) :=
          Perm.mclosure_swap_castSucc_succ (n + 1) ▸ Submonoid.mem_top τ
        induction hτ using Submonoid.closure_induction with
        | mem τ hτ =>
          obtain ⟨k, rfl⟩ := hτ
          have h1 := congrArg π.compMultilinearMap (rel_product R L n k)
          refine Eq.trans ?_ h1
          ext v
          have h2 := congr($ih (merge k v))
          simp only [LinearMap.compMultilinearMap_apply, act_apply, map_add,
            domDomCongr_apply] at h2 ⊢
          rw [h2]
          exact (add_zero _).symm
        | one => rfl
        | mul σ τ _ _ hσ hτ => rw [domDomCongr_mul, hτ, hσ]
  have h1 : π ∘ₗ (UniversalEnvelopingAlgebra.mkAlgHom R L).toLinearMap = 0 :=
    tensorAlgebra_ext fun n v => by
      have h2 := congr($(h n) v)
      simp only [LinearMap.compMultilinearMap_apply, product, compLinearMap_apply,
        mkPiAlgebraFin_apply] at h2
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, TensorAlgebra.tprod_apply,
        map_list_prod, List.map_ofFn]
      exact h2
  intro u
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom R L t = u := Quotient.mk_surjective u
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h1 t)

/-- **The Poincaré–Birkhoff–Witt theorem** over a commutative ring that contains the rational
numbers: the symmetrisation map from the symmetric algebra of a Lie algebra to its enveloping
algebra is bijective. -/
theorem symmetrization_bijective : Function.Bijective (symmetrization R L) := by
  obtain ⟨Φ, hΦ⟩ := exists_leftInverse_symmetrization R L
  exact ⟨Function.LeftInverse.injective fun s => LinearMap.congr_fun hΦ s,
    symmetrization_surjective R L⟩

end Symmetrization

end FurtherTheorems.Enveloping
