/-
Linear maps out of an enveloping algebra, prescribed on powers.
-/
import Canon.Lemmas.Coxeter.SymmetricGroup
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Linear maps out of an enveloping algebra

Let `L` be a Lie algebra over a commutative ring `R` that contains the rational numbers.  For every
linear map `j` from `L` to an associative algebra `A` there is a linear map from the enveloping
algebra of `L` to `A` that sends the power `x ^ n` of an element `x` of `L` to `j x ^ n`.  This is
the theorem of Poincaré, Birkhoff and Witt for an arbitrary Lie algebra, in the form in which it
compares the enveloping algebras of two Lie algebras with the same underlying module.

## Main results

* `FurtherTheorems.EtingofKazhdan.exists_linearMap_pow`: the linear map.

## Proof

A linear map out of the enveloping algebra is a sequence of multilinear maps `φ n` in `n` arguments
of `L` with `φ (… x y …) = φ (… y x …) + φ (… ⁅x, y⁆ …)`.  For a given `φ (n + 1)` the right-hand
side is an affine involution of the multilinear maps in `n + 2` arguments.  These involutions
satisfy the relations of the symmetric group, and they do not change the values at equal arguments.
So the mean value of the orbit of a multilinear map with the prescribed values at equal arguments
is a possible `φ (n + 2)`.
-/

universe u v w

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} {N : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N]

namespace PowerMap

/-- The bilinear map that sends `x`, `y` to the value of a linear map at `⁅x, y⁆`. -/
noncomputable def contract {M : Type*} [AddCommGroup M] [Module R M] :
    (L →ₗ[R] M) →ₗ[R] L →ₗ[R] L →ₗ[R] M where
  toFun f := (LieModule.toEnd R L L).toLinearMap.compr₂ f
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp

variable (R L N) in
/-- The multilinear maps in `n` arguments of `L` with values in `N`, one argument at a time,
together with their structure of a module. -/
noncomputable def Forms : ℕ → ModuleCat.{max v w} R
  | 0 => ModuleCat.of R (ULift.{v} N)
  | n + 1 => ModuleCat.of R (L →ₗ[R] Forms n)

/-- A multilinear map in `n + 1` arguments is a linear map to those in `n` arguments. -/
noncomputable def curry (n : ℕ) : Forms R L N (n + 1) ≃ₗ[R] L →ₗ[R] Forms R L N n :=
  LinearEquiv.refl R (L →ₗ[R] Forms R L N n)

/-- The multilinear map `f` with the element `x` as its first argument. -/
noncomputable def ap {n : ℕ} (f : Forms R L N (n + 1)) (x : L) : Forms R L N n :=
  curry n f x

/-- Two multilinear maps are equal if they are equal after each first argument. -/
theorem ext_ap {n : ℕ} {f f' : Forms R L N (n + 1)} (h : ∀ x, ap f x = ap f' x) : f = f' :=
  (curry n).injective (LinearMap.ext h)

/-- The exchange of two consecutive arguments of a multilinear map. -/
noncomputable def swapAt : (n : ℕ) → Fin (n + 1) → Forms R L N (n + 2) →ₗ[R] Forms R L N (n + 2)
  | 0, _ => (LinearMap.lflip (M := L) (N := L) (P := Forms R L N 0)).toLinearMap
  | n + 1, k => Fin.cases (LinearMap.lflip (M := L) (N := L) (P := Forms R L N (n + 1))).toLinearMap
      (fun k => (curry (n + 2)).symm.toLinearMap ∘ₗ
        (swapAt n k).compRight R ∘ₗ (curry (n + 2)).toLinearMap) k

/-- The insertion of the bracket of two consecutive arguments into a multilinear map. -/
noncomputable def contractAt :
    (n : ℕ) → Fin (n + 1) → Forms R L N (n + 1) →ₗ[R] Forms R L N (n + 2)
  | 0, _ => contract (M := Forms R L N 0)
  | n + 1, k => Fin.cases (contract (M := Forms R L N (n + 1)))
      (fun k => (curry (n + 2)).symm.toLinearMap ∘ₗ
        (contractAt n k).compRight R ∘ₗ (curry (n + 1)).toLinearMap) k

/-- The value at a first argument is additive in the multilinear map. -/
theorem ap_add {n : ℕ} (f f' : Forms R L N (n + 1)) (x : L) : ap (f + f') x = ap f x + ap f' x :=
  rfl

/-- A multilinear map is additive in its first argument. -/
theorem ap_apply_add {n : ℕ} (f : Forms R L N (n + 1)) (x y : L) :
    ap f (x + y) = ap f x + ap f y :=
  map_add (curry n f) x y

/-- A multilinear map vanishes at the first argument `0`. -/
theorem ap_apply_zero {n : ℕ} (f : Forms R L N (n + 1)) : ap f 0 = 0 :=
  map_zero (curry n f)

/-- A multilinear map at the negative of a first argument. -/
theorem ap_apply_neg {n : ℕ} (f : Forms R L N (n + 1)) (x : L) : ap f (-x) = -ap f x :=
  map_neg (curry n f) x

/-- A multilinear map is homogeneous in its first argument. -/
theorem ap_apply_smul {n : ℕ} (f : Forms R L N (n + 1)) (c : R) (x : L) :
    ap f (c • x) = c • ap f x :=
  map_smul (curry n f) c x

/-- The affine operator on the multilinear maps in `n + 2` arguments that exchanges two consecutive
arguments and adds the value of `c` at their bracket. -/
noncomputable def act (n : ℕ) (c : Forms R L N (n + 1)) (k : Fin (n + 1))
    (f : Forms R L N (n + 2)) : Forms R L N (n + 2) :=
  swapAt n k f + contractAt n k c

/-- The operator at the first two arguments. -/
theorem ap_act_zero {n : ℕ} (c : Forms R L N (n + 1)) (f : Forms R L N (n + 2)) (x y : L) :
    ap (ap (act n c 0 f) x) y = ap (ap f y) x + ap c ⁅x, y⁆ := by
  cases n <;> rfl

/-- The operator at two further arguments acts on the values at a first argument. -/
theorem ap_act_succ {n : ℕ} (c : Forms R L N (n + 2)) (k : Fin (n + 1)) (f : Forms R L N (n + 3))
    (x : L) : ap (act (n + 1) c k.succ f) x = act n (ap c x) k (ap f x) :=
  rfl

/-- The operators are involutions. -/
theorem act_act (n : ℕ) (c : Forms R L N (n + 1)) (k : Fin (n + 1)) (f : Forms R L N (n + 2)) :
    act n c k (act n c k f) = f := by
  have hzero (n : ℕ) (c : Forms R L N (n + 1)) (f : Forms R L N (n + 2)) :
      act n c 0 (act n c 0 f) = f := by
    refine ext_ap fun x => ext_ap fun y => ?_
    rw [ap_act_zero, ap_act_zero, ← lie_skew x y, ap_apply_neg, add_neg_cancel_right]
  induction n with
  | zero => rw [Fin.fin_one_eq_zero k, hzero]
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact hzero _ _ _
    | succ k => exact ext_ap fun x => by rw [ap_act_succ, ap_act_succ, ih]

/-- The operator at the second and the third argument. -/
theorem ap_act_one {n : ℕ} (c : Forms R L N (n + 2)) (f : Forms R L N (n + 3)) (x y z : L) :
    ap (ap (ap (act (n + 1) c (Fin.succ 0) f) x) y) z =
      ap (ap (ap f x) z) y + ap (ap c x) ⁅y, z⁆ := by
  rw [ap_act_succ, ap_act_zero]

/-- The braid relation at the first three arguments. -/
theorem act_braid_zero {n : ℕ} {c : Forms R L N (n + 2)} {d : Forms R L N (n + 1)}
    (h : act n d 0 c = c) (f : Forms R L N (n + 3)) :
    act (n + 1) c 0 (act (n + 1) c (Fin.succ 0) (act (n + 1) c 0 f)) =
      act (n + 1) c (Fin.succ 0) (act (n + 1) c 0 (act (n + 1) c (Fin.succ 0) f)) := by
  have hc (x y : L) : ap (ap c x) y = ap (ap c y) x + ap d ⁅x, y⁆ := by
    rw [← ap_act_zero d c x y, h]
  refine ext_ap fun x => ext_ap fun y => ext_ap fun z => ?_
  have h1 := hc x ⁅y, z⁆
  have h2 := hc y ⁅x, z⁆
  have h3 := hc ⁅x, y⁆ z
  have h4 := congrArg (ap d) (leibniz_lie x y z)
  rw [ap_apply_add] at h4
  rw [ap_act_zero, ap_add, ap_act_one, ap_act_zero, ap_add, ap_act_one, ap_act_zero, ap_add,
    ap_act_one]
  linear_combination (norm := module) h2 + h3 - h1 - h4

/-- The operator at the first two arguments commutes with those at the further arguments. -/
theorem act_comm_zero {n : ℕ} {c : Forms R L N (n + 3)} {d : Forms R L N (n + 2)} (l : Fin (n + 1))
    (h : act (n + 1) d 0 c = c) (hl : act (n + 1) d l.succ c = c) (f : Forms R L N (n + 4)) :
    act (n + 2) c 0 (act (n + 2) c l.succ.succ f) =
      act (n + 2) c l.succ.succ (act (n + 2) c 0 f) := by
  refine ext_ap fun x => ext_ap fun y => ?_
  have h1 : ap (ap c x) y = ap (ap c y) x + ap d ⁅x, y⁆ := by
    rw [← ap_act_zero d c x y, h]
  have h2 : act n (ap d ⁅x, y⁆) l (ap c ⁅x, y⁆) = ap c ⁅x, y⁆ := by
    rw [← ap_act_succ, hl]
  rw [act] at h2
  rw [ap_act_zero, ap_act_succ, ap_act_succ, ap_act_succ, ap_act_succ, ap_act_zero, act, act, h1,
    map_add, map_add]
  linear_combination (norm := module) -h2

/-- The relations of a multilinear map `f` in `n + 2` arguments over one in `n + 1` arguments: the
exchange of two consecutive arguments changes `f` by `c` at their bracket. -/
def Rel (n : ℕ) (f : Forms R L N (n + 2)) (c : Forms R L N (n + 1)) : Prop :=
  ∀ k, act n c k f = f

/-- The relations pass to the values at a first argument. -/
theorem Rel.ap {n : ℕ} {f : Forms R L N (n + 3)} {c : Forms R L N (n + 2)} (h : Rel (n + 1) f c)
    (x : L) : Rel n (ap f x) (ap c x) := fun k => by
  rw [← ap_act_succ, h]

/-- Operators at distant arguments commute. -/
theorem Rel.act_comm {n : ℕ} {c : Forms R L N (n + 2)} {d : Forms R L N (n + 1)} (h : Rel n c d)
    (k l : Fin (n + 2)) (hkl : (k : ℕ) + 1 < l) (f : Forms R L N (n + 3)) :
    act (n + 1) c k (act (n + 1) c l f) = act (n + 1) c l (act (n + 1) c k f) := by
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
        refine ext_ap fun x => ?_
        simp only [ap_act_succ]
        exact ih (h.ap x) k l (by simpa using hkl) _

/-- Operators at neighbouring arguments satisfy the braid relation. -/
theorem Rel.act_braid {n : ℕ} {c : Forms R L N (n + 2)} {d : Forms R L N (n + 1)} (h : Rel n c d)
    (k l : Fin (n + 2)) (hkl : (k : ℕ) + 1 = l) (f : Forms R L N (n + 3)) :
    act (n + 1) c k (act (n + 1) c l (act (n + 1) c k f)) =
      act (n + 1) c l (act (n + 1) c k (act (n + 1) c l f)) := by
  have h0 (m : ℕ) (c : Forms R L N (m + 2)) (d : Forms R L N (m + 1)) (h : Rel m c d)
      (l : Fin (m + 2)) (hl : 1 = (l : ℕ)) (f : Forms R L N (m + 3)) :
      act (m + 1) c 0 (act (m + 1) c l (act (m + 1) c 0 f)) =
        act (m + 1) c l (act (m + 1) c 0 (act (m + 1) c l f)) := by
    rw [show l = Fin.succ 0 from Fin.ext hl.symm]
    exact act_braid_zero (h 0) f
  induction n with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact h0 _ _ _ h l (by simpa using hkl) f
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact h0 _ _ _ h l (by simpa using hkl) f
    | succ k =>
      induction l using Fin.cases with
      | zero => simp at hkl
      | succ l =>
        refine ext_ap fun x => ?_
        simp only [ap_act_succ]
        exact ih (h.ap x) k l (by simpa using hkl) _

/-- The value of a multilinear map at equal arguments. -/
noncomputable def diag : (n : ℕ) → Forms R L N n → L → N
  | 0, f, _ => ULift.down f
  | n + 1, f, x => diag n (ap f x) x

/-- The value at equal arguments is additive in the multilinear map. -/
theorem diag_add {n : ℕ} (f f' : Forms R L N n) (x : L) :
    diag n (f + f') x = diag n f x + diag n f' x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (ap f x) (ap f' x)

/-- The value of `c • f` at equal arguments. -/
theorem diag_smul {n : ℕ} (c : R) (f : Forms R L N n) (x : L) :
    diag n (c • f) x = c • diag n f x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (ap f x)

/-- The operators do not change the values at equal arguments. -/
theorem diag_act {n : ℕ} (c : Forms R L N (n + 1)) (k : Fin (n + 1)) (f : Forms R L N (n + 2))
    (x : L) : diag (n + 2) (act n c k f) x = diag (n + 2) f x := by
  have h0 (n : ℕ) (c : Forms R L N (n + 1)) (f : Forms R L N (n + 2)) :
      diag (n + 2) (act n c 0 f) x = diag (n + 2) f x := by
    change diag n (ap (ap (act n c 0 f) x) x) x = _
    rw [ap_act_zero, lie_self, ap_apply_zero, add_zero]
    rfl
  induction n with
  | zero => rw [Fin.fin_one_eq_zero k, h0]
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact h0 _ _ _
    | succ k => exact ih (ap c x) k (ap f x)

/-- If the operators satisfy the relations of the symmetric group, then they have a common fixed
point with the values of `p` at equal arguments, the mean value of the orbit of `p`. -/
theorem exists_rel [Algebra ℚ R] {n : ℕ} (c : Forms R L N (n + 1)) (p : Forms R L N (n + 2))
    (hcomm : ∀ k l : Fin (n + 1), (k : ℕ) + 1 < l → ∀ f,
      act n c k (act n c l f) = act n c l (act n c k f))
    (hbraid : ∀ k l : Fin (n + 1), (k : ℕ) + 1 = l → ∀ f,
      act n c k (act n c l (act n c k f)) = act n c l (act n c k (act n c l f))) :
    ∃ f, Rel n f c ∧ ∀ x, diag (n + 2) f x = diag (n + 2) p x := by
  let T (k : Fin (n + 1)) : Equiv.Perm (Forms R L N (n + 2)) :=
    ⟨act n c k, act n c k, act_act n c k, act_act n c k⟩
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations T
    (fun k => Equiv.ext (act_act n c k)) (fun k l h => Equiv.ext (hcomm k l h))
    (fun k l h => Equiv.ext (hbraid k l h))
  have hr : algebraMap ℚ R (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℚ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin (n + 2))) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by simp), map_one]
  have hd : ∀ (σ : Equiv.Perm (Fin (n + 2))) (x : L),
      diag (n + 2) (φ σ p) x = diag (n + 2) p x := by
    intro σ x
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin (n + 1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction_left with
    | one => rw [map_one]; rfl
    | mul_left s hs τ _ ih =>
      obtain ⟨k, rfl⟩ := hs
      rw [map_mul, hφ, ← ih]
      exact diag_act c k _ x
  refine ⟨algebraMap ℚ R (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℚ)⁻¹ • ∑ σ, φ σ p,
    fun k => ?_, fun x => ?_⟩
  · have h1 : ∑ σ, act n c k (φ σ p) = ∑ σ, φ σ p :=
      Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap k.castSucc k.succ)) _ _ fun σ => by
        rw [Equiv.coe_mulLeft, map_mul, hφ]
        rfl
    simp only [act, Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul R] at h1
    rw [act, map_smul]
    conv_rhs => rw [← h1, smul_add, ← map_smul (contractAt n k), smul_smul, hr, one_smul]
  · let D : Forms R L N (n + 2) →+ N := ⟨⟨fun f => diag (n + 2) f x, by
      simpa using diag_smul (0 : R) (0 : Forms R L N (n + 2)) x⟩, fun f f' => diag_add f f' x⟩
    have hs : diag (n + 2) (∑ σ, φ σ p) x = ∑ σ, diag (n + 2) (φ σ p) x :=
      map_sum D (fun σ => φ σ p) Finset.univ
    rw [diag_smul, hs]
    simp only [hd, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hr,
      one_smul]

/-- There are multilinear maps in any number of arguments that satisfy the relations, with
prescribed values at equal arguments. -/
theorem exists_forms [Algebra ℚ R] (c : ∀ n, Forms R L N n) : ∃ φ : ∀ n, Forms R L N n,
    (∀ n, Rel n (φ (n + 2)) (φ (n + 1))) ∧ ∀ n x, diag n (φ n) x = diag n (c n) x := by
  obtain ⟨f, hf, hfc⟩ := exists_rel (n := 0) (c 1) (c 2) (fun k l h => by omega)
    (fun k l h => by omega)
  have step (n : ℕ) (p : {p : Forms R L N (n + 1) × Forms R L N (n + 2) // Rel n p.2 p.1}) :
      ∃ q : {q : Forms R L N (n + 2) × Forms R L N (n + 3) // Rel (n + 1) q.2 q.1},
        q.1.1 = p.1.2 ∧ ∀ x, diag (n + 3) q.1.2 x = diag (n + 3) (c (n + 3)) x := by
    obtain ⟨f, hf, hfc⟩ := exists_rel p.1.2 (c (n + 3)) p.2.act_comm p.2.act_braid
    exact ⟨⟨(p.1.2, f), hf⟩, rfl, hfc⟩
  choose s hs hsc using step
  let p (n : ℕ) : {p : Forms R L N (n + 1) × Forms R L N (n + 2) // Rel n p.2 p.1} :=
    Nat.rec ⟨(c 1, f), hf⟩ s n
  refine ⟨fun n => Nat.casesOn n (c 0) fun n => (p n).1.1, fun n => ?_, fun n x => ?_⟩
  · have h := (p n).2
    rw [← hs] at h
    exact h
  · match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact (congrArg (fun q => diag 2 q x) (hs 0 (p 0))).trans (hfc x)
    | n + 3 =>
      exact (congrArg (fun q => diag (n + 3) q x) (hs (n + 1) (p (n + 1)))).trans (hsc n (p n) x)

variable (R L N) in
/-- The sequences of multilinear maps, one in each number of arguments, that satisfy the
relations. -/
noncomputable def sequences : Submodule R (∀ n, Forms R L N n) where
  carrier := {φ | ∀ n, Rel n (φ (n + 2)) (φ (n + 1))}
  zero_mem' n k := by simp [act]
  add_mem' {φ ψ} hφ hψ n k := by
    have h1 := hφ n k
    have h2 := hψ n k
    rw [act] at h1 h2
    rw [act, Pi.add_apply, Pi.add_apply, map_add, map_add, add_add_add_comm, h1, h2]
  smul_mem' r φ hφ n k := by
    have h1 := hφ n k
    rw [act] at h1
    rw [act, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, ← smul_add, h1]

/-- The operator on the sequences that puts `x` as the first argument. -/
noncomputable def translate : L →ₗ[R] Module.End R (sequences R L N) where
  toFun x :=
    { toFun φ := ⟨fun n => ap (φ.1 (n + 1)) x, fun n => (φ.2 (n + 1)).ap x⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' x y := LinearMap.ext fun _ => Subtype.ext <| funext fun _ => ap_apply_add _ x y
  map_smul' r x := LinearMap.ext fun _ => Subtype.ext <| funext fun _ => ap_apply_smul _ r x

/-- The enveloping algebra acts on the sequences, in the opposite order. -/
noncomputable def envAct :
    UniversalEnvelopingAlgebra R L →ₐ[R] (Module.End R (sequences R L N))ᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift R
    { (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ translate with
      map_lie' := fun {x y} => by
        refine MulOpposite.unop_injective (LinearMap.ext fun ψ => Subtype.ext <| funext fun n => ?_)
        have h := ap_act_zero (ψ.1 (n + 1)) (ψ.1 (n + 2)) x y
        rw [ψ.2 n 0] at h
        exact (sub_eq_iff_eq_add'.2 h).symm }

/-- The power of an element `x` acts by putting `x` as the first arguments. -/
theorem diag_envAct_pow (x : L) (m : ℕ) (ψ : sequences R L N) :
    diag 0 (((envAct (UniversalEnvelopingAlgebra.ι R x ^ m)).unop ψ).1 0) x =
      diag m (ψ.1 m) x := by
  induction m generalizing ψ with
  | zero => rw [pow_zero, map_one]; rfl
  | succ m ih =>
    rw [pow_succ', map_mul, MulOpposite.unop_mul, Module.End.mul_apply, ih, envAct,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl

/-- The multilinear map `(x₁, …, xₙ) ↦ a (j x₁) ⋯ (j xₙ)` to an algebra, for a linear map `j`. -/
noncomputable def mulForm {A : Type w} [Ring A] [Algebra R A] (j : L →ₗ[R] A) :
    (n : ℕ) → A →ₗ[R] Forms R L A n
  | 0 => ULift.moduleEquiv.symm.toLinearMap
  | n + 1 => (curry n).symm.toLinearMap ∘ₗ ((LinearMap.mul R A).compl₂ j).compr₂ (mulForm j n)

/-- The value of `mulForm` at equal arguments. -/
theorem diag_mulForm {A : Type w} [Ring A] [Algebra R A] (j : L →ₗ[R] A) (n : ℕ) (a : A) (x : L) :
    diag n (mulForm j n a) x = a * j x ^ n := by
  induction n generalizing a with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ n ih => rw [pow_succ', ← mul_assoc]; exact ih (a * j x)

end PowerMap

open PowerMap in
/-- **Poincaré–Birkhoff–Witt.**  Over a commutative ring that contains the rational numbers, every
linear map `j` from a Lie algebra to an associative algebra gives a linear map from the enveloping
algebra that sends the powers `x ^ n` to `j x ^ n`. -/
theorem exists_linearMap_pow [Algebra ℚ R] {A : Type w} [Ring A] [Algebra R A] (j : L →ₗ[R] A) :
    ∃ f : UniversalEnvelopingAlgebra R L →ₗ[R] A,
      ∀ x n, f (UniversalEnvelopingAlgebra.ι R x ^ n) = j x ^ n := by
  obtain ⟨φ, hφ, hφj⟩ := exists_forms fun n => mulForm j n 1
  let ψ : sequences R L A := ⟨φ, hφ⟩
  let p : sequences R L A →ₗ[R] ULift.{v} A := LinearMap.proj 0 ∘ₗ (sequences R L A).subtype
  exact ⟨ULift.moduleEquiv.toLinearMap ∘ₗ p ∘ₗ LinearMap.applyₗ ψ ∘ₗ
    (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ envAct.toLinearMap, fun x n =>
    (diag_envAct_pow x n ψ).trans ((hφj n x).trans (by rw [diag_mulForm, one_mul]))⟩

/-- Every semilinear map `j` from a Lie algebra to an associative algebra gives a semilinear map
from the enveloping algebra that sends the powers `x ^ n` to `j x ^ n`. -/
theorem exists_semilinearMap_pow [Algebra ℚ R] {K A : Type*} [CommRing K] {φ : R →+* K} [Ring A]
    [Algebra K A] (j : L →ₛₗ[φ] A) : ∃ f : UniversalEnvelopingAlgebra R L →ₛₗ[φ] A,
      ∀ x n, f (UniversalEnvelopingAlgebra.ι R x ^ n) = j x ^ n := by
  let _ : Algebra R A := Algebra.compHom A φ
  obtain ⟨f, hf⟩ := exists_linearMap_pow (R := R) (L := L) (A := A)
    { toFun := j
      map_add' := map_add j
      map_smul' := j.map_smulₛₗ }
  exact ⟨{ toFun := f, map_add' := map_add f, map_smul' := map_smul f }, hf⟩

end FurtherTheorems.EtingofKazhdan
