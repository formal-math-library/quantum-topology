import Canon.Lemmas.GroupTheory.MagnusExpansion
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Quotients of free groups of prime exponent

Finitely many non-trivial elements of a free group of finite rank survive, for every large prime
`p`, in a finite quotient of exponent `p`: the Magnus expansion modulo `p` cut off above the
length of the elements, in which the leading coefficient of each is not zero.

## Main results

* `FreeGroup.exists_isChain_prod_zpow`: an element as a product of powers of generators.
* `FreeGroup.exists_exponent_prime_quotient`: the quotients.
-/

open GradedCompletion

namespace FreeGroup

variable {X : Type*}

/-- An element is a product of non-zero powers of generators, consecutive ones distinct. -/
theorem exists_isChain_prod_zpow (g : FreeGroup X) :
    ∃ l : List (X × ℤ), l.IsChain (fun a b => a.1 ≠ b.1) ∧ (∀ a ∈ l, a.2 ≠ 0) ∧
      (l.map fun a => of a.1 ^ a.2).prod = g := by
  suffices H : ∀ (x : X) (e : ℤ) (g : FreeGroup X),
      (∃ l : List (X × ℤ), l.IsChain (fun a b => a.1 ≠ b.1) ∧ (∀ a ∈ l, a.2 ≠ 0) ∧
        (l.map fun a => of a.1 ^ a.2).prod = g) →
      ∃ l : List (X × ℤ), l.IsChain (fun a b => a.1 ≠ b.1) ∧ (∀ a ∈ l, a.2 ≠ 0) ∧
        (l.map fun a => of a.1 ^ a.2).prod = of x ^ e * g by
    classical
    obtain ⟨w, rfl⟩ : ∃ w, mk w = g := ⟨g.toWord, mk_toWord⟩
    induction w with
    | nil => exact ⟨[], List.IsChain.nil, by simp, rfl⟩
    | cons a w ih =>
      rcases a with ⟨x, b⟩
      have h := H x (if b then 1 else -1) (mk w) ih
      have hm : of x ^ (if b then 1 else -1 : ℤ) * mk w = mk ((x, b) :: w) := by
        cases b <;> simp [of, inv_mk, invRev]
      rwa [hm] at h
  rintro x e g ⟨l, hl, hl0, rfl⟩
  by_cases he : e = 0
  · exact ⟨l, hl, hl0, by simp [he]⟩
  cases l with
  | nil => exact ⟨[(x, e)], List.isChain_singleton _, by simp [he], by simp⟩
  | cons a l =>
    by_cases hx : x = a.1
    · subst hx
      by_cases hs : e + a.2 = 0
      · refine ⟨l, hl.tail, fun b hb => hl0 b (List.mem_cons_of_mem _ hb), ?_⟩
        rw [List.map_cons, List.prod_cons, ← mul_assoc, ← zpow_add, hs, zpow_zero, one_mul]
      · refine ⟨(a.1, e + a.2) :: l, ?_, ?_, ?_⟩
        · cases l with
          | nil => exact List.isChain_singleton _
          | cons b l =>
            exact List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 hl).1, hl.tail⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hs, fun b hb => hl0 b (List.mem_cons_of_mem _ hb)⟩
        · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc,
            ← zpow_add]
    · refine ⟨(x, e) :: a :: l, List.isChain_cons_cons.2 ⟨hx, hl⟩, ?_, by simp⟩
      simp only [List.mem_cons, forall_eq_or_imp] at hl0 ⊢
      exact ⟨he, hl0⟩

/-- For a prime `p ≥ d` there is a finite quotient of exponent `p` whose kernel consists of
elements with Magnus expansion `1` below degree `d` modulo `p`. -/
theorem exists_exponent_kernel [Finite X] {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : d ≤ p) :
    ∃ K : Subgroup (FreeGroup X), K.Normal ∧ K.FiniteIndex ∧ (∀ g, g ^ p ∈ K) ∧
      ∀ g ∈ K, ((magnus (ZMod p) X g : (GradedCompletion (FreeAlgebra.gradedPart (ZMod p) X))ˣ) :
        GradedCompletion (FreeAlgebra.gradedPart (ZMod p) X)) - 1 ∈
          degreeGE (FreeAlgebra.gradedPart (ZMod p) X) d := by
  have : Fact p.Prime := ⟨hp⟩
  set 𝒜 := FreeAlgebra.gradedPart (ZMod p) X
  let m : FreeGroup X →* GradedCompletion 𝒜 := (Units.coeHom _).comp (magnus (ZMod p) X)
  have hideal : ∀ a b c : GradedCompletion 𝒜, b ∈ degreeGE 𝒜 d →
      a * b * c ∈ degreeGE 𝒜 d := fun a b c hb => by
    have h := mul_mem_degreeGE (mul_mem_degreeGE (m := 0) (x := a)
      (by rw [degreeGE_zero]; exact Submodule.mem_top) hb) (n := 0) (y := c)
      (by rw [degreeGE_zero]; exact Submodule.mem_top)
    rwa [zero_add, add_zero] at h
  let K : Subgroup (FreeGroup X) :=
    { carrier := {g | m g - 1 ∈ degreeGE 𝒜 d}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        have h := add_mem (hideal (m a) _ 1 hb) ha
        rwa [mul_one, mul_sub, mul_one, ← _root_.map_mul, sub_add_sub_cancel] at h
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h := neg_mem (hideal (m a⁻¹) _ 1 ha)
        rwa [mul_one, mul_sub, mul_one, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, neg_sub] at h }
  have hmem : ∀ g, g ∈ K ↔ m g - 1 ∈ degreeGE 𝒜 d := fun g => Iff.rfl
  refine ⟨K, ⟨fun a ha g => ?_⟩, ?_, fun g => ?_, fun g hg => hg⟩
  · rw [hmem] at ha ⊢
    have h := hideal (m g) _ (m g⁻¹) ha
    rwa [mul_sub, sub_mul, mul_one, ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one] at h
  · have hgrade : ∀ e, Finite (𝒜 e) := fun e => by
      have hfg : (𝒜 e).FG :=
        (Submodule.fg_span (Set.finite_range (FreeAlgebra.ι (ZMod p) (X := X)))).pow e
      have := Module.Finite.iff_fg.2 hfg
      exact Module.finite_of_finite (ZMod p)
    refine @Subgroup.finiteIndex_of_finite_quotient _ _ _ (Finite.of_injective
      (fun q : FreeGroup X ⧸ K => fun e : Fin d =>
        (⟨component 𝒜 e (m q.out), component_mem (e : ℕ) _⟩ : 𝒜 e)) fun a b h => ?_)
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, hmem, mem_degreeGE]
    have hab : m b.out - m a.out ∈ degreeGE 𝒜 d := mem_degreeGE.2 fun e he => by
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val (congrFun h ⟨e, he⟩)).symm
    have h' := hideal (m a.out⁻¹) _ 1 hab
    rw [mul_one, mul_sub, ← _root_.map_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one] at h'
    exact mem_degreeGE.1 h'
  · rw [hmem, _root_.map_pow]
    have h1 : m g - 1 ∈ degreeGE 𝒜 1 := by
      refine mem_degreeGE.2 fun e he => ?_
      obtain rfl : e = 0 := by omega
      rw [map_sub, component_zero_one, sub_eq_zero]
      induction g using FreeGroup.induction_on with
      | C1 => rw [_root_.map_one, component_zero_one]
      | of x => exact (component_magnus_of (ZMod p) X x 0).trans (if_pos rfl)
      | inv_of x _ => exact (component_magnus_of_inv (ZMod p) X x 0).trans (pow_zero _)
      | mul a b ha hb => rw [_root_.map_mul, component_zero_mul, ha, hb, one_mul]
    have hpow : ∀ k, (m g - 1) ^ k ∈ degreeGE 𝒜 k := fun k => by
      induction k with
      | zero => rw [degreeGE_zero]; exact Submodule.mem_top
      | succ k ih => rw [pow_succ]; exact mul_mem_degreeGE ih h1
    have hp0 : (p : GradedCompletion 𝒜) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) (GradedCompletion 𝒜)), ZMod.natCast_self, map_zero]
    obtain ⟨r, hr⟩ := (Commute.one_right (m g - 1)).exists_add_pow_prime_eq hp
    rw [sub_add_cancel, one_pow, hp0, zero_mul, zero_mul, zero_mul, add_zero] at hr
    rw [hr, add_sub_cancel_right]
    exact degreeGE_antitone 𝒜 hd (hpow p)

/-- Finitely many non-trivial elements of a free group of finite rank survive in finite quotients
of exponent `p`, for all large primes `p`. -/
theorem exists_exponent_prime_quotient [Finite X] (S : Finset (FreeGroup X)) (hS : 1 ∉ S) :
    ∃ N, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup (FreeGroup X),
      K.Normal ∧ K.FiniteIndex ∧ (∀ g, g ^ p ∈ K) ∧ ∀ s ∈ S, s ∉ K := by
  classical
  choose l hl hl0 hprod using fun g : FreeGroup X => exists_isChain_prod_zpow g
  let d := S.sup (fun s => (l s).length + 1)
  refine ⟨max d (S.sup (fun s => ((l s).map Prod.snd).prod.natAbs + 1)), fun p hp hNp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hn, hf, hexp, hK⟩ :=
    exists_exponent_kernel (X := X) hp (le_trans (le_max_left _ _) hNp)
  refine ⟨K, hn, hf, hexp, fun s hs hsK => ?_⟩
  have hlen : (l s).length < d :=
    Nat.lt_of_succ_le (Finset.le_sup (f := fun s => (l s).length + 1) hs)
  have hcoef : ((((l s).map Prod.snd).prod : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd := Int.natAbs_dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
    have hne : ((l s).map Prod.snd).prod.natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      refine List.prod_ne_zero fun ha => ?_
      obtain ⟨b, hb, hb0⟩ := List.mem_map.1 ha
      exact hl0 s b hb hb0
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (by simpa using hdvd)
    have := (Finset.le_sup (f := fun s => ((l s).map Prod.snd).prod.natAbs + 1) hs).trans
      ((le_max_right d _).trans hNp)
    omega
  have hne : (l s).map Prod.fst ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff]
    intro h
    have h1 := hprod s
    rw [h] at h1
    simp only [List.map_nil, List.prod_nil] at h1
    rw [← h1] at hs
    exact hS hs
  have h := mem_degreeGE.1 (hK s hsK) ((l s).map Prod.fst).length (by rwa [List.length_map])
  rw [map_sub, component_one, if_neg (mt List.length_eq_zero_iff.1 hne), sub_zero] at h
  apply hcoef
  have hw := wordCoeff_magnus_prod_zpow (R := ZMod p) (l s) (hl s)
  rw [hprod s, FreeAlgebra.wordCoeff, h, map_zero, Finsupp.zero_apply] at hw
  exact hw.symm

end FreeGroup
