/-
The bar chain of a word by Fox calculus, and the fan of the word.
-/
import Canon.Goldman.ParabolicPairing
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Published3.Goldman.FundamentalCycle

/-!
# The Fox chain of a word

The chain `∑ᵢ (∂R/∂xᵢ, xᵢ)` of a word `R` is computed letter by letter: a letter `x` at the prefix
`p` gives `(p, x)` and a letter `x⁻¹` gives `-(p x⁻¹, x)`.  Up to a boundary it is the fan of the
word, corrected for every inverse letter.

## Main results

* `Published3.foxChain_mul`, `Published3.foxChain_of`, `Published3.foxChain_inv_of`: the rules.
* `Published3.foxChain_prod`: the chain of a product of words.
* `Published3.surfaceFundamentalCycle_eq`: Goldman's cycle written out.
* `Published3.fanChain_sub_foxChain_mem`: the fan of a word and its Fox chain.
-/

open groupHomology
open scoped commutatorElement

noncomputable section

namespace Published3

section Rules

variable {α : Type*} [Fintype α] [DecidableEq α] {π : Type*} [Group π] (f : FreeGroup α →* π)

/-- The chain of the trivial word vanishes. -/
theorem foxChain_one : foxChain f 1 = 0 := by
  simp [foxChain, Alexander.foxRow_one]

/-- The rule for products: the chain of the second word is moved by the value of the first. -/
theorem foxChain_mul (u v : FreeGroup α) :
    foxChain f (u * v) = foxChain f u +
      (foxChain f v).mapDomain fun xy => (f u * xy.1, xy.2) := by
  have key : ∀ (z : MonoidAlgebra ℤ π) (y : π),
      (MonoidAlgebra.of ℤ π (f u) * z).coeff.mapDomain (fun h => (h, y)) =
        (z.coeff.mapDomain fun h => (h, y)).mapDomain fun xy : π × π => (f u * xy.1, xy.2) := by
    intro z y
    rw [← Finsupp.mapDomain_comp]
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z w hz hw =>
      rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_add, hz, hw]
    | single g r =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
      rfl
  rw [foxChain, foxChain, foxChain, Finsupp.mapDomain_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Alexander.foxRow_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_add,
    Finsupp.mapDomain_add, key]

/-- The chain of a letter. -/
theorem foxChain_of (a : α) : foxChain f (FreeGroup.of a) =
    Finsupp.single (1, f (FreeGroup.of a)) 1 := by
  rw [foxChain, Finset.sum_eq_single a]
  · rw [Alexander.foxRow_of, Pi.single_eq_same, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.mapDomain_single]
  · intro b _ hb
    rw [Alexander.foxRow_of, Pi.single_eq_of_ne hb, MonoidAlgebra.coeff_zero,
      Finsupp.mapDomain_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The chain of the inverse of a letter. -/
theorem foxChain_inv_of (a : α) : foxChain f (FreeGroup.of a)⁻¹ =
    -Finsupp.single ((f (FreeGroup.of a))⁻¹, f (FreeGroup.of a)) 1 := by
  have h := foxChain_mul f (FreeGroup.of a)⁻¹ (FreeGroup.of a)
  rw [inv_mul_cancel, foxChain_one, foxChain_of, Finsupp.mapDomain_single, mul_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The chain of a product of words, each moved by the value of those before it. -/
theorem foxChain_prod (L : List (FreeGroup α)) :
    foxChain f L.prod = ∑ i : Fin L.length,
      (foxChain f L[i]).mapDomain fun xy => (f (L.take i).prod * xy.1, xy.2) := by
  induction L with
  | nil => simp [foxChain_one]
  | cons u L ih =>
    simp only [List.prod_cons, foxChain_mul, ih, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons, List.prod_nil, map_one,
      one_mul, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, map_mul, mul_assoc,
      Finsupp.mapDomain_finsetSum, ← Finsupp.mapDomain_comp]
    exact congrArg₂ (· + ·) Finsupp.mapDomain_id.symm rfl

/-- The chain of a commutator of two letters. -/
theorem foxChain_commutator (x y : α) :
    foxChain f ⁅FreeGroup.of x, FreeGroup.of y⁆ =
      Finsupp.single (1, f (FreeGroup.of x)) 1 + Finsupp.single (f (FreeGroup.of x),
        f (FreeGroup.of y)) 1 -
      Finsupp.single (f (FreeGroup.of x) * f (FreeGroup.of y) * (f (FreeGroup.of x))⁻¹,
        f (FreeGroup.of x)) 1 -
      Finsupp.single (⁅f (FreeGroup.of x), f (FreeGroup.of y)⁆, f (FreeGroup.of y)) 1 := by
  rw [commutatorElement_def, foxChain_mul, foxChain_mul, foxChain_mul, foxChain_of, foxChain_of,
    foxChain_inv_of, foxChain_inv_of, ← Finsupp.single_neg, ← Finsupp.single_neg]
  simp only [Finsupp.mapDomain_single, map_mul, map_inv, mul_one, commutatorElement_def]
  simp only [Finsupp.single_neg]
  abel

end Rules

section Surface

variable {π : Type*} [Group π] {g : ℕ}

/-- **Goldman's cycle written out**: with `P` the product of the commutators before the `i`-th, the
sum over `i` of `(P, aᵢ) + (P aᵢ, bᵢ) - (P aᵢ bᵢ aᵢ⁻¹, aᵢ) - (P ⁅aᵢ, bᵢ⁆, bᵢ)`. -/
theorem surfaceFundamentalCycle_eq (a b : Fin g → π) :
    surfaceFundamentalCycle a b = ∑ i : Fin g,
      (Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod, a i) 1 +
        Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * a i, b i) 1 -
        Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod *
          (a i * b i * (a i)⁻¹), a i) 1 -
        Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * ⁅a i, b i⁆, b i) 1) := by
  rw [surfaceFundamentalCycle, SurfaceGroup.relator, foxChain_prod]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  have h : ∀ n : ℕ, FreeGroup.lift (Sum.elim a b)
      (((List.ofFn fun i : Fin g => ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
        FreeGroup.of (Sum.inr i)⁆).take n).prod) =
      ((List.ofFn fun j => ⁅a j, b j⁆).take n).prod := by
    intro n
    rw [map_list_prod, List.map_take, List.map_ofFn]
    congr 3
    funext i
    simp [map_commutatorElement]
  rw [h, Fin.getElem_fin, List.getElem_ofFn, foxChain_commutator]
  simp [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  rfl

/-- The value of a function of two group elements on Goldman's cycle. -/
theorem linearCombination_surfaceFundamentalCycle {A : Type*} [AddCommGroup A] (a b : Fin g → π)
    (f : π × π → A) :
    Finsupp.linearCombination ℤ f (surfaceFundamentalCycle a b) = ∑ i : Fin g,
      (f (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod, a i) +
        f (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * a i, b i) -
        f (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * (a i * b i * (a i)⁻¹), a i) -
        f (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * ⁅a i, b i⁆, b i)) := by
  simp only [surfaceFundamentalCycle_eq, map_sum, map_add, map_sub,
    Finsupp.linearCombination_single, one_smul]

end Surface

section Fan

variable {π : Type} [Group π]

/-- A letter `x⁻¹` at the prefix `p`: the pair `(p, x⁻¹)` of the fan and the pair `-(p x⁻¹, x)` of
the Fox chain differ by `(x, x⁻¹) + (1, 1)` and a boundary. -/
theorem single_add_single_sub_mem_boundaries₂ (p x : π) :
    (Finsupp.single (p, x⁻¹) 1 + Finsupp.single (p * x⁻¹, x) 1 - Finsupp.single (x, x⁻¹) 1 -
      Finsupp.single (1, 1) 1 : π × π →₀ ℤ) ∈ boundaries₂ (Rep.trivial ℤ π ℤ) := by
  have hB : ∀ a b c : π, (Finsupp.single (b, c) 1 - Finsupp.single (a * b, c) 1 +
      Finsupp.single (a, b * c) 1 - Finsupp.single (a, b) 1 : π × π →₀ ℤ) ∈
        boundaries₂ (Rep.trivial ℤ π ℤ) := fun a b c =>
    ⟨Finsupp.single (a, b, c) 1, (d₃₂_single (A := Rep.trivial ℤ π ℤ) (a, b, c) 1).trans (by simp)⟩
  have h := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (hB x x⁻¹ x) (hB p x⁻¹ x)) (hB p 1 1)) (hB 1 1 x)) (hB x 1 1)
  convert h using 1
  simp only [mul_one, one_mul, inv_mul_cancel, mul_inv_cancel]
  abel

/-- The fan of a word with one more letter. -/
theorem fanChain_concat {π : Type*} [Group π] (L : List π) (y : π) :
    Goldman.fanChain (L ++ [y]) = Goldman.fanChain L + Finsupp.single (L.prod, y) 1 := by
  have h : (L ++ [y]).length = L.length + 1 := by simp
  rw [Goldman.fanChain, ← Equiv.sum_comp (finCongr h.symm), Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · simp [List.take_append_of_le_length i.2.le, List.getElem_append_left]
  · simp

/-- **The fan of a word and its Fox chain.**  The fan of the values of the letters differs from the
Fox chain of the word by `(x, x⁻¹) + (1, 1)` for every inverse letter `x⁻¹`, and a boundary. -/
theorem fanChain_sub_foxChain_mem {α : Type*} [Fintype α] [DecidableEq α] (f : FreeGroup α →* π)
    (L : List (α × Bool)) :
    Goldman.fanChain (L.map fun l => cond l.2 (f (FreeGroup.of l.1)) (f (FreeGroup.of l.1))⁻¹) -
      foxChain f (FreeGroup.mk L) - (L.map fun l => cond l.2 (0 : π × π →₀ ℤ)
        (Finsupp.single (f (FreeGroup.of l.1), (f (FreeGroup.of l.1))⁻¹) 1 +
          Finsupp.single (1, 1) 1)).sum ∈ boundaries₂ (Rep.trivial ℤ π ℤ) := by
  induction L using List.reverseRecOn with
  | nil =>
    have h : Goldman.fanChain ([] : List π) = 0 := rfl
    simp [← FreeGroup.one_eq_mk, foxChain_one, h]
  | append_singleton L l ih =>
    obtain ⟨a, b⟩ := l
    have hprod : (L.map fun l => cond l.2 (f (FreeGroup.of l.1)) (f (FreeGroup.of l.1))⁻¹).prod =
        f (FreeGroup.mk L) := by
      have h := FreeGroup.lift_mk (f := fun a => f (FreeGroup.of a)) (L := L)
      rw [← h]
      exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun a => f (FreeGroup.of a)) f
        fun a => FreeGroup.lift_apply_of) _
    rw [← FreeGroup.mul_mk, foxChain_mul, List.map_append, List.map_singleton, fanChain_concat,
      List.map_append, List.sum_append, hprod]
    cases b with
    | true =>
      have h1 : foxChain f (FreeGroup.mk [(a, true)]) = Finsupp.single (1, f (FreeGroup.of a)) 1 :=
        foxChain_of f a
      rw [h1, Finsupp.mapDomain_single]
      convert ih using 1
      simp
    | false =>
      have h1 : foxChain f (FreeGroup.mk [(a, false)]) =
          -Finsupp.single ((f (FreeGroup.of a))⁻¹, f (FreeGroup.of a)) 1 := foxChain_inv_of f a
      rw [h1, ← Finsupp.single_neg, Finsupp.mapDomain_single, Finsupp.single_neg]
      convert Submodule.add_mem _ ih (single_add_single_sub_mem_boundaries₂ (f (FreeGroup.mk L))
        (f (FreeGroup.of a))) using 1
      simp only [cond_false, List.map_singleton, List.sum_singleton]
      abel

/-- **Two chains of the fundamental class.**  Goldman's cycle and the chain `Goldman.relatorChain`
of the relation differ by a boundary. -/
theorem surfaceFundamentalCycle_sub_relatorChain_mem {g : ℕ} (a b : Fin g → π) (c : Fin 0 → π) :
    surfaceFundamentalCycle a b - Goldman.relatorChain a b c ∈ boundaries₂ (Rep.trivial ℤ π ℤ) := by
  set L : List ((Fin g ⊕ Fin g) × Bool) := (List.ofFn fun i : Fin g =>
    [(Sum.inl i, true), (Sum.inr i, true), (Sum.inl i, false), (Sum.inr i, false)]).flatten with hL
  have hmk : FreeGroup.mk L = SurfaceGroup.relator g := by
    have h : ∀ M : List (List ((Fin g ⊕ Fin g) × Bool)),
        FreeGroup.mk M.flatten = (M.map FreeGroup.mk).prod := fun M => by
      induction M with
      | nil => rfl
      | cons m M ih => rw [List.flatten_cons, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons]
    rw [hL, h, List.map_ofFn]
    rfl
  have h := fanChain_sub_foxChain_mem (FreeGroup.lift (Sum.elim a b)) L
  rw [hmk] at h
  have h' := Submodule.neg_mem _ h
  convert h' using 1
  rw [surfaceFundamentalCycle, Goldman.relatorChain, List.ofFn_zero, List.append_nil, hL,
    List.map_flatten, List.map_flatten, List.map_ofFn, List.map_ofFn, List.sum_flatten,
      List.map_ofFn,
    List.sum_ofFn]
  have h2 : ∀ i : Fin g, (Finsupp.single (a i, (a i)⁻¹) 1 + Finsupp.single (b i, (b i)⁻¹) 1 +
      Finsupp.single (1, 1) 2 : π × π →₀ ℤ) = Finsupp.single (a i, (a i)⁻¹) 1 +
        Finsupp.single (1, 1) 1 + (Finsupp.single (b i, (b i)⁻¹) 1 + Finsupp.single (1, 1) 1) := by
    intro i
    rw [show (2 : ℤ) = 1 + 1 from rfl, Finsupp.single_add]
    abel
  simp only [h2, Function.comp_def, List.map_cons, List.map_nil, cond_true, cond_false,
    FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr, List.sum_cons, List.sum_nil, zero_add,
    add_zero]
  abel

end Fan

end Published3
