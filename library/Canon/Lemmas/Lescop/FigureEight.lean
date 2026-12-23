/-
The figure-eight linkings of all sublinks as the diagonal of a matrix with square-zero variables.
-/
import Canon.Lemmas.Lescop.FormulaSum
import Mathlib.Data.Fintype.List

/-!
# The generating function of the figure-eight linkings

Let `y` be variables with `yᵢ² = 0`, one for each index of a matrix `E`, and let `H` solve
`H = E + E Y H`.  Then `yᵢ Hᵢᵢ` is the sum of the weights of the cycles through `i` with distinct
indices, each with the product of the variables on it, and the figure-eight linkings of all
subsets `J`, weighted by `∏_{i ∈ J} yᵢ`, sum to `∑ᵢ yᵢ Hᵢᵢ² + ∑ᵢ yᵢ`.

## Main results

* `Lescop.sum_prod_mul_figureEightOn`: the generating function.
-/

noncomputable section

namespace Lescop

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lists without repetition with entries in a set. -/
def nodupListsIn (S : Finset ι) : Finset (List ι) :=
  ((univ : Finset {l : List ι // l.Nodup}).map (Function.Embedding.subtype _)).filter
    fun l => ∀ x ∈ l, x ∈ S

/-- A list is among those of a set when it has no repetition and its entries are in the set. -/
theorem mem_nodupListsIn {S : Finset ι} {l : List ι} :
    l ∈ nodupListsIn S ↔ l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  simp [nodupListsIn]

/-- A sum over the lists of a set, by their first entry. -/
theorem sum_nodupListsIn {R : Type*} [AddCommMonoid R] (S : Finset ι) (f : List ι → R) :
    ∑ l ∈ nodupListsIn S, f l =
      f [] + ∑ b ∈ S, ∑ l ∈ nodupListsIn (S.erase b), f (b :: l) := by
  have hS : nodupListsIn S = insert []
      (S.biUnion fun b => (nodupListsIn (S.erase b)).image (List.cons b)) := by
    ext l
    cases l with
    | nil => simp [mem_nodupListsIn]
    | cons b l =>
      simp only [mem_nodupListsIn, mem_insert, mem_biUnion, mem_image, List.nodup_cons,
        List.cons.injEq, reduceCtorEq, false_or, mem_erase, List.mem_cons, forall_eq_or_imp]
      grind
  rw [hS, sum_insert (by simp), sum_biUnion]
  · refine congrArg _ (sum_congr rfl fun b _ => sum_image fun l _ l' _ h => (List.cons.inj h).2)
  · intro b _ b' _ hne
    simp only [Function.onFun, disjoint_left, mem_image]
    rintro _ ⟨l, _, rfl⟩ ⟨l', _, h⟩
    exact hne (List.cons.inj h).1.symm

section Walk

variable {R : Type*} [CommRing R] (e : Matrix ι ι ℤ) (y : ι → R)

/-- The product of the entries of a matrix along a walk. -/
def walkWeight : ι → List ι → ι → ℤ
  | a, [], j => e a j
  | a, b :: l, j => e a b * walkWeight b l j

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a cycle is the weight of the walk from its first index back to itself. -/
theorem cycleWeight_cons (i : ι) (l : List ι) :
    cycleWeight e (i :: l) = walkWeight e i l i := by
  suffices ∀ a j, (List.zipWith (fun x z => e x z) (a :: l) (l ++ [j])).prod =
      walkWeight e a l j by
    rw [← this, cycleWeight, List.rotate_cons_succ, List.rotate_zero]
  induction l with
  | nil => intro a j; simp [walkWeight]
  | cons b l ih => intro a j; simp [walkWeight, ← ih b j]

/-- The walks between two indices through distinct indices of a set, with their variables. -/
def walkSum (S : Finset ι) (a j : ι) : R :=
  ∑ l ∈ nodupListsIn S, (walkWeight e a l j : R) * (l.map y).prod

/-- The walks by their first step. -/
theorem walkSum_eq (S : Finset ι) (a j : ι) :
    walkSum e y S a j = e a j + ∑ b ∈ S, e a b * (y b * walkSum e y (S.erase b) b j) := by
  simp only [walkSum, mul_sum]
  rw [sum_nodupListsIn]
  refine congrArg₂ (· + ·) (by simp [walkWeight]) (sum_congr rfl fun b _ => ?_)
  refine sum_congr rfl fun l _ => ?_
  simp [walkWeight]
  ring

/-- Times the variables outside a set, a solution of `H = E + E Y H` is the sum of the walks
inside the set. -/
theorem prod_compl_mul_eq (hy : ∀ i, y i * y i = 0) (H : Matrix ι ι R)
    (hH : ∀ i j, H i j = e i j + ∑ k, e i k * y k * H k j) (S : Finset ι) (a j : ι) :
    (∏ i ∈ Sᶜ, y i) * H a j = (∏ i ∈ Sᶜ, y i) * walkSum e y S a j := by
  induction S using Finset.strongInduction generalizing a j with
  | _ S ih =>
    rw [hH, walkSum_eq, mul_add, mul_add, mul_sum, mul_sum]
    refine congrArg _ ?_
    rw [← sum_subset S.subset_univ fun k _ hk => ?_]
    · refine sum_congr rfl fun b hb => ?_
      have h := ih (S.erase b) (erase_ssubset hb) b j
      rw [compl_erase, prod_insert (by simpa using hb)] at h
      linear_combination (e a b : R) * h
    · rw [← mul_prod_erase _ y (mem_compl.2 hk)]
      linear_combination (∏ i ∈ Sᶜ.erase k, y i) * ((e a k : R) * H k j) * hy k

omit [Fintype ι] [DecidableEq ι] in
/-- Two lists that share an index have the product zero. -/
theorem map_prod_mul_map_prod_eq_zero (hy : ∀ i, y i * y i = 0) {l l' : List ι} {x : ι}
    (hx : x ∈ l) (hx' : x ∈ l') : (l.map y).prod * (l'.map y).prod = 0 := by
  obtain ⟨u, hu⟩ := List.dvd_prod (List.mem_map_of_mem (f := y) hx)
  obtain ⟨v, hv⟩ := List.dvd_prod (List.mem_map_of_mem (f := y) hx')
  rw [hu, hv, mul_mul_mul_comm, hy, zero_mul]

/-- Pairs of lists are cuts of lists, up to pairs that share an index. -/
theorem sum_cut (hy : ∀ i, y i * y i = 0) (S : Finset ι) (Φ : List ι → List ι → R) :
    ∑ l ∈ nodupListsIn S, (l.map y).prod * ∑ k ∈ range (l.length + 1),
        Φ (l.take k) (l.drop k) =
      ∑ l₁ ∈ nodupListsIn S, ∑ l₂ ∈ nodupListsIn S,
        (l₁.map y).prod * (l₂.map y).prod * Φ l₁ l₂ := by
  classical
  simp only [mul_sum]
  rw [← sum_product', ← sum_filter_of_ne (p := fun p : List ι × List ι => p.1.Disjoint p.2)
    fun p _ hp x hx hx' => hp (by rw [map_prod_mul_map_prod_eq_zero y hy hx hx', zero_mul]),
    sum_sigma']
  refine sum_bij' (fun p _ => (p.1.take p.2, p.1.drop p.2))
    (fun p _ => ⟨p.1 ++ p.2, p.1.length⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, k⟩ hl
    obtain ⟨hl, -⟩ := mem_sigma.1 hl
    obtain ⟨hn, hS⟩ := mem_nodupListsIn.1 hl
    rw [← List.take_append_drop k l] at hn
    rw [List.nodup_append'] at hn
    exact mem_filter.2 ⟨mem_product.2
      ⟨mem_nodupListsIn.2 ⟨hn.1, fun x hx => hS x (List.mem_of_mem_take hx)⟩,
        mem_nodupListsIn.2 ⟨hn.2.1, fun x hx => hS x (List.mem_of_mem_drop hx)⟩⟩, hn.2.2⟩
  · rintro ⟨l₁, l₂⟩ hl
    obtain ⟨hl, hd⟩ := mem_filter.1 hl
    obtain ⟨h₁, h₂⟩ := mem_product.1 hl
    obtain ⟨n₁, S₁⟩ := mem_nodupListsIn.1 h₁
    obtain ⟨n₂, S₂⟩ := mem_nodupListsIn.1 h₂
    refine mem_sigma.2 ⟨mem_nodupListsIn.2 ⟨List.nodup_append'.2 ⟨n₁, n₂, hd⟩, fun x hx =>
      (List.mem_append.1 hx).elim (S₁ x) (S₂ x)⟩, mem_range.2 ?_⟩
    simp
  · rintro ⟨l, k⟩ hl
    simp only [mem_sigma, mem_range] at hl
    simp [List.take_append_drop, Nat.lt_succ_iff.1 hl.2]
  · rintro ⟨l₁, l₂⟩ _
    simp
  · rintro ⟨l, k⟩ _
    simp only
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]

/-- The two cycles through the first index of a list that a cut leaves, with the variables. -/
def cutWeight (l : List ι) : R :=
  ∑ k ∈ range l.length, (l.map y).prod *
    (((cycleWeight e (l.take (k + 1)) : ℤ) : R) *
      ((cycleWeight e (l.take 1 ++ l.drop (k + 1)) : ℤ) : R))

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a cycle in a submatrix. -/
theorem cycleWeight_submatrix {m : ℕ} (f : Fin m → ι) (l : List (Fin m)) :
    cycleWeight (e.submatrix f f) l = cycleWeight e (l.map f) := by
  simp [cycleWeight, ← List.map_rotate, List.zipWith_map]

/-- The orderings of a set and their cuts, as lists. -/
theorem sum_perm_cutWeight (J : Finset ι) {m : ℕ} (t : J ≃ Fin m) :
    (∏ i ∈ J, y i) * ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m,
      ((cycleWeight e (((List.ofFn σ).take (k.val + 1)).map fun a => (t.symm a : ι)) : ℤ) : R) *
        ((cycleWeight e (((List.ofFn σ).take 1 ++ (List.ofFn σ).drop (k.val + 1)).map
          fun a => (t.symm a : ι)) : ℤ) : R) =
      ∑ l ∈ (nodupListsIn univ).filter (fun l => l.toFinset = J), cutWeight e y l := by
  let f : Fin m → ι := fun a => (t.symm a : ι)
  have hf : Function.Injective f := Subtype.val_injective.comp t.symm.injective
  have hm : J.card = m := by rw [← Fintype.card_coe, Fintype.card_congr t, Fintype.card_fin]
  rw [mul_sum]
  refine sum_bij (fun σ _ => List.ofFn (f ∘ σ)) ?_ ?_ ?_ ?_
  · intro σ _
    refine mem_filter.2 ⟨mem_nodupListsIn.2
      ⟨List.nodup_ofFn.2 (hf.comp σ.injective), by simp⟩, ?_⟩
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      exact (t.symm (σ a)).2
    · exact fun hx => ⟨σ.symm (t ⟨x, hx⟩), by simp [f]⟩
  · exact fun σ _ τ _ h => Equiv.ext fun a => hf (congrFun (List.ofFn_injective h) a)
  · intro l hl
    rw [mem_filter, mem_nodupListsIn] at hl
    obtain ⟨⟨hn, -⟩, rfl⟩ := hl
    have hc : m = l.length := hm.symm.trans (List.toFinset_card_of_nodup hn)
    let g : Fin m → Fin m := fun a =>
      t ⟨l.get (Fin.cast hc a), List.mem_toFinset.2 (List.get_mem _ _)⟩
    have hg : Function.Injective g := fun a b h => Fin.cast_injective hc <|
      hn.injective_get (congrArg Subtype.val (t.injective h))
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), mem_univ _, ?_⟩
    exact List.ext_getElem (by simp [hc]) (by simp [f, g])
  · intro σ _
    have hσ : ((List.ofFn (f ∘ σ)).map y).prod = ∏ i ∈ J, y i := by
      rw [List.map_ofFn, List.prod_ofFn, ← J.prod_coe_sort]
      exact Equiv.prod_comp (σ.trans t.symm) fun a : J => y a
    simp only [cutWeight, List.length_ofFn, hσ]
    rw [← Fin.sum_univ_eq_sum_range fun k => (∏ i ∈ J, y i) *
      (((cycleWeight e ((List.ofFn (f ∘ σ)).take (k + 1)) : ℤ) : R) *
        ((cycleWeight e ((List.ofFn (f ∘ σ)).take 1 ++
          (List.ofFn (f ∘ σ)).drop (k + 1)) : ℤ) : R)), mul_sum]
    simp only [List.map_append, List.map_take, List.map_drop, List.map_ofFn, f]

/-- The figure-eight linkings as a sum over lists. -/
theorem sum_prod_mul_figureEightOn_eq :
    ∑ J : Finset ι, (∏ i ∈ J, y i) * (figureEightOn e J : R) =
      ∑ l ∈ nodupListsIn univ, cutWeight e y l + ∑ i, y i := by
  have hJ : ∀ J : Finset ι, (∏ i ∈ J, y i) * (figureEightOn e J : R) =
      (∑ l ∈ (nodupListsIn univ).filter (fun l => l.toFinset = J), cutWeight e y l) +
        if J.card = 1 then ∏ i ∈ J, y i else 0 := fun J => by
    rw [← sum_perm_cutWeight e y J J.equivFin]
    simp only [figureEightOn, figureEightLinking, cycleWeight_submatrix, Int.cast_add,
      Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_add, mul_ite,
      mul_one, mul_zero]
  rw [sum_congr rfl fun J _ => hJ J, sum_add_distrib,
    sum_fiberwise (nodupListsIn univ) List.toFinset fun l => cutWeight e y l, ← sum_filter]
  refine congrArg _ ?_
  rw [show (univ.filter fun J : Finset ι => J.card = 1) = univ.map ⟨_, singleton_injective⟩ by
    ext J; simp [card_eq_one, eq_comm]]
  simp

/-- **The generating function of the figure-eight linkings.** -/
theorem sum_prod_mul_figureEightOn (hy : ∀ i, y i * y i = 0) (H : Matrix ι ι R)
    (hH : ∀ i j, H i j = e i j + ∑ k, e i k * y k * H k j) :
    ∑ J : Finset ι, (∏ i ∈ J, y i) * (figureEightOn e J : R) =
      ∑ i, y i * H i i ^ 2 + ∑ i, y i := by
  rw [sum_prod_mul_figureEightOn_eq]
  refine congrArg (· + _) ?_
  rw [sum_nodupListsIn]
  simp only [cutWeight, List.length_nil, range_zero, sum_empty, zero_add]
  refine sum_congr rfl fun i _ => ?_
  simp only [List.map_cons, List.prod_cons, List.length_cons, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.singleton_append, cycleWeight_cons, mul_assoc,
    ← mul_sum]
  rw [sum_cut y hy (univ.erase i)
    fun l₁ l₂ => (walkWeight e i l₁ i : R) * (walkWeight e i l₂ i : R)]
  have h := prod_compl_mul_eq e y hy H hH (univ.erase i) i i
  rw [compl_erase, compl_univ, insert_empty, prod_singleton] at h
  calc
    _ = y i * (walkSum e y (univ.erase i) i i) ^ 2 := by
      rw [pow_two, walkSum, sum_mul_sum]
      refine congrArg _ (sum_congr rfl fun l₁ _ => sum_congr rfl fun l₂ _ => ?_)
      ring
    _ = _ := by
      linear_combination -(H i i + walkSum e y (univ.erase i) i i) * h

end Walk

end Lescop
