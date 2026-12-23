import Canon.LinearAlgebra.Matrix.TraceIdentity
import Canon.Lemmas.OpenClosedTFT.Data.Cycles
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.CycleProd

/-!
# Products over the cycles of a permutation

Let `t` be a function on a monoid with `t (a * b) = t (b * a)`, let `σ` be a permutation of `Fin n`
and let `g i` be elements of the monoid. Along each cycle of `σ` we multiply the `g i`, and take the
value of `t` at the product. Some proofs use the product of these values over all cycles,
`Canon.CharacterVariety.GroupSkein.cycleProd t g σ`, which is defined by recursion. The official
`TraceAlgebra.permPhi` is the case where `t` is the formal trace of a free algebra. All other cases
are obtained from this one by substitution.

## Main results

* `Published3.Links.cycleProd_eq_prod_cycleMins`: a formula for `cycleProd`, cycle by cycle.
* `Published3.Links.permPhi_eq_cycleProd`: the official product is `cycleProd` for the formal trace.
* `Published3.Links.cycleProd_eq_aeval_permPhi`: all values of `cycleProd` come from the official
  product.
-/

open Equiv Equiv.Perm
open OpenClosedTFT (IsCycleList)
open Canon.CharacterVariety.GroupSkein (cycleProd cycleProd_zero cycleProd_symm_zero
  cycleProd_symm_succ)

namespace Published3.Links

/-- Replacing every entry `i` of a cycle list by a block `c i :: r i` gives a cycle list, if the new
permutation runs through each block and then to the next one. -/
private theorem isCycleList_flatMap {α β : Type*} {e : Perm α} {σ : Perm β} {c : α → β}
    {r : α → List β} (h : ∀ i, (c i :: r i).map σ = r i ++ [c (e i)]) {L : List α}
    (hL : IsCycleList e L) : IsCycleList σ (L.flatMap fun i => c i :: r i) := by
  have key : ∀ (x y : α) (M : List α), (x :: M).map e = M ++ [y] →
      ((x :: M).flatMap fun i => c i :: r i).map σ =
        r x ++ (M.flatMap fun i => c i :: r i) ++ [c y] := by
    intro x y M
    induction M generalizing x with
    | nil =>
      intro hM
      obtain rfl : e x = y := by simpa using hM
      simpa using h x
    | cons z M ih =>
      intro hM
      obtain ⟨rfl, hM⟩ : e x = z ∧ (z :: M).map e = M ++ [y] := by simpa using hM
      rw [List.flatMap_cons, List.map_append, h, ih _ hM]
      simp
  cases L with
  | nil => exact .nil σ
  | cons x L => exact IsCycleList.cons_iff.2 (key x x L (IsCycleList.cons_iff.1 hL))

/-- The cycles of a permutation of `Fin n` can be written as lists, such that `cycleProd t g σ` is
the product over them of the values of `t` at the products of `g`. -/
private theorem exists_cycleProd_eq {M S : Type*} [Monoid M] [CommMonoid S] (t : M → S) :
    ∀ {n : ℕ} (σ : Perm (Fin n)), ∃ Ls : List (List (Fin n)),
      (∀ L ∈ Ls, IsCycleList σ L) ∧ (∀ L ∈ Ls, L ≠ []) ∧ Ls.flatten.Nodup ∧
        (∀ x, x ∈ Ls.flatten) ∧
        ∀ g : Fin n → M, cycleProd t g σ = (Ls.map fun L => t (L.map g).prod).prod
  | 0, σ => ⟨[], by simp, by simp, by simp, fun x => x.elim0, fun g => cycleProd_zero t g σ⟩
  | n + 1, σ => by
    obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
    obtain ⟨Ls, hc, hne, hn, hx, ht⟩ := exists_cycleProd_eq t e
    let c : Fin n → Fin (n + 1) := fun i => if i.succ = p then 0 else i.succ
    let r : Fin n → List (Fin (n + 1)) := fun i => if i.succ = p then [i.succ] else []
    have hσ : ∀ i, (c i :: r i).map (decomposeFin.symm (p, e)) = r i ++ [c (e i)] := fun i => by
      have h : decomposeFin.symm (p, e) i.succ = c (e i) := by
        simp [c, swap_apply_def, Fin.succ_ne_zero]
      by_cases hi : i.succ = p
      · rw [show c i = 0 from if_pos hi, show r i = [i.succ] from if_pos hi, List.map_cons,
          List.map_singleton, h, decomposeFin_symm_apply_zero, hi, List.singleton_append]
      · rw [show c i = i.succ from if_neg hi, show r i = [] from if_neg hi, List.map_singleton, h,
          List.nil_append]
    have hmem : ∀ i x, x ∈ c i :: r i ↔ x = i.succ ∨ x = 0 ∧ i.succ = p := fun i x => by
      by_cases hi : i.succ = p <;> simp [c, r, hi, or_comm]
    have hF : (Ls.map fun L => L.flatMap fun i => c i :: r i).flatten =
        Ls.flatten.flatMap fun i => c i :: r i := by
      simp [List.flatMap_def, List.flatten_flatten, Function.comp_def]
    have hnd : (Ls.flatten.flatMap fun i => c i :: r i).Nodup := by
      refine List.nodup_flatMap.2 ⟨fun i _ => ?_, hn.imp fun {i j} hij x hi hj => ?_⟩
      · by_cases hi : i.succ = p
        · simp only [c, r, if_pos hi]
          simpa using (Fin.succ_ne_zero i).symm
        · simp [c, r, if_neg hi]
      · rcases (hmem i x).1 hi with rfl | ⟨rfl, hi'⟩
        · rcases (hmem j i.succ).1 hj with h | ⟨h, -⟩
          · exact hij (Fin.succ_injective n h)
          · exact Fin.succ_ne_zero i h
        · rcases (hmem j 0).1 hj with h | ⟨-, hj'⟩
          · exact Fin.succ_ne_zero j h.symm
          · exact hij (Fin.succ_injective n (hi'.trans hj'.symm))
    have hcov : ∀ x, x ∈ (Ls.flatten.flatMap fun i => c i :: r i) ↔ x ≠ 0 ∨ p ≠ 0 := fun x => by
      simp only [List.mem_flatMap, hx, true_and, hmem]
      constructor
      · rintro ⟨i, rfl | ⟨rfl, rfl⟩⟩
        exacts [.inl (Fin.succ_ne_zero i), .inr (Fin.succ_ne_zero i)]
      · intro h
        induction x using Fin.cases with
        | zero =>
          obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (h.resolve_left (not_not.2 rfl))
          exact ⟨i, .inr ⟨rfl, hi⟩⟩
        | succ i => exact ⟨i, .inl rfl⟩
    have hcyc : ∀ L ∈ Ls.map fun L => L.flatMap fun i => c i :: r i,
        IsCycleList (decomposeFin.symm (p, e)) L ∧ L ≠ [] := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine fun L hL => ⟨isCycleList_flatMap hσ (hc L hL), ?_⟩
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil L (hne L hL)
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩)
    have hval : ∀ (g : Fin (n + 1) → M) (L : List (Fin n)),
        ((L.flatMap fun i => c i :: r i).map g).prod =
          (L.map fun i => ((c i :: r i).map g).prod).prod := fun g L => by
      rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      rfl
    induction p using Fin.cases with
    | zero =>
      refine ⟨[0] :: Ls.map fun L => L.flatMap fun i => c i :: r i, fun L hL => ?_, fun L hL => ?_,
        ?_, fun x => ?_, fun g => ?_⟩
      · rcases List.mem_cons.1 hL with rfl | hL
        exacts [by simp [IsCycleList], (hcyc L hL).1]
      · rcases List.mem_cons.1 hL with rfl | hL
        exacts [by simp, (hcyc L hL).2]
      · rw [List.flatten_cons, hF, List.singleton_append, List.nodup_cons, hcov]
        exact ⟨by simp, hnd⟩
      · rw [List.flatten_cons, hF, List.singleton_append, List.mem_cons, hcov]
        simp [em]
      · rw [cycleProd_symm_zero, ht, List.map_cons, List.prod_cons, List.map_map]
        congr 2
        · simp
        · refine List.map_congr_left fun L _ => ?_
          rw [Function.comp_apply, hval]
          congr 3
          funext i
          simp [c, r, Fin.tail, Fin.succ_ne_zero]
    | succ q =>
      refine ⟨Ls.map fun L => L.flatMap fun i => c i :: r i, fun L hL => (hcyc L hL).1,
        fun L hL => (hcyc L hL).2, hF ▸ hnd, fun x => hF ▸ (hcov x).2 (.inr (Fin.succ_ne_zero q)),
        fun g => ?_⟩
      rw [cycleProd_symm_succ, ht, List.map_map]
      congr 1
      refine List.map_congr_left fun L _ => ?_
      rw [Function.comp_apply, hval]
      congr 3
      funext i
      rcases eq_or_ne i q with rfl | h
      · simp [c, r]
      · simp [c, r, h, Fin.tail]

section CycleWord

open TraceAlgebra

variable {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n)

/-- The word of a cycle runs through the points of the cycle. -/
private theorem mem_cycleWord_iff : b ∈ cycleWord σ a ↔ σ.SameCycle a b := by
  unfold cycleWord
  split_ifs with h
  · rw [List.mem_singleton, eq_comm]
    exact ⟨fun e => e ▸ .refl σ a, fun hs => (hs.eq_of_left h)⟩
  · rw [mem_toList_iff, mem_support]
    exact and_iff_left h

/-- The word of a cycle has no repetitions. -/
private theorem nodup_cycleWord : (cycleWord σ a).Nodup := by
  unfold cycleWord
  split_ifs with h
  exacts [List.nodup_singleton a, nodup_toList σ a]

/-- The word of a cycle follows the permutation. -/
private theorem isCycleList_cycleWord : IsCycleList σ (cycleWord σ a) := by
  unfold cycleWord
  split_ifs with h
  · simp [IsCycleList, h]
  · rw [IsCycleList, ← toList_pow_apply_eq_rotate, pow_one]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_map, getElem_toList, getElem_toList, ← mul_apply, ← mul_apply, ← pow_succ,
      ← pow_succ']

variable {σ} in
/-- For a function `t` with `t (a * b) = t (b * a)`, the product `cycleProd t g σ` is taken over the
cycles of `σ`, each written from its least element on. -/
theorem cycleProd_eq_prod_cycleMins {M S : Type*} [Monoid M] [CommMonoid S] {t : M → S}
    (ht : ∀ a b, t (a * b) = t (b * a)) (g : Fin n → M) :
    cycleProd t g σ = ∏ a ∈ cycleMins σ, t ((cycleWord σ a).map g).prod := by
  have hrot : ∀ (L : List (Fin n)) (k : ℕ), t ((L.rotate k).map g).prod = t (L.map g).prod := by
    intro L k
    rw [List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append, ht,
      ← List.prod_append, ← List.map_append, List.take_append_drop]
  obtain ⟨Ls, hc, hne, hn, hx, hg⟩ := exists_cycleProd_eq t σ
  have hmin : ∀ {a}, a ∈ cycleMins σ ↔ ∀ b, σ.SameCycle a b → a ≤ b := by simp [cycleMins]
  have h := OpenClosedTFT.prod_map_eq_cycleProd (f := fun L => t (L.map g).prod) hrot
    (σ := σ) (Ls := (cycleMins σ).toList.map (cycleWord σ)) (s := Finset.univ)
    (by simpa using fun a _ => isCycleList_cycleWord σ a)
    (by simpa using fun a _ => List.ne_nil_of_mem ((mem_cycleWord_iff σ a a).2 (.refl σ a)))
    (by
      rw [← List.flatMap_def, List.nodup_flatMap]
      refine ⟨fun a _ => nodup_cycleWord σ a, (Finset.nodup_toList _).imp_of_mem
        fun {a b} ha hb hab x hxa hxb => hab ?_⟩
      rw [Finset.mem_toList, hmin] at ha hb
      rw [mem_cycleWord_iff] at hxa hxb
      exact le_antisymm (ha b (hxa.trans hxb.symm)) (hb a (hxb.trans hxa.symm)))
    (fun x => by
      obtain ⟨a, ha, hle⟩ := Set.exists_min_image {b | σ.SameCycle x b} id (Set.toFinite _)
        ⟨x, .refl σ x⟩
      rw [← List.flatMap_def, List.mem_flatMap]
      exact ⟨fun _ => Finset.mem_univ x, fun _ => ⟨a, Finset.mem_toList.2 (hmin.2 fun b hb =>
        hle b (ha.trans hb)), (mem_cycleWord_iff σ a x).2 ha.symm⟩⟩)
  rw [hg, OpenClosedTFT.prod_map_eq_cycleProd (f := fun L => t (L.map g).prod) hrot hc hne hn
    (s := Finset.univ) (by simpa using hx), ← h, List.map_map, ← Finset.prod_map_toList]
  rfl

end CycleWord

section Trace

open TraceAlgebra

/-- The basis of words of a free algebra consists of the products of generators. -/
private theorem basisFreeMonoid_apply {S I : Type*} [CommSemiring S] (w : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid S I w = (w.toList.map (FreeAlgebra.ι S)).prod := by
  rw [FreeAlgebra.basisFreeMonoid, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  refine (MonoidAlgebra.lift_single _ _ _).trans ?_
  rw [one_smul, FreeMonoid.lift_apply]

variable {R I : Type*} [CommRing R]

/-- The formal trace of a product of generators is the variable at its cyclic word. -/
private theorem trace_prod_map_ι (w : List I) :
    TraceAlgebra.trace R I (w.map (FreeAlgebra.ι (TraceAlgebra R I))).prod = tr w := by
  rw [← FreeMonoid.toList_ofList w, ← basisFreeMonoid_apply, TraceAlgebra.trace,
    Module.Basis.constr_basis]

/-- The formal trace of a product does not depend on the order of the two factors. -/
private theorem trace_mul_comm (x y : FreeAlgebra (TraceAlgebra R I) I) :
    TraceAlgebra.trace R I (x * y) = TraceAlgebra.trace R I (y * x) := by
  have h : (LinearMap.mul (TraceAlgebra R I) (FreeAlgebra (TraceAlgebra R I) I)).compr₂
      (TraceAlgebra.trace R I) = (LinearMap.mul _ _).flip.compr₂ (TraceAlgebra.trace R I) := by
    refine (FreeAlgebra.basisFreeMonoid _ I).ext fun u =>
      (FreeAlgebra.basisFreeMonoid _ I).ext fun v => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', LinearMap.mul_apply', basisFreeMonoid_apply, basisFreeMonoid_apply,
      ← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append,
      trace_prod_map_ι, trace_prod_map_ι]
    exact congrArg MvPolynomial.X (Cycle.coe_eq_coe.2 List.isRotated_append)
  exact LinearMap.congr_fun₂ h x y

/-- **Products over the cycles of a permutation.** The official product `TraceAlgebra.permPhi σ Y`
over the cycles of `σ` is `Canon.CharacterVariety.GroupSkein.cycleProd` for the formal trace. -/
theorem permPhi_eq_cycleProd {n : ℕ} (σ : Perm (Fin n))
    (Y : Fin n → FreeAlgebra (TraceAlgebra R I) I) :
    permPhi σ Y = cycleProd (TraceAlgebra.trace R I) Y σ :=
  (cycleProd_eq_prod_cycleMins trace_mul_comm Y).symm

variable (R) in
/-- For a function `t` with `t (a * b) = t (b * a)` and values in a commutative algebra, the product
`cycleProd t g σ` is a value of the official product at the generators of the free algebra: the
variable of each cyclic word is replaced by the value of `t` at the product of the `g i` along the
word. -/
theorem cycleProd_eq_aeval_permPhi {M S : Type*} [Monoid M] [CommRing S] [Algebra R S] {t : M → S}
    (ht : ∀ a b, t (a * b) = t (b * a)) {n : ℕ} (g : Fin n → M) (σ : Perm (Fin n)) :
    cycleProd t g σ = MvPolynomial.aeval (R := R)
      (cyclicLift (fun w => t (w.map g).prod) fun u v => by
        rw [List.map_append, List.map_append, List.prod_append, List.prod_append, ht])
      (permPhi σ (FreeAlgebra.ι (TraceAlgebra R (Fin n)))) := by
  rw [cycleProd_eq_prod_cycleMins ht, permPhi, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [trace_prod_map_ι, tr, MvPolynomial.aeval_X]
  rfl

end Trace

end Published3.Links
