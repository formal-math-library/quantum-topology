/-
The positions of a closed braid arranged along their components.
-/
import Canon.Lemmas.HenningsSmall.PathSum
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Mul

/-!
# Paths along components

The positions `ι` of a closed braid are sent to their components `C`, and the positions of a
component are listed in the order in which it runs through them.

## Main definitions

* `HenningsSmall.Paths`: the data.
* `HenningsSmall.Paths.later`: the sums of degrees at later places.
* `HenningsSmall.Paths.pushMatrix`: the matrix of a quadratic form on positions, added up over
  components.
* `HenningsSmall.Paths.mergeMul`: the product of the beads along every component.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function

namespace HenningsSmall

/-- The positions `ι` sent to components `C`, with a list of the positions of every component. -/
structure Paths (ι C : Type*) where
  /-- The component of a position. -/
  cmp : ι → C
  /-- The positions of a component in their order. -/
  path : C → List ι
  nodup : ∀ c, (path c).Nodup
  mem_path : ∀ p c, p ∈ path c ↔ cmp p = c

namespace Paths

variable {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (P : Paths ι C)

/-- The sum of `d` over the later places of the component of a position. -/
def later (d : ι → ℤ) (p : ι) : ℤ := tailSum (P.path (P.cmp p)) d p

/-- The indicator of the positions of a component. -/
def ind (c : C) (p : ι) : ℤ := if P.cmp p = c then 1 else 0

/-- The sums over the components. -/
def push (x : ι → ℤ) (c : C) : ℤ := P.ind c ⬝ᵥ x

/-- A matrix on positions, added up over the components. -/
def pushMatrix (X : Matrix ι ι ℤ) : Matrix C C ℤ := of fun c c' => P.ind c ⬝ᵥ X *ᵥ P.ind c'

omit [Fintype ι] [Fintype C] [DecidableEq C] in
/-- The later sums are additive. -/
theorem later_add (d e : ι → ℤ) : P.later (d + e) = P.later d + P.later e :=
  funext fun _ => tailSum_add _ _ _ _

omit [Fintype C] in
/-- The sum along a path is the sum over the component. -/
theorem sum_map_path (x : ι → ℤ) (c : C) : ((P.path c).map x).sum = P.push x c := by
  rw [← List.sum_toFinset _ (P.nodup c), push, dotProduct]
  have : (P.path c).toFinset = Finset.univ.filter fun p => P.cmp p = c := by
    ext p
    simp [P.mem_path]
  rw [this, Finset.sum_filter]
  simp only [ind, ite_mul, one_mul, zero_mul]

omit [DecidableEq C] in
/-- The pairings along all paths add up to the pairing with the later sums. -/
theorem sum_tailPair [DecidableEq C] (x d : ι → ℤ) :
    ∑ c, tailPair (P.path c) x d = x ⬝ᵥ P.later d := by
  have h : ∀ c, tailPair (P.path c) x d =
      ∑ p ∈ Finset.univ.filter (fun p => P.cmp p = c), x p * P.later d p := fun c => by
    rw [tailPair_eq_sum (P.nodup c), ← List.sum_toFinset _ (P.nodup c)]
    refine Finset.sum_congr (by ext p; simp [P.mem_path]) fun p hp => ?_
    rw [later, (Finset.mem_filter.1 hp).2]
  simp only [h]
  exact Finset.sum_fiberwise _ _ fun p => x p * P.later d p

omit [Fintype ι] [Fintype C] in
/-- A place that is last on its component: the places before it are the others. -/
theorem later_single_last {c : C} {l : List ι} {p : ι} (h : P.path c = l ++ [p]) (e : ℤ) :
    P.later (Pi.single p e) + Pi.single p e = e • P.ind c := by
  have hn := P.nodup c
  rw [h] at hn
  have hp : P.cmp p = c := (P.mem_path p c).1 (by simp [h])
  funext r
  have hmem := P.mem_path r c
  rw [h, List.mem_append, List.mem_singleton] at hmem
  rw [Pi.add_apply, later, Pi.smul_apply, ind, smul_eq_mul]
  by_cases hr : P.cmp r = c
  · rw [if_pos hr, mul_one, hr, h, tailSum_single hn]
    by_cases hrp : r = p
    · subst hrp
      simp [show r ∉ l from fun hl => (List.nodup_append.1 hn).2.2 r hl r (by simp) rfl]
    · simp [(hmem.2 hr).resolve_right hrp, hrp]
  · rw [if_neg hr, mul_zero, Pi.single_eq_of_ne (fun hrp : r = p => hr (by rw [hrp]; exact hp)),
      add_zero]
    exact tailSum_eq_zero_of_forall (fun t ht => Pi.single_eq_of_ne
      (fun htp : t = p => hr (((P.mem_path t _).1 ht).symm.trans (by rw [htp]; exact hp))) _) r

omit [Fintype ι] [Fintype C] in
/-- A place that is first on its component sees nothing. -/
theorem later_single_first {c : C} {l : List ι} {s : ι} (h : P.path c = s :: l) (e : ℤ) :
    P.later (Pi.single s e) = 0 := by
  have hn := P.nodup c
  rw [h] at hn
  have hs : P.cmp s = c := (P.mem_path s c).1 (by simp [h])
  funext r
  rw [later, Pi.zero_apply]
  by_cases hr : P.cmp r = c
  · rw [hr, h]
    exact (tailSum_single (l₁ := []) hn e r).trans (if_neg List.not_mem_nil)
  · exact tailSum_eq_zero_of_forall (fun t ht => Pi.single_eq_of_ne
      (fun hts : t = s => hr (((P.mem_path t _).1 ht).symm.trans (by rw [hts]; exact hs))) _) r

omit [Fintype ι] [Fintype C] in
/-- Of two adjacent places the second is seen by the first and by those that see the first. -/
theorem later_single_adjacent {c : C} {l₁ l₂ : List ι} {p s : ι}
    (h : P.path c = l₁ ++ p :: s :: l₂) (e : ℤ) :
    P.later (Pi.single s e) = P.later (Pi.single p e) + Pi.single p e := by
  have hn := P.nodup c
  rw [h] at hn
  have hp : P.cmp p = c := (P.mem_path p c).1 (by simp [h])
  have hs : P.cmp s = c := (P.mem_path s c).1 (by simp [h])
  have hn' : ((l₁ ++ [p]) ++ s :: l₂).Nodup := by simpa using hn
  funext r
  rw [Pi.add_apply, later, later]
  by_cases hr : P.cmp r = c
  · rw [hr, h, tailSum_single hn e r, show l₁ ++ p :: s :: l₂ = (l₁ ++ [p]) ++ s :: l₂ by simp,
      tailSum_single hn' e r]
    have hpl : p ∉ l₁ := fun hl => (List.nodup_append.1 hn).2.2 p hl p (by simp) rfl
    by_cases hrp : r = p
    · subst hrp
      simp [hpl]
    · simp [hrp]
  · rw [Pi.single_eq_of_ne (fun hrp : r = p => hr (by rw [hrp]; exact hp)), add_zero,
      tailSum_eq_zero_of_forall (fun t ht => Pi.single_eq_of_ne
        (fun h' : t = s => hr (((P.mem_path t _).1 ht).symm.trans (by rw [h']; exact hs))) _) r,
      tailSum_eq_zero_of_forall (fun t ht => Pi.single_eq_of_ne
        (fun h' : t = p => hr (((P.mem_path t _).1 ht).symm.trans (by rw [h']; exact hp))) _) r]

section Merge

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

omit [Fintype ι] [Fintype C] [DecidableEq C] in
/-- A changed bead leaves the products on the other paths. -/
theorem prod_map_update_of_ne (b : ι → A) {p : ι} (x : A) {c : C} (hc : c ≠ P.cmp p) :
    ((P.path c).map (update b p x)).prod = ((P.path c).map b).prod := by
  refine congrArg _ (List.map_congr_left fun r hr => update_of_ne (fun h => hc ?_) _ _)
  rw [← h, (P.mem_path r c).1 hr]

omit [Fintype ι] [Fintype C] [DecidableEq C] in
/-- The product along a path is linear in every bead. -/
theorem exists_prod_map_update (b : ι → A) (p : ι) :
    ∃ y z : A, ∀ x, ((P.path (P.cmp p)).map (update b p x)).prod = y * x * z := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((P.mem_path p _).2 rfl)
  have hn := P.nodup (P.cmp p)
  rw [hl, List.nodup_append] at hn
  refine ⟨(l₁.map b).prod, (l₂.map b).prod, fun x => ?_⟩
  rw [hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons, update_self,
    mul_assoc]
  congr 2
  · exact List.map_congr_left fun r hr =>
      update_of_ne (fun h => hn.2.2 r hr p List.mem_cons_self h) _ _
  · refine congrArg _ (List.map_congr_left fun r hr => update_of_ne (fun h => ?_) _ _)
    exact (List.nodup_cons.1 hn.2.1).1 (h ▸ hr)

omit [Fintype ι] [Fintype C] in
/-- The tensor of the products along the paths, with one bead changed. -/
theorem prods_update (b : ι → A) (p : ι) (x : A) :
    (fun c => ((P.path c).map (update b p x)).prod) =
      update (fun c => ((P.path c).map b).prod) (P.cmp p)
        (((P.path (P.cmp p)).map (update b p x)).prod) := by
  funext c
  rcases eq_or_ne c (P.cmp p) with rfl | hc
  · rw [update_self]
  · rw [update_of_ne hc, P.prod_map_update_of_ne b x hc]

variable (k A) in
/-- The product of beads along every component. -/
def mergeMul : MultilinearMap k (fun _ : ι => A) (⨂[k] _ : C, A) where
  toFun b := PiTensorProduct.tprod k fun c => ((P.path c).map b).prod
  map_update_add' {dec} b p x y := by
    rw [Subsingleton.elim dec ‹DecidableEq ι›]
    obtain ⟨u, w, h⟩ := P.exists_prod_map_update b p
    rw [P.prods_update b p (x + y), P.prods_update b p x, P.prods_update b p y, h, h, h,
      mul_add, add_mul, MultilinearMap.map_update_add]
  map_update_smul' {dec} b p r x := by
    rw [Subsingleton.elim dec ‹DecidableEq ι›]
    obtain ⟨u, w, h⟩ := P.exists_prod_map_update b p
    rw [P.prods_update b p (r • x), P.prods_update b p x, h, h, mul_smul_comm, smul_mul_assoc,
      MultilinearMap.map_update_smul]

omit [Fintype ι] [DecidableEq ι] [Fintype C] in
@[simp] theorem mergeMul_apply (b : ι → A) :
    P.mergeMul k A b = PiTensorProduct.tprod k fun c => ((P.path c).map b).prod := rfl

end Merge

end Paths

end HenningsSmall
