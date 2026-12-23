import Canon.Lemmas.Links2.Shuffle.Steps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The boundary of a cross product of ordered simplices

The cross product of two ordered simplices is written as a sum over sets of steps, and its boundary
is computed by the Leibniz rule.
-/

noncomputable section

namespace Published2.Shuffle

open Finset ChainFactorization.EilenbergZilber

variable {p q : ℕ} {V W : Type*}

/-- The vertices `(a_{f t}, b_{g t})`, where indices beyond the last vertex stand for that one. -/
def cell (n : ℕ) (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) (f g : ℕ → ℕ) (t : Fin (n + 1)) :
    V × W :=
  (a ⟨min (f t) p, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    b ⟨min (g t) q, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- The cross product as a sum over the sets of steps in the first direction. -/
theorem crossProduct_eq_sum (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) :
    crossProduct a b = ∑ S ∈ (range (p + q)).powersetCard p,
      Finsupp.single (cell (p + q) a b (EZ.lv S) (fun x => x - EZ.lv S x)) (EZ.sgn p S) := by
  refine sum_eq_sum_steps _ _ fun S hS => ?_
  rw [sign_ofSteps]
  congr 1
  funext t
  have h1 := ((ofSteps S hS).1 t).1.2
  have h2 := ((ofSteps S hS).1 t).2.2
  refine Prod.ext (congrArg a (Fin.ext ?_)) (congrArg b (Fin.ext ?_))
  · exact (min_eq_left (Nat.lt_succ_iff.1 h1)).symm
  · exact (min_eq_left (Nat.lt_succ_iff.1 h2)).symm

/-- The cross product, with its dimension `p + q` called `n`. -/
def cross {n : ℕ} (h : p + q = n) (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) :
    (Fin (n + 1) → V × W) →₀ ℤ :=
  (crossProduct a b).mapDomain fun s t => s (t.cast (by rw [h]))

/-- The cross product in dimension `p + q`. -/
theorem cross_rfl (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) :
    cross rfl a b = crossProduct a b :=
  Finsupp.mapDomain_id

/-- The cross product as a sum over the sets of steps in the first direction. -/
theorem cross_eq_sum {n : ℕ} (h : p + q = n) (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) :
    cross h a b = ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
      Finsupp.single (cell n a b (EZ.lv S) (fun x => x - EZ.lv S x)) 1 := by
  subst h
  rw [cross_rfl, crossProduct_eq_sum]
  exact sum_congr rfl fun S _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The boundary of a chain of ordered simplices: the alternating sum of the faces. -/
def boundary {X : Type*} (n : ℕ) : ((Fin (n + 2) → X) →₀ ℤ) →ₗ[ℤ] (Fin (n + 1) → X) →₀ ℤ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℤ ℤ fun s => s ∘ i.succAbove

/-- The boundary of an ordered simplex. -/
theorem boundary_single {X : Type*} {n : ℕ} (s : Fin (n + 2) → X) (c : ℤ) :
    boundary n (Finsupp.single s c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s ∘ i.succAbove) c := by
  rw [boundary, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- A face of the simplex of a pair of functions. -/
theorem cell_comp_succAbove (n : ℕ) (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) (f g : ℕ → ℕ)
    (i : Fin (n + 2)) :
    cell (n + 1) a b f g ∘ i.succAbove =
      cell n a b (fun x => f (EZ.skp i x)) (fun x => g (EZ.skp i x)) := by
  funext t
  have : ((i.succAbove t : Fin (n + 2)) : ℕ) = EZ.skp i t := by
    unfold EZ.skp
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> rfl
  simp only [cell, Function.comp_apply, this]

/-- The simplex of a pair of functions depends on their values at its places only. -/
theorem cell_congr (n : ℕ) (a : Fin (p + 1) → V) (b : Fin (q + 1) → W) {f f' g g' : ℕ → ℕ}
    (hf : ∀ x ≤ n, f x = f' x) (hg : ∀ x ≤ n, g x = g' x) :
    cell n a b f g = cell n a b f' g' := by
  funext t
  simp only [cell, hf t (Nat.lt_succ_iff.1 t.2), hg t (Nat.lt_succ_iff.1 t.2)]

/-- A simplex that skips the vertex `i` of the first factor. -/
theorem cell_face_left (n : ℕ) (a : Fin (p + 2) → V) (b : Fin (q + 1) → W) {f : ℕ → ℕ}
    (g : ℕ → ℕ) (i : Fin (p + 2)) (hf : ∀ x ≤ n, f x ≤ p) :
    cell n a b (fun x => EZ.skp i (f x)) g = cell n (a ∘ i.succAbove) b f g := by
  funext t
  have h := hf t (Nat.lt_succ_iff.1 t.2)
  refine Prod.ext (congrArg a (Fin.ext ?_)) rfl
  simp only [EZ.skp, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, min_eq_left h]
  split_ifs <;> simp <;> omega

/-- A simplex that skips the vertex `j` of the second factor. -/
theorem cell_face_right (n : ℕ) (a : Fin (p + 1) → V) (b : Fin (q + 2) → W) (f : ℕ → ℕ)
    {g : ℕ → ℕ} (j : Fin (q + 2)) (hg : ∀ x ≤ n, g x ≤ q) :
    cell n a b f (fun x => EZ.skp j (g x)) = cell n a (b ∘ j.succAbove) f g := by
  funext t
  have h := hg t (Nat.lt_succ_iff.1 t.2)
  refine Prod.ext rfl (congrArg b (Fin.ext ?_))
  simp only [EZ.skp, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, min_eq_left h]
  split_ifs <;> simp <;> omega

/-- The boundary of a cross product as a sum over the faces of all shuffles. -/
theorem boundary_cross_eq {n : ℕ} (h : p + q = n + 1) (a : Fin (p + 1) → V)
    (b : Fin (q + 1) → W) :
    boundary n (cross h a b) =
      ∑ x ∈ EZ.P n p, EZ.w p (fun f g => Finsupp.single (cell n a b f g) (1 : ℤ)) x := by
  rw [cross_eq_sum, map_sum, EZ.P, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [map_smul, boundary_single, smul_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => EZ.w p (fun f g => Finsupp.single (cell n a b f g) (1 : ℤ))
      (S, i))]
  refine sum_congr rfl fun i _ => ?_
  rw [cell_comp_succAbove, smul_smul, EZ.w]

/-- The sum over the shuffles of a face of the first simplex. -/
theorem sum_face_left {n : ℕ} (h : p + q = n) (a : Fin (p + 2) → V) (b : Fin (q + 1) → W)
    (i : Fin (p + 2)) :
    ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
      Finsupp.single (cell n a b (fun x => EZ.skp i (EZ.lv S x)) fun x => x - EZ.lv S x) (1 : ℤ) =
      cross h (a ∘ i.succAbove) b := by
  rw [cross_eq_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [cell_face_left n a b _ i fun x _ => (EZ.lv_le_card S x).trans (mem_powersetCard.1 hS).2.le]

/-- The sum over the shuffles of a face of the second simplex. -/
theorem sum_face_right {n : ℕ} (h : p + q = n) (a : Fin (p + 1) → V) (b : Fin (q + 2) → W)
    (j : Fin (q + 2)) :
    ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
      Finsupp.single (cell n a b (fun x => EZ.lv S x) fun x => EZ.skp j (x - EZ.lv S x)) (1 : ℤ) =
      cross h a (b ∘ j.succAbove) := by
  rw [cross_eq_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powersetCard.1 hS
  rw [cell_face_right n a b _ j fun x hx => by
    have h1 := EZ.lv_le_add S hx
    rw [EZ.lv_of_subset hS'.1 le_rfl, hS'.2] at h1
    omega]

/-- **The Leibniz rule**: `∂(a × b) = ∂a × b + (-1)^(p+1) a × ∂b` for a `(p + 1)`-simplex `a` and a
`(q + 1)`-simplex `b`. -/
theorem boundary_cross {n : ℕ} (h : p + 1 + (q + 1) = n + 1) (a : Fin (p + 2) → V)
    (b : Fin (q + 2) → W) :
    boundary n (cross h a b) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          cross (show p + (q + 1) = n by omega) (a ∘ i.succAbove) b +
        (-1 : ℤ) ^ (p + 1) • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
          cross (show p + 1 + q = n by omega) a (b ∘ j.succAbove) := by
  rw [boundary_cross_eq, EZ.shuffle_boundary n (fun f f' g g' hf hg => by
    rw [cell_congr n a b hf hg]) h, if_neg (Nat.succ_ne_zero p), if_neg (Nat.succ_ne_zero q),
    sum_range, sum_range]
  simp only [Nat.add_sub_cancel, sum_face_left (show p + (q + 1) = n by omega) a b,
    sum_face_right (show p + 1 + q = n by omega) a b]

end Published2.Shuffle
