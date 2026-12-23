/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualBases
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Rows
import Canon.FurtherTheorems.GraphHQFT.Plexus

/-!
# The states of the rims at coupons

The states of a rim are dual bases, and the weight of a coupon is multilinear in the vectors at its
bases.  So the sum over the states of the rims at the coupons joins the vectors of the strands to
the coupons.

## Main results

* `FurtherTheory.GraphHQFT.sum_couponWeight`: one coupon.
* `FurtherTheory.GraphHQFT.finsum_prod_couponWeight`: all coupons.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open StateSum (sphericalTrace)

universe w v'' v u' u

noncomputable section

/-- A multilinear map at sums. -/
theorem MultilinearMap.sum_prod_smul {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ l, AddCommMonoid (M l)] [∀ l, Module R (M l)] {P : Type*} [AddCommMonoid P]
    [Module R P] (φ : MultilinearMap R M P) (N : ι → ℕ) (c : ι → ℕ → R) (v : ∀ l, ℕ → M l) :
    ∑ n ∈ Fintype.piFinset fun l => Finset.range (N l), (∏ l, c l (n l)) • φ (fun l => v l (n l)) =
      φ fun l => ∑ n ∈ Finset.range (N l), c l n • v l n := by
  rw [MultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun n _ => (φ.map_smul_univ _ _).symm

namespace FurtherTheory.GraphHQFT

section Sums

/-- A sum over states at the points of several sets, for a product of functions of those at each of
them. -/
theorem finsum_sigma_mul_prod {k : Type*} [CommSemiring k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → Type*} [∀ c, Fintype (L c)] [∀ c, DecidableEq (L c)] (h : (Σ c, L c) → ℕ → k)
    (N : (Σ c, L c) → ℕ) (hN : ∀ l n, N l ≤ n → h l n = 0) (K : ∀ c, (L c → ℕ) → k) :
    ∑ᶠ n : (Σ c, L c) → ℕ, (∏ l, h l (n l)) * ∏ c, K c (fun l => n ⟨c, l⟩) =
      ∏ c, ∑ n ∈ Fintype.piFinset fun l => Finset.range (N ⟨c, l⟩),
        (∏ l, h ⟨c, l⟩ (n l)) * K c n := by
  rw [finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun l => Finset.range (N l)),
    Finset.prod_univ_sum]
  · refine Finset.sum_equiv (Equiv.piCurry fun (_ : ι) _ => ℕ) (fun n => ?_) fun n _ => ?_
    · simp only [Fintype.mem_piFinset]
      exact Sigma.forall
    · rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
      rfl
  · intro n hn
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    by_contra! hl
    obtain ⟨l, hl⟩ := hl
    exact hn (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ l) (hN l _ hl)) _)

/-- A sum over states at the bottom and the top of a coupon. -/
theorem sum_piFinset_bool {M : Type*} [AddCommMonoid M] {s : Bool → ℕ}
    (N : ((top : Bool) × Fin (s top)) → ℕ) (g : (Fin (s false) → ℕ) → (Fin (s true) → ℕ) → M) :
    ∑ n ∈ Fintype.piFinset fun l => Finset.range (N l),
        g (fun l => n ⟨false, l⟩) (fun l => n ⟨true, l⟩) =
      ∑ n ∈ Fintype.piFinset fun l => Finset.range (N ⟨false, l⟩),
        ∑ n' ∈ Fintype.piFinset fun l => Finset.range (N ⟨true, l⟩), g n n' := by
  rw [← Finset.sum_product']
  let e : (((top : Bool) × Fin (s top)) → ℕ) ≃ (Fin (s false) → ℕ) × (Fin (s true) → ℕ) :=
    { toFun n := (fun l => n ⟨false, l⟩, fun l => n ⟨true, l⟩)
      invFun p l := match l with
        | ⟨false, l⟩ => p.1 l
        | ⟨true, l⟩ => p.2 l
      left_inv n := funext fun ⟨b, l⟩ => by cases b <;> rfl
      right_inv _ := rfl }
  refine Finset.sum_equiv e (fun n => ?_) fun _ _ => rfl
  simp [Fintype.mem_piFinset, Sigma.forall, e]

end Sums

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]
  (hC : IsNonDegenerate C)

include hC

/-- The vectors at the inputs of a coupon. -/
theorem sum_row {m : ℕ} (A : Fin m → D) (i : Fin (m + 1) → C)
    (x : ∀ l : Fin m, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ) :
    ∑ n ∈ Fintype.piFinset fun l : Fin m => Finset.range
        (Module.finrank k (i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)),
      (∏ l, sphericalTrace k _ (x l ≫ covec k _ _ (n l))) •
        row F A i (fun l => vec k _ _ (n l)) = row F A i x := by
  obtain ⟨φ, hφ⟩ := exists_row_eq k F A i
  simp only [← hφ]
  refine (φ.sum_prod_smul _ (fun l n => sphericalTrace k _ (x l ≫ covec k _ _ n))
    fun l n => vec k _ _ n).trans (congrArg φ (funext fun l => ?_))
  exact (Finset.sum_range _).trans (sum_trace_covec hC (x l))

variable [RightRigidCategory D] [PivotalCategoryB D]

/-- The vectors at the outputs of a coupon. -/
theorem sum_corow {m : ℕ} (e : Fin m → Bool) (U : Fin m → D) (i : Fin (m + 1) → C)
    (x : ∀ l : Fin m, i l.succ ⟶ F.obj (signed (e l != false) (U l)) ⊗ i l.castSucc) :
    ∑ n ∈ Fintype.piFinset fun l : Fin m => Finset.range
        (Module.finrank k (i l.succ ⟶ F.obj (signed (e l != false) (U l)) ⊗ i l.castSucc)),
      (∏ l, sphericalTrace k _ (x l ≫ covec k _ _ (n l))) •
        corow F (fun l => signed (e l != true) (U l)) i
          (fun l => asOutput F (U l) (e l) (vec k _ _ (n l))) =
      corow F (fun l => signed (e l != true) (U l)) i fun l => asOutput F (U l) (e l) (x l) := by
  obtain ⟨φ, hφ⟩ := exists_corow_eq k F (fun l => signed (e l != true) (U l)) i
  simp only [← hφ]
  refine (φ.sum_prod_smul _ (fun l n => sphericalTrace k _ (x l ≫ covec k _ _ n))
    fun l n => asOutput F (U l) (e l) (vec k _ _ n)).trans (congrArg φ (funext fun l => ?_))
  conv_rhs => rw [← sum_trace_covec (k := k) hC (x l)]
  simp [asOutput, whiskerLeft_sum, Preadditive.sum_comp, Finset.sum_range]

/-- **The sum over the states of the rims at a coupon** joins the vectors of the strands to it. -/
theorem sum_couponWeight {s : Bool → ℕ} (A : Fin (s false) → D) (e : Fin (s true) → Bool)
    (U : Fin (s true) → D) (f : tensorObj A ⟶ tensorObj fun l => signed (e l != true) (U l))
    (i : Fin (s false + 1) → C) (j : Fin (s true + 1) → C)
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, j l.succ ⟶ F.obj (signed (e l != false) (U l)) ⊗ j l.castSucc)
    {h : ((top : Bool) × Fin (s top)) → ℕ → k} {N : ((top : Bool) × Fin (s top)) → ℕ}
    (h₀ : ∀ l n, h ⟨false, l⟩ n = sphericalTrace k _ (x l ≫ covec k _ _ n))
    (h₁ : ∀ l n, h ⟨true, l⟩ n = sphericalTrace k _ (y l ≫ covec k _ _ n))
    (N₀ : ∀ l, N ⟨false, l⟩ = Module.finrank k (i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ))
    (N₁ : ∀ l, N ⟨true, l⟩ = Module.finrank k (j l.succ ⟶ F.obj (signed (e l != false) (U l)) ⊗
      j l.castSucc)) :
    ∑ n ∈ Fintype.piFinset fun l => Finset.range (N l), (∏ l, h l (n l)) *
        couponWeight k F f i j (fun l => vec k _ _ (n ⟨false, l⟩))
          (fun l => asOutput F (U l) (e l) (vec k _ _ (n ⟨true, l⟩))) =
      couponWeight k F f i j x fun l => asOutput F (U l) (e l) (y l) := by
  simp only [Fintype.prod_sigma, Fintype.prod_bool, h₀, h₁]
  rw [sum_piFinset_bool N fun n n' => ((∏ l, sphericalTrace k _ (y l ≫ covec k _ _ (n' l))) *
    ∏ l, sphericalTrace k _ (x l ≫ covec k _ _ (n l))) *
      couponWeight k F f i j (fun l => vec k _ _ (n l))
        fun l => asOutput F (U l) (e l) (vec k _ _ (n' l))]
  simp only [N₀, N₁]
  by_cases hij : j 0 = i 0 ∧ i (Fin.last _) = j (Fin.last _)
  · simp only [couponWeight, dif_pos hij]
    rw [← sum_row (k := k) F hC A i x, ← sum_corow (k := k) F hC e U j y]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, Linear.smul_comp,
      Linear.comp_smul, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · simp only [couponWeight, dif_neg hij, mul_zero, Finset.sum_const_zero]

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- **The sum over the states of the rims at the coupons** joins the vectors of the strands to the
coupons. -/
theorem finsum_prod_couponWeight (U : Γ.Leg → D)
    (f : ∀ c : Fin Γ.coupons,
      tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
        tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))
    (i : ∀ c top, Fin ((Γ.legs c top).length + 1) → C)
    (x : ∀ c l, i c false l.castSucc ⟶
      F.obj (signed (((Γ.legs c false).get l).2 != false) (U ⟨c, false, l⟩)) ⊗ i c false l.succ)
    (y : ∀ c l, i c true l.succ ⟶
      F.obj (signed (((Γ.legs c true).get l).2 != false) (U ⟨c, true, l⟩)) ⊗ i c true l.castSucc)
    {w : Γ.Leg → ℕ → k}
    (hx : ∀ c l n, w ⟨c, false, l⟩ n = sphericalTrace k _ (x c l ≫ covec k _ _ n))
    (hy : ∀ c l n, w ⟨c, true, l⟩ n = sphericalTrace k _ (y c l ≫ covec k _ _ n)) :
    ∑ᶠ n : Γ.Leg → ℕ, (∏ l, w l (n l)) *
        ∏ c, couponWeight k F (f c) (i c false) (i c true) (fun l => vec k _ _ (n ⟨c, false, l⟩))
          (fun l => asOutput F _ _ (vec k _ _ (n ⟨c, true, l⟩))) =
      ∏ c, couponWeight k F (f c) (i c false) (i c true) (x c) fun l => asOutput F _ _ (y c l) := by
  let N : Γ.Leg → ℕ := fun
    | ⟨c, false, l⟩ => Module.finrank k (i c false l.castSucc ⟶
        F.obj (signed (((Γ.legs c false).get l).2 != false) (U ⟨c, false, l⟩)) ⊗ i c false l.succ)
    | ⟨c, true, l⟩ => Module.finrank k (i c true l.succ ⟶
        F.obj (signed (((Γ.legs c true).get l).2 != false) (U ⟨c, true, l⟩)) ⊗ i c true l.castSucc)
  have hN : ∀ l n, N l ≤ n → w l n = 0 := by
    rintro ⟨c, _ | _, l⟩ n h
    · rw [hx, covec_eq_zero h, Limits.comp_zero, map_zero]
    · rw [hy, covec_eq_zero h, Limits.comp_zero, map_zero]
  refine (finsum_sigma_mul_prod w N hN fun c n => couponWeight k F (f c) (i c false) (i c true)
    (fun l => vec k _ _ (n ⟨false, l⟩)) fun l => asOutput F _ _ (vec k _ _ (n ⟨true, l⟩))).trans ?_
  exact Finset.prod_congr rfl fun c _ => sum_couponWeight F hC _ _ _ _ _ _ _ _ (hx c) (hy c)
    (fun _ => rfl) fun _ => rfl

end FurtherTheory.GraphHQFT

end
