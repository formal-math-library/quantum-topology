/-
Bordisms over orbifolds which are cut along several slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CopiesNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TorusPassage

/-!
# Bordisms which are cut along several slices

A cycle passes through a bordism if it pairs with a cocycle there.  When the bordism is cut along
several slices, it passes through all of them; so none of them has an exact complex.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.not_isSeen`: nothing passes through an exact slice.
* `FurtherProofs.Orbifold.Bordism.IsComposite.isSeen_copies_iff`: copies of one bordism.
* `FurtherProofs.Orbifold.exists_passages`: **the passage through several necks**.
* `FurtherProofs.Orbifold.exists_isSeen`: several three-tori.
-/

open Module Function Matrix Finset InstantonFloer.Admissible
open FurtherProofs.InstantonKnot (Numbers Laws evaluation sumOrder sumOrder_inl_lt
  sumOrder_inr_lt_iff sumOrder_injective)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

/-- The complex of the slice is exact over the complex numbers. -/
def FloerSlice.IsExact (N : FloerSlice) : Prop :=
  ∀ a : N.Generator → ℂ, a ᵥ* N.complexDifferential = 0 → ∃ b, a = b ᵥ* N.complexDifferential

theorem FloerSlice.complexDifferential_mul_self (N : FloerSlice) :
    N.complexDifferential * N.complexDifferential = 0 := by
  refine (Matrix.map_mul (f := Int.castRingHom ℂ)).symm.trans ?_
  rw [N.differential_mul_self]
  exact Matrix.map_zero _ (map_zero _)

/-- **The complex of a slice** is homotopy equivalent to a complex without differential. -/
theorem FloerSlice.exists_projection (N : FloerSlice) : ∃ P H : Matrix N.Generator N.Generator ℂ,
    P * P = P ∧ P * N.complexDifferential = 0 ∧ N.complexDifferential * P = 0 ∧
      (∀ s t, P s t ≠ 0 → N.degree s = N.degree t) ∧
        (∀ s t, H s t ≠ 0 → N.degree s = N.degree t + 1) ∧
          1 - P = N.complexDifferential * H + H * N.complexDifferential := by
  have hD := N.complexDifferential_mul_self
  have hd := N.degree_of_complexDifferential_ne_zero
  generalize N.complexDifferential = D at *
  obtain ⟨T, hT, hT'⟩ : ∃ T : Matrix N.Generator N.Generator ℂ, D * T * D = D ∧
      ∀ s t, T s t ≠ 0 → N.degree s = N.degree t + 1 := by
    obtain ⟨T, hT⟩ := InstantonKnot.exists_generalisedInverse (toLin' D)
    have h1 : D * LinearMap.toMatrix' T * D = D := by
      refine toLin'.injective (LinearMap.ext fun x => ?_)
      rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
      exact hT x
    refine ⟨of fun s t => if N.degree s = N.degree t + 1 then LinearMap.toMatrix' T s t else 0,
      Matrix.ext fun s t => ?_, fun s t h => by_contra fun h2 => h (if_neg h2)⟩
    have h2 (u v) : D s u * (if N.degree u = N.degree v + 1 then LinearMap.toMatrix' T u v else 0) *
        D v t = if N.degree t = N.degree s + 1 then D s u * LinearMap.toMatrix' T u v * D v t
          else 0 := by
      by_cases hu : D s u = 0
      · simp [hu]
      by_cases hv : D v t = 0
      · simp [hv]
      have h3 : N.degree u = N.degree v + 1 ↔ N.degree t = N.degree s + 1 := by
        rw [hd _ _ hu, hd _ _ hv, eq_comm]
      simp only [h3]
      split_ifs <;> simp
    have h3 : D s t = if N.degree t = N.degree s + 1 then (D * LinearMap.toMatrix' T * D) s t
        else 0 := by
      rw [h1]
      exact (ite_eq_left_iff.2 fun h => (not_not.1 (mt (hd s t) h)).symm).symm
    rw [h3]
    simp only [Matrix.mul_apply, of_apply, sum_mul, h2]
    split_ifs <;> simp
  have hD' (A) : D * (D * A) = 0 := by rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]
  have hT₂ (A) : D * (T * (D * A)) = D * A := by
    rw [← Matrix.mul_assoc T, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
  rw [Matrix.mul_assoc] at hT
  have h1 : 1 - (1 - D * T) * (1 - T * D) = D * (T - T * T * D) + (T - T * T * D) * D := by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul, hD,
      Matrix.mul_zero]
    abel
  have h2 : (1 - D * T) * (1 - T * D) * D = 0 := by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul, hT, hD,
      Matrix.mul_zero]
    abel
  have h3 : D * ((1 - D * T) * (1 - T * D)) = 0 := by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul, hT, hD']
    abel
  have h4 : (1 - D * T) * (1 - T * D) * ((1 - D * T) * (1 - T * D)) =
      (1 - D * T) * (1 - T * D) := by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul, hT, hD', hT₂,
      Matrix.mul_zero]
    abel
  have hm {A B : Matrix N.Generator N.Generator ℂ} {p q : ZMod 2}
      (hA : ∀ s t, A s t ≠ 0 → N.degree s = N.degree t + p)
      (hB : ∀ s t, B s t ≠ 0 → N.degree s = N.degree t + q) (s t) (h : (A * B) s t ≠ 0) :
      N.degree s = N.degree t + (q + p) := by
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [hA _ _ (left_ne_zero_of_mul hu), hB _ _ (right_ne_zero_of_mul hu), add_assoc]
  have hs {A B : Matrix N.Generator N.Generator ℂ} {p : ZMod 2}
      (hA : ∀ s t, A s t ≠ 0 → N.degree s = N.degree t + p)
      (hB : ∀ s t, B s t ≠ 0 → N.degree s = N.degree t + p) (s t) (h : (A - B) s t ≠ 0) :
      N.degree s = N.degree t + p := by
    by_contra h'
    exact h (by simp [not_not.1 (mt (hA s t) h'), not_not.1 (mt (hB s t) h')])
  have hd' (s t) (h : D s t ≠ 0) : N.degree s = N.degree t + 1 := by
    rw [hd s t h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h5 (s t) (h : (1 : Matrix N.Generator N.Generator ℂ) s t ≠ 0) :
      N.degree s = N.degree t + (1 + 1) := by
    obtain rfl := not_not.1 (mt (Matrix.one_apply_ne (α := ℂ)) h)
    exact (add_zero _).symm
  exact ⟨(1 - D * T) * (1 - T * D), T - T * T * D, h4, h2, h3,
    fun s t h => (hm (hs h5 (hm hd' hT')) (hs h5 (hm hT' hd')) s t h).trans (add_zero _),
    hs hT' (hm (hm hT' hT') hd'), h1⟩

section Composite

variable {ι₁ ι₂ κ₁ κ₂ η : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype η]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq η]
  {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice}
  {K : η → FloerSlice} {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)} [Nonempty L.Space] [Nonempty R.Space]
  {left right c c'} {a : ∀ i, (Sum.elim N₁ N₂ i).Generator → ℂ}
  {φ : ∀ k, (Sum.elim N₁' N₂' k).Generator → ℂ} {p : ι₁ ⊕ ι₂ → ZMod 2} {q : κ₁ ⊕ κ₂ → ZMod 2}

/-- At the necks of a composite the identity may be replaced by maps which are homotopic to it. -/
theorem Bordism.IsComposite.isSeen_iff_sum_prod (h : X.IsComposite L R left right c c')
    {r₁ : ι₁ ⊕ Empty → ℕ} {r₂' : κ₂ ⊕ Empty → ℕ}
    {l : Entries (Sum.elim N₁ noSlice) (Sum.elim N₁' K)}
    {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' noSlice)} (hl : IsCount L r₁ (sumOrder κ₁ η) l)
    (hb : IsCount R (sumOrder ι₂ η) r₂' b) (ha : ∀ i, (Sum.elim N₁ N₂ i).IsCycle (p i) (a i))
    (hφ : ∀ k, (Sum.elim N₁' N₂' k).IsCocycle (q k) (φ k))
    {P H : ∀ k, Matrix (K k).Generator (K k).Generator ℂ}
    (hH : ∀ k s t, H k s t ≠ 0 → (K k).degree s = (K k).degree t + 1)
    (hP : ∀ k, 1 - P k = (K k).complexDifferential * H k + H k * (K k).complexDifferential) :
    X.IsSeen a φ ↔ ∑ s : ∀ k, (K k).Generator, ∑ t : ∀ k, (K k).Generator,
      evaluation (fun x y => l.complex x (Sum.rec y s)) (Sum.rec (fun i => a (.inl i)) isEmptyElim)
        (fun k => φ (.inl k)) * (∏ k, P k (s k) (t k)) *
      evaluation (fun y x => b.complex (Sum.rec x t) y) (Sum.rec (fun k => φ (.inr k)) isEmptyElim)
        (fun i => a (.inr i)) ≠ 0 := by
  have ha₁ : ∀ i, (Sum.elim N₁ noSlice i).IsCycle (Sum.elim (fun i => p (.inl i)) isEmptyElim i)
      ((Sum.rec (fun i => a (.inl i)) isEmptyElim :
        ∀ i, (Sum.elim N₁ noSlice i).Generator → ℂ) i) := Sum.rec (fun i => ha (.inl i)) isEmptyElim
  have hφ₂ : ∀ k, (Sum.elim N₂' noSlice k).IsCocycle (Sum.elim (fun k => q (.inr k)) isEmptyElim k)
      ((Sum.rec (fun k => φ (.inr k)) isEmptyElim :
        ∀ k, (Sum.elim N₂' noSlice k).Generator → ℂ) k) :=
    Sum.rec (fun k => hφ (.inr k)) isEmptyElim
  have hf := hl.isChainMap.signedSum_inr_eq_zero sumOrder_inl_lt (fun i => (ha₁ i).isInDegree)
    (fun k => (hφ (.inl k)).isInDegree) (fun i => (ha₁ i).vecMul_eq_zero)
    fun k => (hφ (.inl k)).vecMul_eq_zero
  have hg := hb.isChainMap.swap.signedSum_inr_eq_zero sumOrder_inl_lt
    (fun k => (hφ₂ k).isInDegree) (fun i => (ha (.inr i)).isInDegree)
    (fun k => (hφ₂ k).vecMul_eq_zero) fun i => (ha (.inr i)).vecMul_eq_zero
  have hr (i j) : sumOrder ι₂ η (.inr i) < sumOrder ι₂ η (.inr j) ↔
      sumOrder κ₁ η (.inr i) < sumOrder κ₁ η (.inr j) :=
    sumOrder_inr_lt_iff.trans sumOrder_inr_lt_iff.symm
  refine (h.isSeen_iff_sum hl hb sumOrder_inl_lt sumOrder_inl_lt (fun i j => (hr i j).2) ha
    hφ).trans (not_congr (Eq.congr_left (InstantonKnot.sum_mul_eq_sum_prod_mul
      (sumOrder_injective.comp Sum.inr_injective) (fun k => (K k).complexDifferential_mul_self)
      (fun k => (K k).degree_of_complexDifferential_ne_zero) hH hP hf fun s => ?_)))
  exact (InstantonKnot.signedSum_congr (fun i j => (hr i j).symm) _ _ _ _).trans (hg s)

/-- **Nothing passes through an exact slice.** -/
theorem Bordism.IsComposite.not_isSeen (h : X.IsComposite L R left right c c') {k : η}
    (hk : (K k).IsExact) (ha : ∀ i, (Sum.elim N₁ N₂ i).IsCycle (p i) (a i))
    (hφ : ∀ k, (Sum.elim N₁' N₂' k).IsCocycle (q k) (φ k)) : ¬ X.IsSeen a φ := by
  choose P H hP hP' hP'' hd hH hPH using fun k => (K k).exists_projection
  have hk : P k = 0 := funext fun s => by
    obtain ⟨b, hb⟩ := hk (P k s) (congrFun (hP' k) s)
    have h1 : P k s = P k s ᵥ* P k := (congrFun (hP k) s).symm
    rw [h1, hb, vecMul_vecMul, hP'', vecMul_zero]
    rfl
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (ι₁ ⊕ Empty)
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat (κ₂ ⊕ Empty)
  obtain ⟨l, hl⟩ := L.exists_isCount hr sumOrder_injective
  obtain ⟨b, hb⟩ := R.exists_isCount sumOrder_injective hr'
  rw [h.isSeen_iff_sum_prod hl hb ha hφ hH hPH, not_not]
  refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
  rw [prod_eq_zero (mem_univ k) (by rw [hk]; rfl), mul_zero, zero_mul]

/-- Products of closed chains are closed. -/
theorem signedSum_prod_eq_zero {S : ι₁ → Type*} [∀ i, Fintype (S i)]
    {T : ∀ i, Matrix (S i) (S i) ℂ} {u : ∀ i, S i → ℂ} (h : ∀ i, u i ᵥ* T i = 0) (x : ∀ i, S i)
    (r : ι₁ → ℕ) (d : ∀ i, S i → ZMod 2) :
    InstantonKnot.signedSum (fun i => (T i)ᵀ) (fun x => ∏ i, u i (x i)) x r d = 0 := by
  refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  have h1 (t : S i) : (T i)ᵀ (x i) t * ∏ j, u j (update x i t j) =
      u i t * T i t (x i) * ∏ j ∈ univ.erase i, u j (x j) := by
    rw [← mul_prod_erase univ _ (mem_univ i), update_self, transpose_apply, ← mul_assoc,
      mul_comm (T i t _)]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  simp only [h1]
  rw [← sum_mul]
  exact mul_eq_zero_of_left (congrFun (h i) (x i)) _

/-- **Copies of one bordism** at several necks leave the same cycle at each of them. -/
theorem Bordism.IsComposite.isSeen_copies_iff {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {H K : FloerSlice} {X : Bordism (Sum.elim (fun _ : I => H) N₂) (Sum.elim (fun _ : I => H) N₂')}
    {Q : Bordism (Sum.elim (fun _ : I => H) noSlice) (Sum.elim (fun _ : I => H) fun _ : I => K)}
    {R : Bordism (Sum.elim N₂ fun _ : I => K) (Sum.elim N₂' noSlice)} [Nonempty Q.Space]
    [Nonempty R.Space] {left right c c'} (h : X.IsComposite Q R left right c c')
    {L : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K)} {a S} (hQ : Q.IsCopies L a S)
    {r : Unit ⊕ Empty → ℕ} {r' : Unit ⊕ Unit → ℕ} {l} (hl : IsCount L r r' l)
    (hr : r' (.inl ()) < r' (.inr ())) {χ η : H.Generator → ℂ} {p q : ZMod 2}
    (hχ : H.IsCycle p χ) (hη : H.IsCocycle q η) {α : ∀ i, (N₂ i).Generator → ℂ}
    {φ : ∀ k, (N₂' k).Generator → ℂ} {p₂ : ι₂ → ZMod 2} {q₂ : κ₂ → ZMod 2}
    (hα : ∀ i, (N₂ i).IsCycle (p₂ i) (α i)) (hφ : ∀ k, (N₂' k).IsCocycle (q₂ k) (φ k)) :
    X.IsSeen (Sum.rec (fun _ => χ) α) (Sum.rec (fun _ => η) φ) ↔
      R.IsSeen (Sum.rec α fun _ => l.rest (Sum.rec (fun _ => χ) isEmptyElim) fun _ => η)
        (Sum.rec φ isEmptyElim) := by
  obtain ⟨P, T, hP, -, hP', hd, hT, hPT⟩ := K.exists_projection
  obtain ⟨r₁, hr₁⟩ := Countable.exists_injective_nat (I ⊕ Empty)
  obtain ⟨r₂, hr₂⟩ := Countable.exists_injective_nat (κ₂ ⊕ Empty)
  obtain ⟨c, hc⟩ := Q.exists_isCount hr₁ sumOrder_injective
  obtain ⟨b, hb⟩ := R.exists_isCount sumOrder_injective hr₂
  obtain ⟨z, hz, hcz⟩ := hQ.exists_evaluation_eq hc hl
  obtain ⟨t, ht⟩ := hl.exists_degree
  obtain ⟨s, hs⟩ : ∃ s, K.IsCycle s (l.rest (Sum.rec (fun _ => χ) isEmptyElim) fun _ => η) :=
    ⟨_, hl.isCycle_rest (fun _ => hr) ht (p := Sum.elim (fun _ => p) isEmptyElim)
      (a := Sum.rec (fun _ => χ) isEmptyElim) (Sum.rec (fun _ => hχ) isEmptyElim)
        (q := fun _ => q) fun _ => hη⟩
  have h1 := h.isSeen_iff_sum_prod hc hb (a := Sum.rec (fun _ => χ) α)
    (φ := Sum.rec (fun _ => η) φ) (p := Sum.elim (fun _ => p) p₂) (q := Sum.elim (fun _ => q) q₂)
    (Sum.rec (fun _ => hχ) hα) (Sum.rec (fun _ => hη) hφ) (P := fun _ => P) (H := fun _ => T)
    (fun _ => hT) fun _ => hPT
  have h2 (s t) : P s t = ∑ j, P s j * P j t := (congrFun₂ hP s t).symm
  have h3 (j : K.Generator) : K.IsCocycle (K.degree j) fun s => P s j :=
    ⟨fun s => hd s j, funext fun s => (sum_congr rfl fun t _ => mul_comm _ _).trans
      (congrFun₂ hP' s j)⟩
  have h4 (j : I → K.Generator) : ∑ x : I → K.Generator, evaluation
      (fun v y => c.complex v (Sum.rec y x)) (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) *
        ∏ i, P (x i) (j i) = z (fun _ => p) (fun _ => q) (fun _ => s) * ∏ i, ∑ x,
          l.rest (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) x * P x (j i) := by
    have h4 := hcz (fun _ => hχ) (fun _ => hη) fun i => h3 (j i)
    have h5 := InstantonKnot.evaluation_eq_sum_inr c.complex (Sum.rec (fun _ => χ) isEmptyElim)
      (Sum.rec (fun _ => η) fun i s => P s (j i))
    refine h5.symm.trans (h4.trans ?_)
    simp only [l.evaluation_eq_sum_rest]
    by_cases h6 : ∀ i, ∑ x,
      l.rest (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) x * P x (j i) ≠ 0
    · refine congrArg (fun s => z _ _ s * _) (funext fun i => ?_)
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (h6 i)
      exact (hd _ _ (right_ne_zero_of_mul hx)).symm.trans
        (hs.isInDegree _ (left_ne_zero_of_mul hx))
    · push Not at h6
      obtain ⟨i, hi⟩ := h6
      rw [prod_eq_zero (mem_univ i) hi, mul_zero, mul_zero]
  generalize l.rest (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) = u at *
  have hφ' : ∀ k, (Sum.elim N₂' noSlice k).IsCocycle (Sum.elim q₂ isEmptyElim k)
      ((Sum.rec φ isEmptyElim : ∀ k, (Sum.elim N₂' noSlice k).Generator → ℂ) k) :=
    Sum.rec hφ isEmptyElim
  have h5 := InstantonKnot.sum_mul_eq_sum_prod_mul
    (sumOrder_injective.comp Sum.inr_injective : Injective fun i => sumOrder ι₂ I (.inr i))
    (fun _ => K.complexDifferential_mul_self)
    (fun _ => K.degree_of_complexDifferential_ne_zero) (fun _ => hT) (fun _ => hPT)
    (signedSum_prod_eq_zero (T := fun _ => K.complexDifferential) (u := fun _ => u)
      (fun _ => hs.vecMul_eq_zero) · _ _)
    (hb.isChainMap.swap.signedSum_inr_eq_zero sumOrder_inl_lt (fun k => (hφ' k).isInDegree)
      (fun i => (hα i).isInDegree) (fun k => (hφ' k).vecMul_eq_zero) fun i => (hα i).vecMul_eq_zero)
  have h6 := hb.isSeen_iff (a := Sum.rec α fun _ => u) (φ := Sum.rec φ isEmptyElim)
    (p := Sum.elim p₂ fun _ => s) (q := Sum.elim q₂ isEmptyElim) (Sum.rec hα fun _ => hs) hφ'
  refine h1.trans (Iff.trans (not_congr (Eq.congr_left ?_)) ((mul_ne_zero_iff_left (hz (fun _ => p)
    (fun _ => q) fun _ => s)).trans h6.symm))
  rw [← InstantonKnot.evaluation_swap b.complex]
  refine Eq.trans ?_ (congrArg _ ((sum_congr rfl fun x _ => mul_comm _ _).trans
    (InstantonKnot.evaluation_eq_sum_inr (fun y x => b.complex x y) (Sum.rec φ isEmptyElim)
      (Sum.rec α fun _ => u)).symm))
  rw [InstantonKnot.sum_mul_prod_mul fun _ => h2] at h5
  refine Eq.trans ?_ (congrArg _ h5.symm)
  refine (InstantonKnot.sum_mul_prod_mul (fun _ => h2) _ _).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  refine congrArg (· * _) ((h4 j).trans (congrArg _ ?_))
  simp only [prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

end Composite

/-- **The passage through several necks.**  If one of the slices `B` is exact, then the part `R`
does not see the cycle that the copies of `L₁` leave at their necks. -/
theorem exists_passages {I β : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype β]
    [DecidableEq β] {A H K : FloerSlice} {B : β → FloerSlice}
    {W : Bordism (Sum.elim (Sum.elim (fun _ : I => H) fun _ : Unit => A) noSlice)
      (Sum.elim noSlice B)}
    {W' : Bordism (Sum.elim noSlice B)
      (Sum.elim (Sum.elim (fun _ : I => H) fun _ : Unit => A) noSlice)}
    {V₁ : Bordism (Sum.elim (Sum.elim (fun _ : I => H) fun _ : Unit => A) noSlice)
      (Sum.elim noSlice (Sum.elim (fun _ : I => H) fun _ : Unit => A))}
    {Q : Bordism (Sum.elim (fun _ : I => H) noSlice) (Sum.elim (fun _ : I => H) fun _ : I => K)}
    {L₁ : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : I => K)
      (Sum.elim (fun _ : Unit => A) noSlice)}
    {V₂ : Bordism (Sum.elim (fun _ : I => H) fun _ : Unit => A)
      (Sum.elim (fun _ : I => H) fun _ : Unit => A)}
    {C : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim noSlice noSlice)}
    {Z : Bordism (Sum.elim (fun _ : Unit => H) noSlice) (Sum.elim (fun _ : Unit => H) noSlice)}
    {Y₁ : Bordism (fun _ : Unit => H) fun _ : Unit => H} [Nonempty W.Space] [Nonempty W'.Space]
    [Nonempty Q.Space] [Nonempty L₁.Space] [Nonempty R.Space] [Nonempty C.Space]
    {l₁ l₂ l₃ r₁ r₂ r₃ e₁ e₂ e₃ e₁' e₂' e₃' j₂ j₃ U₂ U₃ a S}
    (h₁ : V₁.IsComposite W W' l₁ r₁ e₁ e₁') (h₂ : V₂.IsComposite Q R l₂ r₂ e₂ e₂')
    (h₃ : Z.IsComposite L₁ C l₃ r₃ e₃ e₃') (hQ : Q.IsCopies L₁ a S)
    (hV : (V₁.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism V₂ j₂ U₂)
    (hZ : (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism Y₁ j₃ U₃)
    (hY : Y₁.IsCylinder) {χ η : H.Generator → ℂ} {p q : ZMod 2} (hχ : H.IsCycle p χ)
    (hη : H.IsCocycle q η) (hH : ∑ s, χ s * η s ≠ 0) {b : β} (hB : (B b).IsExact) :
    ∃ (u : K.Generator → ℂ) (s : ZMod 2), K.IsCycle s u ∧ (∀ b, u ≠ b ᵥ* K.complexDifferential) ∧
      ∀ p α q φ, A.IsCycle p α → A.IsCocycle q φ →
        ¬ R.IsSeen (Sum.rec (fun _ => α) fun _ => u) (Sum.rec (fun _ => φ) isEmptyElim) := by
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  have hr' : Injective (Sum.elim (fun _ : Unit => 0) fun _ : Unit => 1) := by
    rintro (_ | _) (_ | _) h <;> simp_all
  obtain ⟨l, hl⟩ := L₁.exists_isCount hr hr'
  obtain ⟨t, ht⟩ := hl.exists_degree
  have hχ' : ∀ i, (Sum.elim (fun _ : Unit => H) noSlice i).IsCycle
      (Sum.elim (fun _ => p) isEmptyElim i) ((Sum.rec (fun _ => χ) isEmptyElim :
        ∀ i, (Sum.elim (fun _ : Unit => H) noSlice i).Generator → ℂ) i) :=
    Sum.rec (fun _ => hχ) isEmptyElim
  obtain ⟨s, hs⟩ : ∃ s, K.IsCycle s (l.rest (Sum.rec (fun _ => χ) isEmptyElim) fun _ => η) :=
    ⟨_, hl.isCycle_rest (fun _ => zero_lt_one) ht hχ' (q := fun _ => q) fun _ => hη⟩
  refine ⟨_, s, hs, fun b' hb => ?_, fun p' α q' φ hα hφ hR => ?_⟩
  · have h4 : Y₁.IsSeen (fun _ => χ) fun _ => η := (hY.isSeen_iff hχ hη).2 hH
    have h5 := (hZ.isSeen_iff (a := fun _ => χ) (φ := fun _ => η) (p := fun _ => p)
      (q := fun _ => q) (fun _ => hχ) fun _ => hη).2 h4
    have h6 : Z.IsSeen (Sum.rec (fun _ => χ) isEmptyElim) (Sum.rec (fun _ => η) isEmptyElim) :=
      (Bordism.isSeen_reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm hχ'
        (q := Sum.elim (fun _ => q) isEmptyElim) (Sum.rec (fun _ => hη) isEmptyElim)).1 h5
    have h7 := (h₃.isSeen_iff hl (fun _ => zero_lt_one) (a₁ := fun _ => χ) (a₂ := isEmptyElim)
      (φ₁ := fun _ => η) (φ₂ := isEmptyElim) (p₁ := fun _ => p) (p₂ := isEmptyElim)
      (q₁ := fun _ => q) (q₂ := isEmptyElim) (fun _ => hχ) isEmptyElim (fun _ => hη)
      isEmptyElim).1 h6
    generalize l.rest (Sum.rec (fun _ => χ) isEmptyElim) (fun _ => η) = u at hs hb h7
    exact Bordism.not_isSeen (i := .inr ()) hb (p := Sum.elim isEmptyElim fun _ => s)
      (q := Sum.elim isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => hs)
      (Sum.rec isEmptyElim isEmptyElim) h7
  have h4 : V₂.IsSeen (Sum.rec (fun _ => χ) fun _ => α) (Sum.rec (fun _ => η) fun _ => φ) :=
    (h₂.isSeen_copies_iff hQ hl zero_lt_one hχ hη (p₂ := fun _ => p') (q₂ := fun _ => q')
      (fun _ => hα) fun _ => hφ).2 hR
  have hα' : ∀ i, (Sum.elim (fun _ : I => H) (fun _ : Unit => A) i).IsCycle
      (Sum.elim (fun _ => p) (fun _ => p') i) ((Sum.rec (fun _ => χ) fun _ => α :
        ∀ i, (Sum.elim (fun _ : I => H) (fun _ : Unit => A) i).Generator → ℂ) i) :=
    Sum.rec (fun _ => hχ) fun _ => hα
  have hφ' : ∀ i, (Sum.elim (fun _ : I => H) (fun _ : Unit => A) i).IsCocycle
      (Sum.elim (fun _ => q) (fun _ => q') i) ((Sum.rec (fun _ => η) fun _ => φ :
        ∀ i, (Sum.elim (fun _ : I => H) (fun _ : Unit => A) i).Generator → ℂ) i) :=
    Sum.rec (fun _ => hη) fun _ => hφ
  have h5 := (hV.isSeen_iff hα' hφ').2 h4
  have h6 : V₁.IsSeen (Sum.rec (Sum.rec (fun _ => χ) fun _ => α) isEmptyElim)
      (Sum.rec isEmptyElim (Sum.rec (fun _ => η) fun _ => φ)) :=
    (Bordism.isSeen_reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm
      (p := Sum.elim (Sum.elim (fun _ => p) (fun _ => p')) isEmptyElim)
      (q := Sum.elim isEmptyElim (Sum.elim (fun _ => q) (fun _ => q')))
      (Sum.rec hα' isEmptyElim) (Sum.rec isEmptyElim hφ')).1 h5
  exact h₁.not_isSeen hB (p := Sum.elim (Sum.elim (fun _ => p) (fun _ => p')) isEmptyElim)
    (q := Sum.elim isEmptyElim (Sum.elim (fun _ => q) (fun _ => q')))
    (Sum.rec hα' isEmptyElim) (Sum.rec isEmptyElim hφ') h6

section Torus

variable {A K : InstantonKnot.FloerSlice} {A' K' : FloerSlice} {e : A'.Generator ≃ A.Generator}
  {e' : K'.Generator ≃ K.Generator} {I : Type}

/-- The generators of a slice and of copies of another one. -/
def familyEquiv (e : A'.Generator ≃ A.Generator) (e' : K'.Generator ≃ K.Generator) :
    ∀ i, (Sum.elim (fun _ : Unit => A') (fun _ : I => K') i).Generator ≃
      (Sum.elim (fun _ : Unit => A) (fun _ : I => K) i).Generator :=
  Sum.rec (fun _ => e) fun _ => e'

/-- Cycles at several ends may be changed by boundaries. -/
theorem Bordism.isSeen_family {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype I] [DecidableEq I] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism (Sum.elim N fun _ : I => K') N'} {α : ∀ i, (N i).Generator → ℂ}
    {φ : ∀ k, (N' k).Generator → ℂ} {p : ι → ZMod 2} {q : κ → ZMod 2} {s : ZMod 2}
    (hα : ∀ i, (N i).IsCycle (p i) (α i)) (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k))
    {u v b : K'.Generator → ℂ} (hu : K'.IsCycle s u) (hv : K'.IsCycle s v)
    (hb : u = v + b ᵥ* K'.complexDifferential) (h : X.IsSeen (Sum.rec α fun _ => v) φ) :
    X.IsSeen (Sum.rec α fun _ => u) φ := by
  have key (z : Finset I) : ∀ w : I → K'.Generator → ℂ, (∀ i ∈ z, w i = u) → (∀ i ∉ z, w i = v) →
      X.IsSeen (Sum.rec α w) φ := by
    induction z using Finset.induction_on with
    | empty =>
      intro w _ hw
      obtain rfl : w = fun _ => v := funext fun i => hw i (notMem_empty i)
      exact h
    | insert i z hi ih =>
      intro w hw hw'
      have h1 : ∀ j, K'.IsCycle s (update w i v j) := fun j => by
        by_cases hj : j = i
        · rwa [hj, update_self]
        · rw [update_of_ne hj]
          by_cases hz : j ∈ z
          · rwa [hw j (mem_insert_of_mem hz)]
          · rwa [hw' j (by simp [hj, hz])]
      have h2 := ih (update w i v)
        (fun j hj => (update_of_ne (ne_of_mem_of_not_mem hj hi) _ _).trans
          (hw j (mem_insert_of_mem hj))) fun j hj => by
            by_cases h : j = i
            · rw [h, update_self]
            · rw [update_of_ne h, hw' j (by simp [h, hj])]
      have h3 := (isSeen_update_iff (X := X) (i := .inr i) (a' := u) (b := b)
        (p := Sum.elim p fun _ => s) (a := Sum.rec α (update w i v)) (Sum.rec hα h1) hφ hu (hb.trans
          (congrArg (· + _) (update_self (β := fun _ => K'.Generator → ℂ) i v w).symm))).2 h2
      have h4 : update (update w i v) i u = w := by
        rw [update_idem, ← hw i (mem_insert_self i z), update_eq_self]
      exact (congrArg (fun w : I → K'.Generator → ℂ => X.IsSeen (Sum.rec α w) φ) h4).mp
        ((congrArg (X.IsSeen · φ) (Sum.rec_update_right _ _ _ _)).mpr h3)
  exact key univ _ (fun _ _ => rfl) fun i hi => absurd (mem_univ i) hi

/-- **Several three-tori.**  A cycle of the three-torus which is no boundary is seen, if it is put
at all tubes of a closed slice on which the point has the values `2` and `-2`. -/
theorem exists_isSeen (L : Laws) {D : Numbers} (ρ : ∀ A : InstantonKnot.FloerSlice, A.Retraction)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {θ : K.Space → ℂ}
    (hθ : InstantonKnot.IsOddSurface K.marked.curve θ 1) (hS : InstantonKnot.IsProduct S θ)
    [Fintype I] [Nonempty I] [DecidableEq I]
    {C₀ : InstantonKnot.Bordism (Sum.elim InstantonKnot.noSlice InstantonKnot.noSlice)
      (Sum.elim InstantonKnot.noSlice fun _ : I => K)}
    {R₀ : InstantonKnot.Bordism (Sum.elim (fun _ : Unit => A) fun _ : I => K)
      (Sum.elim (fun _ : Unit => A) InstantonKnot.noSlice)} [PreconnectedSpace R₀.Space]
    {X₀ : InstantonKnot.Bordism (Sum.elim InstantonKnot.noSlice fun _ : Unit => A)
      (Sum.elim InstantonKnot.noSlice fun _ : Unit => A)} {left right c c'}
    (h₀ : X₀.IsComposite C₀ R₀ left right c c') (hX₀ : (D.values ρ).IsPairing X₀)
    (hA : ∀ p, p = 2 ∨ p = -2 → End.maxGenEigenspace A.orientation.muPoint p ≠ ⊥)
    (he : A'.IsPlain A e) (he' : K'.IsPlain K e')
    {R : Bordism (Sum.elim (fun _ : Unit => A') fun _ : I => K')
      (Sum.elim (fun _ : Unit => A') noSlice)} {r r' c₁} (hc : Bordism.IsCount R r r' c₁)
    (hR : D.IsMatrix R₀ r r' fun x y => c₁ (fun i => (familyEquiv e e' i).symm (x i))
      fun k => (singleEquiv e k).symm (y k)) {u : K'.Generator → ℂ} {s : ZMod 2}
    (hu : K'.IsCycle s u) (hu' : ∀ b, u ≠ b ᵥ* K'.complexDifferential) :
    ∃ p α q φ, A'.IsCycle p α ∧ A'.IsCocycle q φ ∧
      R.IsSeen (Sum.rec (fun _ => α) fun _ => u) (Sum.rec (fun _ => φ) isEmptyElim) := by
  obtain ⟨y, hy, b, hyb⟩ := he'.exists_chain (ρ K) hu
  have hy0 : y ≠ 0 := by
    rintro rfl
    refine hu' b (hyb.trans ?_)
    rw [map_zero]
    exact zero_add _
  obtain ⟨p, hp, hpx⟩ := SingularDetection.exists_forall_eq_zero_of_value_family L (D.values ρ) hθ
    hS h₀ hX₀ hy0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hA p hp)
  obtain ⟨q, ξ, hξ, hxξ⟩ : ∃ q ξ, InstantonKnot.FloerSlice.HasDualDegree ξ q ∧
      (D.values ρ).value R₀ (Sum.rec (fun _ => x) fun _ => y) ξ ≠ 0 := by
    by_contra! h
    exact hx0 (hpx x hx h)
  have hadd (x₀ x₁ : A.homology) : (D.values ρ).value R₀ (Sum.rec (fun _ => x₀ + x₁) fun _ => y) ξ =
      (D.values ρ).value R₀ (Sum.rec (fun _ => x₀) fun _ => y) ξ +
        (D.values ρ).value R₀ (Sum.rec (fun _ => x₁) fun _ => y) ξ := by
    have h1 (x' : A.homology) : update (Sum.rec (fun _ => x₀) fun _ => y :
        ∀ i, (Sum.elim (fun _ : Unit => A) (fun _ : I => K) i).homology) (.inl ()) x' =
          Sum.rec (fun _ => x') fun _ => y := by
      funext i
      rcases i with i | i
      · exact update_self _ _ _
      · exact update_of_ne (by simp) _ _
    rw [← h1 x₁, ← h1 (x₀ + x₁)]
    refine (congrArg (· ξ) (((D.values ρ).value R₀).map_update_add _ (.inl ()) x₀ x₁)).trans ?_
    rw [h1 x₀]
    rfl
  obtain ⟨t, x', hx', hxξ'⟩ : ∃ t, ∃ x' ∈ A.part t,
      (D.values ρ).value R₀ (Sum.rec (fun _ => x') fun _ => y) ξ ≠ 0 := by
    obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := Submodule.mem_sup.1
      ((A.isCompl_part 0).sup_eq_top.ge (Submodule.mem_top (x := x)))
    by_contra! h
    exact hxξ (by rw [hadd, h 0 x₀ h₀, h _ x₁ h₁, add_zero])
  have he₁ : ∀ i, (Sum.elim (fun _ : Unit => A') (fun _ : I => K') i).IsPlain _
    (familyEquiv e e' i) := Sum.rec (fun _ => he) fun _ => he'
  have he₂ : ∀ k, (Sum.elim (fun _ : Unit => A') noSlice k).IsPlain _ (singleEquiv e k) :=
    Sum.rec (fun _ => he) isEmptyElim
  have h1 : InstantonKnot.FloerSlice.HasDegree
      (Sum.rec (fun _ => x') fun _ => y :
        ∀ i, (Sum.elim (fun _ : Unit => A) (fun _ : I => K) i).homology)
      (Sum.elim (fun _ => t) fun _ => s) := Sum.rec (fun _ => hx') fun _ => hy
  have h2 := (Bordism.isSeen_chain_iff he₁ he₂ ρ hc hR h1 hξ).2 hxξ'
  have hα := he.isCycle_chain (ρ A) hx'
  have hφ := he.isCocycle_cochain (ρ A) (hξ (.inl ()))
  refine ⟨t, _, _, _, hα, hφ, ?_⟩
  have hφ' : ∀ k, (Sum.elim (fun _ : Unit => A') noSlice k).IsCocycle
      (Sum.elim (fun _ => q (.inl ())) isEmptyElim k)
      ((Sum.rec (fun _ => (ρ A).cochain (ξ (.inl ())) ∘ e) isEmptyElim :
        ∀ k, (Sum.elim (fun _ : Unit => A') noSlice k).Generator → ℂ) k) :=
    Sum.rec (fun _ => hφ) isEmptyElim
  refine Bordism.isSeen_family (p := fun _ => t) (fun _ => hα) hφ' hu (he'.isCycle_chain (ρ K) hy)
    hyb ((congrArg₂ R.IsSeen (funext ?_) (funext ?_)).mp h2)
  · exact Sum.rec (fun _ => rfl) fun i => rfl
  · exact Sum.rec (fun _ => rfl) isEmptyElim

end Torus

end FurtherProofs.Orbifold
