/-
Composites over orbifolds along one neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Composites along one neck

If a bordism is cut along one slice, its numbers of solutions are sums over the generators of this
slice.  The terms have one sign if at most one end on each side has generators of odd degree, and if
the neck has such generators only where all other ends between the parts have none.

## Main definition

* `FurtherProofs.Orbifold.FloerSlice.IsEven`: all generators have even degree.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isCount_of_isEven`: **one neck, one sign**.
* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isCount_mul`: **products of matrices**.
* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isCount_sum`: a part without other ends.
-/

open Function

noncomputable section

namespace FurtherProofs.Orbifold

/-- All generators of the slice have even degree. -/
def FloerSlice.IsEven (N : FloerSlice) : Prop := ∀ x, N.degree x = 0

namespace Bordism

open InstantonKnot (laterSum)

/-- Only ends of odd degree count. -/
theorem laterSum_eq_zero {κ : Type*} [Fintype κ] {ε : κ → ℝ} {r : κ → ℕ} {v : κ → ZMod 2}
    {k : κ} (h : ∀ j, j ≠ k → ε j = ε k → v j = 0) : laterSum ε r v k = 0 := by
  rw [InstantonKnot.laterSum_eq_sum]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun hj =>
    h j (by rintro rfl; exact lt_irrefl _ hj.2) hj.1

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice}
  {K : FloerSlice} {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ} {r₁ : ι₁ ⊕ Empty → ℕ} {r₁' : κ₁ ⊕ Unit → ℕ}
  {r₂ : ι₂ ⊕ Unit → ℕ} {r₂' : κ₂ ⊕ Empty → ℕ}

/-- The signs of a composite along one neck.  On solutions the first product is zero. -/
private theorem isDegree_of_isEven [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁]
    [DecidableEq κ₂]
    (hN : Pairwise fun i j => (Sum.elim N₁ N₂ i).IsEven ∨ (Sum.elim N₁ N₂ j).IsEven)
    (hN' : Pairwise fun i j => (Sum.elim N₁' N₂' i).IsEven ∨ (Sum.elim N₁' N₂' j).IsEven)
    (hK : K.IsEven ∨ (∀ k, (N₁' k).IsEven) ∧ ∀ i, (N₂ i).IsEven) (c₁ c₂ : ZMod 2) :
    IsDegree N₁ N₂ N₁' N₂' (fun _ : Unit => K) r r' r₁ r₁' r₂ r₂' c₁ c₂ fun a b t =>
      (c₁ + t + ∑ k, a k) * (c₂ + t + ∑ k, b k) +
        (c₁ + ∑ k, Sum.elim (fun _ => 0) (fun _ => 1) k * a k) *
          (c₂ + ∑ k, Sum.elim (fun _ => 1) (fun _ => 0) k * b k) := by
  have h3 (a : ZMod 2) := CharTwo.add_self_eq_zero a
  have hN₁ {k} (h : ¬(N₁ k).IsEven) : (∀ j ≠ k, (N₁ j).IsEven) ∧ ∀ j, (N₂ j).IsEven :=
    ⟨fun j hj => (hN (i := .inl j) (j := .inl k) (Sum.inl_injective.ne hj)).resolve_right h,
      fun j => (hN (i := .inr j) (j := .inl k) Sum.inr_ne_inl).resolve_right h⟩
  have hN₂ {k} (h : ¬(N₂ k).IsEven) : (∀ j, (N₁ j).IsEven) ∧ ∀ j ≠ k, (N₂ j).IsEven :=
    ⟨fun j => (hN (i := .inl j) (j := .inr k) Sum.inl_ne_inr).resolve_right h,
      fun j hj => (hN (i := .inr j) (j := .inr k) (Sum.inr_injective.ne hj)).resolve_right h⟩
  have hN₁' {k} (h : ¬(N₁' k).IsEven) : (∀ j ≠ k, (N₁' j).IsEven) ∧ ∀ j, (N₂' j).IsEven :=
    ⟨fun j hj => (hN' (i := .inl j) (j := .inl k) (Sum.inl_injective.ne hj)).resolve_right h,
      fun j => (hN' (i := .inr j) (j := .inl k) Sum.inr_ne_inl).resolve_right h⟩
  have hN₂' {k} (h : ¬(N₂' k).IsEven) : (∀ j, (N₁' j).IsEven) ∧ ∀ j ≠ k, (N₂' j).IsEven :=
    ⟨fun j => (hN' (i := .inl j) (j := .inr k) Sum.inl_ne_inr).resolve_right h,
      fun j hj => (hN' (i := .inr j) (j := .inr k) (Sum.inr_injective.ne hj)).resolve_right h⟩
  refine ⟨fun z x y k t => ?_, fun z x y k t => ?_, fun z x y k t => ?_⟩
  · rw [LongNeck.sum_update fun _ => K.degree]
    dsimp only
    rcases hK with hK | hK
    · simp only [show ∀ x, K.degree x = 0 from hK, add_zero, zero_mul]
      exact h3 _
    · rw [laterSum_eq_zero, laterSum_eq_zero]
      · generalize ∑ j, K.degree (z j) = T, ∑ j, (Sum.elim N₁ N₁' j).degree (x j) = A,
          ∑ j, (Sum.elim N₂ N₂' j).degree (y j) = B
        linear_combination h3 ((c₁ + T + A) * (c₂ + T + B) +
          (c₁ + ∑ k, Sum.elim (fun _ => 0) (fun _ => 1) k * (Sum.elim N₁ N₁' k).degree (x k)) *
            (c₂ + ∑ k, Sum.elim (fun _ => 1) (fun _ => 0) k * (Sum.elim N₂ N₂' k).degree (y k)))
      · rintro (j | (j | j)) h h'
        · exact (h rfl).elim
        · exact hK.2 j _
        · norm_num [endSign] at h'
      · rintro (j | (j | j)) h h'
        · exact (h rfl).elim
        · norm_num [endSign] at h'
        · exact hK.1 j _
  · dsimp only
    rw [LongNeck.sum_update (fun k => (Sum.elim N₁ N₁' k).degree) x k t, LongNeck.sum_update
      (fun k s => Sum.elim (fun _ => 0) (fun _ => 1) k * (Sum.elim N₁ N₁' k).degree s) x k t]
    by_cases h : (Sum.elim N₁ N₁' k).IsEven
    · rw [h (x k), h t]
      simp only [add_zero, mul_zero, zero_mul]
      exact h3 _
    rcases k with k | k
    · rw [laterSum_eq_zero, laterSum_eq_zero, if_neg (by norm_num [endSign])]
      · generalize ∑ j, (Sum.elim N₁ N₁' j).degree (x j) = A
        simp only [Sum.elim_inl, zero_mul, add_zero]
        linear_combination h3 ((c₁ + ∑ j, K.degree (z j) + A) *
            (c₂ + ∑ j, K.degree (z j) + ∑ j, (Sum.elim N₂ N₂' j).degree (y j)) +
          (c₁ + ∑ k, Sum.elim (fun _ => 0) (fun _ => 1) k * (Sum.elim N₁ N₁' k).degree (x k)) *
            (c₂ + ∑ k, Sum.elim (fun _ => 1) (fun _ => 0) k * (Sum.elim N₂ N₂' k).degree (y k)))
      · rintro (j | (j | j)) h1 h2
        · norm_num [endSign] at h2
        · exact (hN₁ h).1 j (by simpa using h1) _
        · norm_num [endSign] at h2
      · rintro ((j | j) | (j | j)) h1 h2
        · exact (hN₁ h).1 j (by simpa using h1) _
        · norm_num [endSign] at h2
        · exact (hN₁ h).2 j _
        · norm_num [endSign] at h2
    · have h1 := hK.resolve_right fun h' => h (h'.1 k)
      have h2 : ∑ j, Sum.elim (fun _ => 1) (fun _ => 0) j * (Sum.elim N₂ N₂' j).degree (y j) =
          ∑ j, (Sum.elim N₂ N₂' j).degree (y j) := Finset.sum_congr rfl fun j _ => by
        rcases j with j | j
        · exact one_mul _
        · exact (zero_mul _).trans ((hN₁' h).2 j _).symm
      rw [laterSum_eq_zero, laterSum_eq_zero, if_pos (show endSign ι₁ κ₁ (.inr k) = 1 from rfl), h2,
        Finset.sum_eq_zero fun j _ => h1 (z j)]
      · generalize ∑ j, (Sum.elim N₁ N₁' j).degree (x j) = A
        simp only [Sum.elim_inr, one_mul, add_zero, mul_zero]
        linear_combination h3 ((2 * c₁ + A + (N₁' k).degree (x (.inr k)) + (N₁' k).degree t +
          ∑ j, Sum.elim (fun _ => 0) (fun _ => 1) j * (Sum.elim N₁ N₁' j).degree (x j)) *
            (c₂ + ∑ j, (Sum.elim N₂ N₂' j).degree (y j)))
      · rintro (j | (j | j)) h2 h3
        · exact h1 _
        · norm_num [endSign] at h3
        · exact (hN₁' h).1 j (by simpa using h2) _
      · rintro ((j | j) | (j | j)) h2 h3
        · norm_num [endSign] at h3
        · exact (hN₁' h).1 j (by simpa using h2) _
        · norm_num [endSign] at h3
        · exact (hN₁' h).2 j _
  · dsimp only
    rw [LongNeck.sum_update (fun k => (Sum.elim N₂ N₂' k).degree) y k t, LongNeck.sum_update
      (fun k s => Sum.elim (fun _ => 1) (fun _ => 0) k * (Sum.elim N₂ N₂' k).degree s) y k t]
    by_cases h : (Sum.elim N₂ N₂' k).IsEven
    · rw [h (y k), h t]
      simp only [add_zero, mul_zero, zero_mul]
      exact h3 _
    rcases k with k | k
    · have h1 := hK.resolve_right fun h' => h (h'.2 k)
      have h2 : ∑ j, Sum.elim (fun _ => 0) (fun _ => 1) j * (Sum.elim N₁ N₁' j).degree (x j) =
          ∑ j, (Sum.elim N₁ N₁' j).degree (x j) := Finset.sum_congr rfl fun j _ => by
        rcases j with j | j
        · exact (zero_mul _).trans ((hN₂ h).1 j _).symm
        · exact one_mul _
      rw [laterSum_eq_zero, laterSum_eq_zero, if_neg (by norm_num [endSign]), h2,
        Finset.sum_eq_zero fun j _ => h1 (z j)]
      · generalize ∑ j, (Sum.elim N₂ N₂' j).degree (y j) = A
        simp only [Sum.elim_inl, one_mul, add_zero, mul_zero]
        linear_combination h3 ((2 * c₂ + A + (N₂ k).degree (y (.inl k)) + (N₂ k).degree t +
          ∑ j, Sum.elim (fun _ => 1) (fun _ => 0) j * (Sum.elim N₂ N₂' j).degree (y j)) *
            (c₁ + ∑ j, (Sum.elim N₁ N₁' j).degree (x j)))
      · rintro (j | (j | j)) h2 h3
        · exact h1 _
        · exact (hN₂ h).2 j (by simpa using h2) _
        · norm_num [endSign] at h3
      · rintro ((j | j) | (j | j)) h2 h3
        · exact (hN₂ h).1 j _
        · norm_num [endSign] at h3
        · exact (hN₂ h).2 j (by simpa using h2) _
        · norm_num [endSign] at h3
    · rw [laterSum_eq_zero, laterSum_eq_zero, if_pos (show endSign ι₂ κ₂ (.inr k) = 1 from rfl)]
      · generalize ∑ j, (Sum.elim N₂ N₂' j).degree (y j) = A
        simp only [Sum.elim_inr, zero_mul, add_zero]
        linear_combination h3 ((c₁ + ∑ j, K.degree (z j) + ∑ j, (Sum.elim N₁ N₁' j).degree (x j)) *
            (c₂ + ∑ j, K.degree (z j) + A) +
          (c₁ + ∑ k, Sum.elim (fun _ => 0) (fun _ => 1) k * (Sum.elim N₁ N₁' k).degree (x k)) *
            (c₂ + ∑ k, Sum.elim (fun _ => 1) (fun _ => 0) k * (Sum.elim N₂ N₂' k).degree (y k)))
      · rintro (j | (j | j)) h1 h2
        · norm_num [endSign] at h2
        · norm_num [endSign] at h2
        · exact (hN₂' h).2 j (by simpa using h1) _
      · rintro ((j | j) | (j | j)) h1 h2
        · norm_num [endSign] at h2
        · exact (hN₂' h).1 j _
        · norm_num [endSign] at h2
        · exact (hN₂' h).2 j (by simpa using h1) _

variable {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)}
  {R : Bordism (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)} {left right c c'}

/-- **One neck, one sign.**  If at most one end on each side has generators of odd degree, the
numbers of the composite are sums of products, up to one sign.  If the neck has such generators too,
the other outgoing ends of the first part and the other incoming ends of the second have none. -/
theorem IsComposite.exists_isCount_of_isEven (h : X.IsComposite L R left right c c')
    (hr : Injective r) (hr' : Injective r')
    (hN : Pairwise fun i j => (Sum.elim N₁ N₂ i).IsEven ∨ (Sum.elim N₁ N₂ j).IsEven)
    (hN' : Pairwise fun i j => (Sum.elim N₁' N₂' i).IsEven ∨ (Sum.elim N₁' N₂' j).IsEven)
    (hK : K.IsEven ∨ (∀ k, (N₁' k).IsEven) ∧ ∀ i, (N₂ i).IsEven) {a b} (ha : IsCount L r₁ r₁' a)
    (hb : IsCount R r₂ r₂' b) :
    ∃ e : ℤˣ, IsCount X r r' fun x y => e * ∑ s : K.Generator,
      a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) fun _ => s) *
        b (Sum.rec (fun i => x (.inr i)) fun _ => s)
          (Sum.rec (fun k => y (.inr k)) isEmptyElim) := by
  classical
  have : Nonempty L.Space := ⟨L.outgoing (.inr ()) (1, Classical.arbitrary K.Space)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr ()) (-1, Classical.arbitrary K.Space)⟩
  obtain ⟨n, e, c₁, c₂, -, hn, hd₁, hd₂, h1⟩ :=
    h.exists_isCount_of_isDegree hr hr' (isDegree_of_isEven hN hN' hK) ha hb
  -- the sign does not depend on the generators
  obtain ⟨q, hq⟩ : ∃ q : ZMod 2, ∀ (x : ∀ i, (N₁ i).Generator) (y : ∀ k, (N₁' k).Generator)
      (x' : ∀ i, (N₂ i).Generator) (y' : ∀ k, (N₂' k).Generator) (s : Unit → K.Generator),
      a (Sum.rec x isEmptyElim) (Sum.rec y s) ≠ 0 → b (Sum.rec x' s) (Sum.rec y' isEmptyElim) ≠ 0 →
        (c₁ + ∑ k, degrees y k) * (c₂ + ∑ i, degrees x' i) = q := by
    have h0 {ι : Type} [Fintype ι] {N : ι → FloerSlice} (h : ∀ i, (N i).IsEven)
        (x : ∀ i, (N i).Generator) : ∑ i, degrees x i = 0 :=
      Finset.sum_eq_zero fun i _ => h i (x i)
    by_cases h2 : (∀ k, (N₁' k).IsEven) ∧ ∀ i, (N₂ i).IsEven
    · exact ⟨c₁ * c₂, fun x y x' y' s _ _ => by rw [h0 h2.1, h0 h2.2, add_zero, add_zero]⟩
    · refine ⟨0, fun x y x' y' s h3 h4 => ?_⟩
      have h5 := hd₁ x y s h3
      have h6 := hd₂ x' y' s h4
      rw [h0 fun _ => hK.resolve_right h2] at h5 h6
      rcases not_and_or.1 h2 with h2 | h2 <;> obtain ⟨k, hk⟩ := not_forall.1 h2
      · rw [h0 (N := N₂') fun j =>
          (hN' (i := .inr j) (j := .inl k) Sum.inr_ne_inl).resolve_right hk, add_zero] at h6
        rw [← h6, mul_zero]
      · rw [h0 (N := N₁) fun j =>
          (hN (i := .inl j) (j := .inr k) Sum.inl_ne_inr).resolve_right hk, add_zero] at h5
        rw [← h5, zero_mul]
  refine ⟨e * (-1) ^ q.val, ?_⟩
  convert h1 using 3 with x y
  rw [hn, Nat.cast_one, one_mul, Units.val_mul, mul_assoc, Finset.mul_sum]
  refine congrArg (_ * ·)
    (Fintype.sum_equiv (Equiv.funUnique Unit K.Generator).symm _ _ fun s => ?_)
  change _ = _ * (a _ (Sum.rec (fun k => y (.inl k)) fun _ => s) *
    b (Sum.rec (fun i => x (.inr i)) fun _ => s) _)
  by_cases h2 : a (Sum.rec (fun i => x (.inl i)) isEmptyElim)
      (Sum.rec (fun k => y (.inl k)) fun _ => s) = 0
  · rw [h2, zero_mul, mul_zero, mul_zero]
  by_cases h3 : b (Sum.rec (fun i => x (.inr i)) fun _ => s)
      (Sum.rec (fun k => y (.inr k)) isEmptyElim) = 0
  · rw [h3, mul_zero, mul_zero, mul_zero]
  have h4 := hq _ _ _ _ _ h2 h3
  have h5 : ∑ j, degrees ((Equiv.funUnique Unit K.Generator).symm s) j =
      c₁ + ∑ i, degrees x (.inl i) + ∑ k, degrees y (.inl k) := hd₁ _ _ _ h2
  simp only [h5, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, one_mul,
    Finset.sum_const_zero, zero_add, add_zero]
  have h6 (a b : ZMod 2) : c₁ + (c₁ + a + b) + (a + b) = 0 := by
    linear_combination CharTwo.add_self_eq_zero (c₁ + a + b)
  rw [h6, zero_mul, zero_add, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    show (c₁ + ∑ k, degrees y (.inl k)) * (c₂ + ∑ i, degrees x (.inr i)) = q from h4]

variable {N N' : FloerSlice}

/-- **The numbers of a composite along one neck between two slices** are the products of the
matrices, up to one sign. -/
theorem IsComposite.exists_isCount_mul
    {X : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => N')}
    {L : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => K)}
    {R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim (fun _ : Unit => N') noSlice)}
    {left right c c'} (h : X.IsComposite L R left right c c') {r r' r₁ r₁' r₂ r₂'}
    (hr : Injective r) (hr' : Injective r') {a b} (ha : IsCount L r₁ r₁' a)
    (hb : IsCount R r₂ r₂' b) :
    ∃ e : ℤˣ, IsCount X r r' fun x y => e * ∑ s : K.Generator,
      a (Sum.rec (fun _ => x (.inl ())) isEmptyElim) (Sum.rec isEmptyElim fun _ => s) *
        b (Sum.rec isEmptyElim fun _ => s) (Sum.rec (fun _ => y (.inr ())) isEmptyElim) := by
  have := (Equiv.sumEmpty Unit Empty).subsingleton
  have := (Equiv.emptySum Empty Unit).subsingleton
  obtain ⟨e, h1⟩ := h.exists_isCount_of_isEven hr hr' Subsingleton.pairwise Subsingleton.pairwise
    (.inr ⟨isEmptyElim, isEmptyElim⟩) ha hb
  refine ⟨e, ?_⟩
  convert h1 using 5 with x y s
  refine congrArg₂ (· * ·) (congrArg₂ a ?_ ?_) (congrArg₂ b ?_ ?_) <;> funext k <;>
    rcases k with k | k <;> first | rfl | exact k.elim

/-- **A part without other ends**: if the degrees on the neck are even, the numbers of the composite
are sums of products, up to one sign. -/
theorem IsComposite.exists_isCount_sum (hK : K.IsEven)
    {X : Bordism (Sum.elim noSlice fun _ : Unit => N) (Sum.elim noSlice fun _ : Unit => N')}
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K)}
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => N') noSlice)}
    {left right c c'} (h : X.IsComposite L R left right c c') {r r' r₁ r₁' r₂ r₂'}
    (hr : Injective r) (hr' : Injective r') {a b} (ha : IsCount L r₁ r₁' a)
    (hb : IsCount R r₂ r₂' b) :
    ∃ e : ℤˣ, IsCount X r r' fun x y => e * ∑ s : K.Generator,
      a (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => s) *
        b (Sum.rec (fun _ => x (.inr ())) fun _ => s)
          (Sum.rec (fun _ => y (.inr ())) isEmptyElim) := by
  have := (Equiv.emptySum Empty Unit).subsingleton
  obtain ⟨e, h1⟩ := h.exists_isCount_of_isEven hr hr' Subsingleton.pairwise Subsingleton.pairwise
    (.inl hK) ha hb
  refine ⟨e, ?_⟩
  convert h1 using 5 with x y s
  refine congrArg₂ (· * ·) (congrArg₂ a ?_ ?_) (congrArg₂ b ?_ ?_) <;> funext k <;>
    rcases k with k | k <;> first | rfl | exact k.elim

end Bordism

end FurtherProofs.Orbifold
