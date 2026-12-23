/-
Parts of chain maps with labels in the integers, and their degrees.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Labels that shift the degree

The coefficients of a chain map may carry labels in the integers, so that the map is a sum of parts
with one label.  We consider two such maps `T` and `T'` for which `T`, followed by a map without
labels, is `T'` plus its shift by one label, up to homotopy.  If the degree of an image changes with
its label by a number that `N` does not divide, and `T` takes a cycle to a chain of one degree
modulo `N`, up to boundaries, then `T'` takes this cycle to a boundary: the parts of its image under
`T'` with neighbouring labels are homologous, and their degrees are different.

## Main definitions

* `FurtherProofs.OpenBook.degreePart`: the part of a chain in one degree.
* `FurtherProofs.OpenBook.labelledPart`: the part of an image with one label.

## Main results

* `FurtherProofs.OpenBook.sum_mem_range_of_parts`: the statement above for the parts.
* `FurtherProofs.OpenBook.vecMul_mem_range_of_labels`: the statement above.
-/

open Matrix AddMonoidAlgebra

noncomputable section

namespace FurtherProofs.OpenBook

section Parts

variable {R G G' : Type*} [CommRing R] [Fintype G] [Fintype G'] {N : ℕ} {M : G → ℤ} {M' : G' → ℤ}

open Classical in
/-- The part of a chain in a degree modulo `N`. -/
def degreePart (M : G → ℤ) (N : ℕ) (k : ZMod N) : (G → R) →ₗ[R] (G → R) where
  toFun v x := if (M x : ZMod N) = k then v x else 0
  map_add' v w := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r v := by ext x; simp

omit [Fintype G] in
/-- The part of a chain of one degree in this degree. -/
theorem degreePart_of_mem {k : ZMod N} {v : G → R} (h : ∀ x, v x ≠ 0 → (M x : ZMod N) = k) :
    degreePart M N k v = v := by
  ext x
  simp only [degreePart, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left_iff]
  exact fun hx => by_contra fun h0 => hx (h x (Ne.symm h0))

omit [Fintype G] in
/-- The part of a chain of one degree in another one. -/
theorem degreePart_of_ne {k l : ZMod N} (hkl : k ≠ l) {v : G → R}
    (h : ∀ x, v x ≠ 0 → (M x : ZMod N) = k) : degreePart M N l v = 0 := by
  ext x
  simp only [degreePart, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ite_eq_right_iff]
  exact fun hx => by_contra fun h0 => hkl ((h x h0).symm.trans hx)

/-- A differential that lowers degrees by one. -/
theorem degreePart_vecMul {D : Matrix G G R} (hD : ∀ x y, D x y ≠ 0 → M x = M y + 1) (k : ZMod N)
    (v : G → R) : degreePart M N k (v ᵥ* D) = degreePart M N (k + 1) v ᵥ* D := by
  ext y
  simp only [degreePart, LinearMap.coe_mk, AddHom.coe_mk, vecMul, dotProduct, ite_mul, zero_mul]
  by_cases hy : (M y : ZMod N) = k
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : D x y = 0
    · simp [h]
    · rw [if_pos (by rw [hD x y h, ← hy]; push_cast; rfl)]
  · rw [if_neg hy]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases h : D x y = 0
    · simp [h]
    · refine if_neg fun e => hy ?_
      rw [hD x y h] at e
      push_cast at e
      exact add_right_cancel e

/-- **Parts in pairs.**  The sums `Y r + Y (r - 1)` are homologous to the images of `X r`, and the
degrees of `X r` and of `Y r` change with `r` by a number that `N` does not divide.  If the sum of
all `X r` is homologous to a chain of one degree modulo `N`, the sum of all `Y r` is a boundary. -/
theorem sum_mem_range_of_parts {D : Matrix G G R} {D' : Matrix G' G' R} {F : Matrix G G' R}
    (hD : ∀ x y, D x y ≠ 0 → M x = M y + 1) (hD' : ∀ x y, D' x y ≠ 0 → M' x = M' y + 1)
    (hF : D * F = F * D') (T : Finset ℤ)
    {X : ℤ → G → R} {Y : ℤ → G' → R} (hXT : ∀ r ∉ T, X r = 0) (hYT : ∀ r ∉ T, Y r = 0)
    (hXY : ∀ r, X r ᵥ* F - (Y r + Y (r - 1)) ∈ LinearMap.range D'.vecMulLinear)
    {a b e e' : ℤ} (he : ¬ (N : ℤ) ∣ e) (hee : e' = e ∨ e' = -e)
    (hX : ∀ r x, X r x ≠ 0 → M x = a + r * e) (hY : ∀ r x, Y r x ≠ 0 → M' x = b + r * e')
    {k : ZMod N} {v u : G → R} (hv : ∀ x, v x ≠ 0 → (M x : ZMod N) = k)
    (huv : ∑ r ∈ T, X r - v = u ᵥ* D) : ∑ r ∈ T, Y r ∈ LinearMap.range D'.vecMulLinear := by
  classical
  have he0 : (e : ZMod N) ≠ 0 := fun h => he ((ZMod.intCast_zmod_eq_zero_iff_dvd e N).1 h)
  -- the sums over one residue
  let Z : ZMod N → G' → R := fun κ => ∑ r ∈ T, if (r * e : ZMod N) = κ then Y r else 0
  have hZ : ∑ r ∈ T, Y r = ∑ κ ∈ T.image fun r : ℤ => (r * e : ZMod N), Z κ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hr)]
  -- two neighbours
  have hstep : ∀ κ : ZMod N, a + κ ≠ k → Z κ + Z (κ - e) ∈ LinearMap.range D'.vecMulLinear := by
    intro κ hκ
    let U : Finset ℤ := T ∪ T.map (addRightEmbedding 1)
    have h1 : ∑ r ∈ U, (if (r * e : ZMod N) = κ then Y r else 0) = Z κ :=
      (Finset.sum_subset Finset.subset_union_left fun r _ hr => by rw [hYT r hr, ite_self]).symm
    have h2 : ∑ r ∈ U, (if (r * e : ZMod N) = κ then Y (r - 1) else 0) = Z (κ - e) := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := T)) fun r _ hr => ?_,
        Finset.sum_map]
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp only [addRightEmbedding_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one,
          add_mul, one_mul, ← eq_sub_iff_add_eq]
      · rw [hYT (r - 1) fun h => hr (Finset.mem_map.2 ⟨r - 1, h, by simp⟩), ite_self]
    have h3 : ∑ r ∈ U, (if (r * e : ZMod N) = κ then X r else 0) =
        degreePart M N (a + κ) (∑ r ∈ T, X r) := by
      rw [map_sum, ← Finset.sum_subset
        (Finset.subset_union_left (s₂ := T.map (addRightEmbedding 1)))
        fun r _ hr => by rw [hXT r hr, ite_self]]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdeg : ∀ x, X r x ≠ 0 → (M x : ZMod N) = a + r * e := fun x hx => by
        rw [hX r x hx]
        push_cast
        rfl
      split_ifs with h
      · rw [degreePart_of_mem fun x hx => (hdeg x hx).trans (by rw [h])]
      · rw [degreePart_of_ne (fun h' => h (add_left_cancel h')) hdeg]
    have h4 : (∑ r ∈ U, if (r * e : ZMod N) = κ then X r else 0) ᵥ* F ∈
        LinearMap.range D'.vecMulLinear := by
      rw [h3, sub_eq_iff_eq_add.1 huv, map_add, degreePart_of_ne hκ.symm hv, add_zero,
        degreePart_vecMul hD, vecMul_vecMul, hF, ← vecMul_vecMul]
      exact LinearMap.mem_range_self _ _
    have h5 : ∑ r ∈ U, (if (r * e : ZMod N) = κ then X r ᵥ* F - (Y r + Y (r - 1)) else 0) ∈
        LinearMap.range D'.vecMulLinear := sum_mem fun r _ => by
      split_ifs
      exacts [hXY r, zero_mem _]
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    convert sub_mem h4 h5 using 1
    rw [← vecMulLinear_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  -- the degrees of the sums
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, e' = s * e ∧ (s = 1 ∨ s = -1) := by
    rcases hee with h | h
    exacts [⟨1, by rw [h, one_mul], Or.inl rfl⟩, ⟨-1, by rw [h]; ring, Or.inr rfl⟩]
  have hdegZ : ∀ κ : ZMod N, ∀ x, Z κ x ≠ 0 → (M' x : ZMod N) = b + s * κ := fun κ x hx => by
    obtain ⟨r, -, hr⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply x T _).symm.trans_ne hx)
    split_ifs at hr with h
    · rw [hY r x hr, hs, ← h]
      push_cast
      ring
    · simp at hr
  have hone : ∀ κ : ZMod N, a + κ ≠ k → Z κ ∈ LinearMap.range D'.vecMulLinear := fun κ hκ => by
    obtain ⟨w, hw⟩ := hstep κ hκ
    have := congrArg (degreePart M' N (b + s * κ)) hw
    rw [vecMulLinear_apply, degreePart_vecMul hD', map_add, degreePart_of_mem (hdegZ κ),
      degreePart_of_ne (fun h => he0 ?_) (hdegZ (κ - e)), add_zero] at this
    · exact ⟨_, this⟩
    · have h' := add_left_cancel h
      rcases hs' with rfl | rfl
      · simpa using h'
      · simpa using h'
  have hall : ∀ κ : ZMod N, Z κ ∈ LinearMap.range D'.vecMulLinear := fun κ => by
    by_cases hκ : a + κ = k
    · have h' : (a : ZMod N) + (κ + e) ≠ k := fun h => he0 (by
        rw [← hκ, ← add_assoc] at h
        simpa using h)
      have := hstep (κ + e) h'
      rw [add_sub_cancel_right] at this
      exact (Submodule.add_mem_iff_right _ (hone _ h')).1 this
    · exact hone κ hκ
  rw [hZ]
  exact sum_mem fun κ _ => hall κ

end Parts

section Labels

variable {A P V : Type*} [Fintype A] [Fintype P] [Fintype V]

/-- The part with label `r` of the image of a chain, the labels of its members being changed by a
potential. -/
def labelledPart (m : A → ℤ) (v : A → ZMod 2) (T : Matrix A P (AddMonoidAlgebra (ZMod 2) ℤ)) (r : ℤ)
    (p : P) : ZMod 2 :=
  ∑ x, v x * (T x p).coeff (r + m x)

omit [Fintype P] in
/-- The parts of an image add up to it. -/
theorem sum_labelledPart {m : A → ℤ} {v : A → ZMod 2}
    {T : Matrix A P (AddMonoidAlgebra (ZMod 2) ℤ)} {t : Matrix A P (ZMod 2)}
    (ht : ∀ x p, (T x p).coeff.sum (fun _ r => r) = t x p) {U : Finset ℤ}
    (hU : ∀ x p r, (T x p).coeff r ≠ 0 → r - m x ∈ U) :
    (∀ r ∉ U, labelledPart m v T r = 0) ∧ ∑ r ∈ U, labelledPart m v T r = v ᵥ* t := by
  have h0 : ∀ r ∉ U, ∀ x p, (T x p).coeff (r + m x) = 0 := fun r hr x p => by_contra fun h =>
    hr (by simpa using hU x p _ h)
  refine ⟨fun r hr => funext fun p => Finset.sum_eq_zero fun x _ => by rw [h0 r hr, mul_zero], ?_⟩
  ext p
  simp only [Finset.sum_apply, labelledPart, vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← ht, Finsupp.sum]
  congr 1
  refine (Finset.sum_subset_zero_on_sdiff (s₁ := (T x p).coeff.support)
    (s₂ := U.map (addRightEmbedding (m x))) (fun r hr => ?_) (fun r hr => ?_) fun _ _ => rfl).trans
    ?_ |>.symm
  · exact Finset.mem_map.2 ⟨r - m x, hU x p r (Finsupp.mem_support_iff.1 hr), by simp⟩
  · exact Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hr).2
  · rw [Finset.sum_map]
    rfl

omit [Fintype P] in
/-- The degrees of the parts of an image. -/
theorem eq_of_labelledPart_ne_zero {m : A → ℤ} {v : A → ZMod 2}
    {T : Matrix A P (AddMonoidAlgebra (ZMod 2) ℤ)} {M : P → ℤ} {a e : ℤ}
    (h : ∀ x, v x ≠ 0 → ∀ p r, (T x p).coeff r ≠ 0 → M p = a + (r - m x) * e) (r : ℤ) (p : P)
    (hr : labelledPart m v T r p ≠ 0) : M p = a + r * e := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  simpa using h x (left_ne_zero_of_mul hx) p _ (right_ne_zero_of_mul hx)

omit [Fintype V] in
/-- A matrix applied to a part of an image. -/
theorem labelledPart_vecMul {m : A → ℤ} {v : A → ZMod 2}
    {T : Matrix A P (AddMonoidAlgebra (ZMod 2) ℤ)} (F : Matrix P V (ZMod 2)) (r : ℤ) (z : V) :
    (labelledPart m v T r ᵥ* F) z =
      ∑ x, v x * (∑ p, T x p * single 0 (F p z)).coeff (r + m x) := by
  simp only [vecMul, dotProduct, labelledPart, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, coeff_mul_single_zero, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **Labels that shift the degree.**  The labelled map `T`, followed by `F`, is `1 + X` times the
labelled map `T'`, up to the homotopy `K`.  If the image of the cycle `v` under `T` is homologous to
a chain of one degree modulo `N`, its image under `T'` is a boundary. -/
theorem vecMul_mem_range_of_labels {M : P → ℤ} {M' : V → ℤ} {N : ℕ}
    {D₁ : Matrix A A (AddMonoidAlgebra (ZMod 2) ℤ)} {T : Matrix A P (AddMonoidAlgebra (ZMod 2) ℤ)}
    {T' K : Matrix A V (AddMonoidAlgebra (ZMod 2) ℤ)}
    {F : Matrix P V (ZMod 2)} {D : Matrix P P (ZMod 2)} {D' : Matrix V V (ZMod 2)}
    (hassoc : ∀ x z, ∑ p, T x p * single 0 (F p z) + (single 0 1 + single 1 1) * T' x z =
      ∑ x', D₁ x x' * K x' z + ∑ z', K x z' * single 0 (D' z' z))
    (hF : D * F = F * D') (hD : ∀ x y, D x y ≠ 0 → M x = M y + 1)
    (hD' : ∀ x y, D' x y ≠ 0 → M' x = M' y + 1)
    {v : A → ZMod 2} {m k : A → ℤ} {δ : Matrix A A (ZMod 2)}
    (hD₁ : ∀ x, v x ≠ 0 → ∀ x', D₁ x x' = single (m x - k x') (δ x x')) (hv : v ᵥ* δ = 0)
    {a b e e' : ℤ} (he : ¬ (N : ℤ) ∣ e) (hee : e' = e ∨ e' = -e)
    (hT : ∀ x, v x ≠ 0 → ∀ p r, (T x p).coeff r ≠ 0 → M p = a + (r - m x) * e)
    (hT' : ∀ x, v x ≠ 0 → ∀ z r, (T' x z).coeff r ≠ 0 → M' z = b + (r - m x) * e')
    {t : Matrix A P (ZMod 2)} {t' : Matrix A V (ZMod 2)}
    (ht : ∀ x p, (T x p).coeff.sum (fun _ r => r) = t x p)
    (ht' : ∀ x z, (T' x z).coeff.sum (fun _ r => r) = t' x z)
    {κ : ZMod N} {w u : P → ZMod 2} (hw : ∀ p, w p ≠ 0 → (M p : ZMod N) = κ)
    (hwu : v ᵥ* t - w = u ᵥ* D) : v ᵥ* t' ∈ LinearMap.range D'.vecMulLinear := by
  classical
  obtain ⟨U, hU, hU'⟩ : ∃ U : Finset ℤ, (∀ x p r, (T x p).coeff r ≠ 0 → r - m x ∈ U) ∧
      ∀ x z r, (T' x z).coeff r ≠ 0 → r - m x ∈ U := by
    refine ⟨(Finset.univ.biUnion fun q : A × P => (T q.1 q.2).coeff.support.image (· - m q.1)) ∪
      Finset.univ.biUnion fun q : A × V => (T' q.1 q.2).coeff.support.image (· - m q.1),
      fun x p r h => Finset.mem_union_left _ ?_, fun x z r h => Finset.mem_union_right _ ?_⟩
    exacts [Finset.mem_biUnion.2 ⟨(x, p), Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h)⟩,
      Finset.mem_biUnion.2 ⟨(x, z), Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h)⟩]
  obtain ⟨hX0, hX⟩ := sum_labelledPart (v := v) ht hU
  obtain ⟨hY0, hY⟩ := sum_labelledPart (v := v) ht' hU'
  rw [← hY]
  refine sum_mem_range_of_parts hD hD' hF U hX0 hY0 (fun r => ⟨labelledPart m v K r, ?_⟩) he hee
    (eq_of_labelledPart_ne_zero hT) (eq_of_labelledPart_ne_zero hT') hw (by rw [hX, hwu])
  ext z
  have hδ : ∀ x, v x * (∑ x', D₁ x x' * K x' z).coeff (r + m x) =
      ∑ x', v x * δ x x' * (K x' z).coeff (r + k x') := fun x => by
    by_cases hx : v x = 0
    · simp [hx]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [hD₁ x hx, AddMonoidAlgebra.coeff_single_mul_apply, mul_assoc]
    congr 3
    ring
  have h0 : ∑ x, v x * (∑ x', D₁ x x' * K x' z).coeff (r + m x) = 0 := by
    simp only [hδ]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x' _ => ?_
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left (congrFun hv x') _
  have h1 := Finset.sum_congr (M := ZMod 2) rfl fun x (_ : x ∈ Finset.univ) =>
    congrArg (fun y => v x * y.coeff (r + m x)) (hassoc x z)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, h0,
    ← labelledPart_vecMul, zero_add, add_mul, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    neg_zero] at h1
  rw [vecMulLinear_apply, ← h1, Pi.sub_apply, CharTwo.sub_eq_add]
  simp only [Pi.add_apply, labelledPart, show ∀ x, r - 1 + m x = -1 + (r + m x) by intro x; ring]

end Labels

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
