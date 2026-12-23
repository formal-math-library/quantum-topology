import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InnerVertices
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.MonomialRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideFactor
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso

/-!
# The monomials of a triangle in its minors

Let the vertices of an `m`-triangulated triangle carry the minors of three frames.  The monomial
of the arrows inside the triangle is the vertex ratio at a vertex inside it and, up to a sign,
the ratio of minors that the triangle contributes to an edge function at a vertex on a side.

## Main definition

* `GarsideBaxter.DonaldsonThomas.triangleMinor`: the minor of a vertex.

## Main statements

* `GarsideBaxter.DonaldsonThomas.monomialPoint_rotate`: turning the triangle.
* `GarsideBaxter.DonaldsonThomas.monomialPoint_triangleMinor_zero` (`_one`, `_two`): the three
  sides.
* `GarsideBaxter.DonaldsonThomas.monomialPoint_triangleMinor_inner`: the interior.
* `GarsideBaxter.DonaldsonThomas.isGenericFrames_iff_triangleMinor`: genericity.
-/

open Cluster Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The minor of three frames at the weights of a vertex. -/
def triangleMinor (g : Fin 3 → Matrix (Fin m) (Fin m) K) (r : TriangleVertex m) : K :=
  frameMinor g (faceWeight r 0) (faceWeight r 1) (faceWeight r 2)

/-- Turning the triangle turns the monomials. -/
theorem monomialPoint_rotate (d : Fin 3) (Δ : TriangleVertex m → K) (p : TriangleVertex m) :
    monomialPoint (innerArrows m) (fun r => Δ (rotate d r)) p =
      monomialPoint (innerArrows m) Δ (rotate d p) := by
  simp only [monomialPoint]
  rw [← (rotate d).prod_comp fun j => Δ j ^ innerArrows m (rotate d p) j]
  simp only [innerArrows_rotate]

/-- The exponents `1` and `-1` at two vertices give a quotient. -/
theorem prod_zpow_indicator {I : Type*} [Fintype I] [DecidableEq I] {Δ : I → K}
    (hΔ : ∀ r, Δ r ≠ 0) (h u : I) :
    ∏ r, Δ r ^ ((if r = h then (1 : ℤ) else 0) - if r = u then 1 else 0) = Δ h / Δ u := by
  simp only [zpow_sub₀ (hΔ _), Finset.prod_div_distrib]
  congr 1 <;> simp [apply_ite]

/-- A vertex is given by two of its weights. -/
theorem eq_iff_faceWeight (r h : TriangleVertex m) :
    r = h ↔ faceWeight r 0 = faceWeight h 0 ∧ faceWeight r 1 = faceWeight h 1 := by
  refine ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => ext_faceWeight fun k => ?_⟩
  have e₁ := sum_faceWeight r 0
  have e₂ := sum_faceWeight h 0
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals simp only [zero_add] at *
  all_goals omega

/-- The arrows inside a triangle by the weights at their ends. -/
theorem innerArrows_apply (p r : TriangleVertex m) :
    innerArrows m p r =
      ((if faceWeight r 0 + 1 = faceWeight p 0 ∧ faceWeight r 1 = faceWeight p 1 + 1 ∧
            faceWeight p 2 ≠ 0 then (1 : ℤ) else 0) -
          if faceWeight r 0 = faceWeight p 0 + 1 ∧ faceWeight r 1 + 1 = faceWeight p 1 ∧
            faceWeight p 2 ≠ 0 then 1 else 0) +
        ((if faceWeight r 0 = faceWeight p 0 ∧ faceWeight r 1 + 1 = faceWeight p 1 ∧
            faceWeight p 0 ≠ 0 then (1 : ℤ) else 0) -
          if faceWeight r 0 = faceWeight p 0 ∧ faceWeight r 1 = faceWeight p 1 + 1 ∧
            faceWeight p 0 ≠ 0 then 1 else 0) +
        ((if faceWeight r 0 = faceWeight p 0 + 1 ∧ faceWeight r 1 = faceWeight p 1 ∧
            faceWeight p 1 ≠ 0 then (1 : ℤ) else 0) -
          if faceWeight r 0 + 1 = faceWeight p 0 ∧ faceWeight r 1 = faceWeight p 1 ∧
            faceWeight p 1 ≠ 0 then 1 else 0) := by
  have hw : ∀ (q : TriangleVertex m) (k : Fin 3), (q.toSmallVertex.1 k : ℕ) = faceWeight q k :=
    fun q k => by fin_cases k <;> rfl
  have hp : faceWeight p 0 + faceWeight p 1 + faceWeight p 2 = m := sum_faceWeight p 0
  have hr : faceWeight r 0 + faceWeight r 1 + faceWeight r 2 = m := sum_faceWeight r 0
  simp only [innerArrows, Matrix.of_apply, Surface.triangleExchange, Surface.SmallVertex.IsArrow,
    hw, Fin.sum_univ_three, Fin.reduceAdd, zero_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (congrArg₂ (· - ·) ?_ ?_))
    (congrArg₂ (· - ·) ?_ ?_)
  all_goals exact if_congr (by omega) rfl rfl

/-- The row of a vertex on the first side: the arrow to the next line towards the first corner,
less the one from it towards the second. -/
theorem monomialPoint_side {Δ : TriangleVertex m → K} (hΔ : ∀ r, Δ r ≠ 0)
    {p h u : TriangleVertex m} (hp : faceWeight p 2 = 0) (h0 : faceWeight h 0 = faceWeight p 0)
    (h2 : faceWeight h 2 = 1) (u1 : faceWeight u 1 = faceWeight p 1) (u2 : faceWeight u 2 = 1) :
    monomialPoint (innerArrows m) Δ p = Δ h / Δ u := by
  rw [monomialPoint, ← prod_zpow_indicator hΔ h u]
  refine Finset.prod_congr rfl fun r _ => congrArg (Δ r ^ ·) ?_
  have : faceWeight p 0 + faceWeight p 1 + faceWeight p 2 = m := sum_faceWeight p 0
  have : faceWeight h 0 + faceWeight h 1 + faceWeight h 2 = m := sum_faceWeight h 0
  have : faceWeight u 0 + faceWeight u 1 + faceWeight u 2 = m := sum_faceWeight u 0
  have := faceWeight_lt p 0
  have := faceWeight_lt p 1
  rw [innerArrows_apply,
    if_neg (fun e => e.2.2 hp), if_neg (fun e => e.2.2 hp), sub_self, zero_add,
    if_congr (show (faceWeight r 0 = faceWeight p 0 ∧ faceWeight r 1 + 1 = faceWeight p 1 ∧
      faceWeight p 0 ≠ 0) ↔ r = h by rw [eq_iff_faceWeight]; omega) rfl rfl,
    if_neg (show ¬(faceWeight r 0 = faceWeight p 0 ∧ faceWeight r 1 = faceWeight p 1 + 1 ∧
      faceWeight p 0 ≠ 0) by have := sum_faceWeight r 0; simp only [zero_add] at this; omega),
    if_neg (show ¬(faceWeight r 0 = faceWeight p 0 + 1 ∧ faceWeight r 1 = faceWeight p 1 ∧
      faceWeight p 1 ≠ 0) by have := sum_faceWeight r 0; simp only [zero_add] at this; omega),
    if_congr (show (faceWeight r 0 + 1 = faceWeight p 0 ∧ faceWeight r 1 = faceWeight p 1 ∧
      faceWeight p 1 ≠ 0) ↔ r = u by rw [eq_iff_faceWeight]; omega) rfl rfl]
  ring

variable {g : Fin 3 → Matrix (Fin m) (Fin m) K}

/-- Generic frames have no zero minor. -/
theorem triangleMinor_ne_zero (hg : IsGenericFrames g) (r : TriangleVertex m) :
    triangleMinor g r ≠ 0 :=
  hg _ _ _ (sum_faceWeight r 0)

/-- The minors of turned frames, up to a sign. -/
theorem triangleMinor_rotate_one (g : Fin 3 → Matrix (Fin m) (Fin m) K) (r : TriangleVertex m) :
    triangleMinor g (rotate 1 r) = (-1) ^ (faceWeight r 2 * (faceWeight r 0 + faceWeight r 1)) *
      triangleMinor (rotateFrames g) r := by
  have e0 : faceWeight (rotate 1 r) 0 = faceWeight r 2 := faceWeight_rotate 1 r 2
  have e1 : faceWeight (rotate 1 r) 1 = faceWeight r 0 := faceWeight_rotate 1 r 0
  have e2 : faceWeight (rotate 1 r) 2 = faceWeight r 1 := faceWeight_rotate 1 r 1
  rw [triangleMinor, triangleMinor, e0, e1, e2, frameMinor_rotateFrames g
    (show faceWeight r 2 + faceWeight r 0 + faceWeight r 1 = m by
      have : faceWeight r 0 + faceWeight r 1 + faceWeight r 2 = m := sum_faceWeight r 0
      omega), ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow, one_mul]

/-- The monomial at a vertex of the side from the first corner to the second. -/
theorem monomialPoint_triangleMinor_zero (hg : IsGenericFrames g) {p : TriangleVertex m}
    (hp : faceWeight p 2 = 0) :
    monomialPoint (innerArrows m) (triangleMinor g) p =
      sideFactor (g 0) (g 1) (g 2) (faceWeight p 0) := by
  have hs : faceWeight p 0 + faceWeight p 1 + faceWeight p 2 = m := sum_faceWeight p 0
  have h0 := faceWeight_lt p 0
  have h1 := faceWeight_lt p 1
  set a := faceWeight p 0 with ha
  rw [monomialPoint_side (triangleMinor_ne_zero hg)
    (h := weightVertex ![a, m - a - 1, 1] (by simp; omega) (by
      intro i; fin_cases i <;> simp <;> omega))
    (u := weightVertex ![a - 1, m - a, 1] (by simp; omega) (by
      intro i; fin_cases i <;> simp <;> omega)) hp (by simp [ha]) (by simp) (by simp; omega)
    (by simp)]
  have e : (![g 0, g 1, g 2] : Fin 3 → Matrix (Fin m) (Fin m) K) = g := by
    funext i
    fin_cases i <;> rfl
  simp [triangleMinor, sideFactor, e]

/-- The monomial at a vertex of the side from the second corner to the third. -/
theorem monomialPoint_triangleMinor_one (hg : IsGenericFrames g) {p : TriangleVertex m}
    (hp : faceWeight p 0 = 0) :
    monomialPoint (innerArrows m) (triangleMinor g) p =
      sideFactor (g 1) (g 2) (g 0) (faceWeight p 1) := by
  obtain ⟨q, rfl⟩ := (rotate 1).surjective p
  have e0 : faceWeight (rotate 1 q) 0 = faceWeight q 2 := faceWeight_rotate 1 q 2
  have e1 : faceWeight (rotate 1 q) 1 = faceWeight q 0 := faceWeight_rotate 1 q 0
  rw [e0] at hp
  rw [← monomialPoint_rotate, e1]
  refine Eq.trans ?_ (monomialPoint_triangleMinor_zero hg.rotate hp)
  have hs : faceWeight q 0 + faceWeight q 1 + faceWeight q 2 = m := sum_faceWeight q 0
  have h0 := faceWeight_lt q 0
  have h1 := faceWeight_lt q 1
  set a := faceWeight q 0 with ha
  let h := weightVertex (m := m) ![a, m - a - 1, 1] (by simp; omega) (by
    intro i; fin_cases i <;> simp <;> omega)
  let u := weightVertex (m := m) ![a - 1, m - a, 1] (by simp; omega) (by
    intro i; fin_cases i <;> simp <;> omega)
  rw [monomialPoint_side (fun r => triangleMinor_ne_zero hg _) (h := h) (u := u) hp
      (by simp [h, ha]) (by simp [h]) (by simp [u]; omega) (by simp [u]),
    monomialPoint_side (triangleMinor_ne_zero hg.rotate) (h := h) (u := u) hp
      (by simp [h, ha]) (by simp [h]) (by simp [u]; omega) (by simp [u]),
    triangleMinor_rotate_one, triangleMinor_rotate_one]
  have eh : faceWeight h 2 * (faceWeight h 0 + faceWeight h 1) = m - 1 := by simp [h]; omega
  have eu : faceWeight u 2 * (faceWeight u 0 + faceWeight u 1) = m - 1 := by simp [u]; omega
  rw [eh, eu, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : K) ≠ 0))]

/-- The monomial at a vertex of the side from the third corner to the first. -/
theorem monomialPoint_triangleMinor_two (hg : IsGenericFrames g) {p : TriangleVertex m}
    (hp : faceWeight p 1 = 0) :
    monomialPoint (innerArrows m) (triangleMinor g) p =
      (-1) ^ (m + 1) * sideFactor (g 2) (g 0) (g 1) (faceWeight p 2) := by
  obtain ⟨q, rfl⟩ := (rotate 2).surjective p
  have e2 : faceWeight (rotate 2 q) 2 = faceWeight q 0 := faceWeight_rotate 2 q 0
  have e1 : faceWeight (rotate 2 q) 1 = faceWeight q 2 := faceWeight_rotate 2 q 2
  rw [e1] at hp
  rw [← monomialPoint_rotate, e2]
  refine Eq.trans ?_ (congrArg _ (monomialPoint_triangleMinor_zero hg.rotate.rotate hp))
  have hr : ∀ r : TriangleVertex m, rotate 2 r = rotate 1 (rotate 1 r) := fun r =>
    ext_faceWeight fun k => by
      obtain ⟨j, rfl⟩ : ∃ j, j + 2 = k := ⟨k - 2, sub_add_cancel _ _⟩
      rw [faceWeight_rotate, show j + 2 = j + 1 + 1 from (add_assoc j 1 1).symm, faceWeight_rotate,
        faceWeight_rotate]
  have hT : ∀ r : TriangleVertex m, triangleMinor g (rotate 2 r) =
      (-1) ^ (faceWeight r 1 * (faceWeight r 2 + faceWeight r 0)) *
        ((-1) ^ (faceWeight r 2 * (faceWeight r 0 + faceWeight r 1)) *
          triangleMinor (rotateFrames (rotateFrames g)) r) := fun r => by
    rw [hr, triangleMinor_rotate_one, triangleMinor_rotate_one,
      show faceWeight (rotate 1 r) 2 = faceWeight r 1 from faceWeight_rotate 1 r 1,
      show faceWeight (rotate 1 r) 0 = faceWeight r 2 from faceWeight_rotate 1 r 2,
      show faceWeight (rotate 1 r) 1 = faceWeight r 0 from faceWeight_rotate 1 r 0]
  have hs : faceWeight q 0 + faceWeight q 1 + faceWeight q 2 = m := sum_faceWeight q 0
  have h0 := faceWeight_lt q 0
  have h1 := faceWeight_lt q 1
  obtain ⟨a, ha⟩ : ∃ a, a = faceWeight q 0 := ⟨_, rfl⟩
  rw [← ha] at hs h0
  let h := weightVertex (m := m) ![a, m - a - 1, 1] (by simp; omega) (by
    intro i; fin_cases i <;> simp <;> omega)
  let u := weightVertex (m := m) ![a - 1, m - a, 1] (by simp; omega) (by
    intro i; fin_cases i <;> simp <;> omega)
  rw [monomialPoint_side (fun r => triangleMinor_ne_zero hg _) (h := h) (u := u) hp
      (by simp [h, ha]) (by simp [h]) (by simp [u]; omega) (by simp [u]),
    monomialPoint_side (triangleMinor_ne_zero hg.rotate.rotate) (h := h) (u := u) hp
      (by simp [h, ha]) (by simp [h]) (by simp [u]; omega) (by simp [u]), hT, hT]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = b + n + 2 := ⟨m - b - 2, by omega⟩
  simp only [h, u, faceWeight_weightVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul,
    show b + n + 2 - (b + 1) = n + 1 by omega, Nat.add_sub_cancel]
  have hne : ∀ i : ℕ, ((-1 : K) ^ i) ≠ 0 := fun i => pow_ne_zero _ (by norm_num)
  have hsign : (-1 : K) ^ (n * (1 + (b + 1))) * (-1) ^ (b + 1 + n) =
      (-1) ^ (b + n + 2 + 1) * ((-1) ^ ((n + 1) * (1 + b)) * (-1) ^ (b + (n + 1))) := by
    rw [← pow_add, ← pow_add, ← pow_add, neg_one_pow_congr]
    simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one, iff_false, even_two, iff_true]
    tauto
  rw [← mul_assoc, ← mul_assoc, hsign, mul_assoc, mul_assoc, mul_assoc, mul_div_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero (hne _) (hne _))]

/-- The monomial at a vertex inside the triangle is the vertex ratio. -/
theorem monomialPoint_triangleMinor_inner (hg : IsGenericFrames g) {p : TriangleVertex m}
    (hp : ∀ i, faceWeight p i ≠ 0) :
    monomialPoint (innerArrows m) (triangleMinor g) p =
      frameVertexRatio g (faceWeight p 0) (faceWeight p 1) (faceWeight p 2) := by
  have hs : faceWeight p 0 + faceWeight p 1 + faceWeight p 2 = m := sum_faceWeight p 0
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  set a := faceWeight p 0 with ha
  set b := faceWeight p 1 with hb
  set c := faceWeight p 2 with hc
  let v : ∀ w : Fin 3 → ℕ, w 0 + w 1 + w 2 = m ∧ (∀ i, w i < m) → TriangleVertex m :=
    fun w h => weightVertex w h.1 h.2
  have hΔ := triangleMinor_ne_zero hg
  set H₀ := v ![a - 1, b + 1, c] ⟨by simp; omega, by intro i; fin_cases i <;> simp <;> omega⟩
  set U₀ := v ![a + 1, b - 1, c] ⟨by simp; omega, by intro i; fin_cases i <;> simp <;> omega⟩
  set H₁ := v ![a, b - 1, c + 1] ⟨by simp; omega, by intro i; fin_cases i <;> simp <;> omega⟩
  set U₁ := v ![a, b + 1, c - 1] ⟨by simp; omega, by intro i; fin_cases i <;> simp <;> omega⟩
  set H₂ := v ![a + 1, b, c - 1] ⟨by simp; omega, by intro i; fin_cases i <;> simp <;> omega⟩
  set U₂ := v ![a - 1, b, c + 1] ⟨by simp; omega, by intro i; fin_cases i <;> simp <;> omega⟩
  have hrow : ∀ r, innerArrows m p r =
      ((if r = H₀ then (1 : ℤ) else 0) - if r = U₀ then 1 else 0) +
        ((if r = H₁ then (1 : ℤ) else 0) - if r = U₁ then 1 else 0) +
          ((if r = H₂ then (1 : ℤ) else 0) - if r = U₂ then 1 else 0) := fun r => by
    simp only [innerArrows_apply, eq_iff_faceWeight, H₀, U₀, H₁, U₁, H₂, U₂, v,
      faceWeight_weightVertex, Matrix.cons_val_zero, Matrix.cons_val_one, ← ha, ← hb, ← hc]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (congrArg₂ (· - ·) ?_ ?_))
      (congrArg₂ (· - ·) ?_ ?_)
    all_goals exact if_congr (by omega) rfl rfl
  simp only [monomialPoint, hrow, zpow_add₀ (hΔ _), Finset.prod_mul_distrib,
    prod_zpow_indicator hΔ]
  simp [H₀, U₀, H₁, U₁, H₂, U₂, v, triangleMinor, frameVertexRatio, div_mul_div_comm, mul_assoc]

/-- A frame has a non-zero determinant. -/
theorem rowsDet_prefixCols_self_ne_zero (g : GL (Fin m) K) :
    rowsDet (prefixCols (g : Matrix (Fin m) (Fin m) K) m) ≠ 0 := by
  have e : rowsMatrix (prefixCols (g : Matrix (Fin m) (Fin m) K) m) =
      (g : Matrix (Fin m) (Fin m) K)ᵀ := Matrix.ext fun i j => by
    simp only [rowsMatrix, Matrix.of_apply, prefixCols_getD _ i.2, colVec, dif_pos i.2]
  rw [rowsDet, e, Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

/-- **Frames are generic when the minors at all vertices are not zero.** -/
theorem isGenericFrames_iff_triangleMinor (g : Fin 3 → GL (Fin m) K) :
    IsGenericFrames (fun i => (g i : Matrix (Fin m) (Fin m) K)) ↔
      ∀ r : TriangleVertex m, triangleMinor (fun i => (g i : Matrix (Fin m) (Fin m) K)) r ≠ 0 := by
  refine ⟨triangleMinor_ne_zero, fun h a b c hs => ?_⟩
  by_cases ha : a < m ∧ b < m ∧ c < m
  · have h' := h (weightVertex ![a, b, c] (by simpa using hs) (by
      intro i; fin_cases i <;> simp [ha]))
    simpa [triangleMinor] using h'
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
        (a = m ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = m ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = m) := by omega
    all_goals
      simp only [frameMinor, prefixCols_zero, List.append_nil, List.nil_append]
      exact rowsDet_prefixCols_self_ne_zero _

end GarsideBaxter.DonaldsonThomas
