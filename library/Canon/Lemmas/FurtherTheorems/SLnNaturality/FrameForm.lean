/-
The form of the exponents of the last minors.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Monomials
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareDegree

/-!
# The form of the last minors

The monomial of the last minors at a corner commutes with every monomial up to a power of the
parameter that only depends on the exponents of the latter at two small vertices of the sides of the
corner.  In a square the same is true for the corners at the ends of the diagonal.

## Main results

* `FurtherTheorems.SLnNaturality.sum_cornerExponent_last`: the form on one triangle.
* `FurtherTheorems.SLnNaturality.faceForm_diagonalExponent`: the form on the square.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open SLnTriangle Surface Skein.SnakePaths

variable {n : ℕ}

/-- **The form of the exponents of the last minors** at a corner of a triangle. -/
theorem sum_cornerExponent_last (k : Fin 3) {l : ℕ} (hl : 0 < l) (hln : l < n)
    (y : SmallVertex n → ℤ) :
    ∑ v : SmallVertex n, ∑ u : SmallVertex n,
        triangleQuiver v u * cornerExponent k (n - l) l v * y u =
      n * (y (sideVertex (k + 1) l hl hln) -
        y (sideVertex (k + 2) (n - l) (by omega) (by omega))) := by
  obtain ⟨e1, e2, e3, e4⟩ := SLnTriangle.fin_three_add k
  have hinj : Function.Injective (cornerPoint (n := n) (k + 1)) := fun v u h =>
    cornerPair_injective (k + 1) (congrArg Subtype.val h)
  let g : ℕ → ℕ → ℤ := fun M _ => n * min ((n - l : ℕ) : ℤ) (n - M) - (n - l : ℕ) * (n - M)
  let y' : Point n → ℤ := Function.extend (cornerPoint (k + 1)) y 0
  have hy' : ∀ v, y' (cornerPoint (k + 1) v) = y v := fun v => hinj.extend_apply _ _ _
  have hy0 : ∀ {M j : ℕ} (h : j ≤ M ∧ M ≤ n), (M, j) ∈ corners n → extend n y' M j = 0 :=
    fun {M j} h hc => by
      rw [extend, dif_pos h]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨v, hv⟩
      have hv' := congrArg Subtype.val hv
      have hs := SLnTriangle.coord_sum (k + 1) v
      have h1 := (v.1 (k + 1)).2
      have h2 := (v.1 (k + 1 + 1)).2
      have h3 := (v.1 (k + 1 + 2)).2
      simp only [SLnTriangle.cornerPoint, cornerPair, Prod.mk.injEq] at hv'
      rw [mem_corners] at hc
      simp only [Prod.mk.injEq] at hc
      omega
  have hpt : ∀ {M j : ℕ} (h : j ≤ M ∧ M ≤ n) (v : SmallVertex n), (v.1 (k + 1 + 1) : ℕ) = n - M →
      (v.1 (k + 1 + 2) : ℕ) = j → extend n y' M j = y v := fun {M j} h v h1 h2 => by
    rw [extend, dif_pos h, ← hy' v]
    refine congrArg y' (Subtype.ext (Prod.ext ?_ h2.symm))
    show M = n - v.1 (k + 1 + 1)
    omega
  have hv : VanishesAtCorners n (extend n y') :=
    ⟨hy0 ⟨le_rfl, Nat.zero_le n⟩ (by simp [mem_corners]),
      hy0 ⟨Nat.zero_le n, le_rfl⟩ (by simp [mem_corners]),
      hy0 ⟨le_rfl, le_rfl⟩ (by simp [mem_corners])⟩
  have hsum : ∑ v : SmallVertex n, ∑ u : SmallVertex n,
      triangleQuiver v u * cornerExponent k (n - l) l v * y u =
      latticeForm n (onPoints n g) (onPoints n (extend n y')) := by
    have hg : VanishesAtCorners n g := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [g, Nat.cast_zero, sub_zero]
        rw [min_eq_left (by omega)]
        ring
      all_goals simp [g]
    rw [latticeForm_eq_sum_triangleQuiver (k + 1) (vanishesAtCorners_onPoints hg)
      (vanishesAtCorners_onPoints hv)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    have h1 : onPoints n g (SLnTriangle.cornerPoint (k + 1) v) = cornerExponent k (n - l) l v := by
      have hs := SLnTriangle.coord_sum (k + 1) v
      rw [cornerExponent_last k hln.le]
      show (n : ℤ) * min ((n - l : ℕ) : ℤ) (n - (n - v.1 (k + 1 + 1) : ℕ)) -
        (n - l : ℕ) * (n - (n - v.1 (k + 1 + 1) : ℕ)) = _
      rw [e1] at hs ⊢
      have h2 : min ((n - l : ℕ) : ℤ) (n - (n - v.1 (k + 2) : ℕ)) =
          (v.1 (k + 2) : ℕ) - (((v.1 (k + 2) : ℕ) + l - n : ℕ) : ℤ) := by omega
      rw [h2, Nat.cast_sub hln.le, Nat.cast_sub (by omega : (v.1 (k + 2) : ℕ) ≤ n)]
      ring
    rw [h1, show onPoints n (extend n y') = y' from funext fun p => dif_pos p.2, hy']
  rw [hsum, latticeForm_onPoints, form_min_left hv (Nat.sub_le n l), Nat.sub_sub_self hln.le]
  congr 2
  · refine hpt ⟨Nat.zero_le _, hln.le⟩ _ ?_ ?_
    · rw [sideVertex_apply, if_neg (by simp), if_pos rfl]
    · rw [sideVertex_apply, if_neg (fin_three_ne (k + 1)).1, if_neg (fin_three_ne (k + 1)).2]
  · refine hpt ⟨le_rfl, hln.le⟩ _ ?_ ?_
    · rw [e1, sideVertex_apply, if_pos rfl]
    · rw [e2, sideVertex_apply, if_neg (by simp), if_pos e3.symm, Nat.sub_sub_self hln.le]

variable {F : Type*} [Fintype F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The form of the faces is antisymmetric. -/
theorem faceForm_swap (x y : F × SmallVertex n → ℤ) :
    faceForm n F y x = -faceForm n F x y := by
  have h : ∀ v u : SmallVertex n, triangleQuiver u v = -triangleQuiver v u := fun v u => by
    simp only [triangleQuiver, ← Finset.sum_neg_distrib, neg_sub]
  simp only [faceForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [h v u]
  ring

/-- The form of an exponent of one face only sees this face. -/
theorem faceForm_singleFace_left (f : F) (x : SmallVertex n → ℤ) (y : F × SmallVertex n → ℤ) :
    faceForm n F (singleFace f x) y =
      ∑ v : SmallVertex n, ∑ u : SmallVertex n, triangleQuiver v u * x v * y (f, u) := by
  rw [faceForm_apply, Fintype.sum_eq_single f fun g hg => by simp [singleFace_of_ne hg]]
  simp only [singleFace_self]

/-- The form of the last minors at the corner of the first triangle. -/
theorem faceForm_cornerExponent {l : ℕ} (hl : l ∈ Set.Ioo 0 n) (hl' : n - l ∈ Set.Ioo 0 n)
    (y : F × SmallVertex n → ℤ) :
    faceForm n F (singleFace f₁ (cornerExponent k₁ (n - l) l)) y =
      n * ((boundaryValue f₁ f₂ k₁ k₂ y).1 0 ⟨l, hl⟩ -
        (boundaryValue f₁ f₂ k₁ k₂ y).1 1 ⟨n - l, hl'⟩) := by
  rw [faceForm_singleFace_left]
  exact sum_cornerExponent_last k₁ hl.1 hl.2 fun b => y (f₁, b)

/-- **The form of the last minors at an end of the diagonal.** -/
theorem faceForm_diagonalExponent {l : ℕ} (hl : l ∈ Set.Ioo 0 n) (hl' : n - l ∈ Set.Ioo 0 n)
    {y : F × SmallVertex n → ℤ} (hy : y ∈ squareLattice n f₁ f₂ k₁ k₂) :
    faceForm n F (diagonalExponent f₁ f₂ k₁ k₂ l) y =
      n * ((boundaryValue f₁ f₂ k₁ k₂ y).1 3 ⟨l, hl⟩ -
        (boundaryValue f₁ f₂ k₁ k₂ y).1 0 ⟨n - l, hl'⟩) := by
  obtain ⟨a1, a2, a3, a4⟩ := SLnTriangle.fin_three_add k₁
  obtain ⟨b1, b2, b3, b4⟩ := SLnTriangle.fin_three_add k₂
  have h1 := sum_cornerExponent_last (k₁ + 2) hl.1 hl.2 fun b => y (f₁, b)
  have h2 := sum_cornerExponent_last (k₂ + 1) hl.1 hl.2 fun b => y (f₂, b)
  have h3 := hy.2.2 (sideVertex k₁ l hl.1 hl.2) (sideVertex k₂ (n - l) hl'.1 hl'.2) (by
      rw [sideVertex_apply, if_neg (fin_three_ne k₁).1, if_neg (fin_three_ne k₁).2]) (by
      rw [sideVertex_apply, if_neg (fin_three_ne k₂).1, if_neg (fin_three_ne k₂).2]) (by
      rw [sideVertex_apply, sideVertex_apply, if_pos rfl, if_neg (by simp), if_pos rfl])
  simp only [a3, a4] at h1
  simp only [b1, b2] at h2
  rw [diagonalExponent, map_add, AddMonoidHom.add_apply, faceForm_singleFace_left,
    faceForm_singleFace_left, h1, h2, h3]
  show _ = (n : ℤ) * (y (f₂, sideVertex (k₂ + 2) l _ _) - y (f₁, sideVertex (k₁ + 1) (n - l) _ _))
  ring

/-- The form of an exponent of another face. -/
theorem faceForm_other {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (x : SmallVertex n → ℤ)
    (y : F × SmallVertex n → ℤ) :
    faceForm n F (singleFace f x) y = ∑ v : SmallVertex n, ∑ u : SmallVertex n,
      triangleQuiver v u * x v * (boundaryValue f₁ f₂ k₁ k₂ y).2 (f, u) := by
  rw [faceForm_singleFace_left]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  exact congrArg _ (if_neg (by simp [h₁, h₂])).symm

end FurtherTheorems.SLnNaturality
