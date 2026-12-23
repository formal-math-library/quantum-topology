/-
Massey products of dual classes on the closure and coefficients of the Johnson homomorphism.
-/
import Canon.Lemmas.HomologyCylinder.MasseyTwofold
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.Words

/-!
# Massey products of dual classes are coefficients of the Johnson homomorphism

Let `u_x` be the dual classes of a free basis of the group of the surface and `M` a homology
cylinder in level `k`.  An element `a` of the Massey product `⟨u_{x_1}, …, u_{x_{k+1}}⟩` on the
closure has with a class `h` the intersection number minus the coefficient of the word
`x_1 ⋯ x_{k+1}` in the Lie element of `τ_k(h)`.

## Main results

* `FurtherTheorems.JohnsonMassey.system_apply_eq_corner`: the corner of a system on the last term.
* `FurtherTheorems.JohnsonMassey.intersection_eq_neg_corner`: the intersection numbers of an element of
  a product.
* `FurtherTheorems.JohnsonMassey.intersection_eq_neg_repr`: the intersection numbers for dual classes.
-/

open CategoryTheory AlgebraicTopology TopManifold
open AlgebraicTopology.Massey (IsSystem level)

noncomputable section

namespace FurtherTheorems.JohnsonMassey

/-- Next to the last vanishing diagonal the inverse matrix has the opposite entries. -/
theorem inv_apply_of_mem_level {n m : ℕ} {g : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ}
    (hg : g ∈ level n m) {i j : Fin (n + 1)} (hij : (j : ℕ) = i + (m + 1)) :
    Units.val g i j = -Units.val g⁻¹ i j := by
  have h := mul_mem_diagonalGE rfl (sub_one_mem_diagonalGE hg)
    (sub_one_mem_diagonalGE ((level n m).inv_mem hg)) i j (by omega)
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  rw [sub_mul, one_mul, mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne hne] at h
  linarith

/-- **The corner of a system on the last term of the lower central series.**  For a complete system
of length `k + 1` its corner value at a loop in the term `k` is the corner entry of the Lie element
of the loop, read at strictly triangular matrices with the values of the system on a free basis next
to the diagonal. -/
theorem system_apply_eq_corner {Z : Type} [TopologicalSpace Z] {z : Z} {X : Type}
    (b : FreeGroupBasis X (FundamentalGroup Z z)) {k : ℕ}
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup Z z) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)} (hΦ : b.IsLieClassEquiv k Φ)
    {B : ℕ → ℕ → singularCochain Z ℤ 1} (hB : IsSystem (k + 1) (k + 1) B)
    {N : X → Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ} (hN : ∀ x, N x ∈ diagonalGE (k + 1) 1)
    (hBN : ∀ (i : Fin (k + 1)) (x : X) (η : Path z z),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) = b x →
        B i (i + 1) (Hurewicz.pathSimplex η) = N x i.castSucc i.succ)
    (δ : Path z z) (y : Group.lowerCentralPiece (FundamentalGroup Z z) k)
    (hy : QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      (y : FundamentalGroup Z z ⧸
        (⊤ : Subgroup (FundamentalGroup Z z)).lowerCentralSeries (k + 1))) :
    B 0 (k + 1) (Hurewicz.pathSimplex δ) =
      FreeAlgebra.lift ℤ N (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (Additive.ofMul y))) 0
        (Fin.last (k + 1)) := by
  obtain ⟨θ, hθ, hval⟩ := Massey.exists_transport hB z
  have hδ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∈
      (⊤ : Subgroup (FundamentalGroup Z z)).lowerCentralSeries k :=
    (Group.mk_mem_lowerCentralPiece_iff k _).1 (hy ▸ y.2)
  rw [← corner_lift_congr (fun x => sub_one_mem_diagonalGE (hθ (b x))) hN (fun x r => ?_)
    (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ (Additive.ofMul y)).2)]
  · have h1 := corner_eq_of_isLieClassEquiv (b := b) hθ hΦ y hy
    rw [evalMatrix] at h1
    rw [← h1, inv_apply_of_mem_level (Massey.map_lowerCentralSeries_le_level θ hθ k _ hδ)
      (by simp), hval, Massey.matrix_apply_of_lt (Fin.last_pos)]
    simp
  · obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (b x)
    replace hη : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) = b x := hη
    have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
    rw [Matrix.sub_apply, Matrix.one_apply_ne hlt.ne, sub_zero,
      inv_apply_of_mem_level (hθ (b x)) (by simp), ← hη, hval, Massey.matrix_apply_of_lt hlt,
      neg_neg]
    exact hBN r x η hη

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- The strictly triangular matrix of size `k + 2` with given entries next to the diagonal. -/
def nearDiagonal {k : ℕ} (c : Fin (k + 1) → ℤ) : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ :=
  Matrix.of fun i j => if h : (i : ℕ) + 1 = j then c ⟨i, by have := j.isLt; omega⟩ else 0

/-- The entries next to the diagonal. -/
theorem nearDiagonal_apply {k : ℕ} (c : Fin (k + 1) → ℤ) (r : Fin (k + 1)) :
    nearDiagonal c r.castSucc r.succ = c r := by
  simp [nearDiagonal]

/-- It is strictly triangular. -/
theorem nearDiagonal_mem {k : ℕ} (c : Fin (k + 1) → ℤ) :
    nearDiagonal c ∈ diagonalGE (k + 1) 1 := fun i j h => by
  simp [nearDiagonal, show ¬((i : ℕ) + 1 = j) by omega]

/-- **The intersection number with a Massey product.**  For a cylinder acting trivially on `H`, an
element of the product of `k + 1` classes has with `h` an intersection number that is a function of
the Lie element of `τ_k(h)` and of the values of the classes on a free basis. -/
theorem intersection_eq_neg_corner (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {k : ℕ} (hk : 1 ≤ k)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonPair M.piMinus M.piPlus k τ) {X : Type}
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)} (hΦ : b.IsLieClassEquiv k Φ)
    {u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)}
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} (ha : a ∈ M.masseySet u)
    (h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    ω a h = -FreeAlgebra.lift ℤ (fun x => nearDiagonal fun i => u i (S.homologyClass (b x)))
      (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ h))) 0 (Fin.last (k + 1)) := by
  obtain ⟨c, rfl⟩ := S.homologyClass_surjective h
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨d, hd, hdc⟩ := (τ (S.homologyClass
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toMul.2
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  have hτγ := hτ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [← hdc] at hτγ
  obtain ⟨B, hB, hval, hω'⟩ := M.exists_system_intersection_eq_neg_apply h1 hω hk ha γ δ hd hτγ
  refine hω'.trans (congrArg Neg.neg (system_apply_eq_corner b hΦ hB
    (fun _ => nearDiagonal_mem _) (fun i x η hη => ?_) δ _ hdc))
  rw [hval, hη, nearDiagonal_apply]

/-- **Massey products of dual classes are coefficients of the Johnson homomorphism.**  For a
cylinder acting trivially on `H`, an element `a` of the product of the dual classes of the letters
of a word has with `h` the intersection number minus the coefficient of the word in the Lie element
of `τ_k(h)`. -/
theorem intersection_eq_neg_repr (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {k : ℕ} (hk : 1 ≤ k)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonPair M.piMinus M.piPlus k τ) {X : Type} [DecidableEq X]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)} (hΦ : b.IsLieClassEquiv k Φ)
    {u : X → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)}
    (hu : ∀ x y, u x (S.homologyClass (b y)) = if y = x then 1 else 0) (I : Fin (k + 1) → X)
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    (ha : a ∈ M.masseySet fun i => u (I i))
    (h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    ω a h = -(FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ h)))
      (FreeMonoid.ofList (List.ofFn I)) := by
  rw [intersection_eq_neg_corner M h1 hω hk hτ b hΦ ha h, corner_lift_eq_repr (I := I)
    (fun _ => nearDiagonal_mem _) (fun r x => by rw [nearDiagonal_apply, hu])
    (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ (τ h)).2)]

end FurtherTheorems.JohnsonMassey

end
