import Canon.Lemmas.Homology.MatrixCancellation
import Canon.Lemmas.Homology.PartialContraction

/-!
# Cancellation for the differential of a based module, degree by degree

Let `A` be a square matrix with `A * A = 0` on a finite type `G` of generators, and let `d` be
the endomorphism `x ↦ x ᵥ* A` of `G → R`.  When the generators carry degrees and `A` raises the
degree by a fixed injective map, the homology of `d` in one degree is the module of cycles
supported in that degree modulo the images of the elements supported in the previous degree.
This file shows that cancelling two families of generators against each other along an
invertible block of `A`, which leaves the matrix `Cancellation.redMatrix`, does not change the
homology in any degree.

## Main definitions and results

* `Cancellation.matrixProj`, `Cancellation.matrixIncl`, `Cancellation.matrixHtpy`: the
  projection, the inclusion and the homotopy of the cancellation as maps between modules of
  functions on the generators, with the identities `Cancellation.matrixProj_vecMul`,
  `Cancellation.matrixIncl_vecMul`, `Cancellation.matrixProj_matrixIncl`,
  `Cancellation.matrixIncl_matrixProj`.
* `Cancellation.matrixPieceHomologyEquiv`: the equivalence of the homologies in one degree.
* `Cancellation.matchingPieceHomologyEquiv`: the same for a matching of generators with unit
  coefficients.
* `Cancellation.signPieceHomologyEquiv`: the homology in one degree of an endomorphism given by
  an integer matrix does not change when the generators are relabelled and multiplied by signs.
-/

open LinearMap Matrix

namespace Cancellation

variable {R : Type*} [Ring R]
variable {G ιU ιV ιW : Type*}

section Maps

variable [Fintype ιU] [Fintype ιV] [Fintype ιW]
variable (A : Matrix G G R) (e : ιU ⊕ ιV ⊕ ιW ≃ G) (ψ : Matrix ιV ιU R)

/-- The projection of the cancellation, on functions on the generators: the function `x` goes to
`w ↦ x w - ∑ u, (∑ v, x v * ψ v u) * A u w`. -/
def matrixProj : (G → R) →ₗ[R] (ιW → R) :=
  ((0 : (ιU → R) →ₗ[R] (ιW → R)).coprod
    ((-((A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear ∘ₗ
      ψ.vecMulLinear)).coprod LinearMap.id)) ∘ₗ (splitEquiv e).toLinearMap

/-- The inclusion of the cancellation, on functions on the generators: the function `y` on the
family `W` is extended by `u ↦ -∑ v, (∑ w, y w * A w v) * ψ v u` on the family `U` and by zero
on the family `V`. -/
def matrixIncl : (ιW → R) →ₗ[R] (G → R) :=
  (splitEquiv e).symm.toLinearMap ∘ₗ
    (-(ψ.vecMulLinear ∘ₗ
      (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear)).prod
      ((0 : (ιW → R) →ₗ[R] (ιV → R)).prod LinearMap.id)

/-- The homotopy of the cancellation, on functions on the generators: the function `x` goes to
the function `u ↦ ∑ v, x v * ψ v u` on the family `U`, extended by zero. -/
def matrixHtpy : (G → R) →ₗ[R] (G → R) :=
  (splitEquiv e).symm.toLinearMap ∘ₗ
    (((0 : (ιU → R) →ₗ[R] (ιU → R)).coprod
      (ψ.vecMulLinear.coprod (0 : (ιW → R) →ₗ[R] (ιU → R)))).prod 0) ∘ₗ
      (splitEquiv e).toLinearMap

omit [Fintype ιW] in
/-- The values of the projection of the cancellation. -/
theorem matrixProj_apply (x : G → R) (w : ιW) :
    matrixProj A e ψ x w = x (e (Sum.inr (Sum.inr w))) -
      ∑ u, (∑ v, x (e (Sum.inr (Sum.inl v))) * ψ v u) *
        A (e (Sum.inl u)) (e (Sum.inr (Sum.inr w))) := by
  simp only [matrixProj, coe_comp, LinearEquiv.coe_coe, Function.comp_apply, splitEquiv_apply,
    coprod_apply, LinearMap.zero_apply, LinearMap.neg_apply, Matrix.vecMulLinear_apply, id_coe,
    id_eq, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_add]
  rw [neg_add_eq_sub]
  rfl

omit [Fintype ιU] in
/-- The values of the inclusion of the cancellation on the family `U`. -/
theorem matrixIncl_apply_inl (y : ιW → R) (u : ιU) :
    matrixIncl A e ψ y (e (Sum.inl u)) =
      -∑ v, (∑ w, y w * A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl v)))) * ψ v u := by
  simp only [matrixIncl, coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    splitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inl, LinearMap.prod_apply]
  rfl

omit [Fintype ιU] in
/-- The inclusion of the cancellation vanishes on the family `V`. -/
theorem matrixIncl_apply_inr_inl (y : ιW → R) (v : ιV) :
    matrixIncl A e ψ y (e (Sum.inr (Sum.inl v))) = 0 := by
  simp [matrixIncl]

omit [Fintype ιU] in
/-- The inclusion of the cancellation does not change the values on the family `W`. -/
theorem matrixIncl_apply_inr_inr (y : ιW → R) (w : ιW) :
    matrixIncl A e ψ y (e (Sum.inr (Sum.inr w))) = y w := by
  simp [matrixIncl]

omit [Fintype ιU] [Fintype ιW] in
/-- The values of the homotopy of the cancellation on the family `U`. -/
theorem matrixHtpy_apply_inl (x : G → R) (u : ιU) :
    matrixHtpy e ψ x (e (Sum.inl u)) = ∑ v, x (e (Sum.inr (Sum.inl v))) * ψ v u := by
  simp [matrixHtpy, Matrix.vecMul, dotProduct]

omit [Fintype ιU] [Fintype ιW] in
/-- The homotopy of the cancellation vanishes on the families `V` and `W`. -/
theorem matrixHtpy_apply_inr (x : G → R) (t : ιV ⊕ ιW) :
    matrixHtpy e ψ x (e (Sum.inr t)) = 0 := by
  rcases t with v | w <;> simp [matrixHtpy]

variable [Fintype G] [DecidableEq ιU] [DecidableEq ιV]

/-- The projection of the cancellation commutes with the differentials. -/
theorem matrixProj_vecMul (hA : A * A = 0)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1) (x : G → R) :
    matrixProj A e ψ (x ᵥ* A) = matrixProj A e ψ x ᵥ* redMatrix A e ψ := by
  have hD := block_vecMul_comp A hA e _ (splitEquiv_vecMul e A)
  have h := congrArg (fun F => F (splitEquiv e x))
    (proj_comp_block (φ := vecMulEquiv _ ψ h₁ h₂) hD)
  have hx := splitEquiv_vecMul e A (splitEquiv e x)
  rw [LinearEquiv.symm_apply_apply] at hx
  have h3 := congrArg (fun F => F (matrixProj A e ψ x)) (redDiff_vecMul A e ψ h₁ h₂)
  show proj (vecMulEquiv _ ψ h₁ h₂)
    (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inr)).vecMulLinear (splitEquiv e (x ᵥ* A)) = _
  rw [hx]
  exact h.trans h3

/-- The inclusion of the cancellation commutes with the differentials. -/
theorem matrixIncl_vecMul (hA : A * A = 0)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1) (y : ιW → R) :
    matrixIncl A e ψ (y ᵥ* redMatrix A e ψ) = matrixIncl A e ψ y ᵥ* A := by
  have hD := block_vecMul_comp A hA e _ (splitEquiv_vecMul e A)
  have h := congrArg (fun F => F y) (block_comp_incl (φ := vecMulEquiv _ ψ h₁ h₂) hD)
  have h3 := congrArg (fun F => F y) (redDiff_vecMul A e ψ h₁ h₂)
  have hx := splitEquiv_vecMul e A (incl (vecMulEquiv _ ψ h₁ h₂)
    (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear y)
  apply (splitEquiv e).injective
  refine Eq.trans ?_ (h.symm.trans hx.symm)
  show splitEquiv e ((splitEquiv e).symm (incl (vecMulEquiv _ ψ h₁ h₂)
    (A.submatrix (e ∘ Sum.inr ∘ Sum.inr) (e ∘ Sum.inr ∘ Sum.inl)).vecMulLinear
      (y ᵥ* redMatrix A e ψ))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg _ h3.symm

omit [Fintype G] [DecidableEq ιU] [DecidableEq ιV] in
/-- The projection of the cancellation is a left inverse of the inclusion. -/
theorem matrixProj_matrixIncl (y : ιW → R) : matrixProj A e ψ (matrixIncl A e ψ y) = y := by
  funext w
  rw [matrixProj_apply, matrixIncl_apply_inr_inr]
  simp [matrixIncl_apply_inr_inl]

/-- The inclusion of the cancellation after the projection is homotopic to the identity. -/
theorem matrixIncl_matrixProj (hA : A * A = 0)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1) (x : G → R) :
    matrixIncl A e ψ (matrixProj A e ψ x) =
      x - (matrixHtpy e ψ x ᵥ* A + matrixHtpy e ψ (x ᵥ* A)) := by
  have hD := block_vecMul_comp A hA e _ (splitEquiv_vecMul e A)
  have h := congrArg (fun F => F (splitEquiv e x))
    (incl_comp_proj (φ := vecMulEquiv _ ψ h₁ h₂) hD)
  have hx := splitEquiv_vecMul e A (splitEquiv e x)
  rw [LinearEquiv.symm_apply_apply] at hx
  have hx' := splitEquiv_vecMul e A
    (htpy (W := ιW → R) (vecMulEquiv _ ψ h₁ h₂) (splitEquiv e x))
  apply (splitEquiv e).injective
  rw [map_sub, map_add]
  refine Eq.trans ?_ (h.trans ?_)
  · exact (splitEquiv e).apply_symm_apply _
  · simp only [LinearMap.sub_apply, coe_comp, Function.comp_apply, id_coe, id_eq]
    rw [sub_sub]
    refine congrArg₂ _ rfl (congrArg₂ _ hx'.symm ?_)
    refine Eq.trans ?_ ((splitEquiv e).apply_symm_apply _).symm
    exact congrArg _ hx.symm

end Maps

section Piece

variable [Fintype G] [Fintype ιU] [Fintype ιV] [Fintype ιW] [DecidableEq ιU] [DecidableEq ιV]
variable {Γ : Type*} (A : Matrix G G R) (e : ιU ⊕ ιV ⊕ ιW ≃ G) (ψ : Matrix ιV ιU R)
  (deg : G → Γ) (σ : Γ → Γ)

omit [Fintype G] [Fintype ιW] [DecidableEq ιU] [DecidableEq ιV] in
/-- The projection of the cancellation preserves the degree: if `x` is supported in degree `γ`,
so is its projection. -/
theorem deg_of_matrixProj_ne_zero (hdeg : ∀ x y, A x y ≠ 0 → deg y = σ (deg x))
    (hψ : ∀ v u, ψ v u ≠ 0 → deg (e (Sum.inr (Sum.inl v))) = σ (deg (e (Sum.inl u))))
    {γ : Γ} {x : G → R} (hx : ∀ g, x g ≠ 0 → deg g = γ) {w : ιW}
    (h : matrixProj A e ψ x w ≠ 0) : deg (e (Sum.inr (Sum.inr w))) = γ := by
  rw [matrixProj_apply] at h
  by_cases h0 : x (e (Sum.inr (Sum.inr w))) = 0
  · rw [h0, zero_sub, neg_ne_zero] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hu1 : ∑ v, x (e (Sum.inr (Sum.inl v))) * ψ v u ≠ 0 := left_ne_zero_of_mul hu
    have hu2 : A (e (Sum.inl u)) (e (Sum.inr (Sum.inr w))) ≠ 0 := right_ne_zero_of_mul hu
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu1
    rw [hdeg _ _ hu2, ← hψ v u (right_ne_zero_of_mul hv)]
    exact hx _ (left_ne_zero_of_mul hv)
  · exact hx _ h0

omit [Fintype G] [Fintype ιU] [DecidableEq ιU] [DecidableEq ιV] in
/-- The inclusion of the cancellation preserves the degree: if `y` is supported in degree `γ`,
so is its image. -/
theorem deg_of_matrixIncl_ne_zero (hσ : Function.Injective σ)
    (hdeg : ∀ x y, A x y ≠ 0 → deg y = σ (deg x))
    (hψ : ∀ v u, ψ v u ≠ 0 → deg (e (Sum.inr (Sum.inl v))) = σ (deg (e (Sum.inl u))))
    {γ : Γ} {y : ιW → R} (hy : ∀ w, y w ≠ 0 → deg (e (Sum.inr (Sum.inr w))) = γ) {g : G}
    (h : matrixIncl A e ψ y g ≠ 0) : deg g = γ := by
  obtain ⟨t, rfl⟩ := e.surjective g
  rcases t with u | v | w
  · rw [matrixIncl_apply_inl, neg_ne_zero] at h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hv)
    apply hσ
    rw [← hψ v u (right_ne_zero_of_mul hv), hdeg _ _ (right_ne_zero_of_mul hw),
      hy w (left_ne_zero_of_mul hw)]
  · exact absurd (matrixIncl_apply_inr_inl A e ψ y v) h
  · rw [matrixIncl_apply_inr_inr] at h
    exact hy w h

omit [Fintype G] [Fintype ιU] [Fintype ιW] [DecidableEq ιU] [DecidableEq ιV] in
/-- The homotopy of the cancellation lowers the degree: if `x` is supported in degree `σ γ`, its
image is supported in degree `γ`. -/
theorem deg_of_matrixHtpy_ne_zero (hσ : Function.Injective σ)
    (hψ : ∀ v u, ψ v u ≠ 0 → deg (e (Sum.inr (Sum.inl v))) = σ (deg (e (Sum.inl u))))
    {γ : Γ} {x : G → R} (hx : ∀ g, x g ≠ 0 → deg g = σ γ) {g : G}
    (h : matrixHtpy e ψ x g ≠ 0) : deg g = γ := by
  obtain ⟨t, rfl⟩ := e.surjective g
  rcases t with u | t
  · rw [matrixHtpy_apply_inl] at h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    apply hσ
    rw [← hψ v u (right_ne_zero_of_mul hv)]
    exact hx _ (left_ne_zero_of_mul hv)
  · exact absurd (matrixHtpy_apply_inr e ψ x t) h

/-- **Cancellation for a based module, degree by degree.**  Let `A` be a square matrix with
`A * A = 0` on a finite type `G` of generators, each with a degree `deg g`, such that `A` has
entries only from a generator of degree `γ` to generators of degree `σ γ`, for an injective
map `σ`.  Let the generators be divided into three families `U`, `V`, `W` by `e` so that the
block of `A` from `U` to `V` is invertible, with an inverse `ψ` that has entries only between
generators whose degrees differ by `σ`, and let `B` be the reduced matrix on `W`.  Then, for the
submodules `P'`, `P` of the functions on `G` supported in the degrees `γ'` and `γ = σ γ'`, and
the corresponding submodules `Q'`, `Q` of the functions on `W`, the cycles of `A` in `P` modulo
the images of elements of `P'` are linearly equivalent to the cycles of `B` in `Q` modulo the
images of elements of `Q'`. -/
def matrixPieceHomologyEquiv (hA : A * A = 0)
    (h₁ : A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) * ψ = 1)
    (h₂ : ψ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) = 1)
    (B : Matrix ιW ιW R) (hB : redMatrix A e ψ = B)
    (hσ : Function.Injective σ) (hdeg : ∀ x y, A x y ≠ 0 → deg y = σ (deg x))
    (hψ : ∀ v u, ψ v u ≠ 0 → deg (e (Sum.inr (Sum.inl v))) = σ (deg (e (Sum.inl u))))
    (γ' γ : Γ) (hγ : σ γ' = γ)
    (P' P : Submodule R (G → R)) (Q' Q : Submodule R (ιW → R))
    (hP' : ∀ x, x ∈ P' ↔ ∀ g, x g ≠ 0 → deg g = γ')
    (hP : ∀ x, x ∈ P ↔ ∀ g, x g ≠ 0 → deg g = γ)
    (hQ' : ∀ y, y ∈ Q' ↔ ∀ w, y w ≠ 0 → deg (e (Sum.inr (Sum.inr w))) = γ')
    (hQ : ∀ y, y ∈ Q ↔ ∀ w, y w ≠ 0 → deg (e (Sum.inr (Sum.inr w))) = γ) :
    (↥(ker A.vecMulLinear ⊓ P) ⧸
        (Submodule.map A.vecMulLinear P').comap (ker A.vecMulLinear ⊓ P).subtype) ≃ₗ[R]
      (↥(ker B.vecMulLinear ⊓ Q) ⧸
        (Submodule.map B.vecMulLinear Q').comap (ker B.vecMulLinear ⊓ Q).subtype) :=
  PartialContraction.subquotientEquivOfHomotopy A.vecMulLinear B.vecMulLinear P P' Q Q'
    (matrixProj A e ψ) (matrixIncl A e ψ) (matrixHtpy e ψ) 0
    (fun x => by
      rw [← hB]
      exact matrixProj_vecMul A e ψ hA h₁ h₂ x)
    (fun y => by
      rw [← hB]
      exact matrixIncl_vecMul A e ψ hA h₁ h₂ y)
    (fun x hx => (hQ _).2 fun _ h =>
      deg_of_matrixProj_ne_zero A e ψ deg σ hdeg hψ ((hP x).1 hx) h)
    (fun x hx => (hQ' _).2 fun _ h =>
      deg_of_matrixProj_ne_zero A e ψ deg σ hdeg hψ ((hP' x).1 hx) h)
    (fun y hy => (hP _).2 fun _ h =>
      deg_of_matrixIncl_ne_zero A e ψ deg σ hσ hdeg hψ ((hQ y).1 hy) h)
    (fun y hy => (hP' _).2 fun _ h =>
      deg_of_matrixIncl_ne_zero A e ψ deg σ hσ hdeg hψ ((hQ' y).1 hy) h)
    (fun x hx => (hP' _).2 fun _ h =>
      deg_of_matrixHtpy_ne_zero e ψ deg σ hσ hψ (hγ ▸ (hP x).1 hx) h)
    (fun y _ => by simp)
    (fun x => matrixIncl_matrixProj A e ψ hA h₁ h₂ x)
    (fun y => by
      rw [matrixProj_matrixIncl]
      simp)

/-- **Cancellation along a matching, degree by degree.**  Let `A` be a square matrix with
`A * A = 0` on a finite type `G` of generators, each with a degree `deg g`, such that `A` has
entries only from a generator of degree `γ` to generators of degree `σ γ`, for an injective
map `σ`.  Let the generators be divided by `e` into two families indexed by the same type `K`
and a third family `W`, so that the coefficient in `d (e (inl k))` of the generator
`e (inr (inl k'))` is a unit `ε k` when `k' = k` and vanishes otherwise, the degrees of
`e (inl k)` and `e (inr (inl k))` differing by `σ`.  Let `B` be the matrix on `W` with entries
`A w w' - ∑ k, A w (e (inr (inl k))) * (ε k)⁻¹ * A (e (inl k)) w'`.  Then, for the submodules
`P'`, `P` of the functions on `G` supported in the degrees `γ'` and `γ = σ γ'`, and the
corresponding submodules `Q'`, `Q` of the functions on `W`, the cycles of `A` in `P` modulo the
images of elements of `P'` are linearly equivalent to the cycles of `B` in `Q` modulo the images
of elements of `Q'`. -/
def matchingPieceHomologyEquiv {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix G G R)
    (hA : A * A = 0) (e : K ⊕ K ⊕ ιW ≃ G) (ε : K → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)
    (B : Matrix ιW ιW R)
    (hB : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (deg : G → Γ) (σ : Γ → Γ) (hσ : Function.Injective σ)
    (hdeg : ∀ x y, A x y ≠ 0 → deg y = σ (deg x))
    (hUV : ∀ k, deg (e (Sum.inr (Sum.inl k))) = σ (deg (e (Sum.inl k))))
    (γ' γ : Γ) (hγ : σ γ' = γ)
    (P' P : Submodule R (G → R)) (Q' Q : Submodule R (ιW → R))
    (hP' : ∀ x, x ∈ P' ↔ ∀ g, x g ≠ 0 → deg g = γ')
    (hP : ∀ x, x ∈ P ↔ ∀ g, x g ≠ 0 → deg g = γ)
    (hQ' : ∀ y, y ∈ Q' ↔ ∀ w, y w ≠ 0 → deg (e (Sum.inr (Sum.inr w))) = γ')
    (hQ : ∀ y, y ∈ Q ↔ ∀ w, y w ≠ 0 → deg (e (Sum.inr (Sum.inr w))) = γ) :
    (↥(ker A.vecMulLinear ⊓ P) ⧸
        (Submodule.map A.vecMulLinear P').comap (ker A.vecMulLinear ⊓ P).subtype) ≃ₗ[R]
      (↥(ker B.vecMulLinear ⊓ Q) ⧸
        (Submodule.map B.vecMulLinear Q').comap (ker B.vecMulLinear ⊓ Q).subtype) :=
  matrixPieceHomologyEquiv A e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) deg σ hA
    (matching_mul_diagonal A e ε hε) (matching_diagonal_mul A e ε hε) B
    (redMatrix_diagonal A e ε B hB) hσ hdeg
    (fun v u h => by
      by_cases hvu : v = u
      · rw [hvu]
        exact hUV u
      · exact absurd (Matrix.diagonal_apply_ne _ hvu) h)
    γ' γ hγ P' P Q' Q hP' hP hQ' hQ

end Piece

section Sign

variable {G' : Type*}

/-- The unit of a ring given by an integer whose square is one. -/
def signUnit (R : Type*) [Ring R] (a : ℤ) (ha : a * a = 1) : Rˣ where
  val := (a : R)
  inv := (a : R)
  val_inv := by rw [← Int.cast_mul, ha, Int.cast_one]
  inv_val := by rw [← Int.cast_mul, ha, Int.cast_one]

@[simp] theorem signUnit_val (a : ℤ) (ha : a * a = 1) : ((signUnit R a ha : Rˣ) : R) = (a : R) :=
  rfl

variable [Fintype G] [Fintype G']

/-- A change of generators by a bijection `β` and signs `ε` carries an endomorphism with integer
matrix `A` to an endomorphism with integer matrix `B` as soon as
`A (β x) (β y) = ε x * ε y * B x y` for all generators `x`, `y`. -/
theorem scaleEquiv_sign (A : G → G → ℤ) (B : G' → G' → ℤ)
    (d : (G → R) →ₗ[R] (G → R)) (d' : (G' → R) →ₗ[R] (G' → R))
    (hd : ∀ f y, d f y = ∑ x, f x * (A x y : R)) (hd' : ∀ f y, d' f y = ∑ x, f x * (B x y : R))
    (β : G' ≃ G) (ε : G' → ℤ) (hε : ∀ x, ε x * ε x = 1)
    (h : ∀ x y, A (β x) (β y) = ε x * ε y * B x y) (f : G → R) :
    scaleEquiv β (fun x => signUnit R (ε x) (hε x)) (d f) =
      d' (scaleEquiv β (fun x => signUnit R (ε x) (hε x)) f) := by
  funext y
  rw [scaleEquiv_apply, hd, hd', ← Equiv.sum_comp β, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ((ε x * ε y * B x y : ℤ) : R) * (ε y : R) = (ε x : R) * (B x y : R) := by
    rw [← Int.cast_mul, ← Int.cast_mul]
    congr 1
    calc ε x * ε y * B x y * ε y = ε x * B x y * (ε y * ε y) := by ring
      _ = ε x * B x y := by rw [hε, mul_one]
  rw [scaleEquiv_apply, signUnit_val, signUnit_val, h, mul_assoc, h1, mul_assoc]

/-- **Change of signs of the generators, degree by degree.**  Let `d` and `d'` be endomorphisms
with integer matrices `A` and `B` that a bijection `β` of the generators and signs `ε` carry to
each other.  For the submodules `P'`, `P` of the functions on `G` supported on the generators
satisfying `p'` and `p`, and the corresponding submodules `Q'`, `Q` of the functions on `G'`, the cycles of `d` in `P` modulo the images of elements of `P'` are linearly equivalent
to the cycles of `d'` in `Q` modulo the images of elements of `Q'`. -/
def signPieceHomologyEquiv (A : G → G → ℤ) (B : G' → G' → ℤ)
    (d : (G → R) →ₗ[R] (G → R)) (d' : (G' → R) →ₗ[R] (G' → R))
    (hd : ∀ f y, d f y = ∑ x, f x * (A x y : R)) (hd' : ∀ f y, d' f y = ∑ x, f x * (B x y : R))
    (β : G' ≃ G) (ε : G' → ℤ) (hε : ∀ x, ε x * ε x = 1)
    (h : ∀ x y, A (β x) (β y) = ε x * ε y * B x y)
    (p' p : G → Prop) (P' P : Submodule R (G → R)) (Q' Q : Submodule R (G' → R))
    (hP' : ∀ x, x ∈ P' ↔ ∀ g, x g ≠ 0 → p' g)
    (hP : ∀ x, x ∈ P ↔ ∀ g, x g ≠ 0 → p g)
    (hQ' : ∀ y, y ∈ Q' ↔ ∀ g, y g ≠ 0 → p' (β g))
    (hQ : ∀ y, y ∈ Q ↔ ∀ g, y g ≠ 0 → p (β g)) :
    (↥(ker d ⊓ P) ⧸ (Submodule.map d P').comap (ker d ⊓ P).subtype) ≃ₗ[R]
      (↥(ker d' ⊓ Q) ⧸ (Submodule.map d' Q').comap (ker d' ⊓ Q).subtype) :=
  PartialContraction.subquotientEquiv d d' P P' Q Q'
    (scaleEquiv β fun x => signUnit R (ε x) (hε x)).toLinearMap
    (scaleEquiv β fun x => signUnit R (ε x) (hε x)).symm.toLinearMap
    (scaleEquiv_sign A B d d' hd hd' β ε hε h)
    (fun y => by
      apply (scaleEquiv β fun x => signUnit R (ε x) (hε x)).injective
      have := scaleEquiv_sign A B d d' hd hd' β ε hε h
        ((scaleEquiv β fun x => signUnit R (ε x) (hε x)).symm y)
      simp only [LinearEquiv.apply_symm_apply] at this
      simp [this])
    (fun x hx => (hQ _).2 fun g hg => (hP x).1 hx _ (left_ne_zero_of_mul hg))
    (fun x hx => (hQ' _).2 fun g hg => (hP' x).1 hx _ (left_ne_zero_of_mul hg))
    (fun y hy => (hP _).2 fun g hg => by
      have := (hQ y).1 hy _ (left_ne_zero_of_mul hg)
      rwa [Equiv.apply_symm_apply] at this)
    (fun y hy => (hP' _).2 fun g hg => by
      have := (hQ' y).1 hy _ (left_ne_zero_of_mul hg)
      rwa [Equiv.apply_symm_apply] at this)
    (fun x _ _ => by simp)
    (fun y _ _ => by simp)

end Sign

end Cancellation
