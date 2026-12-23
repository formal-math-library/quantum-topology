/-
The graded dimension pairing as the graded dimension of a tensor product.
-/
import Canon.Lemmas.KLR.K0.Pairing

/-!
# The graded dimension pairing and tensor products

The graded dimension pairing on the Grothendieck ring of the Khovanov–Lauda–Rouquier algebras is
given by dimensions of spaces of matrices. They are the dimensions of the homogeneous parts of
`M^ψ ⊗_{R(ν)} M'`, for all finitely generated graded projective modules `M` and `M'`.

* `KLRAlgebra.FlipTensor`, `KLRAlgebra.flipPiece`: the tensor product `M^ψ ⊗_A M'` of two left
  modules over an algebra `A` with an antiinvolution `ψ`, and its homogeneous parts.
* `KLRAlgebra.K0.isPairing_iff`, `KLRAlgebra.K0.isGdimPairing_iff`: **the pairing.**
-/

universe u v

open scoped TensorProduct DirectSum

noncomputable section

namespace KLRAlgebra

section Tensor

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (ψ : A →ₗ[k] A)
  (M M' : Type*) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']

/-- The tensor product `M^ψ ⊗_A M'` of two left modules, where `M^ψ` is `M` as a right module
through the antiinvolution `ψ`. -/
abbrev FlipTensor : Type _ := (M ⊗[k] M') ⧸ Submodule.span k
  {t | ∃ (r : A) (m : M) (m' : M'), t = (ψ r • m) ⊗ₜ[k] m' - m ⊗ₜ[k] (r • m')}

variable {M M'}

/-- The part of degree `N` of the tensor product of two graded modules. -/
def flipPiece (deg : ℤ → AddSubgroup M) (deg' : ℤ → AddSubgroup M') (N : ℤ) :
    Submodule k (FlipTensor ψ M M') := Submodule.span k
  {t | ∃ a b, a + b = N ∧ ∃ m ∈ deg a, ∃ m' ∈ deg' b, t = Submodule.Quotient.mk (m ⊗ₜ[k] m')}

variable {ψ} (hmul : ∀ x y, ψ (x * y) = ψ y * ψ x) (hψ : ∀ x, ψ (ψ x) = x)
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : Matrix ι ι A} {p' : Matrix ι' ι' A}
  (e : M ≃ₗ[A] IdemModule.carrier p) (e' : M' ≃ₗ[A] IdemModule.carrier p')

/-- A tensor of two row vectors as a matrix. -/
def flipMatrix : FlipTensor ψ M M' →ₗ[k] Matrix ι ι' A :=
  Submodule.liftQ _ (TensorProduct.lift (LinearMap.mk₂ k
    (fun m m' => Matrix.of fun i j => ψ ((e m).1 i) * (e' m').1 j)
    (fun m n m' => by ext; simp [add_mul])
    (fun c m m' => by ext; simp [show e (c • m) = c • e m from e.toLinearMap.map_smul_of_tower c m])
    (fun m n m' => by ext; simp [mul_add])
    (fun c m m' => by
      ext; simp [show e' (c • m') = c • e' m' from e'.toLinearMap.map_smul_of_tower c m']))) (by
      rw [Submodule.span_le]
      rintro _ ⟨r, m, m', rfl⟩
      ext
      simp [hmul, hψ, mul_assoc])

/-- The entries of the matrix of a tensor. -/
theorem flipMatrix_mk (m : M) (m' : M') (i : ι) (j : ι') :
    flipMatrix hmul hψ e e' (Submodule.Quotient.mk (m ⊗ₜ[k] m')) i j =
      ψ ((e m).1 i) * (e' m').1 j := rfl

variable (hp : p * p = p) (hp' : p' * p' = p')

/-- The row vector fixed by an idempotent matrix. -/
def fixedRow : (ι → A) →ₗ[A] IdemModule.carrier p :=
  p.vecMulLinear.codRestrict _ fun v => by
    rw [IdemModule.mem_carrier, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, hp]

/-- A matrix as a combination of tensors. -/
def ofMatrix : Matrix ι ι' A →ₗ[k] FlipTensor ψ M M' :=
  ∑ i, Submodule.mkQ _ ∘ₗ TensorProduct.mk k M M' (e.symm (fixedRow hp (p i))) ∘ₗ
    (e'.symm.toLinearMap ∘ₗ fixedRow hp').restrictScalars k ∘ₗ LinearMap.proj i

omit [Algebra k A] in
/-- A row vector that is fixed already. -/
theorem fixedRow_coe (v : IdemModule.carrier p) : fixedRow hp v.1 = v := Subtype.ext v.2

omit [IsScalarTower k A M] in
/-- The combination of tensors of a matrix. -/
theorem ofMatrix_apply (u : Matrix ι ι' A) : ofMatrix (ψ := ψ) (k := k) e e' hp hp' u =
    ∑ i, Submodule.Quotient.mk
      (e.symm (fixedRow hp (p i)) ⊗ₜ[k] e'.symm (fixedRow hp' (u i))) := by
  rw [ofMatrix, LinearMap.sum_apply]
  rfl

/-- A tensor is the combination of tensors of its matrix. -/
theorem ofMatrix_flipMatrix (x : FlipTensor ψ M M') :
    ofMatrix e e' hp hp' (flipMatrix hmul hψ e e' x) = x := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [Submodule.Quotient.mk_add, map_add, map_add, hx, hy]
  | tmul m m' =>
    have key (r : A) (m : M) (m' : M') : (Submodule.Quotient.mk (m ⊗ₜ[k] (r • m')) :
        FlipTensor ψ M M') = Submodule.Quotient.mk ((ψ r • m) ⊗ₜ[k] m') :=
      ((Submodule.Quotient.eq _).2 (Submodule.subset_span (by exact ⟨r, m, m', rfl⟩))).symm
    have h (i : ι) : fixedRow hp' (flipMatrix hmul hψ e e' (Submodule.Quotient.mk (m ⊗ₜ[k] m')) i) =
        ψ ((e m).1 i) • e' m' := by
      rw [← fixedRow_coe hp' (e' m'), ← map_smul]
      rfl
    have hm : ∑ i, (e m).1 i • e.symm (fixedRow hp (p i)) = m := by
      simp only [← map_smul, ← map_sum]
      rw [← Matrix.vecMul_eq_sum, (e m).2, fixedRow_coe, e.symm_apply_apply]
    simp only [ofMatrix_apply, h, map_smul, LinearEquiv.symm_apply_apply, key, hψ]
    exact (map_sum (Submodule.mkQ _) _ _).symm.trans
      (congrArg _ ((TensorProduct.sum_tmul ..).symm.trans (congrArg (· ⊗ₜ m') hm)))

/-- The matrix of the combination of tensors of a matrix. -/
theorem flipMatrix_ofMatrix (u : Matrix ι ι' A) :
    flipMatrix hmul hψ e e' (ofMatrix e e' hp hp' u) =
      (Matrix.of fun i j => ψ (p j i)) * u * p' := by
  ext a b
  rw [ofMatrix_apply, map_sum, Matrix.sum_apply]
  simp only [flipMatrix_mk, LinearEquiv.apply_symm_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => congrArg₂ (ψ · * ·) ?_ ?_
  · exact congrFun ((Matrix.mul_apply_eq_vecMul p p c).symm.trans (congrFun hp c)) a
  · exact congrFun (Matrix.mul_apply_eq_vecMul u p' c).symm b

end Tensor

section Piece

variable {I : Type u} {k : Type v} [Field k] {c : I → I → ℤ} (hc : ∀ i j, c i j = c j i)
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)] {ν : Multiset I}
  {M M' : GradedModuleCatB (grading c Q ν)} [Module k M] [IsScalarTower k (KLRAlgebra Q ν) M]
  [Module k M'] [IsScalarTower k (KLRAlgebra Q ν) M']
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {P : IdemModule.Datum (grading c Q ν) ι}
  {P' : IdemModule.Datum (grading c Q ν) ι'}

include hc in
/-- The homogeneous parts of the tensor product of the modules that two idempotent matrices cut out
are spaces of matrices. -/
theorem nonempty_flipPiece_equiv (e : M ≅ P.module) (e' : M' ≅ P'.module) (N : ℤ) :
    Nonempty (flipPiece (psi Q ν) M.deg M'.deg N ≃ₗ[k]
      pairSpace c Q ν P.shift P.matrix P'.shift P'.matrix N) := by
  let E : M ≃ₗ[KLRAlgebra Q ν] IdemModule.carrier P.matrix := GradedModuleCatB.linearEquivOfIso e
  let E' : M' ≃ₗ[KLRAlgebra Q ν] IdemModule.carrier P'.matrix :=
    GradedModuleCatB.linearEquivOfIso e'
  have hE (n : ℤ) (m : M) : m ∈ M.deg n ↔ ∀ i, (E m).1 i ∈ grading c Q ν (n - P.shift i) :=
    GradedModuleCatB.linearEquivOfIso_mem_deg e n m
  have hE' (n : ℤ) (m : M') : m ∈ M'.deg n ↔ ∀ i, (E' m).1 i ∈ grading c Q ν (n - P'.shift i) :=
    GradedModuleCatB.linearEquivOfIso_mem_deg e' n m
  let F := flipMatrix (k := k) (psi_mul Q) (psi_psi Q) E E'
  have hF (x) : ofMatrix E E' P.idem P'.idem (F x) = x :=
    ofMatrix_flipMatrix (psi_mul Q) (psi_psi Q) E E' P.idem P'.idem x
  have hF' (u) : F (ofMatrix E E' P.idem P'.idem u) = _ :=
    flipMatrix_ofMatrix (psi_mul Q) (psi_psi Q) E E' P.idem P'.idem u
  have h₁ : ∀ x ∈ flipPiece (psi Q ν) M.deg M'.deg N,
      F x ∈ pairSpace c Q ν P.shift P.matrix P'.shift P'.matrix N := by
    refine fun x hx => ⟨(hF' (F x)).symm.trans (congrArg F (hF x)), ?_⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl, m, hm, m', hm', rfl⟩ := hx
      intro i j
      rw [show a + b - P.shift i - P'.shift j = a - P.shift i + (b - P'.shift j) by ring]
      exact SetLike.mul_mem_graded (psi_mem_grading Q c hc ((hE a m).1 hm i)) ((hE' b m').1 hm' j)
    | zero => exact fun i j => by rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => exact fun i j => by rw [map_add]; exact add_mem (hx i j) (hy i j)
    | smul r x _ hx => exact fun i j => by rw [map_smul]; exact Submodule.smul_mem _ r (hx i j)
  have h₂ : ∀ u ∈ pairSpace c Q ν P.shift P.matrix P'.shift P'.matrix N,
      ofMatrix E E' P.idem P'.idem u ∈ flipPiece (psi Q ν) M.deg M'.deg N := by
    intro u hu
    rw [ofMatrix_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨P.shift i, N - P.shift i, by ring,
      _, (hE _ _).2 fun j => ?_, _, (hE' _ _).2 fun j => ?_, rfl⟩
    · rw [E.apply_symm_apply]
      exact (congrArg (· ∈ _) (congrFun (congrFun P.idem i) j)).mpr (P.homog i j)
    · rw [E'.apply_symm_apply]
      exact (congrArg (· ∈ _) (congrFun (congrFun (mul_eq_self c Q P'.idem hu) i) j)).mpr (hu.2 i j)
  exact ⟨.ofBijective (F.restrict h₁) ⟨fun x y h => Subtype.ext <| (hF x).symm.trans <|
    (congrArg _ (congrArg Subtype.val h)).trans (hF y), fun u =>
      ⟨⟨_, h₂ u.1 u.2⟩, Subtype.ext ((hF' u.1).trans u.2.1)⟩⟩⟩

/-- The vector space of a module. -/
abbrev scalarModule (M : GradedModuleCatB (grading c Q ν)) : Module k M :=
  Module.compHom M (algebraMap k (KLRAlgebra Q ν))

attribute [local instance] scalarModule

/-- The algebra acts on it by linear maps. -/
theorem isScalarTower_scalarModule (M : GradedModuleCatB (grading c Q ν)) :
    IsScalarTower k (KLRAlgebra Q ν) M :=
  ⟨fun a r m => by rw [Algebra.smul_def, mul_smul]; rfl⟩

attribute [local instance] isScalarTower_scalarModule

include hc in
/-- **The graded dimension pairing** takes the classes of two finitely generated graded projective
modules to the graded dimension of `M^ψ ⊗_{R(ν)} M'`. -/
theorem K0.isPairing_iff {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ} :
    K0.IsPairing c Q ν B ↔ ∀ (M M' : GradedModuleCatB (grading c Q ν))
      (hM : GradedModuleCatB.isFGProjective _ M) (hM' : GradedModuleCatB.isFGProjective _ M')
      (N : ℤ), Module.Finite k (flipPiece (psi Q ν) M.deg M'.deg N) ∧
        (B (KTheory.GradedK0.of M hM) (KTheory.GradedK0.of M' hM')).coeff N =
          Module.finrank k (flipPiece (psi Q ν) M.deg M'.deg N) := by
  constructor
  · intro hB M M' hM hM' N
    obtain ⟨n, P, ⟨e⟩⟩ := IdemModule.Datum.exists_iso_module ⟨M, hM⟩
    obtain ⟨n', P', ⟨e'⟩⟩ := IdemModule.Datum.exists_iso_module ⟨M', hM'⟩
    obtain ⟨E⟩ := nonempty_flipPiece_equiv hc e e' N
    obtain ⟨h₁, h₂⟩ := hB _ _ _ _ P.idem P.homog _ _ P'.idem P'.homog N
    have hP : (KTheory.GradedK0.of M hM : K₀ c Q ν) = KTheory.GradedK0.ofIdem P :=
      KTheory.GradedK0.of_iso (P := ⟨M, hM⟩) (Q := P.obj) e
    have hP' : (KTheory.GradedK0.of M' hM' : K₀ c Q ν) = KTheory.GradedK0.ofIdem P' :=
      KTheory.GradedK0.of_iso (P := ⟨M', hM'⟩) (Q := P'.obj) e'
    exact ⟨.equiv E.symm, by rw [hP, hP', E.finrank_eq]; exact h₂⟩
  · intro hB ι ι' _ _ d p hp hd d' p' hp' hd' N
    let P : IdemModule.Datum (grading c Q ν) ι := ⟨d, p, hp, hd⟩
    let P' : IdemModule.Datum (grading c Q ν) ι' := ⟨d', p', hp', hd'⟩
    obtain ⟨E⟩ := nonempty_flipPiece_equiv (P := P) (P' := P') hc (.refl _) (.refl _) N
    obtain ⟨h₁, h₂⟩ := hB P.module P'.module P.isFGProjective_module P'.isFGProjective_module N
    exact ⟨.equiv E, h₂.trans (congrArg _ E.finrank_eq)⟩

include hc in
/-- **The pairing on `K₀(R)`** is the map that is linear over `ℤ[q, q⁻¹]` in both variables, for
which the summands `K₀(R(ν))` are orthogonal, and that takes the classes of two finitely generated
graded projective modules over `R(ν)` to the graded dimension of `M^ψ ⊗_{R(ν)} M'`. -/
theorem K0.isGdimPairing_iff [DecidableEq I]
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ} :
    K0.IsGdimPairing c Q B ↔
      (∀ x y : ⨁ ν, K₀ c Q ν,
        B ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) y = HahnSeries.single 1 1 * B x y ∧
        B x ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • y) = HahnSeries.single 1 1 * B x y) ∧
      (∀ (ν ν' : Multiset I) (x : K₀ c Q ν) (y : K₀ c Q ν'), ν ≠ ν' →
        B (DirectSum.of (K₀ c Q) ν x) (DirectSum.of (K₀ c Q) ν' y) = 0) ∧
      ∀ (ν : Multiset I) (M M' : GradedModuleCatB (grading c Q ν))
        (hM : GradedModuleCatB.isFGProjective _ M) (hM' : GradedModuleCatB.isFGProjective _ M')
        (N : ℤ), Module.Finite k (flipPiece (psi Q ν) M.deg M'.deg N) ∧
          (B (DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of M hM))
            (DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of M' hM'))).coeff N =
              Module.finrank k (flipPiece (psi Q ν) M.deg M'.deg N) :=
  and_congr_right' <| and_congr_right' <| forall_congr' fun _ => K0.isPairing_iff hc

end Piece

end KLRAlgebra
