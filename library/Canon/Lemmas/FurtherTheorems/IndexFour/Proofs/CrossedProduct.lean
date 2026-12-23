import Canon.Lemmas.FurtherTheorems.IndexFour.Implementation
import Canon.Lemmas.FurtherTheorems.IndexFour.PairIndex
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Entries

/-!
# The crossed product by an involution in the matrices

Let `σ` and `τ` be involutions of a von Neumann algebra `P` that unitary operators implement. The
matrices `!![a, b; τ b, τ a]` over `P` are the crossed product by `τ`, a von Neumann algebra of
index two in all `2 × 2` matrices. The matrices `a ⊕ τ a` with `σ a = a` are the subfactor of `σ`
and `τ`.

## Main results

* `FurtherTheorems.IndexFour.exists_crossedProduct`, `FurtherTheorems.IndexFour.exists_fixedAlgebra`: the
  two von Neumann algebras.
* `FurtherTheorems.IndexFour.jonesIndex_crossedProduct`: the index of the crossed product.
* `FurtherTheorems.IndexFour.isDihedralPair_of_entry`: the subfactor.
-/

open MatrixAmplification

namespace FurtherTheorems.IndexFour

/-- The operators of a von Neumann algebra that commute with a unitary operator form a von Neumann
algebra. -/
theorem exists_mem_iff_commute {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : VonNeumannAlgebra K) {U : K →L[ℂ] K} (hU : star U * U = 1)
    (hU' : U * star U = 1) : ∃ N : VonNeumannAlgebra K, ∀ x, x ∈ N ↔ x ∈ M ∧ U * x = x * U := by
  refine ⟨.ofCommutant (insert U (M.commutant : Set (K →L[ℂ] K))), fun x => ?_⟩
  rw [VonNeumannAlgebra.mem_ofCommutant]
  constructor
  · refine fun h => ⟨?_, (h U (Set.mem_insert ..)).1⟩
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    exact fun g hg => (h g (Set.mem_insert_of_mem _ hg)).1
  · rintro ⟨hx, h⟩ g (rfl | hg)
    · refine ⟨h, ?_⟩
      rw [← mul_one (star g * x), ← hU', mul_assoc, ← mul_assoc x, ← h, ← mul_assoc, ← mul_assoc,
        hU, one_mul]
    · exact ⟨(VonNeumannAlgebra.mem_commutant_iff.1 hg x hx).symm,
        (VonNeumannAlgebra.mem_commutant_iff.1 (star_mem hg) x hx).symm⟩

section Ring

variable {R : Type*} [Ring R] {t : R}

/-- The exchange of two copies, composed with an involution, is unitary. -/
theorem star_mul_self_antidiagonal [StarRing R] (h : star t = t) (h' : t * t = 1) :
    star !![0, t; t, 0] * !![0, t; t, 0] = 1 ∧ !![0, t; t, 0] * star !![0, t; t, 0] = 1 := by
  have e : star !![0, t; t, 0] = !![0, t; t, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, h]
  rw [e, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp [h']

/-- The matrices that commute with this unitary. -/
theorem antidiagonal_mul_eq_iff (h : t * t = 1) (X : Matrix (Fin 2) (Fin 2) R) :
    !![0, t; t, 0] * X = X * !![0, t; t, 0] ↔ X 1 0 = t * X 0 1 * t ∧ X 1 1 = t * X 0 0 * t := by
  have e : ∀ a b : R, t * a = b * t ↔ b = t * a * t := fun a b =>
    ⟨fun e => by rw [e, mul_assoc, h, mul_one], fun e => by rw [e, mul_assoc _ t, h, mul_one]⟩
  have e' : ∀ a b : R, a = t * b * t → b = t * a * t := fun a b e => by
    rw [e, mul_assoc, mul_assoc _ t, h, mul_one, ← mul_assoc, h, one_mul]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul,
    zero_add, mul_zero, add_zero, e]
  exact ⟨fun H => ⟨H.2.2, H.2.1⟩, fun H => ⟨⟨e' _ _ H.1, e' _ _ H.2⟩, H.2, H.1⟩⟩

/-- A diagonal matrix of unitaries is unitary. -/
theorem star_mul_self_diagonal [StarRing R] {d : Fin 2 → R} (h : ∀ i, star (d i) * d i = 1)
    (h' : ∀ i, d i * star (d i) = 1) : star (Matrix.diagonal d) * Matrix.diagonal d = 1 ∧
      Matrix.diagonal d * star (Matrix.diagonal d) = 1 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact ⟨congrArg _ (funext h), congrArg _ (funext h')⟩

end Ring

/-- An algebra that is embedded as the matrices `!![a, b; τ b, τ a]` is the crossed product by the
involution `τ`. -/
theorem exists_isInvolutionProduct_of_range {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] {τ : A ≃⋆ₐ[ℂ] A} (hτ : ∀ x, τ (τ x) = x)
    {J : B →⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A} (hJ : Function.Injective J)
    (hJ' : ∀ X, X ∈ Set.range J ↔ ∃ a b, X = !![a, b; τ b, τ a]) :
    ∃ (ι : A →⋆ₐ[ℂ] B) (s : B), IsInvolutionProduct ι τ s ∧ star s = s ∧
      ∀ a, J (ι a) = !![a, 0; 0, τ a] := by
  choose g hg using fun a => (hJ' !![a, 0; 0, τ a]).2 ⟨a, 0, by rw [map_zero]⟩
  obtain ⟨s, hs⟩ := (hJ' !![0, 1; 1, 0]).2 ⟨0, 1, by rw [map_zero, map_one]⟩
  let ι : A →⋆ₐ[ℂ] B :=
    { toFun := g
      map_one' := hJ (by rw [hg, map_one, map_one, Matrix.one_fin_two])
      map_mul' := fun a b => hJ (by rw [map_mul, hg, hg, hg, Matrix.mul_fin_two]; simp)
      map_zero' := hJ (by
        rw [hg, map_zero, map_zero]
        ext i j
        fin_cases i <;> fin_cases j <;> rfl)
      map_add' := fun a b => hJ (by rw [map_add, hg, hg, hg]; simp)
      commutes' := fun c => hJ (by
        rw [hg, AlgHomClass.commutes J c, AlgEquivClass.commutes τ c,
          Matrix.algebraMap_eq_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      map_star' := fun a => hJ (by
        rw [map_star, hg, hg]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, map_star]) }
  have hι : ∀ a, J (ι a) = !![a, 0; 0, τ a] := hg
  refine ⟨ι, s, ⟨hJ ?_, fun x => hJ ?_, fun z => ?_, fun a b h => ?_⟩, hJ ?_, hι⟩
  · rw [map_mul, hs, map_one, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  · rw [map_mul, map_mul, hs, hι, hι, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [hτ]
  · obtain ⟨a, b, h⟩ := (hJ' (J z)).1 ⟨z, rfl⟩
    refine ⟨a, b, hJ ?_⟩
    rw [map_add, map_mul, hs, hι, hι, h, Matrix.mul_fin_two]
    simp
  · have h' := congrArg J h
    rw [map_add, map_mul, hs, hι, hι, map_zero, Matrix.mul_fin_two] at h'
    exact ⟨by simpa using congrFun (congrFun h' 0) 0, by simpa using congrFun (congrFun h' 0) 1⟩
  · rw [map_star, hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- The exchange of the two indices, composed with an involution `τ`, is an involution of the
matrices that changes the sign of an involution. Its fixed points are the matrices
`!![a, b; τ b, τ a]`. -/
theorem exists_exchange {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B]
    [Algebra ℂ B] {τ : A ≃⋆ₐ[ℂ] A} (hτ : ∀ x, τ (τ x) = x)
    (Ψ : B ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A) :
    ∃ (α : B →ₐ[ℂ] B) (z : B), (∀ x, α (α x) = x) ∧ z * z = 1 ∧ α z = -z ∧
      ∀ x, α x = x ↔ ∃ a b, Ψ x = !![a, b; τ b, τ a] := by
  let α : B →ₐ[ℂ] B := (Ψ.symm.toAlgEquiv : _ →ₐ[ℂ] _).comp
    (((Matrix.reindexAlgEquiv ℂ A (Equiv.swap (0 : Fin 2) 1)).toAlgHom.comp
      (τ.toAlgEquiv : A →ₐ[ℂ] A).mapMatrix).comp (Ψ.toAlgEquiv : _ →ₐ[ℂ] _))
  have hα : ∀ x, Ψ (α x) = !![τ (Ψ x 1 1), τ (Ψ x 1 0); τ (Ψ x 0 1), τ (Ψ x 0 0)] := fun x => by
    refine (Ψ.apply_symm_apply _).trans (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨α, Ψ.symm !![1, 0; 0, -1], fun x => Ψ.injective ?_, ?_, Ψ.injective ?_, fun x => ?_⟩
  · change Ψ _ = Ψ _
    rw [hα, hα]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hτ]
  · rw [← map_mul, ← map_one Ψ.symm, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  · change Ψ _ = Ψ _
    rw [hα, map_neg, Ψ.apply_symm_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [← Ψ.injective.eq_iff]
    change Ψ _ = Ψ _ ↔ _
    rw [hα]
    constructor
    · intro h
      have h₁ : τ (Ψ x 0 1) = Ψ x 1 0 := congrFun (congrFun h 1) 0
      have h₂ : τ (Ψ x 0 0) = Ψ x 1 1 := congrFun (congrFun h 1) 1
      exact ⟨Ψ x 0 0, Ψ x 0 1, by rw [h₁, h₂, ← Matrix.eta_fin_two]⟩
    · rintro ⟨a, b, h⟩
      simp [h, hτ]

section Entries

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {v : Fin 2 → H →L[ℂ] K}

/-- The operators of a von Neumann algebra that commute with a unitary `2 × 2` matrix of operators
form a von Neumann algebra. -/
theorem exists_mem_iff_entry (hv : IsIsometryFamily v) (M : VonNeumannAlgebra K)
    {X : Matrix (Fin 2) (Fin 2) (H →L[ℂ] H)} (hX : star X * X = 1) (hX' : X * star X = 1) :
    ∃ N : VonNeumannAlgebra K, ∀ x, x ∈ N ↔ x ∈ M ∧
      X * Matrix.of (fun i j => entry v i j x) = Matrix.of (fun i j => entry v i j x) * X := by
  obtain ⟨U, hU⟩ := exists_entry_eq hv X
  have h₁ : star U * U = 1 := ext_entry hv fun i j => by
    have h := congrFun (congrFun hX i) j
    rw [entry_mul hv, entry_one hv, ← Matrix.one_apply, ← h, Matrix.mul_apply]
    simp_rw [entry_star, hU]
    rfl
  have h₂ : U * star U = 1 := ext_entry hv fun i j => by
    have h := congrFun (congrFun hX' i) j
    rw [entry_mul hv, entry_one hv, ← Matrix.one_apply, ← h, Matrix.mul_apply]
    simp_rw [entry_star, hU]
    rfl
  obtain ⟨N, hN⟩ := exists_mem_iff_commute M h₁ h₂
  refine ⟨N, fun x => (hN x).trans (and_congr_right fun _ => ⟨fun h => Matrix.ext fun i j => ?_,
    fun h => ext_entry hv fun i j => ?_⟩)⟩
  · have h' := congrArg (entry v i j) h
    rw [entry_mul hv, entry_mul hv] at h'
    simp_rw [hU] at h'
    exact h'
  · rw [entry_mul hv, entry_mul hv]
    simp_rw [hU]
    exact congrFun (congrFun h i) j

variable {P : VonNeumannAlgebra H} {σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra}
  {S T : H →L[ℂ] H}

/-- The matrices `!![a, b; τ b, τ a]` over a von Neumann algebra form a von Neumann algebra. -/
theorem exists_crossedProduct (hv : IsIsometryFamily v) (hτ : IsImplementedBy τ T)
    (hT : T * T = 1) : ∃ M : VonNeumannAlgebra K, ∀ x, x ∈ M ↔ ∃ a b : P.toStarSubalgebra,
      entry v 0 0 x = a ∧ entry v 0 1 x = b ∧ entry v 1 0 x = τ b ∧ entry v 1 1 x = τ a := by
  have hT' : star T = T := by rw [← mul_one (star T), ← hT, ← mul_assoc, hτ.star_mul_self, one_mul]
  have hτ' : ∀ a, (τ a : H →L[ℂ] H) = T * a * T := fun a => by rw [hτ.coe_apply, hT']
  have hX := star_mul_self_antidiagonal hT' hT
  obtain ⟨M, hM⟩ := exists_mem_iff_entry hv (matrices v P) hX.1 hX.2
  refine ⟨M, fun x => ?_⟩
  rw [hM, mem_matrices_iff hv, antidiagonal_mul_eq_iff hT]
  simp only [Matrix.of_apply, hτ']
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨⟨_, h 0 0⟩, ⟨_, h 0 1⟩, rfl, rfl, h₁, h₂⟩
  · rintro ⟨a, b, h₁, h₂, h₃, h₄⟩
    refine ⟨?_, by rw [h₂, h₃], by rw [h₁, h₄]⟩
    simp only [Fin.forall_fin_two, h₁, h₂, h₃, h₄, ← hτ']
    exact ⟨⟨a.2, b.2⟩, (τ b).2, (τ a).2⟩

/-- The matrices `a ⊕ τ a` with `σ a = a` form a von Neumann algebra. -/
theorem exists_fixedAlgebra (hv : IsIsometryFamily v) (hσ : IsImplementedBy σ S)
    {M : VonNeumannAlgebra K} (hM : ∀ x, x ∈ M ↔ ∃ a b : P.toStarSubalgebra,
      entry v 0 0 x = a ∧ entry v 0 1 x = b ∧ entry v 1 0 x = τ b ∧ entry v 1 1 x = τ a) :
    ∃ N : VonNeumannAlgebra K, ∀ x, x ∈ N ↔ ∃ a : P.toStarSubalgebra, σ a = a ∧
      entry v 0 0 x = a ∧ entry v 0 1 x = 0 ∧ entry v 1 0 x = 0 ∧ entry v 1 1 x = τ a := by
  have h₁ := star_mul_self_diagonal (R := H →L[ℂ] H) (d := ![1, -1]) (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two])
  have h₂ := star_mul_self_diagonal (R := H →L[ℂ] H) (d := ![S, 1])
    (by simp [Fin.forall_fin_two, hσ.star_mul_self])
    (by simp [Fin.forall_fin_two, hσ.mul_star_self])
  obtain ⟨N₁, hN₁⟩ := exists_mem_iff_entry hv M h₁.1 h₁.2
  obtain ⟨N, hN⟩ := exists_mem_iff_entry hv N₁ h₂.1 h₂.2
  refine ⟨N, fun x => ?_⟩
  rw [hN, hN₁, hM, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, neg_mul, mul_neg]
  have hσ' : ∀ a, σ a = a ↔ S * (a : H →L[ℂ] H) = a * S := fun a => by
    rw [← Subtype.coe_inj, hσ.coe_apply]
    exact ⟨fun h => by rw [← h, mul_assoc _ (star S), hσ.star_mul_self, mul_one, h],
      fun h => by rw [h, mul_assoc, hσ.mul_star_self, mul_one]⟩
  constructor
  · rintro ⟨⟨⟨a, b, h₁, h₂, h₃, h₄⟩, ⟨-, h⟩, -⟩, ⟨h', -⟩, -⟩
    obtain rfl : b = 0 := by
      rw [h₂, ← add_eq_zero_iff_eq_neg, ← two_smul ℂ (b : H →L[ℂ] H), smul_eq_zero] at h
      exact Subtype.ext (h.resolve_left two_ne_zero)
    exact ⟨a, (hσ' a).2 (h₁ ▸ h'), h₁, h₂, by rw [h₃, map_zero]; rfl, h₄⟩
  · rintro ⟨a, ha, h₁, h₂, h₃, h₄⟩
    rw [h₁, h₂, h₃, h₄]
    refine ⟨⟨⟨a, 0, rfl, rfl, by rw [map_zero]; rfl, rfl⟩, ?_⟩, ⟨(hσ' a).1 ha, ?_⟩, ?_⟩ <;> simp

/-- The crossed product is contained in the matrices. -/
theorem le_matrices (hv : IsIsometryFamily v) {M : VonNeumannAlgebra K}
    (hM : ∀ x, x ∈ M ↔ ∃ a b : P.toStarSubalgebra,
      entry v 0 0 x = a ∧ entry v 0 1 x = b ∧ entry v 1 0 x = τ b ∧ entry v 1 1 x = τ a) :
    M ≤ matrices v P := fun x hx => by
  obtain ⟨a, b, h₁, h₂, h₃, h₄⟩ := (hM x).1 hx
  rw [mem_matrices_iff hv]
  simp only [Fin.forall_fin_two, h₁, h₂, h₃, h₄]
  exact ⟨⟨a.2, b.2⟩, (τ b).2, (τ a).2⟩

/-- The crossed product has index two in the matrices. -/
theorem jonesIndex_crossedProduct (hv : IsIsometryFamily v) (hP : P.IsIIOneFactor)
    (hτ : ∀ x, τ (τ x) = x) {M : VonNeumannAlgebra K} (hM : ∀ x, x ∈ M ↔
      ∃ a b : P.toStarSubalgebra,
        entry v 0 0 x = a ∧ entry v 0 1 x = b ∧ entry v 1 0 x = τ b ∧ entry v 1 1 x = τ a) :
    VonNeumannAlgebra.jonesIndex M (matrices v P) = 2 := by
  obtain ⟨Ψ, hΨ⟩ := exists_matrices_starAlgEquiv hv P
  obtain ⟨α, z, hα, hz, hαz, hαM⟩ := exists_exchange hτ Ψ
  obtain ⟨φ, hφ⟩ := (isIIOneFactor_matrices hv hP).2.2
  refine jonesIndex_eq_two (le_matrices hv hM) ⟨φ, hφ.of_le (le_matrices hv hM)⟩ hα (fun x => ?_)
    hz hαz
  rw [hM, hαM]
  refine exists₂_congr fun a b => ?_
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, and_assoc, ← Subtype.coe_inj, hΨ]
  rfl

/-- The two algebras are the subfactor of `σ` and `τ`. -/
theorem isDihedralPair_of_entry (hv : IsIsometryFamily v) (hτ : ∀ x, τ (τ x) = x)
    {N M : VonNeumannAlgebra K} (hM : ∀ x, x ∈ M ↔ ∃ a b : P.toStarSubalgebra,
      entry v 0 0 x = a ∧ entry v 0 1 x = b ∧ entry v 1 0 x = τ b ∧ entry v 1 1 x = τ a)
    (hN : ∀ x, x ∈ N ↔ ∃ a : P.toStarSubalgebra, σ a = a ∧
      entry v 0 0 x = a ∧ entry v 0 1 x = 0 ∧ entry v 1 0 x = 0 ∧ entry v 1 1 x = τ a) :
    IsDihedralPair σ τ N M := by
  obtain ⟨Ψ, hΨ⟩ := exists_matrices_starAlgEquiv hv P
  let J : M.toStarSubalgebra →⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) P.toStarSubalgebra :=
    Ψ.toStarAlgHom.comp (StarSubalgebra.inclusion (le_matrices hv hM))
  have hJ : ∀ x i j, (J x i j : H →L[ℂ] H) = entry v i j x := fun x i j => hΨ _ i j
  have hJ' : ∀ x X, J x = X ↔ ∀ i j, entry v i j (x : K →L[ℂ] K) = X i j := fun x X =>
    ⟨fun h i j => by rw [← hJ, h], fun h => Matrix.ext fun i j => Subtype.ext (by rw [hJ, h])⟩
  have hinj : Function.Injective J := fun x y h =>
    Subtype.ext (ext_entry hv fun i j => by rw [← hJ, ← hJ, h])
  obtain ⟨ι, s, hs, hss, hι⟩ := exists_isInvolutionProduct_of_range hτ hinj fun X => by
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, b, h₁, h₂, h₃, h₄⟩ := (hM x).1 x.2
      refine ⟨a, b, (hJ' _ _).2 ?_⟩
      simp only [Fin.forall_fin_two]
      exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    · rintro ⟨a, b, rfl⟩
      have h := fun i j => (hΨ (Ψ.symm !![a, b; τ b, τ a]) i j).symm
      rw [Ψ.apply_symm_apply] at h
      exact ⟨⟨Ψ.symm !![a, b; τ b, τ a], (hM _).2 ⟨a, b, h 0 0, h 0 1, h 1 0, h 1 1⟩⟩,
        (hJ' _ _).2 h⟩
  refine ⟨ι, s, hs, hss, fun x => ?_⟩
  rw [hN]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [← hinj.eq_iff, hι, eq_comm (b := J x), hJ']
  simp only [Fin.forall_fin_two, and_assoc]
  rfl

end Entries

end FurtherTheorems.IndexFour
