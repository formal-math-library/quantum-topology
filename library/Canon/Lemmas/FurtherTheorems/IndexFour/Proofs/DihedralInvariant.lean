import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.DihedralTower
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.TowerInvariant
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.TracialFactor

/-!
# The standard invariant of the subfactor of two outer involutions

The subfactor `P ^ σ` of the crossed product `P ⋊ τ` has the standard invariant that the outer
period and the obstruction of `τ σ` decide.

## Main results

* `FurtherTheorems.IndexFour.IsDihedralPair.isJonesTower`: the tower of the subfactor.
* `FurtherTheorems.IndexFour.IsDihedralPair.haveIsomorphicStandardInvariants`
-/

noncomputable section

universe u v

open scoped TensorProduct
open VonNeumannAlgebra (jonesIndex)

namespace FurtherTheorems.IndexFour

open TensorTower Subfactor Subfactor.JonesAmplification Crossed

section Product

variable {A D : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring D] [StarRing D]
  [Algebra ℂ D] {σ τ : A ≃⋆ₐ[ℂ] A} {w : A}

/-- The matrices in the first level. -/
theorem IsInvolutionPair.matrixHom_mem_iff (h : IsInvolutionPair σ τ w)
    {b : Matrix (Fin 2) (Fin 2) A} :
    matrixHom (τ * σ) b ∈ fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 1 ↔
      b 1 0 = τ (b 0 1) ∧ b 1 1 = τ (b 0 0) := by
  constructor
  · intro hb
    have h1 := matrixHom_injective
      ((h.exchange_matrixHom b).symm.trans (h.mem_fixedLevel_iff.1 hb).2)
    exact ⟨(congrFun (congrFun h1 1) 0).symm, (congrFun (congrFun h1 1) 1).symm⟩
  · rintro ⟨h1, h2⟩
    have h3 : b = !![b 0 0, b 0 1; τ (b 0 1), τ (b 0 0)] := by
      rw [← h1, ← h2]
      exact Matrix.eta_fin_two b
    rw [h3]
    exact h.matrixHom_mem_fixedLevel _ _

/-- The matrices over `A` that give elements of the first level. -/
def IsInvolutionPair.firstLevel (h : IsInvolutionPair σ τ w) :
    StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) A) :=
  (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 1).comap (matrixHom (τ * σ))

variable {ι : A →⋆ₐ[ℂ] D} {s : D}

/-- The homomorphism of the matrices in the first level to the crossed product. -/
def IsInvolutionPair.productHom (h : IsInvolutionPair σ τ w) (H : IsInvolutionProduct ι τ s)
    (hs : star s = s) : h.firstLevel →⋆ₐ[ℂ] D where
  toFun b := ι (b.1 0 0) + ι (b.1 0 1) * s
  map_one' := by
    show ι ((1 : Matrix (Fin 2) (Fin 2) A) 0 0) + ι ((1 : Matrix (Fin 2) (Fin 2) A) 0 1) * s = 1
    rw [Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one, map_one, map_zero, zero_mul, add_zero]
  map_zero' := by
    show ι 0 + ι 0 * s = 0
    rw [map_zero, zero_mul, add_zero]
  map_add' b c := by
    show ι (b.1 0 0 + c.1 0 0) + ι (b.1 0 1 + c.1 0 1) * s = _
    rw [map_add, map_add, add_mul, add_add_add_comm]
  map_mul' b c := by
    have hc := h.matrixHom_mem_iff.1 c.2
    show ι ((b.1 * c.1) 0 0) + ι ((b.1 * c.1) 0 1) * s = _
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hc.1, hc.2]
    have h1 : ι (b.1 0 1) * s * ι (c.1 0 0) = ι (b.1 0 1 * τ (c.1 0 0)) * s := by
      rw [mul_assoc, H.mul_apply, ← mul_assoc, map_mul]
    have h2 : ι (b.1 0 1) * s * (ι (c.1 0 1) * s) = ι (b.1 0 1 * τ (c.1 0 1)) := by
      rw [← mul_assoc, mul_assoc (ι _) s, H.mul_apply, ← mul_assoc, mul_assoc _ s s, H.mul_self,
        mul_one, map_mul]
    rw [add_mul, mul_add, mul_add, h1, h2, ← mul_assoc, ← map_mul, ← map_mul, map_add, map_add,
      add_mul]
    abel
  commutes' r := by
    show ι ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) A) r) 0 0) +
      ι ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) A) r) 0 1) * s = _
    rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_pos rfl,
      if_neg zero_ne_one, map_zero, zero_mul, add_zero, AlgHomClass.commutes]
  map_star' b := by
    have hb := h.matrixHom_mem_iff.1 b.2
    show ι (star (b.1 0 0)) + ι (star (b.1 1 0)) * s = star (ι (b.1 0 0) + ι (b.1 0 1) * s)
    rw [star_add, star_mul, hs, ← map_star, ← map_star, H.mul_apply, hb.1, ← map_star]

/-- The homomorphism is bijective. -/
theorem IsInvolutionPair.productHom_bijective (h : IsInvolutionPair σ τ w)
    (H : IsInvolutionProduct ι τ s) (hs : star s = s) :
    Function.Bijective (h.productHom H hs) := by
  constructor
  · intro b c hbc
    obtain ⟨h0, h1⟩ := H.ext hbc
    have hb := h.matrixHom_mem_iff.1 b.2
    have hc := h.matrixHom_mem_iff.1 c.2
    refine Subtype.ext ?_
    rw [Matrix.eta_fin_two b.1, Matrix.eta_fin_two c.1, hb.1, hb.2, hc.1, hc.2, h0, h1]
  · intro z
    obtain ⟨a, b, rfl⟩ := H.exists_add z
    exact ⟨⟨!![a, b; τ b, τ a], h.matrixHom_mem_fixedLevel a b⟩, rfl⟩

/-- The matrices in the first level are the elements of the first level. -/
theorem IsInvolutionPair.codRestrict_bijective (h : IsInvolutionPair σ τ w) :
    Function.Bijective (((matrixHom (τ * σ)).comp h.firstLevel.subtype).codRestrict
      (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 1) fun b => b.2) := by
  constructor
  · exact fun b c hbc => Subtype.ext (matrixHom_injective (congrArg Subtype.val hbc))
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := exists_matrixHom_eq (h.mem_fixedLevel_iff.1 hy).1
    exact ⟨⟨b, hy⟩, rfl⟩

/-- The crossed product is the first level of the tower. -/
def IsInvolutionPair.firstLevelEquiv (h : IsInvolutionPair σ τ w) (H : IsInvolutionProduct ι τ s)
    (hs : star s = s) :
    D ≃⋆ₐ[ℂ] fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 1 :=
  (StarAlgEquiv.ofBijective _ (h.productHom_bijective H hs)).symm.trans
    (StarAlgEquiv.ofBijective _ h.codRestrict_bijective)

/-- The value of the identification. -/
theorem IsInvolutionPair.coe_firstLevelEquiv (h : IsInvolutionPair σ τ w)
    (H : IsInvolutionProduct ι τ s) (hs : star s = s) (a b : A) :
    (h.firstLevelEquiv H hs (ι a + ι b * s) : TensorTower 2 ⊗[ℂ] Crossed (τ * σ)) =
      matrixHom (τ * σ) !![a, b; τ b, τ a] := by
  have h1 : (StarAlgEquiv.ofBijective _ (h.productHom_bijective H hs)).symm (ι a + ι b * s) =
      ⟨!![a, b; τ b, τ a], h.matrixHom_mem_fixedLevel a b⟩ :=
    (StarAlgEquiv.symm_apply_eq _).2 rfl
  unfold firstLevelEquiv
  rw [StarAlgEquiv.trans_apply, h1]
  rfl

/-- The zeroth level is the fixed algebra of `σ`. -/
theorem IsInvolutionPair.firstLevelEquiv_mem_iff (h : IsInvolutionPair σ τ w)
    (H : IsInvolutionProduct ι τ s) (hs : star s = s) (x : D) :
    (h.firstLevelEquiv H hs x : TensorTower 2 ⊗[ℂ] Crossed (τ * σ)) ∈
        fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action 0 ↔
      ∃ a, σ a = a ∧ ι a = x := by
  obtain ⟨a, b, rfl⟩ := H.exists_add x
  rw [h.coe_firstLevelEquiv, h.mem_fixedLevel_iff, matrixHom_mem_zero_iff,
    and_iff_left (h.mem_fixedLevel_iff.1 (h.matrixHom_mem_fixedLevel a b)).2]
  constructor
  · rintro ⟨c, hc⟩
    have h1 : a = c := congrFun (congrFun hc 0) 0
    have h2 : b = 0 := congrFun (congrFun hc 0) 1
    have h3 : τ a = τ (σ c) := congrFun (congrFun hc 1) 1
    refine ⟨a, ?_, by rw [h2, map_zero, zero_mul, add_zero]⟩
    rw [h1] at h3 ⊢
    exact (EquivLike.injective τ h3).symm
  · rintro ⟨c, hc, h1⟩
    obtain ⟨h2, h3⟩ := H.ext (a := c) (b := 0) (a' := a) (b' := b) (by
      rw [map_zero, zero_mul, add_zero, h1])
    refine ⟨a, ?_⟩
    have h4 : (τ * σ) a = τ a := by
      show τ (σ a) = τ a
      rw [← h2, hc]
    rw [h4, ← h3]
    ext p q
    fin_cases p <;> fin_cases q <;> simp

end Product

section Tower

variable {H A : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {σ τ : A ≃⋆ₐ[ℂ] A} {w : A} {φ : A →ₗ[ℂ] ℂ}

/-- **The tower of the subfactor of two outer involutions.** -/
theorem IsDihedralPair.isJonesTower (hp : IsDihedralPair σ τ N M) (h : IsInvolutionPair σ τ w)
    (hφ : IsTracialFactor φ) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hidx : jonesIndex N M ≠ ⊤) :
    IsJonesTower N M (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) h.action)
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed (τ * σ)))
      (ampTr TensorTower.tr (extendTrace (τ * σ) φ)) := by
  obtain ⟨ι, s, hH, hs, hι⟩ := hp
  exact isJonesTower_of_starAlgEquiv hN hM hNM hidx (h.isAlgebraicJonesTower hφ)
    (h.firstLevelEquiv hH hs) fun x => (h.firstLevelEquiv_mem_iff hH hs x).trans (hι x).symm

/-- The standard invariant of the subfactor of two outer involutions is decided by the outer period
and the obstruction of their product: the statement for the algebras alone. -/
theorem IsDihedralPair.haveIsomorphicStandardInvariants_of_isTracialFactor {K A' : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {N' M' : VonNeumannAlgebra K}
    [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A'] {σ' τ' : A' ≃⋆ₐ[ℂ] A'} {m : ℕ} {u : A}
    {u' w' : A'} {γ : ℂ} {φ' : A' →ₗ[ℂ] ℂ} (h : IsDihedralTwist σ τ m u w γ)
    (h' : IsDihedralTwist σ' τ' m u' w' γ) (hp : IsDihedralPair σ τ N M)
    (hp' : IsDihedralPair σ' τ' N' M') (hE : IsExtremal N M) (hE' : IsExtremal N' M')
    (hφ : IsTracialFactor φ) (hφ' : IsTracialFactor φ') :
    HaveIsomorphicStandardInvariants N M N' M' := by
  have := hφ.nontrivial
  have := hφ'.nontrivial
  obtain ⟨v, h, hv⟩ := h.exists_sigma_mul_eq_one hφ.hasTrivialCentre
  obtain ⟨v', h', hv'⟩ := h'.exists_sigma_mul_eq_one hφ'.hasTrivialCentre
  exact haveIsomorphicStandardInvariants_of_lattice
    (hp.isJonesTower h.toIsInvolutionPair hφ hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1)
    (hp'.isJonesTower h'.toIsInvolutionPair hφ' hE'.1 hE'.2.1 hE'.2.2.1 hE'.2.2.2.1)
    (lattice_isomorphic_dihedral h hv h' hv' hφ hφ' _ _)

end Tower

/-- **The subfactors of two pairs of outer involutions, with products of the same outer period and
the same obstruction, have isomorphic standard invariants.** -/
theorem IsDihedralPair.haveIsomorphicStandardInvariants {H L : Type u} {K J : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {N M : VonNeumannAlgebra H} {N' M' : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
    {P' : VonNeumannAlgebra J} {σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra}
    {σ' τ' : P'.toStarSubalgebra ≃⋆ₐ[ℂ] P'.toStarSubalgebra} {m : ℕ} {u w : P.toStarSubalgebra}
    {u' w' : P'.toStarSubalgebra} {γ : ℂ} (h : IsDihedralTwist σ τ m u w γ)
    (h' : IsDihedralTwist σ' τ' m u' w' γ) (hp : IsDihedralPair σ τ N M)
    (hp' : IsDihedralPair σ' τ' N' M') (hP : P.IsIIOneFactor) (hP' : P'.IsIIOneFactor)
    (hE : IsExtremal N M) (hE' : IsExtremal N' M') :
    HaveIsomorphicStandardInvariants N M N' M' := by
  obtain ⟨φ, hφ⟩ := exists_isTracialFactor hP
  obtain ⟨φ', hφ'⟩ := exists_isTracialFactor hP'
  exact hp.haveIsomorphicStandardInvariants_of_isTracialFactor h h' hp' hE hE' hφ hφ'

end FurtherTheorems.IndexFour
