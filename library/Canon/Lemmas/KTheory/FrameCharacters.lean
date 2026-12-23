/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.FHT.ProductAlgebra
import Canon.Lemmas.KTheory.MovedFrameCharacters
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.UnitClass
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Characters of twisted classes at fixed frames

For fibres of finite dimension a twisted class has a character at each element of the group and each
frame that the element fixes, the trace of the element on the image of an idempotent.

## Main definitions

* `KTheory.CompactOperatorBundle.characterAt`: the character.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.characterAt_eq`: the character of an exterior
  product is the product of those of the factors.
* `KTheory.CompactOperatorBundle.characterAt_k0Map`: pull-back keeps characters.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace KTheory

variable {G R B : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
  [Ring B] [Algebra ℂ B] {α : G →* (R →ₐ[ℂ] R)} {g : G}

/-- Scalar matrices stay scalar under a map of algebras. -/
theorem map_algebraMap_map (E : R →ₐ[ℂ] B) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    (M.map (algebraMap ℂ R)).map E = M.map (algebraMap ℂ B) :=
  Matrix.ext fun i j => E.commutes (M i j)

/-- The character at `g` of a class, for a map `E` of the algebra that `g` keeps and a trace. -/
def characterOf (E : R →ₐ[ℂ] B) (hE : ∀ r, E (α g r) = E r) (t : B →ₗ[ℂ] ℂ)
    (ht : ∀ a b, t (a * b) = t (b * a)) : equivariantK0 α →+ ℂ :=
  equivariantK0.lift
    (fun P => t (Matrix.trace ((P.rep g).map (algebraMap ℂ B) * P.matrix.map E)))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, -⟩
      have h := congrArg (fun M => M.map E) (hu g)
      have hα : (u.map (α g)).map E = u.map E := Matrix.ext fun i j => hE (u i j)
      simp only [Matrix.map_mul, map_algebraMap_map, hα] at h
      rw [← hvu, ← huv, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
        map_trace_mul_comm t ht, Matrix.mul_assoc])
    (fun P Q => by
      rw [← map_add, ← trace_reindex_fromBlocks _ 0 0]
      refine congrArg (fun M => t (Matrix.trace M)) ?_
      change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (P.rep g) 0 0 (Q.rep g))).map _ *
        (reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.matrix 0 0 Q.matrix)).map _ = _
      simp only [reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add])

/-- The character of the class of an idempotent. -/
@[simp]
theorem characterOf_of (E : R →ₐ[ℂ] B) (hE : ∀ r, E (α g r) = E r) (t : B →ₗ[ℂ] ℂ)
    (ht : ∀ a b, t (a * b) = t (b * a)) (P : EquivariantIdempotent α) :
    characterOf E hE t ht (equivariantK0.of P) =
      t (Matrix.trace ((P.rep g).map (algebraMap ℂ B) * P.matrix.map E)) :=
  equivariantK0.lift_of _ _ _ P

variable {S D B₁ B₂ : Type*} [Semiring S] [Algebra ℂ S] [Semiring D] [Algebra ℂ D] [Ring B₁]
  [Algebra ℂ B₁] [Ring B₂] [Algebra ℂ B₂] {β : G →* (S →ₐ[ℂ] S)} {δ : G →* (D →ₐ[ℂ] D)}

/-- The character of a product is the product of the characters, if the trace is. -/
theorem characterOf_cross (i : CommutingMaps α β δ) {E : D →ₐ[ℂ] B} {E₁ : R →ₐ[ℂ] B₁}
    {E₂ : S →ₐ[ℂ] B₂} {L₁ : B₁ →ₐ[ℂ] B} {L₂ : B₂ →ₐ[ℂ] B} (h₁ : ∀ r, E (i.left r) = L₁ (E₁ r))
    (h₂ : ∀ r, E (i.right r) = L₂ (E₂ r)) (hE : ∀ r, E (δ g r) = E r)
    (hE₁ : ∀ r, E₁ (α g r) = E₁ r) (hE₂ : ∀ r, E₂ (β g r) = E₂ r) {t : B →ₗ[ℂ] ℂ}
    {t₁ : B₁ →ₗ[ℂ] ℂ} {t₂ : B₂ →ₗ[ℂ] ℂ} (ht : ∀ a b, t (a * b) = t (b * a))
    (ht₁ : ∀ a b, t₁ (a * b) = t₁ (b * a)) (ht₂ : ∀ a b, t₂ (a * b) = t₂ (b * a))
    (h : ∀ a b, t (L₁ a * L₂ b) = t₁ a * t₂ b) (x : equivariantK0 α) (y : equivariantK0 β) :
    characterOf E hE t ht (equivariantK0.cross i x y) =
      characterOf E₁ hE₁ t₁ ht₁ x * characterOf E₂ hE₂ t₂ ht₂ y := by
  have key : (AddMonoidHom.compHom (characterOf E hE t ht)).comp (equivariantK0.cross i) =
      (AddMonoidHom.mul.compl₂ (characterOf E₂ hE₂ t₂ ht₂)).comp (characterOf E₁ hE₁ t₁ ht₁) :=
    equivariantK0.hom_ext fun P => equivariantK0.hom_ext fun Q => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, equivariantK0.cross_of,
        AddMonoidHom.compl₂_apply, AddMonoidHom.mul_apply, characterOf_of]
      have e₁ : (P.rep g ⊗ₖ Q.rep g).map (algebraMap ℂ B) =
          (P.rep g).map (algebraMap ℂ B) ⊗ₖ (Q.rep g).map (algebraMap ℂ B) :=
        Matrix.ext fun i j => map_mul (algebraMap ℂ B) _ _
      have e₂ : (P.matrix.map i.left ⊗ₖ Q.matrix.map i.right).map E =
          (P.matrix.map E₁).map L₁ ⊗ₖ (Q.matrix.map E₂).map L₂ :=
        Matrix.ext fun a b => (map_mul E _ _).trans
          (congrArg₂ (· * ·) (h₁ (P.matrix a.1 b.1)) (h₂ (Q.matrix a.2 b.2)))
      have e₃ := kronecker_mul_of_commute ((P.rep g).map (algebraMap ℂ B))
        ((Q.rep g).map (algebraMap ℂ B)) ((P.matrix.map E₁).map L₁) ((Q.matrix.map E₂).map L₂)
        fun i j k l => Algebra.commute_algebraMap_right (R := ℂ) (A := B) _ _
      have e : (reindex finProdFinEquiv finProdFinEquiv (P.rep g ⊗ₖ Q.rep g)).map
            (algebraMap ℂ B) * (i.kron P.matrix Q.matrix).map E =
          reindex finProdFinEquiv finProdFinEquiv
            (((P.rep g).map (algebraMap ℂ B₁) * P.matrix.map E₁).map L₁ ⊗ₖ
              ((Q.rep g).map (algebraMap ℂ B₂) * Q.matrix.map E₂).map L₂) := by
        rw [Matrix.map_mul, Matrix.map_mul, map_algebraMap_map, map_algebraMap_map, ← e₃, ← e₁,
          ← e₂]
        exact submatrix_mul_equiv ((P.rep g ⊗ₖ Q.rep g).map (algebraMap ℂ B))
          ((P.matrix.map i.left ⊗ₖ Q.matrix.map i.right).map E) _ _ _
      refine (congrArg (fun M : Matrix (Fin (P.rank * Q.rank)) (Fin (P.rank * Q.rank)) B =>
        t (Matrix.trace M)) e).trans ?_
      simp only [Matrix.trace, map_sum, Finset.sum_mul_sum, diag_apply, reindex_apply,
        submatrix_apply, kroneckerMap_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [h]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

namespace CompactOperatorBundle

section frame

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

variable {τ} in
/-- The **character** at `g` of a twisted class with fibres of finite dimension, at a frame that
`g` fixes: the trace of `g` on the image of an idempotent.  With fibres of infinite dimension it is
zero, as `operatorTrace` is. -/
def characterAt {g : G} {p : P} (hp : g • p = p) : equivariantK0 τ.action →+ ℂ :=
  characterOf (g := g) (evalAt τ p) (fun r => by
    have h : g⁻¹ • p = p := inv_smul_eq_iff.2 hp.symm
    simp [evalAt, action, CompactOperatorBundle.translate, Unitization.lift_apply, h,
      Unitization.algebraMap_eq_inl])
    (operatorTrace H) operatorTrace_mul_comm

end frame

section product

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X} (μ : Pairing τ₁ τ₂ τ f)

/-- The trace of `A ⊗ B` is the product of the traces. -/
theorem operatorTrace_tensor [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] (A : H₁ →L[ℂ] H₁)
    (B : H₂ →L[ℂ] H₂) :
    operatorTrace H (μ.left A * μ.right B) = operatorTrace H₁ A * operatorTrace H₂ B := by
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  have ho : Orthonormal ℂ fun i : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂) =>
      μ.tensor (b₁ i.1) (b₂ i.2) := orthonormal_iff_ite.2 fun i j => by
    rw [μ.inner_tensor, orthonormal_iff_ite.1 b₁.orthonormal, orthonormal_iff_ite.1 b₂.orthonormal]
    obtain ⟨a, a'⟩ := i
    obtain ⟨c, c'⟩ := j
    by_cases h : a = c <;> by_cases h' : a' = c' <;> simp [h, h']
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin (Module.finrank ℂ H₁) ×
      Fin (Module.finrank ℂ H₂) => μ.tensor (b₁ i.1) (b₂ i.2)) := by
    rw [← μ.dense_tensor]
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i :
      Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂) => μ.tensor (b₁ i.1) (b₂ i.2))
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.closed_of_finiteDimensional _)
    rintro _ ⟨q, rfl⟩
    change μ.tensor q.1 q.2 ∈ _
    rw [← b₁.sum_repr q.1, ← b₂.sum_repr q.2]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ <| Submodule.subset_span ⟨(j, i), rfl⟩
  simp only [operatorTrace, LinearMap.comp_apply]
  rw [LinearMap.trace_eq_sum_inner _ (OrthonormalBasis.mk ho hs), LinearMap.trace_eq_sum_inner _ b₁,
    LinearMap.trace_eq_sum_inner _ b₂, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [μ.right_tensor, μ.left_tensor, μ.inner_tensor]

/-- The value at a pair of frames in the algebra of products. -/
def pairEval (p : P₁) (q : P₂) : μ.productAlgebra →ₐ[ℂ] (H →L[ℂ] H) :=
  (Pi.evalAlgHom ℂ (fun _ : P₂ => H →L[ℂ] H) q).comp
    ((Pi.evalAlgHom ℂ (fun _ : P₁ => P₂ → H →L[ℂ] H) p).comp
      (((AlgHom.snd ℂ _ _).comp (AlgHom.snd ℂ _ _)).comp μ.productAlgebra.val))

/-- Sections of the target have their values at the product of the frames. -/
theorem pairEval_targetMap (p : P₁) (q : P₂) :
    (pairEval μ p q).comp μ.targetMap = evalAt τ (μ.frame p q) :=
  Unitization.algHom_ext'' fun s => by
    simp [pairEval, Pairing.targetMap, Pairing.ofTarget, evalAt]

/-- Sections `a` of the first factor have the values `a ⊗ 1`. -/
theorem pairEval_left (p : P₁) (q : P₂) :
    (pairEval μ p q).comp μ.commutingMaps.left = μ.left.comp (evalAt τ₁ p) :=
  Unitization.algHom_ext'' fun s => by
    simp [pairEval, Pairing.commutingMaps, Pairing.ofLeft, evalAt]

/-- Sections `b` of the second factor have the values `1 ⊗ b`. -/
theorem pairEval_right (p : P₁) (q : P₂) :
    (pairEval μ p q).comp μ.commutingMaps.right = μ.right.comp (evalAt τ₂ q) :=
  Unitization.algHom_ext'' fun s => by
    simp [pairEval, Pairing.commutingMaps, Pairing.ofRight, evalAt]

/-- An element of the group that fixes both frames keeps the values. -/
theorem pairEval_action {g : G} {p : P₁} {q : P₂} (hp : g • p = p) (hq : g • q = q)
    (r : μ.productAlgebra) : pairEval μ p q (μ.productAction g r) = pairEval μ p q r := by
  change r.1.2.2 (g⁻¹ • p) (g⁻¹ • q) = r.1.2.2 p q
  rw [inv_smul_eq_iff.2 hp.symm, inv_smul_eq_iff.2 hq.symm]

/-- **Characters multiply**: the character of an exterior product at a product of frames is the
product of the characters of the factors. -/
theorem Pairing.IsProduct.characterAt_eq [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : μ.IsProduct x y z) {g : G} {p : P₁} {q : P₂} (hp : g • p = p) (hq : g • q = q) :
    characterAt (τ := τ) (p := μ.frame p q) (by rw [← μ.frame_smul, hp, hq]) z =
      characterAt hp x * characterAt hq y := by
  refine Eq.trans ?_ (characterOf_cross μ.commutingMaps
    (DFunLike.congr_fun (pairEval_left μ p q)) (DFunLike.congr_fun (pairEval_right μ p q))
    (pairEval_action μ hp hq) _ _ operatorTrace_mul_comm _ _ (operatorTrace_tensor μ) x y)
  rw [← h.map_eq_cross]
  have key : characterAt (τ := τ) (p := μ.frame p q) (by rw [← μ.frame_smul, hp, hq]) =
      (characterOf (pairEval μ p q) (pairEval_action μ hp hq) (operatorTrace H)
        operatorTrace_mul_comm).comp
          (equivariantK0.map μ.targetMap μ.targetMap_action) :=
    equivariantK0.hom_ext fun P => by
      simp only [AddMonoidHom.comp_apply, equivariantK0.map_of, characterAt, characterOf_of]
      refine congrArg (fun M : Matrix (Fin P.rank) (Fin P.rank) (H →L[ℂ] H) => operatorTrace H
        (Matrix.trace ((P.rep g).map (algebraMap ℂ (H →L[ℂ] H)) * M))) (Matrix.ext fun i j => ?_)
      exact (DFunLike.congr_fun (pairEval_targetMap μ p q) (P.matrix i j)).symm
  exact DFunLike.congr_fun key z

end product

section restriction

variable {G' G X H P : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {φ : G' →ₜ* G} {d : ℕ}

/-- Pull-back along a map `F` of twistings keeps characters. -/
theorem characterAt_k0Map {Y Q : Type*} [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y]
    [TopologicalSpace Q] [MulAction G' Q] {σ : CompactOperatorBundle G' Y H Q} {f : Y → Along φ X}
    {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f)
    (x : equivariantK0 τ.action) {g : G'} {q : Q} (hq : g • q = q)
    (hp : φ g • (F q).out = (F q).out) : characterAt hq (hF.k0Map hf x) = characterAt hp x := by
  have e : (evalAt σ q).comp (hF.unitMap hf) = evalAt τ (F q).out :=
    Unitization.algHom_ext'' fun s => by
      simp [evalAt, IsBundleMap.unitMap, IsBundleMap.sectionMap]
  have key : (characterAt hq).comp (hF.k0Map hf) = characterAt hp :=
    equivariantK0.hom_ext fun P => by
      simp only [AddMonoidHom.comp_apply, IsBundleMap.k0Map, equivariantK0.restrict_of,
        equivariantK0.map_of, characterAt, characterOf_of]
      refine congrArg (fun M : Matrix (Fin P.rank) (Fin P.rank) (H →L[ℂ] H) => operatorTrace H
        (Matrix.trace ((P.rep (φ g)).map (algebraMap ℂ (H →L[ℂ] H)) * M)))
          (Matrix.ext fun i j => ?_)
      exact DFunLike.congr_fun e (P.matrix i j)
  exact DFunLike.congr_fun key x

/-- The character of the class of the section one is the dimension of the Hilbert space. -/
theorem characterAt_oneClass [FiniteDimensional ℂ H] (h : τ.IsSection 1) {g : G} {p : P}
    (hp : g • p = p) : characterAt hp (τ.oneClass h) = Module.finrank ℂ H := by
  have e : ((1 : Matrix (Fin 1) (Fin 1) ℂ).map (algebraMap ℂ (H →L[ℂ] H)) *
      (Matrix.of fun _ _ : Fin 1 => ((⟨1, h⟩ : τ.sectionAlgebra) :
        Unitization ℂ τ.sectionAlgebra)).map (evalAt τ p)) 0 0 = 1 := by
    simp [evalAt, Matrix.mul_apply]
  refine (characterOf_of _ _ _ _ (τ.oneIdempotent h)).trans ((congrArg (operatorTrace H)
    ((Matrix.trace_fin_one (R := H →L[ℂ] H) _).trans e)).trans (LinearMap.trace_one ℂ H))

/-- A continuous character `χ` of the group has a class with the character `χ` times the dimension
of the Hilbert space. -/
theorem exists_characterAt_eq [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℂ H]
    (h : τ.IsSection 1) (χ : G →* ℂ) (hχ : Continuous χ) : ∃ x ∈ τ.twistedK,
      ∀ (g : G) (p : P) (hp : g • p = p), characterAt hp x = χ g * Module.finrank ℂ H := by
  let e : Unitization ℂ τ.sectionAlgebra := (⟨1, h⟩ : τ.sectionAlgebra)
  have he : e * e = e := by
    rw [← Unitization.inr_mul]
    exact congrArg _ (Subtype.ext (mul_one _))
  have hg : ∀ g, τ.action g e = e := fun g => by
    rw [τ.action_inr]
    rfl
  let E : EquivariantIdempotent τ.action :=
    { rank := 1
      rep := (Matrix.scalar (Fin 1)).toMonoidHom.comp χ
      continuous_rep := (continuous_pi fun _ => hχ).matrix_diagonal
      matrix := Matrix.of fun _ _ => e
      isIdempotentElem := Matrix.ext fun i j => by simp [Matrix.mul_apply, he]
      equivariant := fun g => Matrix.ext fun i j => by
        rw [Subsingleton.elim i j]
        simp [Matrix.mul_apply, hg, Matrix.diagonal_apply, Algebra.commutes] }
  refine ⟨equivariantK0.of E, ?_, fun g p hp => ?_⟩
  · rw [twistedK, AddMonoidHom.mem_ker, augmentation, equivariantK0.map_of]
    refine equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j => ?_)
    exact Unitization.fst_inr ℂ (⟨1, h⟩ : τ.sectionAlgebra)
  · have e₁ : ((Matrix.scalar (Fin 1) (χ g)).map (algebraMap ℂ (H →L[ℂ] H)) *
        (Matrix.of fun _ _ : Fin 1 => e).map (evalAt τ p)) 0 0 = χ g • 1 := by
      simp [e, evalAt, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one]
    refine (characterOf_of _ _ _ _ E).trans ((congrArg (operatorTrace H)
      ((Matrix.trace_fin_one (R := H →L[ℂ] H) _).trans e₁)).trans ?_)
    rw [map_smul, smul_eq_mul]
    exact congrArg (χ g * ·) (LinearMap.trace_one ℂ H)

end restriction

end CompactOperatorBundle

end KTheory

end
