import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Comparison
import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Recognition
import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Transfer
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.RecognitionEquiv

/-!
# Compact quantum groups monoidally equivalent to a free orthogonal one

A unitary monoidal equivalence from the corepresentations of a compact quantum group `(A, Δ)` to
those of `O⁺(F₁)` pulls the fundamental corepresentation back to a corepresentation `X` whose tensor
powers hold the entries of every corepresentation.  It carries an isometric vector with the snake
parameter of `F₁`, and its intertwiners have the dimensions of the Temperley–Lieb spaces.  Hence
`(A, Δ)` is some `O⁺(F)` with the same ratio.

## Main results

* `FurtherTheorems.CompactQuantumGroup.exists_isIsomorphic_of_isMonoidallyEquivalent`
-/

noncomputable section

universe u v

namespace FurtherTheorems.CompactQuantumGroup

open CategoryTheory MonoidalCategory Matrix TensorCat CompactMatrixQuantumGroup FreeOrth
open Functor.LaxMonoidal Functor.OplaxMonoidal StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {n : ℕ}
  {H : CompactMatrixQuantumGroup.{v} n}

/-- The tensor powers of a corepresentation. -/
def FdCorep.pow (X : FdCorep Δ) : ℕ → FdCorep Δ
  | 0 => 𝟙_ (FdCorep Δ)
  | k + 1 => X.pow k ⊗ X

/-- The numbering of the multi-indices of a tensor power. -/
def FdCorep.powEquiv (X : FdCorep Δ) : ∀ k, (Fin k → Fin X.dim) ≃ Fin (X.pow k).dim
  | 0 => Equiv.ofUnique (Fin 0 → Fin X.dim) (Fin 1)
  | k + 1 => ((Fin.snocEquiv fun _ => Fin X.dim).symm.trans (Equiv.prodComm _ _)).trans
      (((X.powEquiv k).prodCongr (Equiv.refl _)).trans finProdFinEquiv)

/-- The matrix of a tensor power is the numbered word power. -/
theorem FdCorep.pow_mat (X : FdCorep Δ) (k : ℕ) :
    (X.pow k).mat = (wordPow X.mat k).submatrix (X.powEquiv k).symm (X.powEquiv k).symm := by
  induction k with
  | zero =>
    rw [wordPow_zero, submatrix_one_equiv]
    rfl
  | succ k ih =>
    suffices h : (X.pow (k + 1)).mat.submatrix (X.powEquiv (k + 1)) (X.powEquiv (k + 1)) =
        wordPow X.mat (k + 1) by
      rw [← h, submatrix_submatrix]
      simp
    ext I J
    refine (finKron_apply _ _ _ _ _ _).trans ?_
    rw [wordPow_succ_apply', ih]
    simp [Fin.init_def]

/-- The morphisms between tensor powers are the intertwiners of the word powers. -/
theorem FdCorep.finrank_hom_pow (X : FdCorep Δ) (a b : ℕ) :
    Module.finrank ℂ (X.pow a ⟶ X.pow b) =
      Module.finrank ℂ (FreeOrth.intertwiners (wordPow X.mat a) (wordPow X.mat b)) := by
  refine (LinearEquiv.ofSubmodules
    (Matrix.reindexLinearEquiv ℂ ℂ (X.powEquiv b).symm (X.powEquiv a).symm) _ _ ?_).finrank_eq
  rw [X.pow_mat a, X.pow_mat b]
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    simpa [Equiv.symm_comp_self] using
      submatrix_mem_intertwiners (X.powEquiv a) (X.powEquiv b) hS
  · intro hT
    exact ⟨_, submatrix_mem_intertwiners (X.powEquiv a).symm (X.powEquiv b).symm hT,
      by ext i j; simp⟩

/-- A monoidal functor carries tensor powers to tensor powers. -/
theorem nonempty_map_pow_iso (Φ : FdCorep Δ ⥤ UnitaryCorep H) [Φ.Monoidal] {X : FdCorep Δ}
    {Y : UnitaryCorep H} (e : Φ.obj X ≅ Y) : ∀ k, Nonempty (Φ.obj (X.pow k) ≅ powObj Y k)
  | 0 => ⟨(Functor.Monoidal.εIso Φ).symm⟩
  | k + 1 => by
    obtain ⟨θ⟩ := nonempty_map_pow_iso Φ e k
    exact ⟨(Functor.Monoidal.μIso Φ _ _).symm ≪≫ (θ ⊗ᵢ e)⟩

/-- An isometric vector in `X ⊗ X` with real nonzero snake is a cup datum fixed by `X`. -/
theorem exists_cupData_of_hasSnake {X : FdCorep Δ} {r : 𝟙_ (FdCorep Δ) ⟶ X ⊗ X} {β : ℝ}
    (hβ : β ≠ 0) (hr : HasSnake X r (β : ℂ)) :
    ∃ D : CupData X.dim, D.beta = β ∧ ∀ i j, ∑ a, ∑ b, D.mat a b • (X.mat i a * X.mat j b) =
      algebraMap ℂ A (D.mat i j) := by
  let r' : Matrix (Fin (X.dim * X.dim)) (Fin 1) ℂ := r.1
  let M : Matrix (Fin X.dim) (Fin X.dim) ℂ :=
    Matrix.of fun i j => r' (finProdFinEquiv (i, j)) 0
  let R : Matrix (Fin (X.dim * X.dim)) (Fin 1) ℂ :=
    Matrix.of fun p _ => M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hR : r' = R := by
    ext p x
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain rfl : x = 0 := Subsingleton.elim x 0
    change _ = M (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
    rw [Equiv.symm_apply_apply]
    rfl
  have htrace : (Mᴴ * M).trace = 1 := by
    have h₁ : r'ᴴ * r' = 1 := congrArg Subtype.val hr.isometry
    rw [hR] at h₁
    have h₂ := congrFun (congrFun h₁ 0) 0
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Finset.sum_comm, one_apply_eq] at h₂
    simpa [R, Matrix.trace, Matrix.mul_apply, -finProdFinEquiv_symm_apply] using h₂
  have hconj : M.map (starRingEnd ℂ) * M = (β : ℂ) • 1 := by
    have h₁ : castMat (one_mul X.dim) * finKron r'ᴴ (1 : Matrix (Fin X.dim) (Fin X.dim) ℂ) *
        castMat (mul_assoc X.dim X.dim X.dim).symm *
        finKron (1 : Matrix (Fin X.dim) (Fin X.dim) ℂ) r' * castMat (mul_one X.dim).symm =
        (β : ℂ) • (1 : Matrix (Fin X.dim) (Fin X.dim) ℂ) := congrArg Subtype.val hr.snake_eq
    rw [hR, column_snake M] at h₁
    rw [← transpose_transpose (M.map (starRingEnd ℂ) * M), h₁, transpose_smul, transpose_one]
  refine ⟨⟨M, β, hβ, htrace, hconj⟩, rfl, fun i j => ?_⟩
  have h₁ : scalarMat A r' * (1 : Matrix (Fin 1) (Fin 1) A) =
      finKron X.mat X.mat * scalarMat A r' := r.2
  rw [hR] at h₁
  have h₂ := congrFun (congrFun h₁ (finProdFinEquiv (i, j))) 0
  rw [Matrix.mul_one, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type] at h₂
  simpa [R, scalarMat_apply, finKron_apply, ← Algebra.commutes, ← Algebra.smul_def,
    -finProdFinEquiv_symm_apply] using h₂.symm

/-- If an equivalence sends `X` to the fundamental corepresentation of a group whose powers
generate, the powers of `X` span the entries of every corepresentation. -/
theorem mat_mem_span_wordPow (hgen : IsGeneratedByPowers H)
    (Φ : FdCorep Δ ⥤ UnitaryCorep H) [Φ.Monoidal] [Φ.Additive] [Φ.Full] [Φ.Faithful]
    {X : FdCorep Δ} (e : Φ.obj X ≅ UnitaryCorep.fundamental H) (U : FdCorep Δ)
    (i j : Fin U.dim) :
    U.mat i j ∈ Submodule.span ℂ (Set.range fun p : Σ k, (Fin k → Fin X.dim) ×
      (Fin k → Fin X.dim) => wordPow X.mat p.1 p.2.1 p.2.2) := by
  have θ := fun k => (nonempty_map_pow_iso Φ e k).some
  obtain ⟨o, f, T₀, hT₀, h1⟩ := hgen (Φ.obj U)
  let T : ∀ c, Matrix (Fin (Φ.obj U).dim)
      (Fin (f c) → Fin (UnitaryCorep.fundamental H).dim) ℂ := T₀
  have hT : ∀ c, T c ∈ FreeOrth.intertwiners
      (wordPow (UnitaryCorep.fundamental H).mat (f c)) (Φ.obj U).mat := hT₀
  let p := powEquiv (UnitaryCorep.fundamental H)
  let τ : ∀ c, powObj (UnitaryCorep.fundamental H) (f c) ⟶ Φ.obj U := fun c =>
    UnitaryCorep.homMk ((T c).submatrix id (p (f c)).symm) (by
      have h := submatrix_mem_intertwiners (p (f c)).symm (Equiv.refl _) (hT c)
      rw [UnitaryCorep.mem_intertwiners, powObj_mat]
      rw [Equiv.coe_refl, submatrix_id_id, FreeOrth.mem_intertwiners] at h
      exact h)
  let σ : ∀ c, X.pow (f c) ⟶ U := fun c => Φ.preimage ((θ (f c)).hom ≫ τ c)
  let ρ : ∀ c, U ⟶ X.pow (f c) := fun c =>
    Φ.preimage (DaggerCategory.dagger (τ c) ≫ (θ (f c)).inv)
  let mat : ∀ {V W : UnitaryCorep H}, (V ⟶ W) →+ Matrix (Fin W.dim) (Fin V.dim) ℂ :=
    { toFun := UnitaryCorep.Hom.matrix, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let mat' : ∀ {V W : FdCorep Δ}, (V ⟶ W) →+ Matrix (Fin W.dim) (Fin V.dim) ℂ :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hτ : ∑ c, DaggerCategory.dagger (τ c) ≫ τ c = 𝟙 (Φ.obj U) := by
    refine UnitaryCorep.hom_ext ((map_sum mat _ _).trans (Eq.trans ?_ h1))
    refine Finset.sum_congr rfl fun c _ => ?_
    change (T c).submatrix id (p (f c)).symm * ((T c).submatrix id (p (f c)).symm)ᴴ = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    rfl
  have hσ : ∑ c, ρ c ≫ σ c = 𝟙 U := Φ.map_injective (by simp [σ, ρ, hτ])
  refine entry_mem_of_intertwiners (w := fun k => (X.pow k).mat) f (fun c => (σ c).1)
    (fun c => (ρ c).1) (fun c => (σ c).2) ?_ (fun k a b => ?_) i j
  · exact (map_sum mat' (fun c => ρ c ≫ σ c) _).symm.trans (congrArg Subtype.val hσ)
  · rw [X.pow_mat]
    exact Submodule.subset_span ⟨⟨k, _, _⟩, rfl⟩

/-- **A compact quantum group with dense matrix coefficients that is monoidally equivalent to
`O⁺(F₁)` is some `O⁺(F)` with the same ratio.** -/
theorem exists_isIsomorphic_of_isMonoidallyEquivalent (hΔ : IsCompactQuantumGroup Δ)
    (hd : Dense (matrixCoefficients Δ : Set A)) {n₁ : ℕ} [NeZero n₁] (F₁ : GL (Fin n₁) ℂ) {c₁ : ℝ}
    (hF₁ : IsAdmissibleParameter F₁ c₁)
    (h : IsMonoidallyEquivalent Δ (freeOrthogonal F₁).comul) :
    ∃ (k : ℕ) (F : GL (Fin k) ℂ) (c : ℝ), IsAdmissibleParameter F c ∧
      c / ((F : Matrix (Fin k) (Fin k) ℂ)ᴴ * (F : Matrix (Fin k) (Fin k) ℂ)).trace.re =
        c₁ / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ *
          (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re ∧
      IsIsomorphic Δ (freeOrthogonal F).comul := by
  have hc₁ := ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F₁.isUnit) hF₁
  obtain ⟨Φ, _, _, _, _, hΦ⟩ := h.exists_functor
  set u₁ := UnitaryCorep.fundamental (freeOrthogonal F₁)
  set X := Φ.objPreimage u₁
  obtain ⟨e, he⟩ : ∃ e : Φ.obj X ≅ u₁, DaggerCategory.dagger e.hom = e.inv :=
    exists_unitary_iso_of_iso (Φ.objObjPreimageIso u₁)
  obtain ⟨s, hs⟩ := exists_hasSnake_fundamental F₁ c₁ hc₁ hF₁
  have ht := hs.of_unitary_iso (fun f g => dagger_tensorHom f g) e.symm
    (show DaggerCategory.dagger e.inv = e.hom by rw [← he, DaggerCategory.dagger_dagger])
  set t := s ≫ (e.inv ⊗ₘ e.inv)
  have hsn : HasSnake X (Φ.preimage (η Φ ≫ t ≫ μ Φ X X))
      ((c₁ / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ *
        (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re : ℝ) : ℂ) := by
    refine HasSnake.of_map hΦ ?_
    convert ht using 1
    simp [transportedUnit, t]
  obtain ⟨z, hz, hzF⟩ :=
    CupData.exists_ofAdmissible_mat (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ) c₁ hc₁ hF₁
  set D₁ := CupData.ofAdmissible (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ) c₁ hc₁ hF₁
  have hb : D₁.beta = c₁ / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)ᴴ *
      (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re := rfl
  obtain ⟨D, hβ, hfix⟩ := exists_cupData_of_hasSnake D₁.beta_ne hsn
  have hmodel₁ := isTLModel_freeOrthogonal hc₁ hz hF₁ hzF
  have hgen : IsGeneratedByPowers (freeOrthogonal F₁) := fun V =>
    isGenerated_wordPow_freeOrthogonal hc₁ hz hF₁ hzF V.mat_mem_unitary V.comul_mat
  have hdim : ∀ a b, Module.finrank ℂ (TL D a b) =
      Module.finrank ℂ (FreeOrth.intertwiners (wordPow X.mat a) (wordPow X.mat b)) := by
    intro a b
    obtain ⟨θa⟩ := nonempty_map_pow_iso Φ e a
    obtain ⟨θb⟩ := nonempty_map_pow_iso Φ e b
    rw [← X.finrank_hom_pow a b,
      (LinearEquiv.ofBijective (Φ.mapLinearMap ℂ (X := X.pow a) (Y := X.pow b))
        ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq,
      (Linear.homCongr ℂ θa θb).finrank_eq, finrank_hom_powObj,
      finrank_TL_eq (show D.beta = D₁.beta from hβ)]
    exact congrArg (fun S : Submodule ℂ (TMat n₁ a b) => Module.finrank ℂ S)
      (le_antisymm (hmodel₁.le_intertwiners a b) (hmodel₁.intertwiners_le a b))
  refine ⟨X.dim, D.isUnit_transpose.unit, D.beta, D.transpose_mul_map_star, ?_,
    .of_matrix (FreeOrthogonal.isIsomorphic_ofFixed hΔ hd D X.isUnitaryCorepMatrix hfix
      (fun {k w} hw => mat_mem_span_wordPow hgen Φ e ⟨k, w, hw⟩) hdim
      D.isUnit_transpose.unit_spec)⟩
  rw [D.isUnit_transpose.unit_spec, D.trace_transpose_mat, hβ, hb, Complex.one_re, div_one]

end FurtherTheorems.CompactQuantumGroup
