import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Canon.Lemmas.Surface.MeyerFormSignature

/-!
# Meyer's signature of isometries and of symplectic matrices

`LinearMap.BilinForm.meyerFormSig ω A B` is Meyer's signature of two isometries of an alternating
form on any real vector space, `Matrix.meyerSignature M N` that of two symplectic matrices. A
finite-dimensional space with a nondegenerate alternating form has coordinates in which the form is
the standard one and isometries are symplectic matrices, and in all such coordinates the two
signatures agree.

## Main results

* `Published3.Links.MeyerSignature.meyerFormSig_eq_meyerSignature`: the agreement.
* `Published3.Links.MeyerSignature.exists_coordinates`, `exists_matrix`: it covers every pair of
  isometries.
-/

open Module Matrix LinearMap.BilinForm

namespace Published3.Links.MeyerSignature

variable {l V : Type*} [Fintype l] [DecidableEq l] [AddCommGroup V] [Module ℝ V]
  {ω : LinearMap.BilinForm ℝ V} {A B : V ≃ₗ[ℝ] V}

/-- Meyer's signature is carried along an isometry of forms. -/
theorem meyerFormSig_congr {W : Type*} [AddCommGroup W] [Module ℝ W] {η : LinearMap.BilinForm ℝ W}
    {C D : W ≃ₗ[ℝ] W} (e : V ≃ₗ[ℝ] W) (he : ∀ v w, η (e v) (e w) = ω v w)
    (hA : ∀ v, e (A v) = C (e v)) (hB : ∀ v, e (B v) = D (e v)) :
    meyerFormSig ω A B = meyerFormSig η C D := by
  have hA' : ∀ v, e (A.symm v) = C.symm (e v) := fun v => by
    rw [LinearEquiv.eq_symm_apply, ← hA, LinearEquiv.apply_symm_apply]
  have hmap : ∀ p, p ∈ meyerSpace A B ↔ (e.prodCongr e) p ∈ meyerSpace C D := fun p => by
    rw [mem_meyerSpace, mem_meyerSpace]
    simp only [LinearEquiv.prodCongr_apply]
    rw [← hA', ← hB, ← map_add, ← map_sub, e.injective.eq_iff]
  have hm : (meyerSpace A B).map (e.prodCongr e).toLinearMap = meyerSpace C D := by
    ext q
    obtain ⟨p, rfl⟩ := (e.prodCongr e).surjective q
    rw [← hmap]
    exact ⟨fun ⟨p', hp', h⟩ => (e.prodCongr e).injective h ▸ hp', fun h => ⟨p, h, rfl⟩⟩
  have hq : (meyerForm ω A B).toQuadraticMap.Equivalent (meyerForm η C D).toQuadraticMap :=
    ⟨{ toLinearEquiv := ((e.prodCongr e).submoduleMap _).trans (LinearEquiv.ofEq _ _ hm)
       map_app' := fun p => by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, meyerForm_apply]
        show η (e (p : V × V).1 + e (p : V × V).2) (e (p : V × V).2 - D (e (p : V × V).2)) = _
        rw [← hB, ← map_add, ← map_sub, he] }⟩
  rw [meyerFormSig, meyerFormSig, hq.sigPos_eq, hq.sigNeg_eq]

/-- **Meyer's signature of isometries is that of their matrices**, in all coordinates in which the
alternating form is the standard one. -/
theorem meyerFormSig_eq_meyerSignature (e : V ≃ₗ[ℝ] (l ⊕ l → ℝ))
    (he : ∀ v w, meyerSymplecticForm l (e v) (e w) = ω v w) {M N : symplecticGroup l ℝ}
    (hA : ∀ v, e (A v) = (M : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ e v)
    (hB : ∀ v, e (B v) = (N : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ e v) :
    meyerFormSig ω A B = meyerSignature M N := by
  rw [meyerSignature_eq_meyerFormSig]
  refine meyerFormSig_congr e he (fun v => ?_) fun v => ?_
  · rw [linearEquivHom_apply, hA]
    rfl
  · rw [linearEquivHom_apply, hB]
    rfl

/-- In coordinates in which the form is the standard one, an isometry has a symplectic matrix. -/
theorem exists_matrix (e : V ≃ₗ[ℝ] (l ⊕ l → ℝ))
    (he : ∀ v w, meyerSymplecticForm l (e v) (e w) = ω v w) (hA : ∀ v w, ω (A v) (A w) = ω v w) :
    ∃ M : symplecticGroup l ℝ, ∀ v, e (A v) = (M : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ e v := by
  set M := LinearMap.toMatrix' (e.toLinearMap ∘ₗ A.toLinearMap ∘ₗ e.symm.toLinearMap)
  have hM : ∀ v, e (A v) = M *ᵥ e v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    simp
  have hJ : toBilin' (Mᵀ * (-J l ℝ) * M) = toBilin' (-J l ℝ) := by
    rw [← toBilin'_comp]
    refine LinearMap.ext₂ fun x y => ?_
    obtain ⟨v, rfl⟩ := e.surjective x
    obtain ⟨w, rfl⟩ := e.surjective y
    show meyerSymplecticForm l (M *ᵥ e v) (M *ᵥ e w) = meyerSymplecticForm l (e v) (e w)
    rw [← hM, ← hM, he, he, hA]
  have h := toBilin'.injective hJ
  rw [mul_neg, neg_mul, neg_inj] at h
  exact ⟨⟨M, SymplecticGroup.mem_iff'.2 h⟩, hM⟩

/-- A finite-dimensional space with a nondegenerate alternating form has coordinates in which the
form is the standard one. -/
theorem exists_coordinates [FiniteDimensional ℝ V] (hω : ω.IsAlt) (hn : ω.Nondegenerate) :
    ∃ (g : ℕ) (e : V ≃ₗ[ℝ] (Fin g ⊕ Fin g → ℝ)),
      ∀ v w, meyerSymplecticForm (Fin g) (e v) (e w) = ω v w := by
  obtain ⟨⟨g, hg⟩, b, hb⟩ := LinearMap.exists_symplectic_family ω hω hn.1
  let σ : Fin g ⊕ Fin g ≃ Fin (finrank ℝ V) := Equiv.ofBijective
    (Sum.elim (fun k => ⟨2 * k, by omega⟩) fun k => ⟨2 * k + 1, by omega⟩) <| by
      refine ⟨?_, fun i => ?_⟩
      · rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
        · exact congrArg _ (Fin.ext (by omega))
        · omega
        · omega
        · exact congrArg _ (Fin.ext (by omega))
      · rcases Nat.mod_two_eq_zero_or_one i with h | h
        · exact ⟨.inl ⟨i / 2, by omega⟩, Fin.ext (by simp only [Sum.elim_inl]; omega)⟩
        · exact ⟨.inr ⟨i / 2, by omega⟩, Fin.ext (by simp only [Sum.elim_inr]; omega)⟩
  have hl : ∀ i, (σ (.inl i) : ℕ) = 2 * i := fun _ => rfl
  have hr : ∀ i, (σ (.inr i) : ℕ) = 2 * i + 1 := fun _ => rfl
  let b' := b.reindex σ.symm
  refine ⟨g, b'.equivFun, fun v w => ?_⟩
  have key : (meyerSymplecticForm (Fin g)).compl₁₂ b'.equivFun.toLinearMap
      b'.equivFun.toLinearMap = ω := by
    refine b'.ext fun i => b'.ext fun j => ?_
    have hs : ∀ i, b'.equivFun (b' i) = Pi.single i 1 := fun i => funext fun j => by
      simp [Pi.single_apply, eq_comm]
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hs, meyerSymplecticForm]
    rw [toBilin'_single, show b' i = b (σ i) from by simp [b'], show b' j = b (σ j) from by simp [b'],
      hb, pairsMatrix_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [hl, hr, J, Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
        Fin.ext_iff] <;>
      split_ifs <;> first | (exfalso; omega) | simp
  exact congrArg (fun f : LinearMap.BilinForm ℝ V => f v w) key

end Published3.Links.MeyerSignature
