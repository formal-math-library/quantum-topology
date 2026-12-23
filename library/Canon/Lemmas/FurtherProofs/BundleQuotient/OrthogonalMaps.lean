/-
Semicontinuity of the endomorphisms of a bundle that are orthogonal to the Lie algebra of its group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.EndomorphismMatrices
import Canon.Lemmas.FurtherProofs.BundleQuotient.Specialization

/-!
# Endomorphisms orthogonal to the Lie algebra

Let `X` be the matrix of generating sections over a torsor and `W` a left inverse of it.  A matrix
`N` comes from an endomorphism of the bundle that is orthogonal to the Lie algebra exactly if
`(1 - X W) Nᵀ X = 0` and the traces of `W Nᵀ X ξ` vanish.  These equations are linear in `N`, so
their solutions are semicontinuous.

## Main results

* `BundleQuotient.finrank_orthogonalMaps_le_of_hom`: semicontinuity.
-/

open Module TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation)

universe u

namespace BundleQuotient

/-- **Linear equations on a torsor specialise.** -/
theorem card_le_finrank_of_torsor {k H R E A : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] [Field E] [Algebra k E] [CommRing A] [Algebra k A]
    {z : R →ₐ[k] k} {ψ : R →ₐ[k] E} (h : ∀ r, ψ r = 0 → z r = 0)
    {P : AffineTorsor k H (R ⊗[k] A)} {P₁ : AffineTorsor k H (E ⊗[k] A)}
    {P₀ : AffineTorsor k H (k ⊗[k] A)}
    (q₁ : AffineTorsor.Hom (Algebra.TensorProduct.map ψ (AlgHom.id k A)) P P₁)
    (q₀ : AffineTorsor.Hom (Algebra.TensorProduct.map z (AlgHom.id k A)) P P₀) {ι κ J : Type*}
    [Fintype ι] [Finite κ] [Fintype J] {y : ι → κ → P} {c : J → ι → E} (hc : LinearIndependent E c)
    (hy : ∀ j l, ∑ i, algebraMap _ P₁ (c j i ⊗ₜ[k] (1 : A)) * q₁.toAlgHom (y i l) = 0)
    {U : Submodule k (ι → k)}
    (hU : ∀ c' : ι → k, (∀ l, ∑ i, c' i • q₀.toAlgHom (y i l) = 0) → c' ∈ U) :
    Fintype.card J ≤ finrank k U :=
  card_le_finrank ((algebraMap (E ⊗[k] A) P₁).comp Algebra.TensorProduct.includeLeftRingHom) hc hy
    fun _ h0 hy' ↦ by
      obtain ⟨c', h1, h2, h3⟩ := exists_sum_smul_eq_zero_of_torsor h q₁ q₀ h0 hy'
      exact ⟨c', hU c' h3, h1, h2⟩

/-- Products with a transpose as linear functions of it. -/
theorem mul_transpose_mul_apply {S : Type*} [CommRing S] {a n : ℕ} (M Y : Matrix (Fin a) (Fin a) S)
    (X : Matrix (Fin a) (Fin n) S) (q : Fin a × Fin n) :
    (Y * M.transpose * X : Matrix (Fin a) (Fin n) S) q.1 q.2 =
      ∑ i : Fin a × Fin a, M i.1 i.2 * (Y q.1 i.2 * X i.1 q.2) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Traces of products with a transpose as linear functions of it. -/
theorem trace_mul_transpose_mul {S : Type*} [CommRing S] {a n : ℕ} (M : Matrix (Fin a) (Fin a) S)
    (W : Matrix (Fin n) (Fin a) S) (X : Matrix (Fin a) (Fin n) S) (η : Matrix (Fin n) (Fin n) S) :
    (W * M.transpose * X * η : Matrix (Fin n) (Fin n) S).trace = ∑ i : Fin a × Fin a,
      M i.1 i.2 * (X * η * W : Matrix (Fin a) (Fin a) S) i.1 i.2 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply (M := M.transpose), Fintype.sum_prod_type,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- **The endomorphisms orthogonal to the Lie algebra are semicontinuous.** -/
theorem finrank_orthogonalMaps_le_of_hom {k H R E A : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] [Field E] [Algebra k E] [CommRing A] [Algebra k A]
    {z : R →ₐ[k] k} {ψ : R →ₐ[k] E} (h : ∀ r, ψ r = 0 → z r = 0)
    {P : AffineTorsor k H (R ⊗[k] A)} {P₁ : AffineTorsor k H (E ⊗[k] A)}
    {P₀ P' : AffineTorsor k H (k ⊗[k] A)}
    (q₁ : AffineTorsor.Hom (Algebra.TensorProduct.map ψ (AlgHom.id k A)) P P₁)
    (q₀ : AffineTorsor.Hom (Algebra.TensorProduct.map z (AlgHom.id k A)) P P₀)
    (f : AffineTorsor.Hom (Algebra.TensorProduct.map (Algebra.ofId k E) (AlgHom.id k A)) P' P₁)
    {n a : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {v : Fin a → P.rows c}
    (hv : Submodule.span (R ⊗[k] A) (Set.range v) = ⊤) {v' : Fin a → P'.rows c}
    {Γ : (Matrix (Fin a) (Fin a) E)ˣ}
    (hψ : ∀ j, ∑ i, (Γ.1 i j ⊗ₜ[k] (1 : A)) • f.mapRows (v' i) = q₁.mapRows (v j)) :
    finrank k (orthogonalMaps P' v') ≤
      finrank k (orthogonalMaps P₀ fun j ↦ q₀.mapRows (v j)) := by
  classical
  obtain ⟨W, hW⟩ := P.exists_rowsMatrix_leftInverse hc hv
  obtain ⟨η, hη, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k
    (Set.range (PointDerivation.matrix (k := k) c))
  set X := P.rowsMatrix v
  let y (i : Fin a × Fin a) : (Fin a × Fin n) ⊕ Fin _ → P := Sum.elim
    (fun q ↦ (1 - X * W : Matrix (Fin a) (Fin a) P) q.1 i.2 * X i.1 q.2)
    fun l ↦ (X * (η l).map (algebraMap k P) * W : Matrix (Fin a) (Fin a) P) i.1 i.2
  let e := LinearMap.toMatrix'.trans ((Matrix.ofLinearEquiv k).symm.trans
    (LinearEquiv.curry k k (Fin a) (Fin a)).symm)
  rw [← LinearEquiv.finrank_map_eq LinearMap.toMatrix', ← LinearEquiv.finrank_map_eq e,
    ← Fintype.card_fin (finrank k _)]
  let b := finBasis k ((orthogonalMaps P' v').map
    (LinearMap.toMatrix' (R := k) (m := Fin a) (n := Fin a)).toLinearMap)
  have hb := fun j ↦ mem_orthogonalMaps_iff.1 ((Submodule.mem_map_equiv _).1 (b j).2)
  have hli := linearIndependent_mul_map Γ⁻¹
    (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))
  let M (j) : Matrix (Fin a) (Fin a) E := (Γ⁻¹).1 * (b j).1.map (algebraMap k E) * Γ.1
  let σ : E →+* P₁ := (algebraMap (E ⊗[k] A) P₁).comp Algebra.TensorProduct.includeLeftRingHom
  have hM (j) : ∃ B : Matrix (Fin n) (Fin n) P₁,
      ((M j).map σ).transpose * X.map q₁.toAlgHom = X.map q₁.toAlgHom * B ∧
        ∀ l, (B * (η l).map (algebraMap k P₁)).trace = 0 := by
    obtain ⟨B, hB, hB'⟩ := hb j
    rw [LinearEquiv.apply_symm_apply] at hB
    refine ⟨B.map f.toAlgHom, ?_, fun l ↦ ?_⟩
    · have hX : X.map q₁.toAlgHom = (Γ.1.map σ).transpose *
          (P'.rowsMatrix v').map f.toAlgHom := by
        ext j l
        refine (congrFun (congrArg Subtype.val (hψ j)) l).symm.trans ?_
        simp only [Submodule.coe_sum, Finset.sum_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def _ _
      have hN : ((b j).1.transpose.map (algebraMap k P')).map f.toAlgHom =
          (((b j).1.map (algebraMap k E)).map σ).transpose := by
        ext
        simpa [σ] using IsScalarTower.algebraMap_apply k (E ⊗[k] A) P₁ _
      have h3 := congrArg (fun M ↦ M.map f.toAlgHom) hB
      rw [Matrix.map_mul, Matrix.map_mul, hN] at h3
      have h4 : (((Γ⁻¹).1.map σ).transpose * (Γ.1.map σ).transpose) = 1 := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv]
        simp [Matrix.map_one]
      simp only [M, Matrix.map_mul, Matrix.transpose_mul, hX, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((Γ⁻¹).1.map σ).transpose, h4, Matrix.one_mul, h3]
    · obtain ⟨ξ, hξ⟩ := hη l
      rw [← hξ]
      simpa [Matrix.trace, Matrix.mul_apply] using congrArg f.toAlgHom (hB' ξ)
  have h2 : W.map q₁.toAlgHom * X.map q₁.toAlgHom = 1 := by
    rw [← Matrix.map_mul, hW]
    simp [Matrix.map_one]
  refine card_le_finrank_of_torsor h q₁ q₀ (y := y) (c := fun j i ↦ M j i.1 i.2) ?_ ?_
    fun N hN ↦ ?_
  · let e' := (Matrix.ofLinearEquiv E).symm.trans (LinearEquiv.curry E E (Fin a) (Fin a)).symm
    exact (hli.map' (LinearMap.mulRight E Γ.1) (LinearMap.ker_eq_bot.2 fun _ _ h ↦
      Γ.isUnit.mul_right_cancel h)).map' e'.toLinearMap e'.ker
  · intro j
    obtain ⟨B, hB, hB'⟩ := hM j
    rintro (q | l)
    · have h3 := mul_transpose_mul_apply ((M j).map σ) ((1 - X * W).map q₁.toAlgHom)
        (X.map q₁.toAlgHom) q
      rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_assoc X, hW, Matrix.mul_one, sub_self] at h3
      simp only [y, Sum.elim_inl, map_mul]
      exact h3.symm.trans (by simp [Matrix.map_zero])
    · have h3 := trace_mul_transpose_mul ((M j).map σ) (W.map q₁.toAlgHom) (X.map q₁.toAlgHom)
        ((η l).map (algebraMap k P₁))
      have h4 : ((η l).map (algebraMap k P)).map q₁.toAlgHom = (η l).map (algebraMap k P₁) := by
        ext
        simp
      rw [Matrix.mul_assoc (W.map _), hB, ← Matrix.mul_assoc, h2, Matrix.one_mul, hB' l, ← h4,
        ← Matrix.map_mul, ← Matrix.map_mul] at h3
      exact h3.symm
  · let Nm : Matrix (Fin a) (Fin a) k := Matrix.of fun i j ↦ N (i, j)
    have hNm : LinearMap.toMatrix' (e.symm N) = Nm := by
      simp [e]
      rfl
    let B : Matrix (Fin n) (Fin n) P₀ := W.map q₀.toAlgHom *
      (Nm.map (algebraMap k P₀)).transpose * X.map q₀.toAlgHom
    refine (Submodule.mem_map_equiv _).2 (mem_orthogonalMaps_iff.2 ⟨B, ?_, fun ξ ↦ ?_⟩)
    · have h3 : (1 - X * W).map q₀.toAlgHom * (Nm.map (algebraMap k P₀)).transpose *
          X.map q₀.toAlgHom = 0 := Matrix.ext fun s t ↦ by
        have h4 := hN (Sum.inl (s, t))
        simp only [y, Sum.elim_inl, map_mul, Algebra.smul_def] at h4
        exact (mul_transpose_mul_apply _ _ _ (s, t)).trans h4
      have h4 : (1 - X * W).map q₀.toAlgHom = 1 - X.map q₀.toAlgHom * W.map q₀.toAlgHom := by
        rw [← Matrix.map_mul, Matrix.map_sub _ (map_sub _),
          Matrix.map_one _ (map_zero _) (map_one _)]
      rw [h4, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h3
      rw [hNm]
      exact h3.trans (by simp only [B, Matrix.mul_assoc]; rfl)
    · let τ : Matrix (Fin n) (Fin n) k →ₗ[k] P₀ := Matrix.traceLinearMap (Fin n) k P₀ ∘ₗ
        LinearMap.mulLeft k B ∘ₗ (Algebra.linearMap k P₀).mapMatrix
      have hτ : Submodule.span k (Set.range η) ≤ LinearMap.ker τ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        have h4 : ((η l).map (algebraMap k P)).map q₀.toAlgHom = (η l).map (algebraMap k P₀) := by
          ext
          simp
        have h5 := hN (Sum.inr l)
        simp only [y, Sum.elim_inr, Algebra.smul_def] at h5
        refine (trace_mul_transpose_mul (Nm.map (algebraMap k P₀)) (W.map q₀.toAlgHom)
          (X.map q₀.toAlgHom) ((η l).map (algebraMap k P₀))).trans ?_
        rw [← h4, ← Matrix.map_mul, ← Matrix.map_mul]
        exact h5
      exact hτ (hspan.ge (Submodule.subset_span ⟨ξ, rfl⟩))

end BundleQuotient
