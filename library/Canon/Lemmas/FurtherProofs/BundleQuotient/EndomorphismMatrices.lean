/-
Endomorphisms of a bundle on spaces of sections that generate it.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GeneralizedInverse
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramFrame
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramRange
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockDerivations
import Canon.Lemmas.FurtherProofs.BundleQuotient.CompatibleMaps

/-!
# Endomorphisms on spaces of sections

Let sections generate the bundle that a self-paired representation associates with a torsor. A map
of the combinations of these sections comes from an endomorphism of the bundle exactly if it extends
to the space that is spanned by the columns of their Gram matrix over the function field.

## Main results

* `BundleQuotient.mem_compatibleMaps_iff_exists`: the criterion.
* `HopfAlgebra.AffineTorsor.comatrix_mul_map_coact`: the endomorphisms are equivariant.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_matrix_snd`: over a curve with two charts they
  extend from one chart to the other.
-/

noncomputable section

open HopfAlgebra Matrix TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n a : ℕ} {c : Fin n → Fin n → H} {P : AffineTorsor k H B} {v : Fin a → P.rows c}
  {N : Module.End k (Fin a → k)}

/-- Combinations of sections, as products with the matrix of the sections. -/
theorem linearCombination_eq_vecMul (u : Fin a → k) :
    ((Fintype.linearCombination k v u : P.rows c) : Fin n → P) =
      (algebraMap k P ∘ u) ᵥ* P.rowsMatrix v := by
  ext l
  simp [Fintype.linearCombination_apply, Matrix.vecMul, dotProduct, rowsMatrix, Algebra.smul_def]

/-- Maps of combinations of sections that are given by a matrix over the torsor. -/
theorem forall_vecMul_eq_iff {A : Matrix (Fin n) (Fin n) P} :
    (∀ u, ((Fintype.linearCombination k v (N u) : P.rows c) : Fin n → P) =
      A.vecMul (Fintype.linearCombination k v u : P.rows c).1) ↔
    (LinearMap.toMatrix' N)ᵀ.map (algebraMap k P) * P.rowsMatrix v = P.rowsMatrix v * A := by
  have h (u : Fin a → k) : algebraMap k P ∘ N u =
      (algebraMap k P ∘ u) ᵥ* (LinearMap.toMatrix' N)ᵀ.map (algebraMap k P) := by
    ext i
    rw [Matrix.transpose_map, Matrix.vecMul_transpose, ← RingHom.map_mulVec,
      LinearMap.toMatrix'_mulVec]
    rfl
  simp only [linearCombination_eq_vecMul, h, Matrix.vecMul_vecMul]
  refine ⟨fun h ↦ Matrix.ext_of_single_vecMul fun i ↦ ?_, fun h u ↦ by rw [h]⟩
  have h1 := h (Pi.single i 1)
  have h2 : algebraMap k P ∘ Pi.single i 1 = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, apply_ite (algebraMap k P)]
  rwa [h2] at h1

/-- The pairing with the sections determines a matrix over the torsor. -/
theorem exists_gram_iff {σ : Equiv.Perm (Fin n)} (hc : FDComod.IsComatrix (k := k) c)
    (hv : Submodule.span B (Set.range v) = ⊤) {G K : Matrix (Fin a) (Fin a) B}
    (hG : ∀ i j, algebraMap B P (G i j) = ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l))
    (hK : G * K * G = G) (M : Matrix (Fin a) (Fin a) B) :
    (∃ A : Matrix (Fin n) (Fin n) P, Mᵀ.map (algebraMap B P) * P.rowsMatrix v =
      P.rowsMatrix v * A) ↔ G * M * K * G = G * M := by
  obtain ⟨W, hW⟩ := P.exists_rowsMatrix_leftInverse hc hv
  set V := P.rowsMatrix v
  let U : Matrix (Fin n) (Fin a) P := (V.submatrix id σ)ᵀ
  have hVU : G.map (algebraMap B P) = V * U := Matrix.ext fun i j ↦ hG i j
  have hcancel {m : ℕ} {X Y : Matrix (Fin n) (Fin m) P} (h : V * X = V * Y) : X = Y := by
    have h1 := congrArg (W * ·) h
    simpa only [← Matrix.mul_assoc, hW, Matrix.one_mul] using h1
  have hU : U * K.map (algebraMap B P) * V * U = U := hcancel <| by
    have h1 := congrArg (fun M ↦ M.map (algebraMap B P)) hK
    simp only [Matrix.map_mul, hVU] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hT (X : Matrix (Fin n) (Fin n) P) : X * U = ((V.submatrix id σ) * Xᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hT' : U * M.map (algebraMap B P) = (Mᵀ.map (algebraMap B P) * V.submatrix id σ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_map, Matrix.transpose_transpose]
  constructor
  · rintro ⟨A, hA⟩
    have hA' : U * M.map (algebraMap B P) = (A.submatrix σ σ)ᵀ * U := by
      rw [hT, hT', Matrix.transpose_transpose, Matrix.submatrix_mul_equiv, ← hA,
        ← Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _) σ]
      rfl
    have := P.isTorsor.faithfullyFlat
    refine Matrix.map_injective (FaithfulSMul.algebraMap_injective B P) ?_
    simp only [Matrix.map_mul, hVU]
    calc V * U * M.map (algebraMap B P) * K.map (algebraMap B P) * (V * U)
        = V * (U * M.map (algebraMap B P)) * K.map (algebraMap B P) * V * U := by
          simp only [Matrix.mul_assoc]
      _ = V * (A.submatrix σ σ)ᵀ * (U * K.map (algebraMap B P) * V * U) := by
          rw [hA']; simp only [Matrix.mul_assoc]
      _ = V * U * M.map (algebraMap B P) := by
          rw [hU, Matrix.mul_assoc, Matrix.mul_assoc, hA']
  · intro h
    have h1 : U * M.map (algebraMap B P) * K.map (algebraMap B P) * V * U =
        U * M.map (algebraMap B P) := hcancel <| by
      have h1 := congrArg (fun M ↦ M.map (algebraMap B P)) h
      simp only [Matrix.map_mul, hVU] at h1
      simpa only [Matrix.mul_assoc] using h1
    replace h1 := Matrix.transpose_inj.1 ((hT _).symm.trans (h1.trans hT'))
    refine ⟨(U * M.map (algebraMap B P) * K.map (algebraMap B P) * V)ᵀ.submatrix σ.symm σ.symm,
      Matrix.ext fun i j ↦ ?_⟩
    have h2 := congrFun (congrFun h1 i) (σ.symm j)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h2 ⊢
    rw [← Equiv.sum_comp σ]
    simpa only [Matrix.submatrix_apply, id, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
      h2.symm

/-- Endomorphisms that keep a space of generating sections are equivariant. -/
theorem comatrix_mul_map_coact (hc : FDComod.IsComatrix (k := k) c)
    (hv : Submodule.span B (Set.range v) = ⊤) {M : Matrix (Fin a) (Fin a) k}
    {A : Matrix (Fin n) (Fin n) P}
    (hA : M.map (algebraMap k P) * P.rowsMatrix v = P.rowsMatrix v * A) :
    (Matrix.of c).map (Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H) *
      A.map P.isAlgebraCoaction.algHom =
        A.map (Algebra.TensorProduct.includeLeft : P →ₐ[k] P ⊗[k] H) *
          (Matrix.of c).map (Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H) := by
  obtain ⟨W, hW⟩ := P.exists_rowsMatrix_leftInverse hc hv
  set V := P.rowsMatrix v
  set f₁ : P →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeLeft
  set f₂ : H →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeRight
  have hV : V.map P.isAlgebraCoaction.algHom = V.map f₁ * (Matrix.of c).map f₂ := by
    ext i j
    refine ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (v i).2 j).trans ?_
    simp [Matrix.mul_apply, f₁, f₂, V, rowsMatrix]
  have hM (f : P →ₐ[k] P ⊗[k] H) :
      (M.map (algebraMap k P)).map f = M.map (algebraMap k (P ⊗[k] H)) :=
    Matrix.ext fun i j ↦ f.commutes _
  have h1 := congrArg (fun X ↦ X.map P.isAlgebraCoaction.algHom) hA
  have h2 := congrArg (fun X ↦ X.map f₁) hA
  simp only [Matrix.map_mul, hV, hM] at h1 h2
  rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, Matrix.mul_assoc] at h1
  have h3 := congrArg (W.map f₁ * ·) h1
  simpa only [← Matrix.mul_assoc, ← Matrix.map_mul, hW, Matrix.map_one _ (map_zero f₁) (map_one f₁),
    Matrix.one_mul] using h3.symm

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n a : ℕ}
  {c : Fin n → Fin n → H} {T : TwoChartTorsor H C k} {m : ℤ}
  {w : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- Endomorphisms on the first chart that keep a space of generating sections extend to the
second. -/
theorem exists_matrix_snd (hc : FDComod.IsComatrix (k := k) c) (hw : ∀ i, w i ∈ T.sections c m)
    (hgen : T.IsGenerating w) {M : Matrix (Fin a) (Fin a) k} {A₀ : Matrix (Fin n) (Fin n) T.P₀}
    (hA : M.map (algebraMap k T.P₀) * T.P₀.rowsMatrix (fun i ↦ (w i).1) =
      T.P₀.rowsMatrix (fun i ↦ (w i).1) * A₀) :
    ∃ A₁ : Matrix (Fin n) (Fin n) T.P₁, A₀.map T.ι₀.toAlgHom = A₁.map T.ι₁.toAlgHom ∧
      M.map (algebraMap k T.P₁) * T.P₁.rowsMatrix (fun i ↦ (w i).2) =
        T.P₁.rowsMatrix (fun i ↦ (w i).2) * A₁ := by
  obtain ⟨W, hW⟩ := T.P₁.exists_rowsMatrix_leftInverse hc hgen.2
  set V₀ := T.P₀.rowsMatrix fun i ↦ (w i).1
  set V₁ := T.P₁.rowsMatrix fun i ↦ (w i).2
  let u : T.P.Aˣ := Units.map (algebraMap (k ⊗[k] C.A) T.P).toMonoidHom (C.coord k ^ m)
  have hV : V₀.map T.ι₀.toAlgHom = u.1 • V₁.map T.ι₁.toAlgHom := Matrix.ext fun i l ↦
    (congrFun (congrArg Subtype.val (sub_eq_zero.1 (LinearMap.mem_ker.1 (hw i)))) l).trans
      (Algebra.smul_def _ _)
  have hM (P P' : Type u) [CommRing P] [Algebra k P] [CommRing P'] [Algebra k P'] (f : P →ₐ[k] P') :
      (M.map (algebraMap k P)).map f = M.map (algebraMap k P') :=
    Matrix.ext fun i j ↦ f.commutes _
  have h1 : M.map (algebraMap k T.P) * V₁.map T.ι₁.toAlgHom =
      V₁.map T.ι₁.toAlgHom * A₀.map T.ι₀.toAlgHom := by
    have h := congrArg (fun X ↦ X.map T.ι₀.toAlgHom) hA
    simp only [Matrix.map_mul, hM, hV, Matrix.mul_smul, Matrix.smul_mul] at h
    have h2 := congrArg ((u⁻¹).1 • ·) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using h2
  have h2 : A₀.map T.ι₀.toAlgHom = (W * M.map (algebraMap k T.P₁) * V₁).map T.ι₁.toAlgHom := by
    rw [Matrix.map_mul, Matrix.map_mul, hM, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
      ← Matrix.map_mul, hW, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  refine ⟨W * M.map (algebraMap k T.P₁) * V₁, h2,
    Matrix.map_injective (T.ι₁.injective (C.res₁_injective k)) ?_⟩
  simp only [Matrix.map_mul, hM]
  rw [h1, h2]
  simp only [Matrix.map_mul, hM]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient

variable {k B : Type u} {F : Type*} [Field k] [CommRing B] [Algebra k B] [Field F] [Algebra k F]
  {a : ℕ} {G : Matrix (Fin a) (Fin a) B} {N : Module.End k (Fin a → k)} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H} {P : AffineTorsor k H B} {v : Fin a → P.rows c}

/-- **The maps that extend over the function field** come from endomorphisms of the bundle. -/
theorem mem_compatibleMaps_iff_exists {σ : Equiv.Perm (Fin n)} (hc : FDComod.IsComatrix (k := k) c)
    (hv : Submodule.span B (Set.range v) = ⊤)
    (hG : ∀ i j, algebraMap B P (G i j) = ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l))
    {φ : B →ₐ[k] F} (hφ : Function.Injective φ) :
    N ∈ compatibleMaps F (columnMap φ G) (columnMap φ G) 1 ↔ ∃ A : Matrix (Fin n) (Fin n) P,
      (LinearMap.toMatrix' N)ᵀ.map (algebraMap k P) * P.rowsMatrix v = P.rowsMatrix v * A := by
  obtain ⟨K, hK⟩ := Matrix.exists_mul_mul_eq_self_of_minors G n
    (AffineTorsor.span_det_gram_eq_top hG hc hv) (AffineTorsor.det_gram_submatrix_eq_zero hG)
  have h (M : Matrix (Fin a) (Fin a) k) : M.map (algebraMap k P) =
      (M.map (algebraMap k B)).map (algebraMap B P) :=
    Matrix.ext fun i j ↦ IsScalarTower.algebraMap_apply k B P _
  simp only [h]
  refine (mem_compatibleMaps_iff hφ hK G).trans (.trans ?_
    (AffineTorsor.exists_gram_iff hc hv hG hK _).symm)
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc, eq_comm (a := G * _)]
  exact and_iff_right (mul_one N)

/-- The maps that come from endomorphisms of the bundle that are orthogonal to the Lie algebra. -/
theorem mem_orthogonalMaps_iff : N ∈ orthogonalMaps P v ↔ ∃ A : Matrix (Fin n) (Fin n) P,
    (LinearMap.toMatrix' N)ᵀ.map (algebraMap k P) * P.rowsMatrix v = P.rowsMatrix v * A ∧
      ∀ ξ : PointDerivation k H,
        (A * (PointDerivation.matrix c ξ).map (algebraMap k P)).trace = 0 :=
  exists_congr fun _ ↦ and_congr AffineTorsor.forall_vecMul_eq_iff Iff.rfl

end BundleQuotient
