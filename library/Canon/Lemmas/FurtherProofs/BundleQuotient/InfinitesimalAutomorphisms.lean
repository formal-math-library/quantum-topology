/-
Endomorphisms and infinitesimal automorphisms of the members of a universal family.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.AdjointPart
import Canon.Lemmas.FurtherProofs.BundleQuotient.AdjointSections
import Canon.Lemmas.FurtherProofs.BundleQuotient.EndomorphismMatrices
import Canon.Lemmas.FurtherProofs.BundleQuotient.OrthogonalMaps

/-!
# Endomorphisms and infinitesimal automorphisms

The group of invertible matrices in blocks acts on the universal family with a frame in blocks. An
endomorphism of the bundle of a member is the sum of an infinitesimal automorphism of the member,
an element of the Lie algebra of the stabiliser, and an endomorphism that is orthogonal to the Lie
algebra of the structure group.

## Main results

* `BundleQuotient.Setting.IsUniversal.finrank_lieStabilizer_add_le`,
  `BundleQuotient.Setting.IsUniversal.finrank_compatibleMaps_le`: the dimensions.
-/

noncomputable section

open HopfAlgebra Matrix Module RightComodule TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C k} {n a : ℕ} {c : Fin n → Fin n → H} {m : ℤ}

/-- A global section that vanishes on the first chart vanishes. -/
theorem eq_zero_of_fst_eq_zero {w : T.P₀.rows c × T.P₁.rows c} (hw : w ∈ T.sections c m)
    (h : w.1 = 0) : w = 0 := by
  refine Prod.ext h (Subtype.ext (funext fun j ↦ T.ι₁.injective (C.res₁_injective k) ?_))
  have h1 := sub_eq_zero.1 (LinearMap.mem_ker.1 hw)
  rw [h, map_zero] at h1
  have h2 := congrArg ((↑(C.coord k ^ m)⁻¹ : k ⊗[k] C.A) • ·) h1.symm
  rw [smul_smul, Units.inv_mul, one_smul, smul_zero] at h2
  exact (congrFun (congrArg Subtype.val h2) j).trans (map_zero _).symm

/-- A matrix that takes the members of a frame to sections that vanish on the first chart
vanishes. -/
theorem IsFrame.eq_zero_of_map_mul_eq_zero {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hw : T.IsFrame c m w) {X : Matrix (Fin a) (Fin a) k}
    (h : Xᵀ.map (algebraMap k T.P₀) * T.P₀.rowsMatrix (fun j ↦ (w j).1) = 0) : X = 0 := by
  refine Matrix.ext fun i j ↦ congrFun (hw.eq_of_sum_smul_eq (r := fun i ↦ X i j) (r' := 0) ?_) i
  have h1 : ∑ i, X i j • w i = 0 := eq_zero_of_fst_eq_zero
    (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (hw.mem i)) <| by
      refine Prod.fst_sum.trans (Subtype.ext (funext fun l ↦ ?_))
      refine Eq.trans ?_ (congrFun (congrFun h j) l)
      simp [Matrix.mul_apply, AffineTorsor.rowsMatrix, Algebra.smul_def]
  simpa using h1

variable [Algebra.FiniteType k H] {d : ℕ} {e e' : Module.Basis (Fin d) k (adjointComodule k H)}

/-- The part of an endomorphism of the bundle in the adjoint bundle. -/
theorem exists_section_trace_eq (he : IsTraceDual c e e') (hc : FDComod.IsComatrix (k := k) c)
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hw : ∀ i, w i ∈ T.sections c m)
    (hgen : T.IsGenerating w) {M : Matrix (Fin a) (Fin a) k} {A : Matrix (Fin n) (Fin n) T.P₀}
    (hA : M.map (algebraMap k T.P₀) * T.P₀.rowsMatrix (fun i ↦ (w i).1) =
      T.P₀.rowsMatrix (fun i ↦ (w i).1) * A) : ∃ σ : T.sections (adjointCoeff e) 0, ∀ l,
      (A * (PointDerivation.matrix c (e' l)).map (algebraMap k T.P₀)).trace =
        (σ.1.1 : Fin d → T.P₀) l := by
  obtain ⟨A₁, h01, hA₁⟩ := T.exists_matrix_snd hc hw hgen hA
  refine ⟨⟨(⟨_, he.mem_rows hc (AffineTorsor.comatrix_mul_map_coact hc hgen.1 hA)⟩,
    ⟨_, he.mem_rows hc (AffineTorsor.comatrix_mul_map_coact hc hgen.2 hA₁)⟩), ?_⟩, fun l ↦ rfl⟩
  have key {Q Q' : Type u} [CommRing Q] [Algebra k Q] [CommRing Q'] [Algebra k Q']
      (f : Q →ₐ[k] Q') (A : Matrix (Fin n) (Fin n) Q) (E : Matrix (Fin n) (Fin n) k) :
      f (A * E.map (algebraMap k Q)).trace = (A.map f * E.map (algebraMap k Q')).trace := by
    rw [AddMonoidHom.map_trace, Matrix.map_mul]
    exact congrArg (fun X ↦ (A.map f * X).trace) (Matrix.ext fun i j ↦ f.commutes _)
  refine LinearMap.mem_ker.2 (sub_eq_zero.2 ?_)
  rw [zpow_zero, Units.val_one, one_smul]
  refine Subtype.ext (funext fun l ↦ (key _ _ _).trans ?_)
  rw [h01]
  exact (key _ _ _).symm

end ClassicalLanglands.BunG.TwoChartTorsor

/-- A section of the adjoint bundle that acts on sections by a matrix. -/
theorem HopfAlgebra.AffineTorsor.map_mul_rowsMatrix_eq {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing B] [Algebra k B] {n a d : ℕ}
    {c : Fin n → Fin n → H} {P : AffineTorsor k H B} {v : Fin a → P.rows c}
    {e : Module.Basis (Fin d) k (adjointComodule k H)} (hc : FDComod.IsComatrix (k := k) c)
    {σ : P.rows (adjointCoeff e)} {X : Matrix (Fin a) (Fin a) k}
    (h : ∀ j, P.adjointAction e hc σ (v j) = ∑ i, X i j • v i) :
    Xᵀ.map (algebraMap k P) * P.rowsMatrix v = P.rowsMatrix v * P.adjointMatrix e c σ := by
  ext j l
  have h1 := congrFun (P.adjointAction_eq_vecMul e hc σ (v j)) l
  rw [h] at h1
  refine Eq.trans ?_ h1
  simp [Matrix.mul_apply, rowsMatrix, Algebra.smul_def]

namespace BundleQuotient.Setting.IsUniversal

variable {k H B L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k} [CommRing B]
  [Algebra k B] {V : TwoChartTorsor H C B} {v : Fin D.a → V.P₀.rows D.c × V.P₁.rows D.c}
  [CommRing L] [HopfAlgebra k L] {g : Fin D.a → Fin D.a → L} {P : RightComodule k L B}
  {hP : P.IsAlgebraCoaction} {x : B →ₐ[k] k} {T : TwoChartTorsor H C k}
  (h : TwoChartTorsor.Hom x V T)

/-- Infinitesimal automorphisms act on the first chart by the adjoint bundle. -/
theorem exists_adjointMatrix {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))
    (hV : D.IsUniversal l V v) (hg : IsBlockLinear k D.frameBlock g)
    (hact : D.IsFrameAction V v g hP) {N : Module.End k (Fin D.a → k)}
    (hN : N ∈ stabilizerMaps g P x) :
    ∃ σ : Fin d → T.P₀, (LinearMap.toMatrix' N)ᵀ.map (algebraMap k T.P₀) *
      T.P₀.rowsMatrix (fun j ↦ (h.mapPair (v j)).1) =
        T.P₀.rowsMatrix (fun j ↦ (h.mapPair (v j)).1) * T.P₀.adjointMatrix e D.c σ := by
  obtain ⟨σ, hσ⟩ := (hV.mem_stabilizerMaps_iff h e hg hact).1 hN
  exact ⟨_, AffineTorsor.map_mul_rowsMatrix_eq D.isComatrix fun j ↦
    (congrArg Prod.fst (hσ j)).trans Prod.fst_sum⟩

variable {F : Type*} [Field F] [Algebra k F] {φ : k ⊗[k] C.A₀ →ₐ[k] F} {G₀ G₁}

/-- **The infinitesimal automorphisms of a member** and the endomorphisms that are orthogonal to the
Lie algebra are independent endomorphisms. -/
theorem finrank_lieStabilizer_add_le (hV : D.IsUniversal l V v)
    (hg : IsBlockLinear k D.frameBlock g) (hact : D.IsFrameAction V v g hP)
    (ht : (FDComod.ofMatrix D.c D.isComatrix).traceForm.Nondegenerate)
    (hG : V.IsGram D.σ v G₀ G₁) (hφ : Function.Injective φ) :
    finrank k (P.lieStabilizer x.toLinearMap) +
      finrank k (orthogonalMaps T.P₀ fun j ↦ (h.mapPair (v j)).1) ≤
    finrank k (compatibleMaps F
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀))))
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀)))) 1) := by
  have hw := hV.isThetaFrame.map h
  have hgen := TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hw.surjective_cech hw.isFrame
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨e', he⟩ := exists_isTraceDual e D.isComatrix ht
  have h1 : stabilizerMaps g P x ⊓ orthogonalMaps T.P₀ (fun j ↦ (h.mapPair (v j)).1) = ⊥ := by
    refine eq_bot_iff.2 fun N hN ↦ ?_
    obtain ⟨σ, hσ⟩ := hV.exists_adjointMatrix h e hg hact hN.1
    obtain ⟨A, hA, hA'⟩ := mem_orthogonalMaps_iff.1 hN.2
    obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin D.n) (Fin D.a) T.P₀,
        W * T.P₀.rowsMatrix (fun j ↦ (h.mapPair (v j)).1) = 1 :=
      T.P₀.exists_rowsMatrix_leftInverse D.isComatrix hgen.1
    have h1 : A = T.P₀.adjointMatrix e D.c σ := by
      have h1 : T.P₀.rowsMatrix (fun j ↦ (h.mapPair (v j)).1) * A = _ := hA.symm.trans hσ
      have h2 := congrArg (W * ·) h1
      simpa only [← Matrix.mul_assoc, hW, Matrix.one_mul] using h2
    have h2 : σ = 0 := funext fun l ↦
      (he.trace_adjointMatrix_mul σ l).symm.trans (h1 ▸ hA' (e' l))
    have h3 : T.P₀.adjointMatrix e D.c 0 = 0 := Finset.sum_eq_zero fun l _ ↦ zero_smul _ _
    rw [h2, h3, Matrix.mul_zero] at hσ
    exact LinearMap.toMatrix'.injective
      ((hw.isFrame.eq_zero_of_map_mul_eq_zero hσ).trans (map_zero _).symm)
  rw [← finrank_stabilizerMaps hg, ← Submodule.finrank_sup_add_finrank_inf_eq, h1, finrank_bot,
    add_zero]
  refine Submodule.finrank_mono (sup_le (fun N hN ↦ ?_) fun N hN ↦ ?_) <;>
    rw [mem_compatibleMaps_iff_exists D.isComatrix hgen.1 (hG.map h).1 hφ]
  · obtain ⟨σ, hσ⟩ := hV.exists_adjointMatrix h e hg hact hN
    exact ⟨_, hσ⟩
  · obtain ⟨A, hA, -⟩ := mem_orthogonalMaps_iff.1 hN
    exact ⟨A, hA⟩

/-- **Every endomorphism of the bundle** is the sum of an infinitesimal automorphism and an
endomorphism that is orthogonal to the Lie algebra. -/
theorem finrank_compatibleMaps_le (hV : D.IsUniversal l V v) (hg : IsBlockLinear k D.frameBlock g)
    (hact : D.IsFrameAction V v g hP)
    (ht : (FDComod.ofMatrix D.c D.isComatrix).traceForm.Nondegenerate)
    (hG : V.IsGram D.σ v G₀ G₁) (hφ : Function.Injective φ) :
    finrank k (compatibleMaps F
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀))))
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀)))) 1) ≤
    finrank k (orthogonalMaps T.P₀ fun j ↦ (h.mapPair (v j)).1) +
      finrank k (P.lieStabilizer x.toLinearMap) := by
  have hw := hV.isThetaFrame.map h
  have hgen := TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hw.surjective_cech hw.isFrame
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨e', he⟩ := exists_isTraceDual e D.isComatrix ht
  rw [← finrank_stabilizerMaps hg]
  refine (Submodule.finrank_mono fun N hN ↦ ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  obtain ⟨A, hA⟩ := (mem_compatibleMaps_iff_exists D.isComatrix hgen.1 (hG.map h).1 hφ).1 hN
  obtain ⟨σ, hσ⟩ := TwoChartTorsor.exists_section_trace_eq he D.isComatrix hw.isFrame.mem hgen hA
  obtain ⟨ξ, hξ, hξσ⟩ := hV.exists_mem_lieStabilizer h e hg hact σ
  have hN' : Matrix.toLin' (PointDerivation.matrix g ξ) ∈ stabilizerMaps g P x := ⟨ξ, hξ, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, mem_orthogonalMaps_iff.2 ⟨_, ?_, he.trace_sub_mul hσ⟩, _, hN',
    sub_add_cancel _ _⟩
  have h1 := AffineTorsor.map_mul_rowsMatrix_eq (X := PointDerivation.matrix g ξ) D.isComatrix
    fun j ↦ (congrArg Prod.fst (hξσ j)).trans Prod.fst_sum
  rw [map_sub, LinearMap.toMatrix'_toLin', Matrix.transpose_sub, Matrix.map_sub _ (map_sub _),
    Matrix.sub_mul, Matrix.mul_sub]
  exact congrArg₂ (· - ·) hA h1

end BundleQuotient.Setting.IsUniversal
