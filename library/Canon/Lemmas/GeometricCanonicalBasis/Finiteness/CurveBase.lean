/-
Torsion cohomology of smooth curves over weakly étale bases.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineCharts
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.WeaklyEtaleBase
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance

/-!
# Smooth curves over weakly étale bases

Let `V` be an integrally closed domain with algebraically closed field of fractions and `C` a
`V`-algebra that is étale, or locally étale over a line. For every weakly étale `V`-algebra `B` the
algebra `C ⊗ B` and its base change to the field of fractions have the same cohomology of roots of
unity.
-/

universe u v

open CategoryTheory MonoidalCategory Polynomial TensorProduct Algebra.TensorProduct
  StatementNotions.EtaleCohomology FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {V : Type u}
  [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] [Algebra k V]
  {N : ℕ} (hN : (N : k) ≠ 0) {C : Type u} [CommRing C] [Algebra V C] (B : Type u) [CommRing B]
  [Algebra V B] [Algebra.WeaklyEtale V B]

include hN

/-- The result for curves that are locally étale over a line. -/
theorem isTorsionEquiv_of_isLocallyEtaleOverLine (hC : IsLocallyEtaleOverLine V C) :
    (J.restrictScalars V).IsTorsionEquiv N
      (includeLeft : C ⊗[V] B →ₐ[V] (C ⊗[V] B) ⊗[V] FractionRing V) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  have hNV : IsUnit (N : V) := by simpa using hN.isUnit.map (algebraMap k V)
  let G := (J.restrictScalars V).torsionComplex N
  let α := Functor.whiskerLeft (tensorRight (CommAlgCat.of V B))
    (toTensorRight (CommAlgCat.of V (FractionRing V)))
  have hG (n : ℤ) : IsFlasque (G.X n) := (J.restrictScalars V).isFlasque_torsionComplex N n
  have hG' (n : ℤ) : IsFlasque ((G.cone α).X n) :=
    ((hG (n + 1)).tensorRight _).prod (((hG n).tensorRight _).tensorRight _)
  have h₁ (E : Type u) [CommRing E] [Algebra V E] (hE : IsEtaleOverLine V E) (n : ℤ) :
      HasClassesLE (G.cone α) n 1 (.of V E) := by
    obtain ⟨_, _, _⟩ := hE
    have h := isTorsionEquiv_of_weaklyEtale (J.restrictScalars V) k hN0 hNV E B
    exact hasClassesLE_one_iff.2 ((isExactAt_cone_iff (E := .of V E) α).2
      (FlasqueComplex.isTorsionEquiv_iff.1 h n))
  have h₂ (E : Type u) [CommRing E] [Algebra V E] (a b : E) (hab : IsCoprime a b)
      (hb : ∀ n, HasClassesLE (G.cone α) n 1 (.of V (Localization.Away b)))
      (ha : ∀ n, HasClassesLE (G.cone α) n 1 (.of V (Localization.Away a)))
      (hba : ∀ n, HasClassesLE (G.cone α) n 1
        (.of V (Localization.Away (algebraMap E (Localization.Away b) a)))) (n : ℤ) :
      HasClassesLE (G.cone α) n 1 (.of V E) := by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact .of_isCoprime hG' hab (hb _) (ha _) (hba _)
  have h₃ := hC.induction (Q := fun E _ _ ↦ ∀ n, HasClassesLE (G.cone α) n 1 (.of V E)) h₁ h₂
  refine FlasqueComplex.isTorsionEquiv_iff.2 fun n ↦ ?_
  exact (isExactAt_cone_iff (E := .of V C) α).1 (hasClassesLE_one_iff.1 (h₃ n))

omit [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] in
/-- Homotopy invariance for algebras over `V`. -/
theorem isTorsionEquiv_of_algEquiv_tensor {A A' : Type u} [CommRing A] [Algebra V A] [CommRing A']
    [Algebra V A'] (e : V[X] ⊗[V] A ≃ₐ[V] A') {f : A →ₐ[V] A'}
    (h : f = e.toAlgHom.comp includeRight) : (J.restrictScalars V).IsTorsionEquiv N f := by
  let : Algebra k A := Algebra.compHom A (algebraMap k V)
  have : IsScalarTower k V A := .of_algebraMap_eq' rfl
  have h₁ : (J.restrictScalars V).IsTorsionEquiv N (CAlgHom : A →ₐ[V] A[X]) :=
    FlasqueComplex.isTorsionEquiv_restrictScalars_iff.2 (J.isTorsionEquiv_CAlgHom hN A)
  let e' := ((polyEquivTensor V A).trans (Algebra.TensorProduct.comm V A V[X])).trans e
  convert (FlasqueComplex.isTorsionEquiv_algEquiv e').comp h₁
  rw [h]
  exact AlgHom.ext fun a ↦ by simp [e']

omit [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)]
  [Algebra.WeaklyEtale V B] in
/-- An algebra and the line over it have the same cohomology also after a base change. -/
theorem isTorsionEquiv_of_line {E : Type u} [CommRing E] [Algebra V E]
    (e : V[X] ⊗[V] C ≃ₐ[V] E) (K : Type u) [CommRing K] [Algebra V K]
    (h : (J.restrictScalars V).IsTorsionEquiv N (includeLeft : E ⊗[V] B →ₐ[V] (E ⊗[V] B) ⊗[V] K)) :
    (J.restrictScalars V).IsTorsionEquiv N
      (includeLeft : C ⊗[V] B →ₐ[V] (C ⊗[V] B) ⊗[V] K) := by
  let i : C →ₐ[V] E := e.toAlgHom.comp includeRight
  let e₁ : V[X] ⊗[V] (C ⊗[V] B) ≃ₐ[V] E ⊗[V] B :=
    (Algebra.TensorProduct.assoc V V V V[X] C B).symm.trans (Algebra.TensorProduct.congr e .refl)
  have h₁ := isTorsionEquiv_of_algEquiv_tensor J hN e₁
    (f := Algebra.TensorProduct.map i (.id V B)) (by ext <;> simp [e₁, i, ← one_def])
  let e₂ : V[X] ⊗[V] ((C ⊗[V] B) ⊗[V] K) ≃ₐ[V] (E ⊗[V] B) ⊗[V] K :=
    (Algebra.TensorProduct.assoc V V V V[X] (C ⊗[V] B) K).symm.trans
      (Algebra.TensorProduct.congr e₁ .refl)
  have h₂ := isTorsionEquiv_of_algEquiv_tensor J hN e₂
    (f := Algebra.TensorProduct.map (Algebra.TensorProduct.map i (.id V B)) (.id V K))
    (by ext <;> simp [e₂, e₁, i, ← one_def])
  refine h₂.of_comp_left ?_
  rw [Algebra.TensorProduct.map_comp_includeLeft]
  exact h.comp h₁

/-- The result for étale algebras. -/
theorem isTorsionEquiv_of_etale [Algebra.Etale V C] :
    (J.restrictScalars V).IsTorsionEquiv N
      (includeLeft : C ⊗[V] B →ₐ[V] (C ⊗[V] B) ⊗[V] FractionRing V) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  have hNV : IsUnit (N : V) := by simpa using hN.isUnit.map (algebraMap k V)
  exact isTorsionEquiv_of_line J hN B .refl (FractionRing V)
    (isTorsionEquiv_of_weaklyEtale (J.restrictScalars V) k hN0 hNV (V[X] ⊗[V] C) B)

end ComparisonTheorems.GeometricCanonicalBasis
