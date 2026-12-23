/-
The thickened torus retracts onto its boundary tori.
-/
import Canon.Manifold3.BoundaryTori
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# The retraction of the thickened torus

The projection of the thickened torus `S¹ × (S¹ × [0, 1])` to the torus `S¹ × S¹` is the identity on
both boundary tori. So the classes of curves on these tori can be told apart in the thickened torus.

* `Manifold3.exists_boundaryTori_retraction`: some 3-manifold with two boundary tori has a map to
  the torus `S¹ × S¹` that inverts the parametrisations of both.
-/

namespace Manifold3

open scoped Manifold

/-- Some 3-manifold with two boundary tori, the thickened torus, has a continuous map to the torus
`S¹ × S¹` that inverts the parametrisations of both boundary tori. -/
theorem exists_boundaryTori_retraction :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T : BoundaryTori M 2) (f : C(M, Circle × Circle)), ∀ i x, f (T.torus i x) = x := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 2 ≃ Fin 3, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv, rfl⟩
  let A := Manifold.EuclideanProdOverHalfSpace Manifold.torusCoord
    Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)
  let eA : (Circle × Set.Icc (0 : ℝ) 1) ≃ₜ A := Manifold.ModelChange.homeomorph _ _ _
  let eM : (Circle × A) ≃ₜ Manifold.EuclideanProdOverHalfSpace e he (Circle × A) :=
    Manifold.ModelChange.homeomorph _ _ _
  have hM : (𝓡∂ 3).boundary (Manifold.EuclideanProdOverHalfSpace e he (Circle × A)) =
      eM '' (Set.univ ×ˢ (eA '' (Set.univ ×ˢ {⊥, ⊤}))) := by
    have hA : (𝓡∂ 2).boundary A = eA '' (Set.univ ×ˢ {⊥, ⊤}) := by
      have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq Manifold.torusCoord
        Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)
      rw [h, boundary_product]
      rfl
    have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq e he (Circle × A)
    rw [h, ModelWithCorners.boundary_of_boundaryless_left, hA]
    rfl
  let f : C(Manifold.EuclideanProdOverHalfSpace e he (Circle × A), Circle × Circle) :=
    ⟨fun x => ((eM.symm x).1, (eA.symm (eM.symm x).2).1), by fun_prop⟩
  let h : C(Manifold.EuclideanProdOverHalfSpace e he (Circle × A), Set.Icc (0 : ℝ) 1) :=
    ⟨fun x => (eA.symm (eM.symm x).2).2, by fun_prop⟩
  let lev : Fin 2 → Set.Icc (0 : ℝ) 1 := ![⊥, ⊤]
  let τ : Fin 2 → Circle × Circle → Manifold.EuclideanProdOverHalfSpace e he (Circle × A) :=
    fun i x => eM (x.1, eA (x.2, lev i))
  have hf : ∀ i x, f (τ i x) = x := fun i x => by simp [f, τ]
  have hh : ∀ i x, h (τ i x) = lev i := fun i x => by simp [h, τ]
  refine ⟨_, inferInstance, inferInstance, ⟨τ, fun i => ?_, fun i j hij => ?_, ?_⟩, f, hf⟩
  · have hc : Continuous (τ i) := by fun_prop
    exact (hc.isClosedEmbedding (Function.LeftInverse.injective (hf i))).isEmbedding
  · rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨y, rfl⟩ ⟨z, hz⟩
    have h1 : lev j = lev i := by rw [← hh j z, hz, hh i y]
    have h01 : (⊥ : Set.Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by simpa using congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp_all [lev]
  · rw [hM]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, y, rfl⟩
      refine ⟨_, ⟨(y.2, lev i), ?_, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨⟨w, a⟩, ⟨⟨u, t⟩, rfl | rfl, rfl⟩, rfl⟩
      · exact ⟨0, (w, u), rfl⟩
      · exact ⟨1, (w, u), rfl⟩

end Manifold3
