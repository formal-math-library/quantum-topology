import Canon.Lemmas.FloerLinks.Webster.ClassEuler
import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Classes under functors that are linear on Euler characteristics

A functor whose Euler characteristics depend linearly on those of the object, through values at
the triples, maps classes by every linear map that sends the vectors of the triples to elements
with these values.

## Main results

* `FloerLinks.Webster.isClass_baseChange_of_linear`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
  {r' : Fin m → (I → ℕ) × Bool}

/-- A functor that is linear on Euler characteristics maps classes by a linear map that takes the
vector of each triple to an element with the values of that triple. -/
theorem isClass_baseChange_of_linear (hD : (D : ℤ) = C.index)
    (f : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V →ₗ[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (rowObj col.obj r')).obj.V)
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r'))
    (val : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν →
      ∀ μ : Multiset I, StendhalTriple (labels C w r') μ → QSeries)
    (hval : ∀ ν t, ∃ b : ∀ μ : Multiset I, StendhalTriple (labels C w r') μ → QSeries,
      {μ | ∃ u, b μ u ≠ 0}.Finite ∧
      (∀ μ s, val ν t μ s = ∑ u, b μ u * gram C Q D (labels C w r') s u) ∧
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] f (projectiveVector col r t) : Completion col r') =
        ∑ᶠ μ, ∑ᶠ u, (b μ u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' u : Completion col r'))
    (hlin : ∀ (X : Cat C Q D (labels C w r))
      (a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries),
      {ν | ∃ t, a ν t ≠ 0}.Finite →
      (∀ ν s, eulerSeries s (X ν) = ∑ t, a ν t * gram C Q D (labels C w r) s t) →
      ∀ μ s, eulerSeries s (Φ.obj X μ) = ∑ᶠ ν, ∑ t, a ν t * val ν t μ s)
    (X : Cat C Q D (labels C w r)) (x : Completion col r) (hx : IsClass Q D col X x) :
    IsClass Q D col (Φ.obj X)
      ((LinearMap.baseChange QSeries f : Completion col r →ₗ[QSeries] Completion col r') x) := by
  classical
  obtain ⟨a, hfin, hco, rfl⟩ := (isClass_iff_of_eq_index hD).1 hx
  choose b hbfin hbval hbf using hval
  let F := hfin.toFinset
  have hF : ∀ ν ∉ F, ∀ t, a ν t = 0 := fun ν hν t => by
    by_contra h
    exact hν (hfin.mem_toFinset.2 ⟨t, h⟩)
  have ha : ∀ ν s, eulerSeries s (X ν) = ∑ t, a ν t * gram C Q D (labels C w r) s t :=
    fun ν s => HahnSeries.ext (funext fun j => by
      have h := hco ν s j
      rw [finsum_eq_sum_of_fintype] at h
      exact h.symm)
  let a' : ∀ μ : Multiset I, StendhalTriple (labels C w r') μ → QSeries :=
    fun μ u => ∑ ν ∈ F, ∑ t, a ν t * b ν t μ u
  let G : Finset (Multiset I) := F.biUnion fun ν =>
    Finset.univ.biUnion fun t => (hbfin ν t).toFinset
  have hG : ∀ ν ∈ F, ∀ t, ∀ μ ∉ G, ∀ u, b ν t μ u = 0 := fun ν hν t μ hμ u => by
    by_contra h
    exact hμ (Finset.mem_biUnion.2 ⟨ν, hν, Finset.mem_biUnion.2
      ⟨t, Finset.mem_univ t, (hbfin ν t).mem_toFinset.2 ⟨u, h⟩⟩⟩)
  have ha' : ∀ μ ∉ G, ∀ u, a' μ u = 0 := fun μ hμ u =>
    Finset.sum_eq_zero fun ν hν => Finset.sum_eq_zero fun t _ => by rw [hG ν hν t μ hμ u, mul_zero]
  refine (isClass_iff_of_eq_index hD).2
    ⟨a', G.finite_toSet.subset fun μ ⟨u, hu⟩ => ?_, fun μ s j => ?_, ?_⟩
  · by_contra h
    exact hu (ha' μ h u)
  · rw [finsum_eq_sum_of_fintype]
    refine (congrArg (fun g : QSeries => QSeries.coeff g j) ?_).trans (coeff_eulerSeries s _ j)
    rw [hlin X a hfin ha μ s, finsum_eq_sum_of_support_subset _ (s := F) fun ν hν => by
      by_contra h
      exact hν (Finset.sum_eq_zero fun t _ => by rw [hF ν h t, zero_mul])]
    simp only [a', Finset.sum_mul, hbval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
  · let g : Completion col r →ₗ[QSeries] Completion col r' := LinearMap.baseChange QSeries f
    show g _ = _
    have hl : (∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) =
        ∑ ν ∈ F, ∑ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) := by
      rw [finsum_eq_sum_of_support_subset _ (s := F) fun ν hν => by
        by_contra h
        exact hν (finsum_eq_zero_of_forall_eq_zero fun t => by
          rw [hF ν h t]
          exact TensorProduct.zero_tmul _ _)]
      exact Finset.sum_congr rfl fun ν _ => finsum_eq_sum_of_fintype _
    rw [hl, finsum_eq_sum_of_support_subset _ (s := G) fun μ hμ => by
      by_contra h
      exact hμ (finsum_eq_zero_of_forall_eq_zero fun u => by
        rw [ha' μ h u]
        exact TensorProduct.zero_tmul _ _)]
    simp only [finsum_eq_sum_of_fintype]
    have key : ∀ ν ∈ F, ∀ t,
        g (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
          ∑ μ ∈ G, ∑ u, ((a ν t * b ν t μ u) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' u :
            Completion col r') := by
      intro ν hν t
      have h := hbf ν t
      rw [finsum_eq_sum_of_support_subset _ (s := G) fun μ hμ => by
        by_contra hc
        exact hμ (finsum_eq_zero_of_forall_eq_zero fun u => by
          rw [hG ν hν t μ hc u]
          exact TensorProduct.zero_tmul _ _)] at h
      simp only [finsum_eq_sum_of_fintype] at h
      have h2 : g (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
          a ν t • ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] f (projectiveVector col r t) :
            Completion col r') := by
        show (LinearMap.baseChange QSeries f) (a ν t ⊗ₜ[ℤ[T;T⁻¹]] _) = _
        rw [LinearMap.baseChange_tmul]
        exact ((TensorProduct.smul_tmul' _ _ _).trans
          (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] _) (mul_one _))).symm
      rw [h2, h, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ => TensorProduct.smul_tmul' _ _ _
    refine (map_sum g _ F).trans ((Finset.sum_congr rfl fun ν hν => (map_sum g _ _).trans
      (Finset.sum_congr rfl fun t _ => key ν hν t)).trans ?_)
    refine ((Finset.sum_congr rfl fun ν _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun μ _ => ?_)
    refine ((Finset.sum_congr rfl fun ν _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun u _ => ?_)
    exact (Finset.sum_congr rfl fun ν _ => (TensorProduct.sum_tmul _ _ _).symm).trans
      (TensorProduct.sum_tmul F (fun ν => ∑ t, a ν t * b ν t μ u) _).symm

end FloerLinks.Webster
