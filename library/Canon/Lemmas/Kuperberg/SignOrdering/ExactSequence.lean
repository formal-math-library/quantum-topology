/-
The canonical sign-ordering of the circles of a Heegaard diagram, through the exact sequence of the
Lagrangian subspaces.
-/
import Canon.Lemmas.Hennings.SignOrder.Positive
import Canon.Lemmas.Kuperberg.SignOrdering.LagrangianSum
import Canon.Lemmas.Kuperberg.SignOrdering.RealHomology
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.Surface.CurveIntersection.Form

/-!
# The canonical sign-ordering and the exact sequence of the Lagrangian subspaces

The lower and the upper circles of a Heegaard diagram span Lagrangian subspaces `L` and `L'` of the
real homology of the Heegaard surface. The intersection form gives an exact sequence of `L ∩ L'`,
`L ⊕ L'`, the homology and the dual space of `L ∩ L'`, which orients `L ⊕ L'`. The orders of the
circles which are positive for this orientation form the canonical sign-ordering.

## Main results

* `Kuperberg.isLagrangianB_span_tmul_curveClass`: attaching circles span a Lagrangian subspace.
* `Kuperberg.isSignOrdered_iff_exact_sequence`: the canonical sign-ordering is the orientation of
  `L ⊕ L'` which the exact sequence induces.
-/

open AlgebraicTopology FloerTheory.AbsoluteGrading FloerAnalysis HeegaardFloer Module Set
open ExteriorAlgebra (ι ιMulti)
open Supplements.SignOrdering
open SingularHomology (integralH1)
open StandardForms.Blanchfield (curveClass)
open scoped ContDiff Manifold TensorProduct

noncomputable section

namespace Kuperberg

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

section Attaching

variable {a : Fin g → Circle → S} {z : S}

/-- The classes of attaching circles are independent in real homology. -/
theorem linearIndependent_tmul_curveClass (hS : Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z) :
    LinearIndependent ℝ fun i => (1 : ℝ) ⊗ₜ[ℤ] curveClass (circleMap (ha.1 i)) := by
  have := hS.compactSpace
  refine Fintype.linearIndependent_iff.2 fun r hr =>
    Fintype.linearIndependent_iff.1 (linearIndependent_circleClass ℝ ha) r ?_
  have h1 : ∑ i, r i ⊗ₜ[ℤ] curveClass (circleMap (ha.1 i)) = 0 := by
    simpa [TensorProduct.smul_tmul'] using hr
  rw [sum_tmul_curveClass_eq_zero_iff hS] at h1
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := Bruschlinsky.cls_surjective x
  simpa [LinearMap.sum_apply] using h1 f

/-- The classes of attaching circles span a Lagrangian subspace of the real homology. -/
theorem isLagrangianB_span_tmul_curveClass (hS : Surface.IsOfType S g 0 0)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (hoS : ∀ z, oS.toFun z =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Q : LinearMap.BilinForm ℤ (integralH1 S)}
    (hQ : Manifold.IsHomologyIntersectionForm oS Q)
    {e : Basis (Fin g ⊕ Fin g) ℝ (ℝ ⊗[ℤ] integralH1 S)} (he : (Q.baseChange ℝ).IsSymplecticBasis e)
    (ha : IsAttachingFamily a z) : (Q.baseChange ℝ).IsLagrangianB
      (Submodule.span ℝ (range fun i => (1 : ℝ) ⊗ₜ[ℤ] curveClass (circleMap (ha.1 i)))) := by
  have := hS.compactSpace
  have := e.finiteDimensional_of_finite
  have h0 (i j) : Q (curveClass (circleMap (ha.1 i))) (curveClass (circleMap (ha.1 j))) = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · exact Surface.CurveIntersection.apply_self hQ _
    · have h1 (s t) : a i s ≠ a j t := fun h =>
        Set.disjoint_left.1 (ha.2.1 hij) (mem_range_self s) (h ▸ mem_range_self t)
      rw [Surface.CurveIntersection.apply_curveClass_curveClass hS hoS hQ (ha.1 i) (ha.1 j)
        fun s t h => (h1 s t h).elim, algebraicIntersection,
        show {p : Circle × Circle | a i p.1 = a j p.2} = ∅ from
          eq_empty_of_forall_notMem fun p => h1 _ _, finsum_mem_empty]
  refine LinearMap.BilinForm.isLagrangian_of_two_mul_finrank (isAlt_and_nondegenerate he).2
    (fun v hv w hw => ?_) ?_
  · induction hv, hw using Submodule.span_induction₂ with
    | mem_mem v w hv hw =>
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, rfl⟩ := hw
      simp [LinearMap.BilinForm.baseChange_tmul, h0]
    | zero_left w hw => simp
    | zero_right v hv => simp
    | add_left v v' w _ _ _ h h' => simp [h, h']
    | add_right v w w' _ _ _ h h' => simp [h, h']
    | smul_left r v w _ _ h => simp [h]
    | smul_right r v w _ _ h => simp [h]
  · rw [finrank_span_eq_card (linearIndependent_tmul_curveClass hS ha), finrank_eq_card_basis e]
    simp [two_mul]

end Attaching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {c m : ℕ} {H₁ H₂ : Set M} {φ : S → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

/-- **The canonical sign-ordering is the orientation induced by the exact sequence**
`0 → L ∩ L' → L ⊕ L' → H₁(S;ℝ) → (L ∩ L')* → 0` with the maps `v ↦ (v, -v)`, `(v, v') ↦ v + v'` and
`z ↦ (v ↦ v · z)`, by which the source defines it.

The Heegaard surface `H₁ ∩ H₂` is the image of the Riemann surface `S` under `φ`, with the
orientation `oS` and the intersection form `Q`. The classes `x i` and `y i` of the lower and the
upper circles are bases of the Lagrangian subspaces `L` and `L'` of `H₁(S;ℝ)`. The right-hand side
says that `x 0, y 0, x 1, y 1, …` is a positive basis of `L ⊕ L'`: for a basis `k` of `L ∩ L'`,
vectors `u j` of `L ⊕ L'` and classes `w i` over the dual basis of `k`,
* `x 0 ∧ y 0 ∧ x 1 ∧ y 1 ∧ …` is `c` times the product of the vectors `(k i, -k i)` and `u j`;
* the symplectic orientation `e₁ ∧ f₁ ∧ e₂ ∧ f₂ ∧ …` of `H₁(S;ℝ)` is `d` times the product of the
  images of the `u j` and of the `w i`;
* `c` and `d` have the same sign. -/
theorem isSignOrdered_iff_exact_sequence (hφ : IsSurfaceComplexStructure o g H₁ H₂ φ)
    {a b : Fin g → C(Circle, S)}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (φ ∘ a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (φ ∘ b i))
    (h : Manifold3.IsHeegaardCode o H₁ H₂ (fun i => φ ∘ a i) (fun i => φ ∘ b i) lower upper ε)
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (hoS : ∀ z, oS.toFun z =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Q : LinearMap.BilinForm ℤ (integralH1 S)}
    (hQ : Manifold.IsHomologyIntersectionForm oS Q)
    {x y : Fin g → ℝ ⊗[ℤ] integralH1 S} (hx : ∀ i, x i = 1 ⊗ₜ curveClass (a i))
    (hy : ∀ i, y i = 1 ⊗ₜ curveClass (b i)) {L L' : Submodule ℝ (ℝ ⊗[ℤ] integralH1 S)}
    (hL : L = Submodule.span ℝ (range x)) (hL' : L' = Submodule.span ℝ (range y))
    {e : Basis (Fin g ⊕ Fin g) ℝ (ℝ ⊗[ℤ] integralH1 S)}
    (he : ∀ i j, Q.baseChange ℝ (e i) (e j) = Matrix.fromBlocks 0 1 (-1) 0 i j)
    (k : Basis (Fin m) ℝ ↥(L ⊓ L')) :
    IsSignOrdered o H₁ H₂ (fun i => φ ∘ a i) (fun i => φ ∘ b i) ↔
      ∃ (u : Fin (2 * g - m) → (ℝ ⊗[ℤ] integralH1 S) × (ℝ ⊗[ℤ] integralH1 S))
        (w : Fin m → ℝ ⊗[ℤ] integralH1 S) (c d : ℝ), 0 < c * d ∧ (∀ j, u j ∈ L.prod L') ∧
        (∀ i j, Q.baseChange ℝ (k i) (w j) = if i = j then 1 else 0) ∧
        (List.ofFn fun i => ι ℝ (x i, 0) * ι ℝ (0, y i)).prod =
          c • (ιMulti ℝ m (fun i => ((k i).1, -(k i).1)) * ιMulti ℝ (2 * g - m) u) ∧
        (List.ofFn fun i => ι ℝ (e (.inl i)) * ι ℝ (e (.inr i))).prod =
          d • (ιMulti ℝ (2 * g - m) (fun j => (u j).1 + (u j).2) * ιMulti ℝ m w) := by
  subst hL hL'
  have hS := isOfType_of_isSurfaceComplexStructure hφ
  obtain ⟨a', b', z, z', ha', hb', haα, hbβ, hab, hA⟩ := exists_isAttachingFamily_pair h hφ ha hb
  obtain rfl : a' = fun i => ⇑(a i) := funext fun i => funext fun s =>
    hφ.isEmbedding.injective (congrFun (congrFun haα i) s)
  obtain rfl : b' = fun i => ⇑(b i) := funext fun i => funext fun s =>
    hφ.isEmbedding.injective (congrFun (congrFun hbβ i) s)
  obtain rfl : x = fun i => 1 ⊗ₜ curveClass (a i) := funext hx
  obtain rfl : y = fun i => 1 ⊗ₜ curveClass (b i) := funext hy
  have := hS.compactSpace
  have h1 := hasLagrangianSign_iff_exists he (isLagrangianB_span_tmul_curveClass hS hoS hQ he ha')
    (isLagrangianB_span_tmul_curveClass hS hoS hQ he hb')
    (Basis.span (linearIndependent_tmul_curveClass hS ha'))
    (Basis.span (linearIndependent_tmul_curveClass hS hb')) k
  simp only [Basis.span_apply] at h1
  have h2 : intersectionMatrix lower upper ε = Matrix.of fun i j =>
      Q.baseChange ℝ (1 ⊗ₜ curveClass (a i)) (1 ⊗ₜ curveClass (b j)) := by
    ext i j
    rw [intersectionMatrix, Matrix.of_apply, Matrix.of_apply, LinearMap.BilinForm.baseChange_tmul,
      one_mul, zsmul_one, ← Int.cast_sum, hA]
    exact congrArg _ (Surface.CurveIntersection.apply_curveClass_curveClass hS hoS hQ (ha'.1 i)
      (hb'.1 j) (hab i j)).symm
  have h3 (u v : Fin g → ℝ) :
      AreHomologous (H₁ ∩ H₂) (fun i => φ ∘ a i) (fun i => φ ∘ b i) u v ↔
        ∑ j, u j • (1 : ℝ) ⊗ₜ[ℤ] curveClass (a j) = ∑ j, v j • (1 : ℝ) ⊗ₜ[ℤ] curveClass (b j) := by
    rw [← hφ.range_eq, AdditionalLemmas.SignOrder.areHomologous_iff_classSum hφ.isEmbedding ha' hb',
      classSum_eq_classSum_iff]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (sum_tmul_curveClass_eq_iff hS a b u v).symm
  refine .trans ?_ h1
  constructor
  · rintro ⟨c', lower', upper', ε', K, U, V, h', hd, hK, hpos⟩
    rw [AdditionalLemmas.SignOrder.intersectionMatrix_eq_of_isHeegaardCode h h', h2] at hpos
    exact ⟨K, U, V, by rwa [one_mul], fun i hi => (h3 _ _).1 (hK i hi), hpos⟩
  · rintro ⟨K, U, V, hd, hK, hpos⟩
    exact ⟨c, lower, upper, ε, K, U, V, h, by rwa [one_mul] at hd, fun i hi => (h3 _ _).2 (hK i hi),
      by rwa [h2]⟩

end Kuperberg
