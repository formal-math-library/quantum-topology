/-
Operators on the slices of the ends of an orbifold as terms of an operator of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndForm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Layered

/-!
# The index of operators with terms on the slices

Let an operator of Dirac type over an orbifold with ends have the form `d/dt + D` on the ends, and
add bounded symmetric operators `K` on the slices of the ends.  It is Fredholm if the operators
`D + K` have no kernel.  The index changes with the operators `K` by the spectral flow of `D + K`.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.isFredholm_sum`: the operators are Fredholm.
* `FurtherProofs.Orbifold.IsParallelSymbol.index_sum_sub_index_sum`: the index and the flow.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)
open FarTopology.InstantonClosed (boundedFlow compactResolvent_perturbed perturbed perturbed_zero
  zero_mem_symmOps)

noncomputable section

namespace FurtherProofs.Orbifold

section Abstract

variable {κ : Type*} [DecidableEq κ] {α β : κ → Type*}

/-- A function of families changes by the sum of its changes at the single indices. -/
private theorem sub_eq_sum_of_update [Fintype κ] {P : ∀ k, α k → Prop} (f : (∀ k, α k) → ℤ)
    (g : ∀ k, α k → α k → ℤ)
    (hf : ∀ a, (∀ k, P k (a k)) → ∀ k b, P k b → f (Function.update a k b) - f a = g k (a k) b)
    {a b : ∀ k, α k} (ha : ∀ k, P k (a k)) (hb : ∀ k, P k (b k)) :
    f b - f a = ∑ k, g k (a k) (b k) := by
  have key (s : Finset κ) : f (s.piecewise b a) - f a = ∑ k ∈ s, g k (a k) (b k) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty, sub_self, Finset.sum_empty]
    | insert k s hk ih =>
      have h1 := hf (s.piecewise b a) (fun l => by
        by_cases hl : l ∈ s
        · exact (Finset.piecewise_eq_of_mem s b a hl).symm ▸ hb l
        · exact (Finset.piecewise_eq_of_notMem s b a hl).symm ▸ ha l) k (b k) (hb k)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hk] at h1
      rw [Finset.piecewise_insert, Finset.sum_insert hk, ← ih, ← h1, sub_add_sub_cancel]
  rw [← key, Finset.piecewise_univ]

/-- Relations between two families after a change at one index. -/
private theorem forall_update {P : ∀ k, α k → β k → Prop} {f : ∀ k, α k} {g : ∀ k, β k}
    (h : ∀ k, P k (f k) (g k)) {k : κ} {a : α k} {b : β k} (hab : P k a b) (l : κ) :
    P l (Function.update f k a l) (Function.update g k b l) := by
  rcases eq_or_ne l k with rfl | hl
  · rwa [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    exact h l

/-- Sections with support far out. -/
private theorem ae_eq_zero_of_tsupport {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Zero V] {τ : X → ℝ} {u f : X → V} (hf : f =ᵐ[μ] u)
    (hs : tsupport u ⊆ {x | 1 < τ x}) : ∀ᵐ x ∂μ, τ x ≤ 1 → f x = 0 := by
  filter_upwards [hf] with x h1 hx
  exact h1.trans (image_eq_zero_of_notMem_tsupport fun h2 => (hs h2).not_ge hx)

/-- The negative operator with the negative term. -/
private theorem perturbed_neg_smul {Z 𝓗 : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] (j A : Z →L[ℝ] 𝓗) (K : 𝓗 →L[ℝ] 𝓗) :
    perturbed j (-A) ((-1 : ℝ) • K) = -perturbed j A K :=
  ContinuousLinearMap.ext fun a => by
    show -A a + (-1 : ℝ) • K (j a) = -(A a + K (j a))
    rw [neg_one_smul, neg_add]

end Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {T : MetricFrame I X (n + 1)} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {γ : Fin (n + 1) → V →L[ℝ] W} {κ : Type*} [Fintype κ]

omit [I.Boundaryless] in
/-- Terms of order zero are added. -/
theorem MetricBundle.diracOperator_add (A B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) :
    F.diracOperator γ (A + B) = F.diracOperator γ A + B ∘L F.jetValue := by
  refine ContinuousLinearMap.ext fun a => (F.diracOperator_eq_add a).trans ?_
  exact (add_assoc _ _ _).symm.trans
    (congrArg (· + B (F.jetValue a)) (F.diracOperator_eq_add (B := A) a).symm)

omit [I.Boundaryless] in
/-- One term of a sum is changed. -/
private theorem diracOperator_sum_update [DecidableEq κ]
    (C : κ → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) (k : κ)
    (C₁ : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) :
    F.diracOperator γ (∑ l, Function.update C k C₁ l) =
      F.diracOperator γ (∑ l, Function.update C k 0 l) + C₁ ∘L F.jetValue := by
  refine (congrArg (F.diracOperator γ) ?_).trans (F.diracOperator_add _ _)
  rw [Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sum_update_of_mem (Finset.mem_univ k),
    zero_add, add_comm C₁]

variable [FiniteDimensional ℝ W] {F' : MetricBundle T W}

omit [I.Boundaryless] in
/-- The negative formal adjoint. -/
private theorem neg_formalAdjoint_sum (C : κ → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume)
    (J : F'.jets) : (-F'.formalAdjoint γ 0 +
      (∑ k, (-1 : ℝ) • ContinuousLinearMap.adjoint (C k)) ∘L F'.jetValue) J =
        -F'.formalAdjoint γ (∑ k, C k) J := by
  have h1 : ∑ k, (-1 : ℝ) • ContinuousLinearMap.adjoint (C k) =
      -ContinuousLinearMap.adjoint (∑ k, C k) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => neg_one_smul ℝ (ContinuousLinearMap.adjoint (C k))
  rw [h1, MetricBundle.formalAdjoint_eq_add, neg_add]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S} {β : Fin n → S →L[ℝ] S} {τ : X → ℝ}
  {Φ : κ → T.End J} {F₁ : ∀ k, MetricBundle (Φ k).frame S} [T2Space X]
  (hγ : IsParallelSymbol F F' γ) (hγ' : PropertyP.IsDiracSymbol γ) (h : IsEndSystem τ Φ)
  (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ)
  (hσ : ∀ p, σ (γ 0 p) = ρ p) (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β)
  (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
  {K K' : ∀ k, Lp S 2 (Φ k).frame.volume →L[ℝ] Lp S 2 (Φ k).frame.volume}
  {C C' : κ → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
include hγ hγ' h hF hF' hσ hβ hσβ

/-- **Operators on the slices without kernel** give Fredholm operators. -/
theorem IsParallelSymbol.isFredholm_sum
    (hC : ∀ k, PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      (K k) (C k))
    (hinj : ∀ k, Function.Injective (perturbed (F₁ k).jetValue
      ((Φ k).sign • (F₁ k).diracOperator β 0) (K k))) :
    IsFredholm (F.diracOperator γ (∑ k, C k)) := by
  have hEO (k : κ) := hγ.isEndOperator_product hγ' (hF k) (hF' k) hσ (hβ k) hσβ
  have hcr (k : κ) := compactResolvent_sign_smul hγ' hσ hσβ (hβ k)
  obtain ⟨N, hN⟩ := h.exists_isCurvatureBound hF
  obtain ⟨N', hN'⟩ := h.exists_isCurvatureBound hF'
  obtain ⟨c, hc⟩ := h.exists_norm_le (fun k => compactResolvent_perturbed (hcr k) (hC k).symm) hinj
    (h.isEndOperator_add_sum hC fun k => (hEO k).1)
  have hC' (k : κ) := ((hC k).adjoint ((Φ k).isProductMap_product ρ)
    ((Φ k).isProductMap_product ((Φ k).turn σ))).smul (-1)
  have hinj' (k : κ) : Function.Injective (perturbed (F₁ k).jetValue
      (-((Φ k).sign • (F₁ k).diracOperator β 0)) ((-1 : ℝ) • K k)) := by
    rw [perturbed_neg_smul]
    exact neg_injective.comp (hinj k)
  obtain ⟨c', hc'⟩ := h.exists_norm_le (fun k => compactResolvent_perturbed
    (PropertyP.compactResolvent_neg (hcr k)) (hC' k).symm) hinj'
      (h.isEndOperator_add_sum hC' fun k => (hEO k).2)
  have h1 (J : F.jets) : (F.diracOperator γ 0 + (∑ k, C k) ∘L F.jetValue) J =
      F.diracOperator γ (∑ k, C k) J := (MetricBundle.diracOperator_eq_add J).symm
  refine (hγ.isFredholm hγ' hN h.isExhaustion hN' (h.isLayered_sum hC) (R := 1) (C := max c c')
    (fun J u hJ _ hs => ?_) fun J u hJ _ hs => ?_).1
  · have h2 := hc J (ae_eq_zero_of_tsupport hJ.fst_ae_eq hs)
    rw [h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h2 := hc' J (ae_eq_zero_of_tsupport hJ.fst_ae_eq hs)
    rw [neg_formalAdjoint_sum, norm_neg] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- The operator with the terms of the other ends. -/
private theorem isEndOperator_update [DecidableEq κ]
    (hC : ∀ k, PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      (K k) (C k)) (k : κ) :
    PropertyP.IsEndOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      (F₁ k).jetValue ((Φ k).sign • (F₁ k).diracOperator β 0) F.jetValue
        (F.diracOperator γ (∑ l, Function.update C k 0 l)) := by
  have h0 : PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ)) 0
      (0 : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) :=
    ⟨zero_mem_symmOps, fun v f u => by simp, fun z u _ => by simp⟩
  have h1 := h.isEndOperator_add_sum (forall_update hC h0) (fun l =>
    (hγ.isEndOperator_product hγ' (hF l) (hF' l) hσ (hβ l) hσβ).1) k
  rw [Function.update_self, perturbed_zero] at h1
  have h2 : F.diracOperator γ (∑ l, Function.update C k 0 l) =
      F.diracOperator γ 0 + (∑ l, Function.update C k 0 l) ∘L F.jetValue :=
    ContinuousLinearMap.ext fun a => F.diracOperator_eq_add a
  rw [h2]
  exact h1

/-- The index changes with the operators on the slices of one end. -/
private theorem index_update [DecidableEq κ]
    (hC : ∀ k, PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      (K k) (C k))
    (hinj : ∀ k, Function.Injective (perturbed (F₁ k).jetValue
      ((Φ k).sign • (F₁ k).diracOperator β 0) (K k))) (k : κ)
    {K₀ : Lp S 2 (Φ k).frame.volume →L[ℝ] Lp S 2 (Φ k).frame.volume}
    {C₀ : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
    (hC₀ : PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ)) K₀ C₀)
    (hinj₀ : Function.Injective (perturbed (F₁ k).jetValue
      ((Φ k).sign • (F₁ k).diracOperator β 0) K₀)) :
    (F.diracOperator γ (∑ l, Function.update C k C₀ l)).toLinearMap.index -
        (F.diracOperator γ (∑ l, C l)).toLinearMap.index =
      boundedFlow (F₁ k).jetValue ((Φ k).sign • (F₁ k).diracOperator β 0) (K k) K₀ := by
  have h1 := PropertyP.index_sub_index_eq_boundedFlow (compactResolvent_sign_smul hγ' hσ hσβ (hβ k))
    ((Φ k).isProductMap_product ρ) ((Φ k).isProductMap_product ((Φ k).turn σ))
    (isEndOperator_update hγ hγ' h hF hF' hσ hβ hσβ hC k) (fun K₁ C₁ h1 h2 => ?_)
    (hC k) hC₀ (hinj k) hinj₀
  · have h2 := diracOperator_sum_update (F := F) (γ := γ) C k (C k)
    rw [Function.update_eq_self] at h2
    have h3 := diracOperator_sum_update (F := F) (γ := γ) C k C₀
    rw [h2, h3]
    exact h1
  · have h3 := diracOperator_sum_update (F := F) (γ := γ) C k C₁
    have h4 := hγ.isFredholm_sum hγ' h hF hF' hσ hβ hσβ (forall_update hC h1)
      ((Function.forall_update_iff K (p := fun l L => Function.Injective (perturbed (F₁ l).jetValue
        ((Φ l).sign • (F₁ l).diracOperator β 0) L))).2 ⟨h2, fun l _ => hinj l⟩)
    rw [h3] at h4
    exact h4

/-- **The index changes with the operators on the slices by their spectral flow.** -/
theorem IsParallelSymbol.index_sum_sub_index_sum
    (hC : ∀ k, PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      (K k) (C k))
    (hC' : ∀ k, PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      (K' k) (C' k))
    (hinj : ∀ k, Function.Injective (perturbed (F₁ k).jetValue
      ((Φ k).sign • (F₁ k).diracOperator β 0) (K k)))
    (hinj' : ∀ k, Function.Injective (perturbed (F₁ k).jetValue
      ((Φ k).sign • (F₁ k).diracOperator β 0) (K' k))) :
    (F.diracOperator γ (∑ k, C' k)).toLinearMap.index -
        (F.diracOperator γ (∑ k, C k)).toLinearMap.index =
      ∑ k, boundedFlow (F₁ k).jetValue ((Φ k).sign • (F₁ k).diracOperator β 0) (K k) (K' k) := by
  classical
  refine sub_eq_sum_of_update (α := fun k => (Lp S 2 (Φ k).frame.volume →L[ℝ]
      Lp S 2 (Φ k).frame.volume) × (Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume))
    (P := fun k p => PropertyP.IsSliceOperator ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ))
      p.1 p.2 ∧ Function.Injective (perturbed (F₁ k).jetValue
        ((Φ k).sign • (F₁ k).diracOperator β 0) p.1))
    (fun a => (F.diracOperator γ (∑ k, (a k).2)).toLinearMap.index)
    (fun k p q => boundedFlow (F₁ k).jetValue ((Φ k).sign • (F₁ k).diracOperator β 0) p.1 q.1)
    (fun a ha k b hb => ?_) (a := fun k => (K k, C k)) (b := fun k => (K' k, C' k))
    (fun k => ⟨hC k, hinj k⟩) fun k => ⟨hC' k, hinj' k⟩
  have h1 : ∑ l, (Function.update a k b l).2 =
      ∑ l, Function.update (fun l => (a l).2) k b.2 l :=
    Finset.sum_congr rfl fun l _ => Function.apply_update (fun _ p => p.2) a k b l
  rw [h1]
  exact index_update hγ hγ' h hF hF' hσ hβ hσβ (fun l => (ha l).1) (fun l => (ha l).2) k hb.1 hb.2

end FurtherProofs.Orbifold
