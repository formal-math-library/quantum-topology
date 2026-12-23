/-
Invertible operators with given limits at the ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Euler.WeightedDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.LowerTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCongr

/-!
# Operators of Dirac type with given limits at the ends

Let operators over the cylinders over the ends of an orbifold be given which do not depend on the
time and are invertible.  There are operators of Dirac type over the orbifold which have these
limits, and with finitely many further unknowns and equations some of them are invertible.  With a
small weight the principal part is a Fredholm operator.  Operators over the cylinders which are
joined to the ends change its limits.

## Main results

* `FurtherProofs.Orbifold.isInvertible_lineOperator`: isomorphisms over the cylinder.
* `FurtherProofs.Orbifold.IsParallelSymbol.exists_isFredholm_mem_endClass`: a Fredholm
  operator whose limits are isomorphisms.
* `FurtherProofs.Orbifold.IsParallelSymbol.exists_isInvertible_endClass`: the theorem.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace Module
open FurtherProofs.InstantonKnot (IsHyperbolic corner endClass exists_corner_eq inner_sliceSymbol
  sliceSymbol_sliceSymbol translate)
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

/-- The derivatives of multiples of the exhaustion on the ends. -/
private theorem IsEndSystem.frameDeriv_const_mul (h : IsEndSystem τ Φ) (hτ : T.IsExponent τ) (δ : ℝ)
    (k : κ) (p : ℝ × (Φ k).Slice) (hp : 1 < (Φ k).sign * p.1) (i : Fin (n + 1)) :
    T.frameDeriv i (fun x => δ * τ x) ((Φ k).map p) =
      (Pi.single 0 (δ * (Φ k).sign) : Fin (n + 1) → ℝ) i := by
  have h1 := (Φ k).gradient_map (h.apply_map k) (((Φ k).mem_source_map p).2 (one_pos.trans hp))
    (h.contMDiff.isDiffFunctionAt _) ((hasDerivAt_id p.1).const_mul (Φ k).sign)
  have h2 := congrArg (fun a : PiLp 2 fun _ : Fin (n + 1) => ℝ => a i) h1
  simp only [MetricBundle.gradient_apply, MetricBundle.deriv_trivial] at h2
  rw [hτ.frameDeriv_const_mul, h2, mul_one, Pi.single_apply, ← mul_ite_zero]
  exact congrArg (δ * ·) (Pi.single_apply _ _ _)

variable [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S} {γ : Fin (n + 1) → V →L[ℝ] W}
  {β : Fin n → S →L[ℝ] S}

/-- **Operators over a cylinder** which do not depend on the time are isomorphisms if they are
bounded below on paths. -/
theorem isInvertible_lineOperator {Ψ : T.End J} {F : MetricBundle Ψ.frame S}
    {G : MetricBundle Ψ.frame.cylinder V} (hγ : IsDiracSymbol γ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hβ : IsParallelSymbol F F β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hρ : IsParallel G F.cylinder ρ.toLinearEquiv.toLinearMap) {c : ℝ} (hc : 0 < c)
    {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : IsHyperbolic hβ.operator b c) :
    (F.lineOperator G γ ρ σ.symm (.const ℝ b)).IsInvertible := by
  cases isEmpty_or_nonempty Ψ.Slice
  · exact .of_inverse (g := 0) (ContinuousLinearMap.ext fun _ => Lp.ext (.of_forall isEmptyElim))
      (ContinuousLinearMap.ext fun _ => G.injective_jetValue (Lp.ext (.of_forall isEmptyElim)))
  have h2 := hβ.isInvertible_evolution (inner_sliceSymbol hγ hσ hσβ)
    (sliceSymbol_sliceSymbol hγ hσ hσβ) hc hb
  refine (MetricBundle.exists_evolution_eq (ρ := ρ.toContinuousLinearEquiv)
    (σ := σ.toContinuousLinearEquiv) hρ hρ.symm fun i => Fin.cases hσ hσβ i).elim fun Φ hΦ => ?_
  have h3 : F.lineOperator G γ ρ σ.symm (.const ℝ b) =
      (σ.toContinuousLinearEquiv.compLpL Ψ.frame.cylinder.volume 2).symm ∘L
        F.evolution β (.const ℝ b) ∘L Φ :=
    ContinuousLinearMap.ext fun K => ((ContinuousLinearEquiv.symm_apply_eq _).2 (hΦ.2.2 _ K)).symm
  rw [h3]
  exact ContinuousLinearMap.isInvertible_equiv.comp (h2.comp ContinuousLinearMap.isInvertible_equiv)

/-- Small shifts of operators over a slice. -/
private theorem isHyperbolic_smul_id {Ψ : T.End J} {F : MetricBundle Ψ.frame S}
    (hβ : IsParallelSymbol F F β) {s c : ℝ}
    (hs : IsSliceOperator (hβ.operator + s • LinearMap.id) (hβ.operator + s • LinearMap.id) c) :
    IsHyperbolic hβ.operator (s • .id ℝ _) c := by
  have h0 (v : SmoothSection F) : (s • .id ℝ _ : Completion (SmoothSection F) →L[ℝ] _) v =
      (s • LinearMap.id : End ℝ (SmoothSection F)) v := (Completion.coe_smul s v).symm
  exact ⟨s • LinearMap.id, s • LinearMap.id, h0, fun v => by
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]
    exact h0 v, hs.toIsPathBounded⟩

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T W} {F₁ : ∀ k, MetricBundle (Φ k).frame S}
  {G : ∀ k, MetricBundle (Φ k).frame.cylinder V}

section Weight

variable (h : IsEndSystem τ Φ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
  (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
  (hG' : ∀ k, (G k).IsIdentification F (Φ k).map)
  (hρ : ∀ k, IsParallel (G k) (F₁ k).cylinder ρ.toLinearEquiv.toLinearMap)
include hσ hβ hσβ hρ

/-- The limits of an operator with a weight. -/
private theorem diracOperator_weightTerm_mem_endClass [Fintype κ] (hτ : T.IsExponent τ)
    (hG : ∀ k c, (G k).IsIdentification (G k) (translate (Φ k).Slice c)) (δ : ℝ) :
    F.diracOperator γ (T.weightTerm γ (hτ.const_mul δ)) ∈
      endClass atTop (fun k => h.pieces k W (hG k) (hG' k)) (F.diracOperator γ 0) fun k =>
        (F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ ((δ * (Φ k).sign) • .id ℝ _)) := by
  have h1 := isEndOperator_weightTerm h one_pos (fun k => ⟨G k, hG' k, hρ k⟩) hσ hβ hσβ
    (hτ.const_mul δ) (h.frameDeriv_const_mul hτ δ)
  refine h.diracOperator_mem_endClass hG hG' hρ one_pos (T.isLayered_weightTerm _ γ τ) h1
    (D₀ := fun k => (hβ k).operator) (isEndOperator_diracOperator h one_pos
      (fun k => ⟨G k, hG' k, hρ k⟩) hσ (fun _ _ _ => 0) (fun k v y => ?_)
        fun K u hK hu hs k hv => ?_) fun k v => ?_
  · simp only [hσβ, ρ.apply_symm_apply, add_zero]
    exact (hβ k).operator_apply v y
  · filter_upwards [(Φ k).isIdentification.ae_comp (Lp.coeFn_zero W 2 T.volume)] with p h1 hp
    have hp' : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (one_pos.trans hp)
    rw [MetricFrame.End.pull_apply _ hp']
    exact (congrArg σ (h1 hp')).trans (map_zero σ)
  · rw [LinearMap.add_apply, add_sub_cancel_left]
    exact (Completion.coe_smul _ v).symm

include h hG' in
/-- Operators with small weights are Fredholm operators, and their limits are invertible. -/
private theorem exists_weight [Finite κ] (hτ : T.IsExponent τ)
    (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ)
    (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ) :
    ∃ δ : ℝ, (F.diracOperator γ (T.weightTerm γ (hτ.const_mul δ))).IsFredholm ∧
      ∀ k, ((F₁ k).lineOperator (G k) γ ρ σ.symm
        (.const ℝ ((δ * (Φ k).sign) • .id ℝ _))).IsInvertible := by
  have hs (k : κ) : (Φ k).sign ≠ 0 := left_ne_zero_of_mul_eq_one (Φ k).sign_mul_self
  obtain ⟨δ₀, hδ₀, h1⟩ := hγ.exists_isFredholm_weightTerm hγ' h (fun k => ⟨G k, hG' k, hρ k⟩) hF' hσ
    hβ hσβ hτ one_pos hs fun k p hp i => by simpa using h.frameDeriv_const_mul hτ 1 k p hp i
  choose m hm h2 using fun k => (hβ k).exists_isSliceOperator_add_smul
    (inner_sliceSymbol hγ' hσ hσβ) (sliceSymbol_sliceSymbol hγ' hσ hσβ)
  obtain ⟨δ, hδm, hδ, hδδ₀⟩ := ((eventually_all.2 fun k => Ioo_mem_nhdsGT (hm k)).and
    (Ioo_mem_nhdsGT hδ₀)).exists
  refine ⟨δ, (h1 δ hδ.ne' (by rwa [abs_of_pos hδ])).1, fun k => ?_⟩
  obtain ⟨c, hc, h3⟩ := h2 k (δ * (Φ k).sign) (mul_ne_zero hδ.ne' (hs k)) (by
    rw [abs_mul, (Φ k).abs_sign, mul_one, abs_of_pos hδ]
    exact (hδm k).2)
  exact isInvertible_lineOperator hγ' hσ (hβ k) hσβ (hρ k) hc (isHyperbolic_smul_id (hβ k) h3)

end Weight

variable [Fintype κ] (hγ : IsParallelSymbol F F' γ) (hγ' : IsDiracSymbol γ) (h : IsEndSystem τ Φ)
  (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
  (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
  (hG : ∀ k c, (G k).IsIdentification (G k) (translate (Φ k).Slice c))
  (hG' : ∀ k, (G k).IsIdentification F (Φ k).map)
  (hρ : ∀ k, IsParallel (G k) (F₁ k).cylinder ρ.toLinearEquiv.toLinearMap)
include hγ hγ' hF' hσ hβ hσβ hρ

/-- **Fredholm operators of Dirac type** whose limits at the ends are isomorphisms. -/
theorem IsParallelSymbol.exists_isFredholm_mem_endClass :
    ∃ (c : κ → ℝ) (b : F.jets →L[ℝ] Lp W 2 T.volume),
      F.IsLowerTerm b ∧ (F.diracOperator γ 0 + b).IsFredholm ∧
      (∀ k, ((F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (c k • .id ℝ _))).IsInvertible) ∧
      F.diracOperator γ 0 + b ∈ endClass atTop (fun k => h.pieces k W (hG k) (hG' k))
        (F.diracOperator γ 0)
        fun k => (F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (c k • .id ℝ _)) := by
  have hτ : T.IsExponent τ := ⟨h.contMDiff, h.isExhaustion.exists_bound⟩
  obtain ⟨δ, hδ⟩ := exists_weight h hσ hβ hσβ hG' hρ hτ hγ hγ' hF'
  have h1 : F.diracOperator γ (T.weightTerm γ (hτ.const_mul δ)) =
      F.diracOperator γ 0 + T.weightTerm γ (hτ.const_mul δ) ∘L F.jetValue :=
    ContinuousLinearMap.ext MetricBundle.diracOperator_eq_add
  exact ⟨fun k => δ * (Φ k).sign, T.weightTerm γ (hτ.const_mul δ) ∘L F.jetValue,
    MetricBundle.isLowerTerm_fieldMulL _, h1 ▸ hδ.1, hδ.2, mem_of_eq_of_mem h1.symm
      (diracOperator_weightTerm_mem_endClass h hσ hβ hσβ hG' hρ hτ hG δ)⟩

/-- **Operators of Dirac type with given limits** at the ends: with finitely many further unknowns
and equations some of them are invertible. -/
theorem IsParallelSymbol.exists_isInvertible_endClass
    {b : ∀ k, Completion (SmoothSection (F₁ k)) →L[ℝ] Completion (SmoothSection (F₁ k))}
    (hb : ∀ k, ((F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (b k))).IsInvertible) :
    ∃ (p q : ℕ) (R : F.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T.volume × (Fin q → ℝ)),
      corner R ∈ endClass atTop (fun k => h.pieces k W (hG k) (hG' k)) (F.diracOperator γ 0)
        (fun k => (F₁ k).lineOperator (G k) γ ρ σ.symm (.const ℝ (b k))) ∧ R.IsInvertible := by
  classical
  refine (hγ.exists_isFredholm_mem_endClass hγ' h hF' hσ hβ hσβ hG hG' hρ).elim fun s hs =>
    hs.elim fun a ha => (exists_corner_eq ha.2.1).elim fun p hp => hp.elim fun q hq =>
      hq.elim fun R hR => ?_
  have h1 (k : κ) := h.hasCylinder (hG k) (hG' k) (𝓛 := Bool) (γ := γ) (L := ρ) (L' := σ.symm)
    (β := fun a => bif a then b k else s k • .id ℝ _) (Bool.rec (ha.2.2.1 k) (hb k))
  have h2 := (h.areEndCuts (W := W) hG hG').hasEnds h1 (x := fun _ => false)
    (by rw [hR.1]; exact ha.2.2.2) hR.2
  exact (h2.isOperatorClass fun _ => true).exists_isInvertible

end FurtherProofs.Orbifold
