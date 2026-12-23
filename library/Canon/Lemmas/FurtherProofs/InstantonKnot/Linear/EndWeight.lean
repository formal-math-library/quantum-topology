/-
Operators of Dirac type with exponential weights on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weight

/-!
# Weights on cylindrical ends

Let an operator of Dirac type have the form `d/dt + H` on the ends of a manifold, with symmetric
operators `H` on the slices, and let `φ` be a multiple of the time on each end, up to a constant.
With the weight `exp (δ φ)` the operators on the slices become `H + δ c`.  They have no kernel if
`δ` is small but not zero, so the operator with the weight is Fredholm.

## Main results

* `FurtherProofs.InstantonKnot.exists_gap_add_smul`,
  `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isSliceOperator_add_smul`: symmetric
  operators with a small shift.
* `FurtherProofs.InstantonKnot.IsEndOperator.add_weightTerm`,
  `FurtherProofs.InstantonKnot.isEndOperator_weightTerm`: operators with weights on the ends.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isFredholm_weightTerm`: operators with
  small weights are Fredholm.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Symmetric operators with a small shift** are bounded below. -/
theorem exists_gap_add_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {H : End ℝ S} (hH : SpectralFlow.RegularOperator H) :
    ∃ m > 0, ∀ s : ℝ, s ≠ 0 → |s| < m → ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖H v + s • v‖ := by
  obtain ⟨m, hm, h1⟩ := hH.exists_pos_le_norm_sub_orthogonal 0
  refine ⟨m, hm, fun s hs hsm => ?_⟩
  obtain ⟨c, hc, h2⟩ := hH.exists_pos_le_norm_sub_orthogonal (-s)
  refine ⟨c, hc, fun v => ?_⟩
  have h3 : LinearMap.ker (H - (-s) • LinearMap.id) = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw => by
    rw [SpectralFlow.mem_ker_sub_smul_iff] at hw
    have h4 := h1 w ((Submodule.mem_orthogonal' _ _).2 fun z hz => by
      rw [SpectralFlow.mem_ker_sub_smul_iff, zero_smul] at hz
      have h5 := hH.isSymmetric w z
      rw [hw, hz, inner_zero_right, real_inner_smul_left] at h5
      exact (mul_eq_zero.1 h5).resolve_left (neg_ne_zero.2 hs))
    rw [hw, zero_smul, sub_zero, norm_smul, norm_neg, Real.norm_eq_abs] at h4
    by_contra h0
    exact (le_of_mul_le_mul_right h4 (norm_pos_iff.2 h0)).not_gt hsm
  have h4 := h2 v (by rw [h3, Submodule.bot_orthogonal_eq_top]; trivial)
  rwa [neg_smul, sub_neg_eq_add] at h4

section Symbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}
  {n : ℕ} {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S}
variable (hγ : PropertyP.IsDiracSymbol γ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
  (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
include hγ hσ hσβ

/-- The symbol on the slices is skew. -/
theorem inner_sliceSymbol (i : Fin n) (p q : S) : ⟪β i p, q⟫ = -⟪p, β i q⟫ := by
  obtain ⟨p, rfl⟩ := ρ.surjective p
  obtain ⟨q, rfl⟩ := ρ.surjective q
  rw [← hσβ, ← hσβ, ← hσ, ← hσ, σ.inner_map_map, σ.inner_map_map, eq_neg_iff_add_eq_zero,
    hγ.inner_add_inner, if_neg (Fin.succ_ne_zero i)]

/-- The symbol on the slices has the Clifford relations. -/
theorem sliceSymbol_sliceSymbol (i j : Fin n) (p : S) :
    β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p := by
  refine ext_inner_right ℝ fun q => ?_
  obtain ⟨p, rfl⟩ := ρ.surjective p
  obtain ⟨q, rfl⟩ := ρ.surjective q
  have h1 := hγ.inner_add_inner i.succ j.succ p q
  have h2 (i j : Fin n) : ⟪β i (β j (ρ p)), ρ q⟫ = -⟪γ j.succ p, γ i.succ q⟫ := by
    rw [inner_sliceSymbol hγ hσ hσβ, ← hσβ, ← hσβ, σ.inner_map_map]
  rw [inner_add_left, h2, h2, real_inner_smul_left, ρ.inner_map_map]
  simp only [Fin.succ_inj] at h1
  split_ifs at h1 ⊢ <;> linarith

end Symbol

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}

/-- **Operators of Dirac type with a small shift** over a closed manifold are bounded below. -/
theorem IsParallelSymbol.exists_isSliceOperator_add_smul (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p) :
    ∃ m > 0, ∀ s : ℝ, s ≠ 0 → |s| < m → ∃ c > 0,
      IsSliceOperator (h.operator + s • LinearMap.id) (h.operator + s • LinearMap.id) c := by
  obtain ⟨_, _, h1⟩ := h.exists_isDirac hs hcl (h.isSymmetric_operator hs) (Y := 0)
    fun _ _ => (add_zero _).symm
  obtain ⟨m, hm, h2⟩ := exists_gap_add_smul h1.solvableOperator.toRegularOperator
  refine ⟨m, hm, fun s hs0 hsm => ?_⟩
  obtain ⟨c, hc, h3⟩ := h2 s hs0 hsm
  let D : End ℝ (SmoothSection F) := h.operator + s • LinearMap.id
  have h4 : D.IsSymmetric := fun u v => by
    have h5 := h.isSymmetric_operator hs u v
    simp only [D, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, h5]
  have h5 {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) :
      F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2 :=
    (h.isSmooth_operator_path hu).add (hu.const_smul s)
  exact ⟨c, hc, (isNormalPair_of_isSymmetric h4 h3).isPathBounded hc.le, h5, h5⟩

end Closed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : MetricBundle T V} {F' : MetricBundle T W} {F₁ : ∀ k, MetricBundle (Φ k).frame S}
  {R : ℝ} {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S} {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S}
  {φ : M → ℝ} {c : κ → ℝ}

omit [FiniteDimensional ℝ W] in
/-- **The form on the ends** of an operator with a weight. -/
theorem IsEndOperator.add_weightTerm {D : ∀ k, End ℝ (SmoothSection (F₁ k))}
    {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
    (hL : IsEndOperator τ Φ D R ρ σ (F.diracOperator γ B))
    (hR : 0 < R) (hσ : ∀ p, σ (γ 0 p) = ρ p) (hφ : T.IsExponent φ)
    (hφc : ∀ k (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 → ∀ i,
      frameDeriv T.frame i φ ((Φ k).map p) = (Pi.single 0 (c k) : Fin (n + 1) → ℝ) i) :
    IsEndOperator τ Φ (fun k => D k + c k • LinearMap.id) R ρ σ
      (F.diracOperator γ (B + T.weightTerm γ hφ)) := by
  intro K u hK hu hs k hv
  have h0 : F.diracOperator γ (B + T.weightTerm γ hφ) K =
      F.diracOperator γ B K + T.weightTerm γ hφ (F.jetValue K) := by
    rw [MetricBundle.diracOperator_eq_add, MetricBundle.diracOperator_eq_add (B := B), add_assoc]
    rfl
  filter_upwards [hL K u hK hu hs k hv, (Φ k).isIdentification.ae_comp hK.fst_ae_eq,
    (Φ k).isIdentification.ae_comp (T.coeFn_weightTerm γ hφ (F.jetValue K)),
    (Φ k).isIdentification.ae_comp (Lp.coeFn_add (F.diracOperator γ B K)
      (T.weightTerm γ hφ (F.jetValue K)))] with p h1 h2 h3 h4 hp
  have hp' : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (hR.trans hp)
  have h5 : F.jetValue K ((Φ k).map p) = u ((Φ k).map p) := h2 hp'
  have h6 := h1 hp
  have h7 : σ (∑ i, frameDeriv T.frame i φ ((Φ k).map p) • γ i (u ((Φ k).map p))) =
      c k • ρ ((Φ k).pull u p) := by
    simp only [hφc k p hp, Fin.sum_univ_succ, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_smul, Finset.sum_const_zero, add_zero, map_smul,
      hσ, MetricFrame.End.pull_apply u hp']
  rw [MetricFrame.End.pull_apply _ hp'] at h6
  rw [h0, MetricFrame.End.pull_apply _ hp', h4 hp', Pi.add_apply, map_add, h6, h3 hp', h5, h7,
    add_assoc]
  rfl

omit [FiniteDimensional ℝ W] in
/-- The form on the ends of an operator without a part of order zero, with a weight. -/
theorem isEndOperator_weightTerm (h : IsEndSystem τ Φ) (hR : 0 < R)
    (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hφ : T.IsExponent φ) (hφc : ∀ k (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 →
      ∀ i, frameDeriv T.frame i φ ((Φ k).map p) = (Pi.single 0 (c k) : Fin (n + 1) → ℝ) i) :
    IsEndOperator τ Φ (fun k => (hβ k).operator + c k • LinearMap.id) R ρ σ
      (F.diracOperator γ (T.weightTerm γ hφ)) := by
  have h1 : IsEndOperator τ Φ (fun k => (hβ k).operator) R ρ σ (F.diracOperator γ 0) := by
    refine isEndOperator_diracOperator h hR hF hσ (fun _ _ _ => 0) (fun k v y => ?_)
      fun K u hK hu hs k hv => ?_
    · simp only [hσβ, ρ.apply_symm_apply, add_zero]
      exact (hβ k).operator_apply v y
    · filter_upwards [(Φ k).isIdentification.ae_comp (Lp.coeFn_zero W 2 T.volume)] with p h1 hp
      have hp' : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (hR.trans hp)
      rw [MetricFrame.End.pull_apply _ hp']
      exact (congrArg σ (h1 hp')).trans (map_zero σ)
  rw [← zero_add (T.weightTerm γ hφ)]
  exact h1.add_weightTerm hR hσ hφ hφc

/-- **Operators of Dirac type with a small weight** on a manifold with cylindrical ends are
Fredholm. -/
theorem IsParallelSymbol.exists_isFredholm_weightTerm [BoundarylessManifold I M]
    [SigmaCompactSpace M] [T2Space M] [Finite κ] (hγ : IsParallelSymbol F F' γ)
    (hγ' : PropertyP.IsDiracSymbol γ) (h : IsEndSystem τ Φ)
    (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ)
    (hσ : ∀ p, σ (γ 0 p) = ρ p) (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p)) (hφ : T.IsExponent φ) (hR : 0 < R)
    (hc : ∀ k, c k ≠ 0) (hφc : ∀ k (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 →
      ∀ i, frameDeriv T.frame i φ ((Φ k).map p) = (Pi.single 0 (c k) : Fin (n + 1) → ℝ) i) :
    ∃ δ₀ > 0, ∀ δ ≠ 0, |δ| < δ₀ →
      IsFredholm (F.diracOperator γ (T.weightTerm γ (hφ.const_mul δ))) ∧
      (F.diracOperator γ (T.weightTerm γ (hφ.const_mul δ))).toLinearMap.index =
        (finrank ℝ (F.diracOperator γ (T.weightTerm γ (hφ.const_mul δ))).ker : ℤ) -
          finrank ℝ (F'.formalAdjoint γ (T.weightTerm γ (hφ.const_mul δ))).ker := by
  choose m hm hgap using fun k => (hβ k).exists_isSliceOperator_add_smul
    (inner_sliceSymbol hγ' hσ hσβ) (sliceSymbol_sliceSymbol hγ' hσ hσβ)
  obtain ⟨δ₀, hδ₀m, hδ₀⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT
    (div_pos (hm k) (abs_pos.2 (hc k)))).and self_mem_nhdsWithin).exists
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ => ?_⟩
  choose b hb hD using fun k => hgap k (δ * c k) (mul_ne_zero hδ (hc k)) (by
    rw [abs_mul, ← lt_div_iff₀ (abs_pos.2 (hc k))]
    exact hδδ₀.trans (hδ₀m k).2)
  obtain ⟨b₀, hb₀b, hb₀⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hb k)).and
    self_mem_nhdsWithin).exists
  refine hγ.isFredholm_of_isEndOperator hγ' h hF hF' (T.isLayered_weightTerm _ γ τ)
    (isEndOperator_weightTerm h hR hF hσ hβ hσβ (hφ.const_mul δ) fun k p hp i => ?_) hR
    (fun k => (hD k).mono (le_of_lt hb₀) (hb₀b k).2.le) hb₀
  rw [hφ.frameDeriv_const_mul, hφc k p hp, Pi.single_apply, Pi.single_apply, mul_ite, mul_zero]

end FurtherProofs.InstantonKnot
