/-
The indicial roots at a Nahm pole from the spins of its triple.
-/
import Canon.Lemmas.Gauge.NahmPole.Frobenius
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialRoot

/-!
# The table of indicial roots

The square of the pole of a block is the pole plus the Casimir, so on the vectors of spin `j` its
eigenvalues are `-j` and `j + 1`.

## Main results

* `FurtherNotions.NahmPole.exists_blockPole_eq`: both are eigenvalues.
* `FurtherNotions.NahmPole.exists_spin_of_blockPole_eq`: there are no others except zero.
* `FurtherNotions.NahmPole.exists_smul_add_poleMap_iff`: the indicial family at a Nahm pole from these
  eigenvalues.
* `FurtherNotions.NahmPole.exists_indicialFrame`: every chart and trivialisation gives this family.
-/

open Set Matrix KapustinWitten _root_.NahmPole FurtherTheorems.NahmPole
open scoped Manifold ContDiff Bundle RealInnerProductSpace Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherNotions.NahmPole

section Block

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : Fin 3 → V →ₗ[ℝ] V}

/-- The pole of a block is linear. -/
theorem blockPole_add_smul (r : ℝ) (u w : Fin 4 → V) :
    blockPole c (u + r • w) = blockPole c u + r • blockPole c w := by
  funext i
  fin_cases i <;> simp [blockPole] <;> module

/-- On a vector of spin `j` the numbers `-j` and `j + 1` are eigenvalues of the pole. -/
theorem exists_blockPole_eq (hb : IsTriple c) {j μ : ℝ} (hj : 0 < j) (hμ : μ = -j ∨ μ = j + 1)
    {p : V} (hp : p ≠ 0) (h : casimir c p = (j * (j + 1)) • p) :
    ∃ u, u ≠ 0 ∧ blockPole c u = μ • u := by
  have hκ : μ * μ - μ = j * (j + 1) := by rcases hμ with rfl | rfl <;> ring
  set w : Fin 4 → V := Pi.single 3 p
  have hw : blockPole c (blockPole c w) = blockPole c w + (μ * μ - μ) • w := by
    rw [blockPole_sq hb, hκ]
    congr 1
    funext i
    by_cases hi : i = 3
    · subst hi; simp [w, h]
    · simp [w, Pi.single_eq_of_ne hi, casimir]
  refine ⟨blockPole c w + (μ - 1) • w, fun h0 => hp ?_, ?_⟩
  · have h1 : ∀ a, c a p = 0 := fun a => by
      have := congrFun h0 a.castSucc
      fin_cases a <;> simpa [blockPole, w] using this
    have h2 : casimir c p = 0 := by simp [casimir, h1]
    exact (smul_eq_zero.1 (h.symm.trans h2)).resolve_left (by positivity)
  · rw [blockPole_add_smul, hw]
    module

/-- The eigenvalues of the pole other than zero are the numbers `-j` and `j + 1` for the spins. -/
theorem exists_spin_of_blockPole_eq (hskew : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫) (hb : IsTriple c)
    {μ : ℝ} (hμ : μ ≠ 0) {u : Fin 4 → V} (hu : u ≠ 0) (h : blockPole c u = μ • u) :
    ∃ j : ℝ, 0 < j ∧ (μ = -j ∨ μ = j + 1) ∧ ∃ p, p ≠ 0 ∧ casimir c p = (j * (j + 1)) • p := by
  have h0 : ∀ u : Fin 4 → V, blockPole c (0 : Fin 4 → V) + μ • u = μ • u := fun u => by
    rw [add_eq_right]; funext i; fin_cases i <;> simp [blockPole]
  have hC : ∀ i, casimir c (u i) = (μ * μ - μ) • u i := fun i => by
    have h1 := congrFun (blockPole_sq hb u) i
    have h2 : blockPole c (μ • u) = μ • μ • u := by
      have := blockPole_add_smul (c := c) μ 0 u
      rwa [zero_add, h, h0] at this
    rw [h, h2] at h1
    simp only [Pi.smul_apply, Pi.add_apply] at h1
    rw [← sub_eq_iff_eq_add'] at h1
    rw [← h1]
    module
  have hne : ∃ i, u i ≠ 0 := by
    by_contra! h'
    exact hu (funext h')
  obtain ⟨i, hi⟩ := hne
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · exact ⟨-μ, by linarith, Or.inl (by ring), u i, hi, by rw [hC i]; congr 1; ring⟩
  rcases lt_or_ge 1 μ with h1 | h1
  · exact ⟨μ - 1, by linarith, Or.inr (by ring), u i, hi, by rw [hC i]; congr 1; ring⟩
  -- between zero and one the Casimir would not be positive
  refine (hu ?_).elim
  have hz : ∀ i a, c a (u i) = 0 := fun i a => by
    have h2 : ∑ a, ‖c a (u i)‖ ^ 2 = (μ * μ - μ) * ‖u i‖ ^ 2 := by
      have h3 : ⟪u i, casimir c (u i)⟫ = ∑ a, ‖c a (u i)‖ ^ 2 := by
        rw [casimir, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hskew, real_inner_self_eq_norm_sq]
      rw [← h3, hC i, inner_smul_right, real_inner_self_eq_norm_sq]
    have h4 : ∑ a, ‖c a (u i)‖ ^ 2 ≤ 0 := by
      rw [h2]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖c a (u i)‖).1
      (le_antisymm h4 (Finset.sum_nonneg fun a _ => sq_nonneg _)) a (Finset.mem_univ a)
    simpa using h5
  have h6 : blockPole c u = 0 := by
    funext i
    fin_cases i <;> simp [blockPole, hz]
  exact (smul_eq_zero.1 (h.symm.trans h6)).resolve_left hμ

end Block

section Model

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : Fin 3 → V →ₗ[ℝ] V}

/-- The exchange of the two blocks. -/
def swapBlocks : Blocks V ≃ₗ[ℝ] Blocks V :=
  (blockEquiv V).trans ((LinearEquiv.prodComm ℝ _ _).trans (blockEquiv V).symm)

/-- It changes the sign of the pole. -/
theorem poleMap_swapBlocks (x : Blocks V) :
    poleMap c (swapBlocks x) = -swapBlocks (poleMap c x) := by
  refine (blockEquiv V).injective ?_
  rw [map_neg, blockEquiv_poleMap]
  simp [swapBlocks, blockEquiv_poleMap, modelPole]

/-- The trace of the pole is zero. -/
theorem trace_poleMap : LinearMap.trace ℝ (Blocks V) (poleMap c).toLinearMap = 0 := by
  have h : (swapBlocks (V := V)).symm.conj (poleMap c).toLinearMap = -(poleMap c).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
    refine (swapBlocks (V := V)).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    exact (poleMap_swapBlocks x).trans (map_neg _ _).symm
  have h1 := LinearMap.trace_conj' (poleMap c).toLinearMap (swapBlocks (V := V)).symm
  rw [h, map_neg] at h1
  linarith

/-- The solutions of the indicial equation from the eigenvectors of the pole of a block. -/
theorem exists_smul_add_poleMap_iff {lam : ℝ} :
    (∃ p : Blocks V, p ≠ 0 ∧ lam • p + poleMap c p = 0) ↔
      (∃ u, u ≠ 0 ∧ blockPole c u = lam • u) ∨ ∃ u, u ≠ 0 ∧ blockPole c u = -lam • u := by
  have h0 : blockPole c (0 : Fin 4 → V) = 0 := by funext i; fin_cases i <;> simp [blockPole]
  have key : ∀ u v : Fin 4 → V, lam • (blockEquiv V).symm (u, v) +
      poleMap c ((blockEquiv V).symm (u, v)) = 0 ↔
        blockPole c u = lam • u ∧ blockPole c v = -lam • v := fun u v => by
    rw [← (blockEquiv V).map_eq_zero_iff, map_add, map_smul, blockEquiv_poleMap,
      LinearEquiv.apply_symm_apply, modelPole, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero,
      ← sub_eq_add_neg, sub_eq_zero, neg_smul, add_comm, add_eq_zero_iff_eq_neg, eq_comm]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := (blockEquiv V).symm.surjective p
    obtain ⟨hu, hv⟩ := (key u v).1 h
    by_cases hu0 : u = 0
    · refine Or.inr ⟨v, fun hv0 => hp ?_, hv⟩
      rw [hu0, hv0, Prod.mk_zero_zero, map_zero]
    · exact Or.inl ⟨u, hu0, hu⟩
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨(blockEquiv V).symm (u, 0), by simpa using hu, (key u 0).2 ⟨h, by simp [h0]⟩⟩
    · exact ⟨(blockEquiv V).symm (0, u), by simpa using hu, (key 0 u).2 ⟨by simp [h0], h⟩⟩

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {z : Coord}
  {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}

/-- In every chart and trivialisation the coefficients `a³` and `b` of the normal operator are the
identity and the pole, after isomorphisms. -/
theorem exists_indicialFrame (hpole : IsNahmPole g o t F) (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i)
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) z a b)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) :
    ∃ (M : Blocks V ≃L[ℝ] fieldValues G) (N : Blocks V ≃L[ℝ] equationValues G),
      ∀ p, a 3 (M p) = N p ∧ b (M p) = N (poleMap cl p) := by
  have hbd : param φ z ∈ (𝓡∂ 4).boundary W := by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, param_mem_interior_iff hφ.1 hab.1.1,
      hab.1.2]
    exact lt_irrefl 0
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  obtain ⟨M, N, bas, ⟨h3, h3'⟩, -, hM⟩ := exists_normalFrame ⟨ε, hε, hchart _ hbd⟩ hpole.1.1 hφ hi
    hab.1.1 hab.1.2 hinc hproj hlie hcl
  refine ⟨M, N, fun p => ⟨?_, ?_⟩⟩
  · simpa [Fin.sum_univ_four (M := Target 𝔸), Fin.sum_univ_four (M := Blocks V), Pi.single_apply,
      h3, h3'] using hM a b hab 0 (Pi.single 3 p)
  · simpa using hM a b hab p 0

end Model

end FurtherNotions.NahmPole
