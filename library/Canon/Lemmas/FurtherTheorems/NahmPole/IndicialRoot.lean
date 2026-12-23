/-
The indicial roots of the linearisation at a Nahm pole.
-/
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar
import Canon.Lemmas.FurtherTheorems.NahmPole.NormalFrame

/-!
# The indicial roots at a Nahm pole

The indicial roots are minus the eigenvalues of the pole of the model system.  These have absolute
value at least one where the Casimir is at least two, and the triple itself gives eigenvectors for
`1` and `-1`.

## Main results

* `FurtherTheorems.NahmPole.exists_poleMap_eq`: the eigenvectors.
* `FurtherTheorems.NahmPole.isIndicialRoot_iff`: the roots.
* `FurtherTheorems.NahmPole.isGreatest_and_isLeast_isIndicialRoot`: the roots next to zero.
-/

open Set Filter Topology KapustinWitten NahmPole
open scoped Manifold ContDiff Bundle Matrix RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The triple in its own representation gives eigenvectors of the pole for `1` and `-1`. -/
theorem exists_poleMap_eq {cl : Fin 3 → V →ₗ[ℝ] V} {T : Fin 3 → V} (hT : T ≠ 0)
    (h : cl 0 (T 1) = T 2 ∧ cl 1 (T 2) = T 0 ∧ cl 2 (T 0) = T 1)
    (h' : ∀ a b, cl b (T a) = -cl a (T b)) :
    (∃ x : Blocks V, x ≠ 0 ∧ poleMap cl x = x) ∧ ∃ x : Blocks V, x ≠ 0 ∧ poleMap cl x = -x := by
  obtain ⟨h01, h12, h20⟩ := h
  have h0 : ∀ a, cl a (T a) = 0 := fun a => by
    have h2 := h' a a
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  set u : Fin 4 → V := ![-(2 : ℝ) • T 0, T 1, T 2, 0]
  have hu : blockPole cl u = -u := by
    funext i
    fin_cases i <;> simp [blockPole, u, h0, h01, h12, h20, h' 0 1, h' 1 2, h' 2 0] <;> module
  have hu0 : u ≠ 0 := fun hu => hT <| by
    have h1 : T 1 = 0 := congrFun hu 1
    have h2 : T 2 = 0 := congrFun hu 2
    funext a
    fin_cases a
    exacts [by simpa [h2] using h12.symm, h1, h2]
  refine ⟨⟨(blockEquiv V).symm (u, 0), ?_, (blockEquiv V).injective ?_⟩,
    ⟨(blockEquiv V).symm (0, u), ?_, (blockEquiv V).injective ?_⟩⟩
  · simpa [Prod.ext_iff] using hu0
  · rw [blockEquiv_poleMap, LinearEquiv.apply_symm_apply]
    have h0 : blockPole cl 0 = 0 := by funext i; fin_cases i <;> simp [blockPole]
    simp [modelPole, hu, h0]
  · simpa [Prod.ext_iff] using hu0
  · rw [blockEquiv_poleMap, map_neg, LinearEquiv.apply_symm_apply]
    have h0 : blockPole cl 0 = 0 := by funext i; fin_cases i <;> simp [blockPole]
    simp [modelPole, hu, h0]

open scoped Matrix.Norms.Frobenius in
/-- A principal triple of a compact simple group is not zero. -/
theorem ne_zero_of_isPrincipalTriple {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) : t ≠ 0 := by
  rintro rfl
  let _ := Gauge.frobeniusInner n
  obtain ⟨-, -, cl, -, hcl, -, -, hC⟩ := exists_poleModel hG ht
  obtain ⟨X, hX, Y, -, hXY⟩ := hG.exists_mul_ne_mul
  have h0 : ∀ a p, cl a p = 0 := fun a p => Subtype.ext (by simpa using hcl a p)
  have h1 := hC ⟨X, Submodule.subset_span hX⟩
  simp only [casimir, h0, Finset.sum_const_zero, neg_zero, inner_zero_right] at h1
  exact hXY (by simp [show X = 0 from congrArg Subtype.val (real_inner_self_nonpos.1
    (nonpos_of_mul_nonpos_right h1 two_pos))])

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}

omit [FiniteDimensional ℝ 𝔸] in
/-- The eigenvectors of the pole of the model of a triple that is not zero. -/
theorem exists_poleMap_eq_of_commutator (ht : t ≠ 0)
    (h : (∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧ t 2 * t 0 - t 0 * t 2 = t 1)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) :
    (∃ x : Blocks V, x ≠ 0 ∧ poleMap cl x = x) ∧ ∃ x : Blocks V, x ≠ 0 ∧ poleMap cl x = -x := by
  have hT : ∀ a, inc (proj (t a)) = t a := fun a => by
    obtain ⟨X, hX⟩ := hinc ▸ h.1 a
    rw [← hX, hproj]
  have hinj : Function.Injective inc := Function.LeftInverse.injective hproj
  refine exists_poleMap_eq (T := fun a => proj (t a)) (fun h => ht <| funext fun a => ?_)
    ⟨hinj (by simp [hcl, hT, h.2.1]), hinj (by simp [hcl, hT, h.2.2.1]),
      hinj (by simp [hcl, hT, h.2.2.2])⟩ fun a b => hinj (by simp [hcl, hT])
  rw [← hT a, show proj (t a) = 0 from congrFun h a, map_zero, Pi.zero_apply]

/-- Around a point of a chart with the data of the pole, in every chart and trivialisation, the
indicial family has the kernels of the pole of the model, shifted by the exponent. -/
theorem exists_equiv_smul_add_eq_zero_iff_of_isPoleChart
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {z : Coord}
    (hpole : ∃ ε > (0 : ℝ), ∃ ψ j, param φ z ∈ ψ.source ∧ IsPoleChart g o t F ε ψ j)
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) z a b) :
    ∃ M : Blocks V ≃L[ℝ] fieldValues G, ∀ (lam : ℝ) p,
      lam • a 3 (M p) + b (M p) = 0 ↔ lam • p + poleMap cl p = 0 := by
  obtain ⟨M, N, bas, ⟨h3, h3'⟩, -, hM⟩ :=
    exists_normalFrame hpole ht hφ hi hab.1.1 hab.1.2 hinc hproj hlie hcl
  refine ⟨M, fun lam p => ?_⟩
  have h : lam • a 3 (M p) + b (M p) = N (lam • p + poleMap cl p) := by
    simpa [Fin.sum_univ_four (M := Target 𝔸), Fin.sum_univ_four (M := Blocks V), Pi.single_apply,
      h3, h3'] using hM a b hab p (Pi.single 3 (lam • p))
  rw [h, ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff]

/-- In every chart and trivialisation the indicial family at a Nahm pole has the kernels of the pole
of the model, shifted by the exponent. -/
theorem exists_equiv_smul_add_eq_zero_iff (hpole : IsNahmPole g o t F)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {z : Coord}
    {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) z a b) :
    ∃ M : Blocks V ≃L[ℝ] fieldValues G, ∀ (lam : ℝ) p,
      lam • a 3 (M p) + b (M p) = 0 ↔ lam • p + poleMap cl p = 0 := by
  have hbd : param φ z ∈ (𝓡∂ 4).boundary W := by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, param_mem_interior_iff hφ.1 hab.1.1,
      hab.1.2]
    exact lt_irrefl 0
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  exact exists_equiv_smul_add_eq_zero_iff_of_isPoleChart ⟨ε, hε, hchart _ hbd⟩ hpole.1.1 hinc hproj
    hlie hcl hφ hi hab

/-- **The indicial roots at a point of a chart with the data of the pole** are minus the eigenvalues
of the pole of the model. -/
theorem isIndicialRoot_iff_of_isPoleChart {x : W}
    (hpole : ∃ ε > (0 : ℝ), ∃ ψ j, x ∈ ψ.source ∧ IsPoleChart g o t F ε ψ j)
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔
      ∃ p : Blocks V, p ≠ 0 ∧ lam • p + poleMap cl p = 0 := by
  have hchart : ∀ {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}, x ∈ φ.source →
      ∃ ε > (0 : ℝ), ∃ ψ j, param φ (coords φ x) ∈ ψ.source ∧ IsPoleChart g o t F ε ψ j :=
    fun h => by rwa [param_coords h]
  constructor
  · rintro ⟨φ, i, a, b, ⟨hφ, hxφ, hi⟩, hab, p, hp, h⟩
    obtain ⟨M, hM⟩ := exists_equiv_smul_add_eq_zero_iff_of_isPoleChart (hchart hxφ) ht hinc hproj
      hlie hcl hφ hi hab
    exact ⟨M.symm p, by simpa using hp, (hM lam _).1 (by simpa using h)⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨ε, hε, φ, i, hxφ, hφi⟩ := hpole
    obtain ⟨-, -, -, -, ⟨a, b, hab⟩, -⟩ := exists_normalFrame (hchart hxφ) ht hφi.isOrientedChart
      hφi.source_subset (coords_mem_domain hxφ)
      (FurtherTheory.NahmPole.coords_normal_eq_zero hφi.isOrientedChart.1 hxφ hx) hinc hproj hlie
      hcl
    obtain ⟨M, hM⟩ := exists_equiv_smul_add_eq_zero_iff_of_isPoleChart (hchart hxφ) ht hinc hproj
      hlie hcl hφi.isOrientedChart hφi.source_subset hab
    exact ⟨φ, i, a, b, ⟨hφi.isOrientedChart, hxφ, hφi.source_subset⟩, hab, M p, by simpa using hp,
      (hM lam p).2 h⟩

/-- **The indicial roots at a Nahm pole** are minus the eigenvalues of the pole of the model. -/
theorem isIndicialRoot_iff (hpole : IsNahmPole g o t F)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔
      ∃ p : Blocks V, p ≠ 0 ∧ lam • p + poleMap cl p = 0 := by
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  exact isIndicialRoot_iff_of_isPoleChart ⟨ε, hε, hchart x hx⟩ hpole.1.1 hinc hproj hlie hcl hx

/-- **The indicial roots next to zero** are `-1` and `1`, where the Casimir is at least two. -/
theorem isGreatest_and_isLeast_isIndicialRoot {x : W}
    (hpole : ∃ ε > (0 : ℝ), ∃ ψ j, x ∈ ψ.source ∧ IsPoleChart g o t F ε ψ j)
    (ht : t ≠ 0) (htt : (∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧ t 2 * t 0 - t 0 * t 2 = t 1)
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cl : Fin 3 → V →ₗ[ℝ] V} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) (hx : x ∈ (𝓡∂ 4).boundary W) :
    IsGreatest {lam | lam < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x lam} (-1) ∧
      IsLeast {lam | 0 < lam ∧ IsIndicialRoot P o (scaledLinearization g F) x lam} 1 := by
  have hroot : ∀ {lam : ℝ}, IsIndicialRoot P o (scaledLinearization g F) x lam ↔
      ∃ p : Blocks V, p ≠ 0 ∧ lam • p + poleMap cl p = 0 :=
    isIndicialRoot_iff_of_isPoleChart hpole htt.1 hinc hproj hlie hcl hx
  have habs : ∀ {lam : ℝ}, IsIndicialRoot P o (scaledLinearization g F) x lam → 1 ≤ |lam| := by
    intro lam h
    obtain ⟨p, hp, h⟩ := hroot.1 h
    have h1 := norm_le_poleMap hskew htr hC p
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_smul, Real.norm_eq_abs] at h1
    exact (le_mul_iff_one_le_left (norm_pos_iff.2 hp)).1 h1
  obtain ⟨⟨p, hp, hp1⟩, q, hq, hq1⟩ := exists_poleMap_eq_of_commutator ht htt hinc hproj hcl
  refine ⟨⟨⟨by norm_num, hroot.2 ⟨p, hp, by simp [hp1]⟩⟩, fun lam h => ?_⟩,
    ⟨by norm_num, hroot.2 ⟨q, hq, by simp [hq1]⟩⟩, fun lam h => ?_⟩
  · have := habs h.2
    rw [abs_of_neg h.1] at this
    linarith
  · have := habs h.2
    rwa [abs_of_pos h.1] at this

end FurtherTheorems.NahmPole
