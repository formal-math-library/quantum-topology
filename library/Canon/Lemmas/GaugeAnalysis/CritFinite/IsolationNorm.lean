/-
Bounds of one-forms on charts from bounds on the half cubes of patches that cover.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.PatchOverlap
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra

/-!
# One-forms read on patches

Near a regular point over a point of a patch a one-form of a bundle is a fixed smooth expression in
its components pulled back to the patch.  So if finitely many half cubes cover, bounds on those,
of any order, give bounds on every compact subset of every chart and every smaller cube.

## Main definitions

* `GaugeAnalysis.IsPatchBound`: a bound on the half cubes.

## Main results

* `GaugeAnalysis.exists_patchFormula`: the expression.
* `GaugeAnalysis.exists_bound_chart`, `GaugeAnalysis.exists_bound_pull`: the uniform bounds.
* `GaugeAnalysis.exists_isBoundedFamily_chart`: the bounds of higher order.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}

/-- The components of the one-form pulled back to the half cubes of the patches are at most `N`. -/
def IsPatchBound (s : Set (Patch A)) (b : FrameOneForm A) (N : ℝ) : Prop :=
  ∀ a ∈ s, ∀ x ∈ cube 3 (1 / 2), ∀ μ, ‖a.pullForm b μ x‖ ≤ N

namespace Patch

variable (a : Patch A)

/-- Pulling back a difference. -/
theorem pullForm_sub (b b' : FrameOneForm A) (μ : Fin 3) (x : Coord 3) :
    a.pullForm (b - b') μ x = a.pullForm b μ x - a.pullForm b' μ x := by
  simp [pullForm, formPotential_apply, smul_sub, Finset.sum_sub_distrib]

/-- Pulling back a multiple. -/
theorem pullForm_smul (c : ℝ) (b : FrameOneForm A) (μ : Fin 3) (x : Coord 3) :
    a.pullForm (c • b) μ x = c • a.pullForm b μ x := by
  simp [pullForm, formPotential_apply, Finset.smul_sum, smul_comm c]

end Patch

/-- A coordinate of the image of a coordinate vector is at most the norm of the map. -/
theorem abs_apply_single_le (L : Coord 3 →L[ℝ] Coord 3) (μ ν : Fin 3) :
    |L (EuclideanSpace.single μ 1) ν| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ ν).trans ((L.le_opNorm _).trans_eq ?_)
  rw [PiLp.norm_single, norm_one, mul_one]

/-- **A one-form from its components on a patch**, near a regular point over the patch. -/
theorem exists_patchFormula (P : BifoldBundle A) (a : Patch A) {i : A.Index} {x : Coord 3}
    (hx : A.IsRegularPoint i x) {z : Coord 3} (hz : z ∈ a.source)
    (hp : a.point z = A.chart i x) :
    ∃ (V : Set (Coord 3)) (χ : Coord 3 → Coord 3) (T : Coord 3 → End3), IsOpen V ∧ x ∈ V ∧
      V ⊆ {y | A.IsRegularPoint i y} ∧ ContDiffOn ℝ ∞ χ V ∧ χ x = z ∧ ContDiffOn ℝ ∞ T V ∧
      (∀ y ∈ V, χ y ∈ a.source ∧ a.point (χ y) = A.chart i y ∧ IsRotation (T y) ∧
        T y = P.transition i a.index y (a.toFun (χ y))) ∧
      ∀ b, P.IsOneForm b → ∀ y ∈ V, ∀ μ, b i y μ = star (T y) *
        (∑ ν, fderiv ℝ χ y (EuclideanSpace.single μ 1) ν • a.pullForm b ν (χ y)) * T y := by
  obtain ⟨U, ψ, hψ, hxU, hψx, hreg⟩ := exists_lift_regular hx (a.mapsTo hz).1 hp.symm
  obtain ⟨W, g, hW, hzW, hg, hgz, hgW⟩ := a.exists_inverse hz
  obtain ⟨T, hT, hTe⟩ := P.exists_extension i a.index U ψ hψ
  have hVo : IsOpen (U ∩ ψ ⁻¹' W) := hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 hW
  have hχ : ContDiffOn ℝ ∞ (fun y => g (ψ y)) (U ∩ ψ ⁻¹' W) :=
    hg.comp (hψ.2.2.2.1.mono inter_subset_left) fun y hy => hy.2
  have heq : ∀ y ∈ U ∩ ψ ⁻¹' W, T y = P.transition i a.index y (ψ y) := fun y hy =>
    hTe y hy.1 (hreg y hy.1).1.2
  refine ⟨U ∩ ψ ⁻¹' W, fun y => g (ψ y), T, hVo, ⟨hxU, by rwa [mem_preimage, hψx]⟩,
    fun y hy => (hreg y hy.1).1, hχ, by simp only [hψx, hgz], hT.mono inter_subset_left,
    fun y hy => ⟨(hgW _ hy.2).1, ?_, ?_, ?_⟩, fun b hb y hy μ => ?_⟩
  · show A.chart a.index (a.toFun (g (ψ y))) = _
    rw [(hgW _ hy.2).2, hψ.2.2.2.2 y hy.1]
  · rw [heq y hy]
    exact P.isRotation _ _ _ _ (hreg y hy.1).1 (hreg y hy.1).2 (hψ.2.2.2.2 y hy.1).symm
  · rw [(hgW _ hy.2).2, heq y hy]
  · rw [oneForm_lift_eq hb hψ hy.1 (hreg y hy.1).1 μ, heq y hy]
    congr 2
    set χy := g (ψ y)
    have hχd : DifferentiableAt ℝ (fun t => g (ψ t)) y :=
      (hχ.contDiffAt (hVo.mem_nhds hy)).differentiableAt (by simp)
    have hfd : DifferentiableAt ℝ a.toFun χy := (a.contDiffOn_toFun.contDiffAt
      (a.isOpen_source.mem_nhds (hgW _ hy.2).1)).differentiableAt (by simp)
    have hD : fderiv ℝ ψ y = (fderiv ℝ a.toFun χy).comp (fderiv ℝ (fun t => g (ψ t)) y) := by
      rw [← fderiv_comp y hfd hχd]
      exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hVo.mem_nhds hy)
        fun t ht => (hgW _ ht.2).2.symm)
    have hL : formPotential b a.index (ψ y) (fderiv ℝ ψ y (EuclideanSpace.single μ 1)) =
        ∑ ν, fderiv ℝ (fun t => g (ψ t)) y (EuclideanSpace.single μ 1) ν •
          a.pullForm b ν χy := by
      rw [hD, ContinuousLinearMap.comp_apply]
      set v := fderiv ℝ (fun t => g (ψ t)) y (EuclideanSpace.single μ 1)
      conv_lhs => rw [show v = ∑ ν, v ν • EuclideanSpace.single ν (1 : ℝ) by
        ext k; simp [Pi.single_apply]]
      simp only [map_sum, map_smul, Patch.pullForm]
      rw [show a.toFun χy = ψ y from (hgW _ hy.2).2]
    rw [← hL, formPotential_apply]
    rfl

variable {s : Set (Patch A)} (hcov : ∀ p : M, p ∉ S → ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))

include hcov

/-- Near a regular point the expression uses the half cube of one of the patches. -/
theorem exists_patchFormula_halfCube (P : BifoldBundle A) {i : A.Index} {x : Coord 3}
    (hx : A.IsRegularPoint i x) :
    ∃ a ∈ s, ∃ (ρ : ℝ) (χ : Coord 3 → Coord 3) (T : Coord 3 → End3) (O : Set (Coord 3)),
      0 < ρ ∧ IsOpen O ∧ closedBall x ρ ⊆ O ∧ ContDiffOn ℝ ∞ χ O ∧ ContDiffOn ℝ ∞ T O ∧
      (∀ y ∈ closedBall x ρ, χ y ∈ cube 3 (1 / 2) ∧ a.point (χ y) = A.chart i y ∧
        IsRotation (T y) ∧ T y = P.transition i a.index y (a.toFun (χ y)) ∧
        A.IsRegularPoint i y) ∧
      ∀ b, P.IsOneForm b → ∀ y ∈ O, ∀ μ, b i y μ = star (T y) *
        (∑ ν, fderiv ℝ χ y (EuclideanSpace.single μ 1) ν • a.pullForm b ν (χ y)) * T y := by
  obtain ⟨a, ha, z, hz, hzp⟩ := hcov (A.chart i x)
    (fun h => (A.chart_mem_iff i x hx.1).1 h hx.2)
  obtain ⟨V, χ, T, hVo, hxV, hVr, hχ, hχx, hT, hval, hlaw⟩ :=
    exists_patchFormula P a hx (a.cube_subset (by norm_num) hz) hzp
  obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (hVo.mem_nhds hxV) ((hχ.continuousOn.continuousAt
      (hVo.mem_nhds hxV)).preimage_mem_nhds ((isOpen_cube _).mem_nhds (hχx.symm ▸ hz))))
  exact ⟨a, ha, ρ, χ, T, V, hρ, hVo, fun y hy => (hsub hy).1, hχ, hT, fun y hy =>
    ⟨(hsub hy).2, (hval y (hsub hy).1).2.1, (hval y (hsub hy).1).2.2.1,
      (hval y (hsub hy).1).2.2.2, hVr (hsub hy).1⟩, hlaw⟩

/-- **Uniform bounds on charts** from bounds on the half cubes. -/
theorem exists_bound_chart (P : BifoldBundle A) (i : A.Index) {C : Set (Coord 3)}
    (hC : IsCompact C) (hCr : C ⊆ {y | A.IsRegularPoint i y}) :
    ∃ K, 0 ≤ K ∧ ∀ b N, P.IsOneForm b → 0 ≤ N → IsPatchBound s b N →
      ∀ y ∈ C, ∀ μ, ‖b i y μ‖ ≤ K * N := by
  refine hC.induction_on (p := fun t => ∃ K, 0 ≤ K ∧ ∀ b N, P.IsOneForm b → 0 ≤ N →
    IsPatchBound s b N → ∀ y ∈ t, ∀ μ, ‖b i y μ‖ ≤ K * N)
    ⟨0, le_rfl, fun _ _ _ _ _ _ h => h.elim⟩
    (fun t t' htt h => h.imp fun K hK => ⟨hK.1, fun b N hb hN hbd y hy =>
      hK.2 b N hb hN hbd y (htt hy)⟩) ?_ fun x hx => ?_
  · rintro t t' ⟨K, hK0, hK⟩ ⟨K', -, hK'⟩
    refine ⟨max K K', le_max_of_le_left hK0, fun b N hb hN hbd y hy μ => ?_⟩
    rcases hy with hy | hy
    · exact (hK b N hb hN hbd y hy μ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
    · exact (hK' b N hb hN hbd y hy μ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
  obtain ⟨a, ha, ρ, χ, T, O, hρ, hO, hρO, hχ, -, hval, hlaw⟩ :=
    exists_patchFormula_halfCube hcov P (hCr hx)
  obtain ⟨D, hD⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn
    ((hχ.continuousOn_fderiv_of_isOpen hO (by simp)).mono hρO)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x (mem_closedBall_self hρ.le))
  refine ⟨closedBall x ρ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hρ), 3 * D,
    by positivity, fun b N hb hN hbd y hy μ => ?_⟩
  obtain ⟨hyc, -, hrot, -, -⟩ := hval y hy
  have hu := mem_unitary_of_isRotation hrot
  rw [hlaw b hb y (hρO hy) μ, CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (D * N) fun ν _ => ?_).trans_eq
    (by simp [mul_assoc]))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((abs_apply_single_le _ μ ν).trans (hD y hy)) (hbd a ha _ hyc ν)
    (norm_nonneg _) hD0

/-- **Uniform bounds on smaller cubes** from bounds on the half cubes. -/
theorem exists_bound_pull (P : BifoldBundle A) (a : Patch A) {r : ℝ} (hr : r < 1) :
    ∃ K, 0 ≤ K ∧ ∀ b N, P.IsOneForm b → 0 ≤ N → IsPatchBound s b N →
      ∀ z ∈ cube 3 r, ∀ μ, ‖a.pullForm b μ z‖ ≤ K * N := by
  have hsub : closure (cube 3 r) ⊆ a.source :=
    (closure_mono (show cube 3 r ⊆ cube 3 1 from fun _ hx μ => (hx μ).trans hr)).trans
      a.closure_subset
  have hK := Patch.isCompact_closure_cube (r := r)
  obtain ⟨K, hK0, hKb⟩ := exists_bound_chart hcov P a.index
    (hK.image_of_continuousOn (a.contDiffOn_toFun.continuousOn.mono hsub))
    (image_subset_iff.2 fun z hz => a.mapsTo (hsub hz))
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((a.contDiffOn_toFun.continuousOn_fderiv_of_isOpen a.isOpen_source (by simp)).mono hsub)
  refine ⟨3 * |D| * K, by positivity, fun b N hb hN hbd z hz μ => ?_⟩
  rw [Patch.pullForm, formPotential_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (|D| * (K * N))
    fun ν _ => ?_).trans_eq (by simp [mul_assoc]))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((abs_apply_single_le _ μ ν).trans
    ((hD z (subset_closure hz)).trans (le_abs_self D)))
    (hKb b N hb hN hbd _ ⟨z, subset_closure hz, rfl⟩ ν) (norm_nonneg _) (abs_nonneg _)

/-- **Bounds of higher order on charts** from those on the half cubes. -/
theorem exists_isBoundedFamily_chart (P : BifoldBundle A) {ι : Type*} {k : ℕ}
    {b : ι → FrameOneForm A} (hb : ∀ t, P.IsOneForm (b t))
    (hbd : ∀ a ∈ s, ∀ ν, IsBoundedFamily k (fun t => a.pullForm (b t) ν) (cube 3 (1 / 2)))
    {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) (μ : Fin 3) :
    ∃ V ∈ 𝓝 x, IsBoundedFamily k (fun t y => b t i y μ) V := by
  obtain ⟨a, ha, ρ, χ, T, O, hρ, hO, hρO, hχ, hT, hval, hlaw⟩ :=
    exists_patchFormula_halfCube hcov P hx
  have hfix : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Coord 3 → F},
      ContDiffOn ℝ ∞ φ O → IsBoundedFamily k (fun (_ : ι) => φ) (ball x ρ) := fun hφ =>
    .of_smooth isOpen_ball hO hφ (isCompact_closedBall x ρ) ball_subset_closedBall hρO
  refine ⟨ball x ρ, ball_mem_nhds x hρ,
    (((hfix ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hT)).mul
    (IsBoundedFamily.sum Finset.univ isOpen_ball fun ν _ => IsBoundedFamily.bilinear
      (hfix (φ := fun y => fderiv ℝ χ y (EuclideanSpace.single μ 1) ν)
        ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
          ((hχ.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const)))
      ((hbd a ha ν).comp_right isOpen_ball hO hχ (isCompact_closedBall x ρ) ball_subset_closedBall
        hρO fun y hy => (hval y (ball_subset_closedBall hy)).1)
      (ContinuousLinearMap.lsmul ℝ ℝ (E := End3)))).mul (hfix hT)).congr fun t y hy => ?_⟩
  exact hlaw (b t) (hb t) y (hρO (ball_subset_closedBall hy)) μ

end GaugeAnalysis

end
