/-
Parallel maps and the curvature on the product of a surface and a plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Basic

/-!
# The product of a surface and a plane

The quarter turns of the two factors are parallel on the one-forms with values in any bundle, and so
is a symbol at a vector of the plane.  They determine the curvature of the one-forms with values in
a line bundle of constant curvature, and that of the values of the operator `(d*, d⁺)`.

## Main definition

* `FurtherProofs.InstantonKnot.quarterTurns`: the quarter turns, followed by linear maps.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.isParallel_quarterTurns`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.isParallel_symbol`: parallel maps.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.forms_curvatureMap`,
  `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.values_curvatureMap`: the
  curvature.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {L L' : W →ₗ[ℝ] W}

/-- The quarter turns of the planes of the first two and of the last two vectors of a frame,
followed by a linear map for each of the planes. -/
def quarterTurns (L L' : W →ₗ[ℝ] W) :
    (PiLp 2 fun _ : Fin 4 => W) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => W where
  toFun a := WithLp.toLp 2 ![-L (a 1), L (a 0), -L' (a 3), L' (a 2)]
  map_add' a b := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c a := by
    ext i
    fin_cases i <;> simp

theorem norm_quarterTurns_le (hL : ∀ p, ‖L p‖ ≤ ‖p‖) (hL' : ∀ p, ‖L' p‖ ≤ ‖p‖)
    (a : PiLp 2 fun _ : Fin 4 => W) : ‖quarterTurns L L' a‖ ≤ ‖a‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h (p : W) := pow_le_pow_left₀ (norm_nonneg _) (hL p) 2
  have h' (p : W) := pow_le_pow_left₀ (norm_nonneg _) (hL' p) 2
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp [quarterTurns]
  linarith [h (a 0), h (a 1), h' (a 2), h' (a 3)]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : ℝ} {k : T.Index} {x : M}

namespace MetricFrame.IsSurfaceTimesPlane

variable (hT : T.IsSurfaceTimesPlane κ)
include hT

/-- The connection only turns the first two vectors of the frame. -/
private theorem exists_connection_eq (hk : x ∈ T.source k) (i : Fin 4) :
    ∃ c : ℝ, T.connection k i x = !![0, c, 0, 0; -c, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  have h2 (m : Fin 4) := hT.connection hk i m (le_refl 2)
  have h3 (m : Fin 4) := hT.connection hk i m (show (2 : Fin 4) ≤ 3 by decide)
  have h (j m : Fin 4) := T.connection_swap k i j m x
  refine ⟨T.connection k i x 0 1, ?_⟩
  ext j m
  fin_cases j <;> fin_cases m <;> simp [h2, h3, h _ 2, h _ 3] <;> linarith [h 0 0, h 0 1, h 1 1]

private theorem sum_turn_planeForm (hk : x ∈ T.source k) (i j : Fin 4) :
    ∑ a, ∑ b, T.turn k x a i * T.turn k x b j * planeForm 0 1 a b = planeForm 0 1 i j ∧
      ∑ a, ∑ b, T.turn k x a i * T.turn k x b j * planeForm 2 3 a b = planeForm 2 3 i j := by
  obtain ⟨a, b, h, hR⟩ := hT.exists_turn_eq hk
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, hR, planeForm, Matrix.single_apply] <;> linarith

/-- **The quarter turns are parallel.** -/
theorem isParallel_quarterTurns [CompleteSpace E] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : MetricBundle T W} {L L' : W →ₗ[ℝ] W}
    (hL : IsParallel G G L) (hL' : IsParallel G G L') :
    IsParallel G.forms G.forms (quarterTurns L L') where
  turn hk p := by
    obtain ⟨a, b, -, h⟩ := hT.exists_turn_eq hk
    ext i
    fin_cases i <;> simp [MetricBundle.forms_turn_apply, Fin.sum_univ_four, h, quarterTurns,
      hL.turn hk, hL'.turn hk]
    abel
  form hk i p := by
    obtain ⟨c, h⟩ := hT.exists_connection_eq hk i
    ext i
    fin_cases i <;> simp [MetricBundle.forms_form_apply, Fin.sum_univ_four, h, quarterTurns,
      hL.form hk, hL'.form hk]
    abel

/-- **A parallel symbol at a vector of the plane** is a parallel map. -/
theorem isParallel_symbol {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
    {γ : Fin 4 → V →L[ℝ] W} (h : IsParallelSymbol F F' γ) {j : Fin 4} (hj : 2 ≤ j) :
    IsParallel F F' (γ j) where
  turn {k x} hk p := by simp [h.turn hk, hT.turn hk _ hj, Matrix.one_apply]
  form {k x} hk i p := by simp [h.form hk, T.connection_swap k i _ j, hT.connection hk i _ hj]

end MetricFrame.IsSurfaceTimesPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

theorem IsParallel.values [CompleteSpace E] {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'}
    (hL : IsParallel F F' L) : IsParallel F.values F'.values (mapForm 4 L) where
  turn {k x} hk a := by
    ext i
    simp [MetricBundle.values_turn_apply, hL.turn hk]
  form {k x} hk i a := by
    ext j
    simp [MetricBundle.values_form_apply, hL.form hk]

namespace MetricBundle.HasConstantCurvature

variable {n : V →ₗ[ℝ] V} {c₁ c₂ : ℝ} (hF : F.HasConstantCurvature n c₁ c₂)
include hF

theorem norm_apply (p : V) : ‖n p‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [← real_inner_self_eq_norm_sq, hF.inner_apply, hF.apply_apply, inner_neg_right, neg_neg]

variable (hT : T.IsSurfaceTimesPlane κ)
include hT

/-- **The curvature of the one-forms** with values in a line bundle of constant curvature. -/
theorem forms_curvatureMap [CompleteSpace E] (i j : Fin 4) (x : M)
    (a : PiLp 2 fun _ : Fin 4 => V) : F.forms.curvatureMap i j x a =
      planeForm 0 1 i j • (c₁ • mapForm 4 n a - κ • quarterTurns .id 0 a) -
        planeForm 2 3 i j • (c₂ • mapForm 4 n a) := by
  have hk := T.mem_source_index x
  have hP := hT.isParallel_quarterTurns (G := F) (L := .id) (L' := 0)
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ ⟨by simp, by simp⟩
  have h0 (b : PiLp 2 fun _ : Fin 4 => V) (m : Fin 4) :
      ∑ l, planeForm 0 1 m l • b l = -quarterTurns .id 0 b m := by
    fin_cases m <;> simp [planeForm, Matrix.single_apply, quarterTurns]
  have h1 (i j : Fin 4) (b : PiLp 2 fun _ : Fin 4 => V) :
      F.forms.gaugeCurvature (T.index x) i j x b =
        planeForm 0 1 i j • (c₁ • mapForm 4 n b - κ • quarterTurns .id 0 b) -
          planeForm 2 3 i j • (c₂ • mapForm 4 n b) := by
    ext m : 1
    simp only [F.forms_gaugeCurvature_apply hk, hF.gaugeCurvature hk, hT.riemann hk,
      Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, h0, PiLp.sub_apply, PiLp.smul_apply,
      mapForm_apply]
    module
  simp only [curvatureMap, ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
  refine (F.forms.turn (T.index x) x).symm_apply_eq.2 ?_
  simp only [map_sub, map_smul, hP.turn hk, hF.isParallel.forms.turn hk]
  rw [← (hT.sum_turn_planeForm hk i j).1, ← (hT.sum_turn_planeForm hk i j).2]
  simp only [Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  refine (congrArg _ (h1 p q (F.forms.turn _ x a))).trans ?_
  module

/-- **The curvature of the values** of the operator `(d*, d⁺)` on these forms. -/
theorem values_curvatureMap [FiniteDimensional ℝ E] [BoundarylessManifold I M] (i j : Fin 4) (x : M)
    (a : PiLp 2 fun _ : Fin 4 => V) : F.values.curvatureMap i j x a =
      planeForm 0 1 i j • (c₁ • mapForm 4 n a - κ • quarterTurns 0 .id a) -
        planeForm 2 3 i j • (c₂ • mapForm 4 n a) := by
  obtain ⟨a, rfl⟩ := isDiracSymbol_valueSymbol.surjective 3 a
  have h := (hT.isParallel_symbol F.isParallelSymbol_valueSymbol (j := 3)
    (by decide)).curvatureMap i j x a
  have h1 : valueSymbol V 3 (mapForm 4 n a) = mapForm 4 n (valueSymbol V 3 a) := by
    ext i
    simp [valueSymbol_apply]
  have h2 : valueSymbol V 3 (quarterTurns .id 0 a) = quarterTurns 0 .id (valueSymbol V 3 a) := by
    ext i
    fin_cases i <;> simp [valueSymbol_apply, quarterTurns, Fin.sum_univ_four, symbolMatrix]
  simp only [ContinuousLinearMap.coe_coe, hF.forms_curvatureMap hT, map_sub, map_smul, h1, h2] at h
  exact h

end MetricBundle.HasConstantCurvature

end FurtherProofs.InstantonKnot
