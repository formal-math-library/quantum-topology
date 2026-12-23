/-
The structures at the ends of a family with moved coordinates, with uniform bounds.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedEnds

/-!
# Uniform bounds at the ends of a family with moved coordinates

Wherever the coordinates of a family over the triangle are moved, at the ends it is the path of the
vertex read at an abscissa whose derivatives have bounds that do not depend on the place.  So the
structures at a vertex are one family for compactness.

## Main definitions

* `FurtherProofs.FloerNaturality.chartAbscissa`: the abscissa in the charts at the vertices.

## Main results

* `FurtherProofs.FloerNaturality.hasUniformDerivBounds_chartAbscissa`: its derivatives.
* `FurtherProofs.FloerNaturality.moveEnds_discChart`: the changed family in the charts.
* `FurtherProofs.FloerNaturality.isStructureFamily_chartAbscissa`: the structures at a vertex.
-/

open Complex Filter Set Metric FloerAnalysis HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold Topology Real ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The exponential `e^{-πt}`, cut off at `0`, has bounded derivatives of all orders. -/
theorem hasUniformDerivBounds_exp (ι : Type*) : HasUniformDerivBounds ⊤
    (fun (_ : ι) (t : ℝ) => Real.smoothTransition t * Real.exp (-π * t)) univ := by
  set g : ℝ → ℝ := fun t => Real.smoothTransition t * Real.exp (-π * t) with hg
  have hgs : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine ⟨fun _ => hgs.contDiffOn, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hgs.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C (π ^ k), fun _ t _ => ?_⟩
  rw [iteratedFDerivWithin_univ]
  rcases lt_or_ge t 0 with h | h
  · have h0 : g =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [hg, Real.smoothTransition.zero_of_nonpos (le_of_lt hs)]
    rw [(h0.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using Or.inr (by positivity)
  rcases le_or_gt t 1 with h' | h'
  · exact (hC t ⟨h, h'⟩).trans (le_max_left _ _)
  · have h1 : g =ᶠ[𝓝 t] fun t => Real.exp (-π * t) := by
      filter_upwards [Ioi_mem_nhds h'] with s hs
      simp [hg, Real.smoothTransition.one_of_one_le (le_of_lt hs)]
    rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_exp_const_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans
      (le_max_right _ _)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) h

/-- **The parameter** of the moved coordinate has bounded derivatives of all orders, with bounds
that do not depend on the depth. -/
theorem hasUniformDerivBounds_endParameter {ι : Type*} {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    HasUniformDerivBounds ⊤ (fun i => endParameter (τ i)) univ := by
  have h := (hasUniformDerivBounds_exp ι).comp_affine uniqueDiffOn_univ (s := univ)
    uniqueDiffOn_univ (fun _ => -ContinuousLinearMap.id ℝ ℝ) (fun i => -τ i) (R := 1)
    (fun _ => by simp) fun _ => mapsTo_univ _ _
  have hc : HasUniformDerivBounds ⊤ (fun i (_ : ℝ) => Real.exp (-(π * τ i))) univ :=
    HasUniformDerivBounds.of_const (C := 1) fun i => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.2 (mul_nonneg Real.pi_pos.le (hτ i))
  refine (hc.bilinear h (ContinuousLinearMap.mul ℝ ℝ) uniqueDiffOn_univ).congr fun i t _ => ?_
  show endParameter (τ i) t = Real.exp (-(π * τ i)) *
    (Real.smoothTransition (-τ i + -t) * Real.exp (-π * (-τ i + -t)))
  rw [endParameter, mul_left_comm, ← Real.exp_add]
  congr 2 <;> ring

section Abscissa

variable {ι : Type*} {τ : ι → ℝ} (hτ : ∀ i, 1 ≤ τ i) (k : Fin 3) (lower : Bool)

/-- The abscissa in the chart at the vertex of index `k`, at the lower end (`true`) or at the upper
end (`false`) of the strip, moved beyond the depth `T`. -/
def chartAbscissa (T : ℝ) (k : Fin 3) (lower : Bool) (p : ℝ × ℝ) : ℝ :=
  bif lower then movedPathAbscissa (vertexMove k * endParameter T p.2) p.1
  else 1 - movedPathAbscissa (vertexMove k * endParameter T (-p.2)) (1 - p.1)

/-- It lies in the interval. -/
theorem chartAbscissa_mem (T : ℝ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    chartAbscissa T k lower p ∈ Icc (0 : ℝ) 1 := by
  cases lower
  · exact movedPath_abscissa_mem false (vertexMove k * endParameter T (-p.2)) hp.1
  · exact movedPath_abscissa_mem true (vertexMove k * endParameter T p.2) hp.1

include hτ in
/-- **The abscissa** has bounded derivatives of all orders, with bounds that do not depend on the
depth. -/
theorem hasUniformDerivBounds_chartAbscissa :
    HasUniformDerivBounds ⊤ (fun i => chartAbscissa (τ i) k lower)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_closedStrip
  set Q : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (0 : ℝ) 1
  have hQu : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc zero_lt_one)
  have h0 : ∀ i, 0 ≤ τ i := fun i => zero_le_one.trans (hτ i)
  have hsmall : ∀ i t, vertexMove k * endParameter (τ i) t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    fun i t => abs_le.1 ((abs_mul_endParameter_le k _ _).trans (by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ two_pos ?_
      nlinarith [Real.add_one_le_exp (π * τ i), Real.pi_gt_three, hτ i]))
  have hQ : HasUniformDerivBounds ⊤ (fun (_ : ι) (a : ℝ × ℝ) =>
      bif lower then movedPathAbscissa a.1 a.2 else 1 - movedPathAbscissa a.1 (1 - a.2)) Q :=
    HasUniformDerivBounds.of_contDiffOn_isCompact (contDiffOn_movedPath_abscissa lower)
      ((uniqueDiffOn_Ioo _ _).prod (uniqueDiffOn_Icc zero_lt_one))
      (isCompact_Icc.prod isCompact_Icc)
      (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) subset_rfl) subset_rfl hQu
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hfst : HasUniformDerivBounds ⊤ (fun (_ : ι) (p : ℝ × ℝ) => p.1) S :=
    (HasUniformDerivBounds.of_clm (ι := ι) (ContinuousLinearMap.id ℝ ℝ)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded hI).comp_affine hI hSu
        (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ => 0) (R := 1)
        (fun _ => ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (fun _ p hp => by simpa using hp.1)
      |>.congr fun i p _ => by simp
  have hsnd : HasUniformDerivBounds ⊤ (fun (i : ι) (p : ℝ × ℝ) => vertexMove k *
      endParameter (τ i) (bif lower then p.2 else -p.2)) S :=
    (((hasUniformDerivBounds_endParameter h0).comp_affine uniqueDiffOn_univ hSu
      (fun _ => (bif lower then 1 else -1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => 0)
      (R := 1) (fun _ => by
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
          (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
        cases lower <;> simp) fun _ => mapsTo_univ _ _).clm_comp
        (vertexMove k • ContinuousLinearMap.id ℝ ℝ) hSu).congr fun i p _ => by
          cases lower <;> simp
  refine (hQ.comp (hsnd.prodMk hfst hSu) hQu hSu fun i p hp => ⟨hsmall i _, hp.1⟩).congr
    fun i p _ => ?_
  cases lower <;> rfl

end Abscissa

section Charts

variable {α : Type*} {R T : ℝ} {K : ℂ → α} {Jab Jbc Jac : ℝ → α} (hR : 1 ≤ R) (hRT : R ≤ T)
  (hK : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
    K z = vertexPaths Jab Jbc Jac k (stripCoordinate (vertexTurn k * z)))
  {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1)
include hR hRT hK hp

/-- **The ends in the charts** of the strip at the three vertices. -/
theorem moveEnds_discChart :
    (R < -p.2 → moveEnds T (vertexPaths Jab Jbc Jac) K (discChart 1 (p.1 + p.2 * I)) =
      Jab (chartAbscissa T 0 true p)) ∧
    (R < -p.2 → moveEnds T (vertexPaths Jab Jbc Jac) K (discChart (-I) (p.1 + p.2 * I)) =
      Jbc (chartAbscissa T 1 true p)) ∧
    (R < p.2 → moveEnds T (vertexPaths Jab Jbc Jac) K (discChart 1 (p.1 + p.2 * I)) =
      Jac (chartAbscissa T 2 false p)) := by
  have key : ∀ (k : Fin 3) (q : ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) 1 → R < -q.2 →
      moveEnds T (vertexPaths Jab Jbc Jac) K ((vertexTurn k)⁻¹ * stripMap (q.1 + q.2 * I)) =
        vertexPaths Jab Jbc Jac k (movedPathAbscissa (vertexMove k * endParameter T q.2) q.1) :=
    fun k q hq hd => by
      have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq
      have hdep : vertexDepth k ((vertexTurn k)⁻¹ * stripMap (q.1 + q.2 * I)) = -q.2 := by
        rw [vertexDepth_inv_mul_stripMap k hre]
        simp
      have hmem : (vertexTurn k)⁻¹ * stripMap (q.1 + q.2 * I) ∈ puncturedTriangle :=
        ⟨by simpa [norm_vertexTurn] using norm_stripMap_le hre.1 hre.2, fun hv => by
          have := vertexDepth_eq_zero k hv
          exact hR.not_gt (hd.trans_le (hdep.symm.trans_le (this.trans_le zero_le_one)))⟩
      rw [moveEnds_eq_path hR hRT hK hmem (hdep ▸ hd), endAbscissa_stripMap k T hq]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [vertexTurn, vertexPaths, chartAbscissa, discChart] using key 0 p hp h
  · simpa [vertexTurn, vertexPaths, chartAbscissa, discChart] using key 1 p hp h
  · have h2 := key 2 (1 - p.1, -p.2) ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩ (by simpa using h)
    have he : (vertexTurn 2)⁻¹ * stripMap (((1 - p.1 : ℝ) : ℂ) + ((-p.2 : ℝ) : ℂ) * I) =
        discChart 1 (p.1 + p.2 * I) := by
      rw [show (((1 - p.1 : ℝ) : ℂ) + ((-p.2 : ℝ) : ℂ) * I) = 1 - (p.1 + p.2 * I) by
        push_cast; ring, StripDisc.stripMap_one_sub
        (exp_pi_I_mul_add_I_ne_zero (by simpa using hp.1) (by simpa using hp.2))]
      simp [vertexTurn, discChart]
    rw [he] at h2
    exact h2

end Charts

section Structures

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
  {ι : Type*} {τ : ι → ℝ} (hτ : ∀ i, 1 ≤ τ i) (k : Fin 3) (lower : Bool) (a b : Fin N)
include hP hτ

/-- **The structures** at a vertex, moved beyond any depths, are a family for compactness. -/
theorem isStructureFamily_chartAbscissa :
    IsStructureFamily (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      fun i p => P (chartAbscissa (τ i) k lower p) := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine isStructureFamily_comp_parameter (J := P) (Ω := Icc (0 : ℝ) 1) (L := Icc (0 : ℝ) 1)
    (U := Icc (0 : ℝ) 1) (fun x₀ => ?_) hI isCompact_Icc subset_rfl subset_rfl hI
    (hasUniformDerivBounds_chartAbscissa hτ k lower) (fun i p hp => chartAbscissa_mem k lower _ hp)
    hP.1.1 ?_
  · have h := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hP.1).2 x₀
    simp only [mfld_simps] at h
    exact h
  rintro T' (rfl | rfl) φ L' hφ q hq y hy hyL v hv hmem
  · exact Δ.totallyReal_curve (isNearlySymmetricPathFor_const hP hq) a hφ hy hyL hv hmem
  · exact Δ.totallyReal_curve (isNearlySymmetricPathFor_const hP hq) b hφ hy hyL hv hmem

end Structures

end FurtherProofs.FloerNaturality
