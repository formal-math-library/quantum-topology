/-
The spectral flow along the radial connections of the three-sphere.
-/
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields
import Canon.Lemmas.GaugeAnalysis.ClosedSphereGap
import Canon.Lemmas.SpectralFlow.Diagonal
import Canon.Lemmas.SpectralFlow.RegularOperator
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Three eigenvalues rise along `s (i, j, k)`

At the connection `s (i, j, k)` of the three-sphere in its quaternion frame the pairs
`(q, r ⁅i, q⁆, r ⁅j, q⁆, r ⁅k, q⁆)`, `q` an imaginary quaternion, are eigenvectors for
`μ = s - 1 + √((s - 1)² + 8 s²)`, with `r = s / (μ + 2 - 2 s)`.  By the gap at the trivial
connection there are no others with eigenvalue in `[-1/4, 1/4]` for `s ≤ 1/50`, so after a shift
by a positive number of at most `μ` the flow from the trivial connection is three.

* `GaugeAnalysis.SphereGrade.mem_range_radialPair`: the eigenvectors in the window.
* `GaugeAnalysis.SphereGrade.isSpectralFlow_radial`: the flow.
* `GaugeAnalysis.SphereGrade.isSpectralFlow_constant_trivial`: a constant family at the trivial
  connection, of whatever scale and shift, has flow zero.
-/

open Set Module MeasureTheory Filter Topology
open InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open SingularInstanton (imUnit)
open Manifold (RoundThree)

noncomputable section

namespace GaugeAnalysis.SphereGrade

/-- The eigenvalue `s - 1 + √((s - 1)² + 8 s²)`. -/
def radialValue (s : ℝ) : ℝ := s - 1 + √((s - 1) ^ 2 + 8 * s ^ 2)

/-- The coefficient of the forms in the eigenvectors. -/
def radialCoeff (s : ℝ) : ℝ := s / (radialValue s + 2 - 2 * s)

/-- The connection `s (i, j, k)`. -/
def radialForm (s : ℝ) : Form RoundThree := fun a _ => s • imUnit a

/-- It is a connection. -/
theorem isConnection_radialForm (s : ℝ) : IsConnection (radialForm s) := fun a =>
  ⟨contMDiff_const, fun _ => by simp [radialForm, imUnit_re]⟩

/-- It is the trivial connection for `s = 0`. -/
theorem radialForm_zero : radialForm 0 = 0 := by
  funext a p
  simp [radialForm]

/-- The eigenvalue vanishes at zero. -/
theorem radialValue_zero : radialValue 0 = 0 := by
  simp [radialValue]

/-- The eigenvalue is at least `2 s²` and at most `8 s²` for small `s`. -/
theorem radialValue_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    2 * s ^ 2 ≤ radialValue s ∧ radialValue s ≤ 8 * s ^ 2 := by
  have hq : 0 ≤ (s - 1) ^ 2 + 8 * s ^ 2 := by positivity
  have hsq := Real.sq_sqrt hq
  have hn := Real.sqrt_nonneg ((s - 1) ^ 2 + 8 * s ^ 2)
  constructor <;> rw [radialValue] <;>
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
      pow_nonneg h0 4]

/-- The eigenvalue is a root of `μ (μ + 2 - 2 s) = 8 s²`. -/
theorem radialValue_mul (s : ℝ) : radialValue s * (radialValue s + 2 - 2 * s) = 8 * s ^ 2 := by
  have hq : 0 ≤ (s - 1) ^ 2 + 8 * s ^ 2 := by positivity
  rw [radialValue]
  linear_combination Real.sq_sqrt hq

/-- The eigenvalue depends continuously on `s`. -/
theorem continuous_radialValue : Continuous radialValue := by
  unfold radialValue
  fun_prop

/-- The imaginary quaternion with the coordinates `v`. -/
def imVec : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] := Fintype.linearCombination ℝ imUnit

/-- The coordinates of `imVec v`. -/
theorem imVec_parts (v : Fin 3 → ℝ) :
    (imVec v).re = 0 ∧ (imVec v).imI = v 0 ∧ (imVec v).imJ = v 1 ∧ (imVec v).imK = v 2 := by
  simp [imVec, Fintype.linearCombination_apply, Fin.sum_univ_three, imUnit_re, imUnit_imI,
    imUnit_imJ, imUnit_imK]

/-- The pair `(q, r ⁅i, q⁆, r ⁅j, q⁆, r ⁅k, q⁆)` of an imaginary quaternion `q`. -/
def radialPair (s : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Pair RoundThree where
  toFun v := (fun _ => imVec v, fun a _ => radialCoeff s • ⁅imUnit a, imVec v⁆)
  map_add' v w := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp
    · simp only [map_add, Ring.lie_def, mul_add, add_mul, Prod.snd_add, Pi.add_apply]
      module
  map_smul' c v := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp
    · simp only [map_smul, Ring.lie_def, mul_smul_comm, smul_mul_assoc, RingHom.id_apply,
        Prod.smul_snd, Pi.smul_apply]
      module

/-- These pairs are smooth. -/
theorem isSmoothPair_radialPair (s : ℝ) (v : Fin 3 → ℝ) : IsSmoothPair (radialPair s v) :=
  ⟨contMDiff_const, fun _ => (imVec_parts v).1, fun a => ⟨contMDiff_const, fun _ => by
    simp [radialPair, Ring.lie_def, imUnit_re, (imVec_parts v).1]
    ring_nf
    simp⟩⟩

/-- The embedding is injective. -/
theorem radialPair_injective (s : ℝ) : Function.Injective (radialPair s) := fun v w h => by
  have h0 : imVec v = imVec w :=
    congrFun (congrArg Prod.fst h) ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨-, a, b, c⟩ := imVec_parts v
  obtain ⟨-, a', b', c'⟩ := imVec_parts w
  rw [h0] at a b c
  funext i
  fin_cases i
  · exact a.symm.trans a'
  · exact b.symm.trans b'
  · exact c.symm.trans c'

/-- At zero the pairs have form zero. -/
theorem radialPair_zero_snd (v : Fin 3 → ℝ) : (radialPair 0 v).2 = 0 := by
  funext a p
  simp [radialPair, radialCoeff]

/-- **The pairs are eigenvectors.** -/
theorem extendedHessian_radialPair {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) (v : Fin 3 → ℝ) :
    extendedHessian sphereModel (radialForm s) (radialPair s v) =
      radialValue s • radialPair s v := by
  have hm := (radialValue_mem h0 h1).1
  have hd : 0 < radialValue s + 2 - 2 * s := by nlinarith
  set μ := radialValue s
  set r := radialCoeff s with hr
  have hr1 : r * (μ + 2 - 2 * s) = s := div_mul_cancel₀ s hd.ne'
  have hr2 : 8 * s * r = μ := by
    rw [hr, radialCoeff, mul_div_assoc', div_eq_iff hd.ne', radialValue_mul]
    ring
  obtain ⟨q0, -⟩ := imVec_parts v
  set q := imVec v
  have hconst : ∀ (a : Fin 3) (c : ℍ[ℝ]) (p : RoundThree),
      sphereModel.deriv a (fun _ => c) p = 0 := fun a c p =>
    Manifold.frameDeriv_fun_const (e := sphereModel.toFun) (i := a) c p
  have l0 : ⁅imUnit 0, ⁅imUnit 0, q⁆⁆ + ⁅imUnit 1, ⁅imUnit 1, q⁆⁆ + ⁅imUnit 2, ⁅imUnit 2, q⁆⁆ =
      (-8 : ℝ) • q := by
    ext <;> simp [Ring.lie_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, q0] <;> ring
  have l1 : ∀ a, ⁅imUnit (a + 1), ⁅imUnit (a + 2), q⁆⁆ - ⁅imUnit (a + 2), ⁅imUnit (a + 1), q⁆⁆ =
      (2 : ℝ) • ⁅imUnit a, q⁆ := fun a => by
    fin_cases a <;> ext <;>
      simp [Ring.lie_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, q0] <;> ring
  have hsl : ∀ (x y : ℍ[ℝ]) (c d : ℝ), ⁅c • x, d • y⁆ = (c * d) • ⁅x, y⁆ := fun x y c d => by
    simp only [Ring.lie_def, smul_mul_smul_comm, smul_sub, mul_comm d c]
  refine Prod.ext (funext fun p => ?_) (funext fun a => funext fun p => ?_)
  · change covAdjoint sphereModel (radialForm s) (fun a _ => r • ⁅imUnit a, q⁆) p = μ • q
    simp only [covAdjoint, radialForm, hconst, frameDivergence_sphereModel, zero_smul, zero_add,
      hsl, Fin.sum_univ_three]
    rw [← smul_add, ← smul_add, l0, smul_smul, ← neg_smul, ← hr2]
    ring_nf
  · change covDeriv sphereModel (radialForm s) (fun _ => q) a p +
      starCovCurl sphereModel (radialForm s) (fun a _ => r • ⁅imUnit a, q⁆) a p =
        μ • r • ⁅imUnit a, q⁆
    have hq : ⁅s • imUnit a, q⁆ = s • ⁅imUnit a, q⁆ := by
      simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
    simp only [covDeriv, starCovCurl, radialForm, hconst, sub_zero, zero_add, zero_sub, hsl, hq,
      sum_structureFunction_sphere p (fun k => r • ⁅imUnit k, q⁆) a]
    linear_combination (norm := module) (s * r) • l1 a -
      congrArg (fun t : ℝ => t • ⁅imUnit a, q⁆) hr1

/-- The extended Hessians along the radial connections are near that at the trivial one. -/
theorem norm_radial_sub_le {s : ℝ} (hs : 0 ≤ s) (u : PairFields sphereModel) :
    ‖extendedHessianEnd (isConnection_radialForm s) u -
        extendedHessianEnd (isConnection_radialForm 0) u‖ ≤ 12 * s * ‖u‖ := by
  set w := extendedHessianEnd (isConnection_radialForm s) u -
    extendedHessianEnd (isConnection_radialForm 0) u
  have hl : ∀ (a : Fin 3) (q : ℍ[ℝ]) (N : ℝ), ‖q‖ ≤ N → ‖⁅s • imUnit a, q⁆‖ ≤ 2 * s * N :=
    fun a q N h => by
      rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      have hu : ‖s • imUnit a‖ = s := by
        rw [norm_smul, SingularInstanton.norm_imUnit, mul_one, Real.norm_of_nonneg hs]
      have h1 := norm_mul_le (s • imUnit a) q
      have h2 := norm_mul_le q (s • imUnit a)
      rw [hu] at h1 h2
      nlinarith [mul_le_mul_of_nonneg_left h hs]
  have hpt : ∀ p, ‖w p‖ ≤ 12 * s * ‖u p‖ := fun p => by
    set N := ‖u p‖
    have hN : ∀ k, ‖(u p).1 k‖ ≤ N := fun k => PiLp.norm_apply_le (u p).1 k
    set U := toPair u
    set d : PairValue := pairVec (extendedHessian sphereModel (radialForm s) U) p -
      pairVec (extendedHessian sphereModel (radialForm 0) U) p
    have hw : ‖w p‖ = ‖d‖ := by
      rw [FrameFields.coe_sub, Pi.sub_apply, Submodule.coe_norm, Submodule.coe_sub,
        ← pairVec_toPair, ← pairVec_toPair, toPair_extendedHessianEnd, toPair_extendedHessianEnd]
    have hk : ∀ k, ‖d k‖ ≤ 6 * s * N := by
      intro k
      refine Fin.cases ?_ (fun a => ?_) k
      · rw [show d 0 = -(⁅s • imUnit 0, U.2 0 p⁆ + ⁅s • imUnit 1, U.2 1 p⁆ +
            ⁅s • imUnit 2, U.2 2 p⁆) by
          simp [d, pairVec, extendedHessian, covAdjoint, radialForm, Fin.sum_univ_three,
            Ring.lie_def]
          abel, norm_neg]
        exact norm_add₃_le.trans
          (by linarith [hl 0 (U.2 0 p) N (hN 1), hl 1 (U.2 1 p) N (hN 2), hl 2 (U.2 2 p) N (hN 3)])
      · rw [show d a.succ = ⁅s • imUnit a, U.1 p⁆ + ⁅s • imUnit (a + 1), U.2 (a + 2) p⁆ +
            -⁅s • imUnit (a + 2), U.2 (a + 1) p⁆ by
          fin_cases a <;>
            · simp [d, pairVec, extendedHessian, covDeriv, starCovCurl, radialForm, Ring.lie_def]
              abel]
        refine norm_add₃_le.trans ?_
        rw [norm_neg]
        linarith [hl a (U.1 p) N (hN 0),
          hl (a + 1) (U.2 (a + 2) p) N (hN (a + 2 : Fin 3).succ),
          hl (a + 2) (U.2 (a + 1) p) N (hN (a + 1 : Fin 3).succ)]
    rw [hw]
    have hN0 : 0 ≤ N := norm_nonneg _
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hk 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hk 1) 2, pow_le_pow_left₀ (norm_nonneg _) (hk 2) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hk 3) 2]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [← real_inner_self_eq_norm_sq, mul_pow, ← real_inner_self_eq_norm_sq u, FrameFields.inner_def,
    FrameFields.inner_def, ← integral_const_mul]
  refine integral_mono (FrameFields.integrable_inner w w)
    ((FrameFields.integrable_inner u u).const_mul _) fun p => ?_
  simp only [real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2

/-- Near the trivial connection at most three eigenvalues lie in `[-1/4, 1/4]`. -/
theorem finrank_window_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 50) :
    Module.finrank ℝ (SpectralFlow.spectralSubspace
      ((extendedHessianEnd (e := sphereModel) (isConnection_radialForm s)).toPMap ⊤)
        (Icc (-(1 / 4)) (1 / 4))) ≤ 3 := by
  have hreg : ∀ r, SpectralFlow.RegularOperator
      (extendedHessianEnd (e := sphereModel) (isConnection_radialForm r)) := fun r =>
    (solvableOperator_extendedHessianEnd (isConnection_radialForm r)).toRegularOperator
  set T := extendedHessianEnd (e := sphereModel) (isConnection_radialForm 0) with hT
  set T' := extendedHessianEnd (e := sphereModel) (isConnection_radialForm s)
  obtain ⟨m, hm, -, hb⟩ := (hreg 0).exists_lt_norm_sub_of_orthogonal 0 (1 / 2)
  set W := SpectralFlow.spectralSubspace (T.toPMap ⊤) (Icc (0 - 1 / 2) (0 + 1 / 2)) with hWdef
  have := (hreg 0).finiteDimensional_spectralSubspace (0 - 1 / 2) (0 + 1 / 2)
  have := (hreg s).finiteDimensional_spectralSubspace (-(1 / 4)) (1 / 4)
  have hle : W.map toPair ≤ LinearMap.range (radialPair 0) := by
    rw [hWdef, SpectralFlow.spectralSubspace, Submodule.map_iSup]
    refine iSup_le fun μ => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hμ => ?_
    rintro _ ⟨v, hv, rfl⟩
    have he := congrArg toPair (SpectralFlow.mem_eigenspace_toPMap_iff.1 hv)
    rw [hT, toPair_extendedHessianEnd, map_smul, radialForm_zero] at he
    obtain ⟨hb0, hconst, -⟩ := eq_const_of_extendedHessian_zero (isSmoothPair_toPair v)
      (abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩) he
    set q := (toPair v).1 ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨![q.imI, q.imJ, q.imK], Prod.ext (funext fun p => ?_)
      ((radialPair_zero_snd _).trans hb0.symm)⟩
    obtain ⟨a, b, c, d⟩ := imVec_parts ![q.imI, q.imJ, q.imK]
    rw [show (toPair v).1 p = q from hconst p _]
    change imVec ![q.imI, q.imJ, q.imK] = q
    ext
    · exact a.trans ((isSmoothPair_toPair v).2.1 _).symm
    · simpa using b
    · simpa using c
    · simpa using d
  have hW : Module.finrank ℝ W ≤ 3 := by
    rw [(Submodule.equivMapOfInjective toPair toPair_injective W).finrank_eq]
    exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans_eq (by simp))
  refine le_trans (SpectralFlow.finrank_le_of_forall_mem_orthogonal_eq_zero (L := W)
    fun v hv hvo => ?_).2 hW
  by_contra hv0
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 := SpectralFlow.norm_sub_smul_le_of_mem_spectralSubspace (hreg s).isSymmetric (c := 0)
    (ρ := 1 / 4) (fun μ hμ _ => abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩) hv
  have h2 := hb v hvo
  have h3 := norm_radial_sub_le hs v
  have h4 := norm_sub_norm_le (T v) (T' v)
  rw [norm_sub_rev] at h4
  rw [zero_smul, sub_zero, abs_of_pos (by norm_num)] at h1
  rw [zero_smul, sub_zero] at h2
  nlinarith [mul_le_mul_of_nonneg_right hs1 hn.le, mul_lt_mul_of_pos_right hm hn]

/-- **The eigenvectors in the window** are the radial pairs. -/
theorem mem_range_radialPair {s ν : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 50) (hν : |ν| ≤ 1 / 4)
    {u : Pair RoundThree} (hu : IsSmoothPair u)
    (h : extendedHessian sphereModel (radialForm s) u = ν • u) :
    u ∈ LinearMap.range (radialPair s) ∧ (ν ≠ radialValue s → u = 0) := by
  have hs2 : s ≤ 1 / 2 := hs1.trans (by norm_num)
  have := ((solvableOperator_extendedHessianEnd (e := sphereModel)
    (isConnection_radialForm s)).toRegularOperator).finiteDimensional_spectralSubspace
      (-(1 / 4)) (1 / 4)
  set T := extendedHessianEnd (e := sphereModel) (isConnection_radialForm s) with hT
  set W := SpectralFlow.spectralSubspace (T.toPMap ⊤) (Icc (-(1 / 4)) (1 / 4))
  obtain ⟨hl, hl'⟩ := radialValue_mem hs hs2
  have hmem : ∀ (w : Pair RoundThree) (hw : IsSmoothPair w) (μ : ℝ), |μ| ≤ 1 / 4 →
      extendedHessian sphereModel (radialForm s) w = μ • w → w ∈ W.map toPair :=
    fun w hw μ hμ he => by
      refine ⟨ofPair sphereModel w hw,
        SpectralFlow.eigenspace_le_spectralSubspace _ (abs_le.1 hμ) ?_, toPair_ofPair _ _⟩
      rw [SpectralFlow.mem_eigenspace_toPMap_iff]
      exact toPair_injective (by rw [hT, toPair_extendedHessianEnd, map_smul, toPair_ofPair, he])
  have hle : LinearMap.range (radialPair s) ≤ W.map toPair := by
    rintro _ ⟨v, rfl⟩
    exact hmem _ (isSmoothPair_radialPair s v) _
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (extendedHessian_radialPair hs hs2 v)
  have heq : LinearMap.range (radialPair s) = W.map toPair := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj (radialPair_injective s), Module.finrank_fin_fun,
      ← (Submodule.equivMapOfInjective toPair toPair_injective W).finrank_eq]
    exact finrank_window_le hs hs1
  have hr : u ∈ LinearMap.range (radialPair s) := heq ▸ hmem u hu ν hν h
  refine ⟨hr, fun hne => ?_⟩
  obtain ⟨v, rfl⟩ := hr
  rw [extendedHessian_radialPair hs hs2, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.2 hne.symm)

/-- **Three eigenvalues rise.**  A family whose eigenvectors are the smooth eigenpairs of the
extended Hessian at `t s (i, j, k)`, shifted by a positive `δ` of at most the value at `s`, has
spectral flow three over `[0, 1]`. -/
theorem isSpectralFlow_radial {s δ : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 50) (hδ : 0 < δ)
    (hδ1 : δ ≤ radialValue s) (D : ℝ → (Pair RoundThree →ₗ.[ℝ] Pair RoundThree))
    (hD : ∀ t μ u, u ∈ SpectralFlow.eigenspace (D t) μ ↔ IsSmoothPair u ∧
      extendedHessian sphereModel (radialForm (t * s)) u = (μ + δ) • u) :
    SpectralFlow.IsSpectralFlow D 0 1 3 := by
  classical
  set a : ℝ := 1 / 8 with ha
  have hδ2 : δ ≤ 1 / 16 := by
    have := (radialValue_mem hs (hs1.trans (by norm_num))).2
    nlinarith
  have hts : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * s ∧ t * s ≤ 1 / 50 := fun t ht =>
    ⟨mul_nonneg ht.1 hs, (mul_le_of_le_one_left hs ht.2).trans hs1⟩
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ radialValue (t * s) ∧ radialValue (t * s) ≤ 1 / 300 :=
    fun t ht => by
      obtain ⟨h0, h1⟩ := hts t ht
      obtain ⟨e0, e1⟩ := radialValue_mem h0 (h1.trans (by norm_num))
      constructor <;> nlinarith
  set d : ℝ → ℝ := fun t => radialValue (t * s) - δ
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, |d t| < a := fun t ht => by
    obtain ⟨h0, h1⟩ := hval t ht
    rw [abs_lt, ha]
    constructor <;> simp only [d] <;> linarith
  have heig : ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (-a) a, SpectralFlow.eigenspace (D t) μ =
      if μ = d t then LinearMap.range (radialPair (t * s)) else ⊥ := fun t ht μ hμ => by
    obtain ⟨h0, h1⟩ := hts t ht
    have hμ' : |μ + δ| ≤ 1 / 4 := by
      obtain ⟨k1, k2⟩ := hμ
      simp only [a] at k1 k2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    split_ifs with he
    · ext u
      rw [hD]
      refine ⟨fun ⟨hu, hh⟩ => (mem_range_radialPair h0 h1 hμ' hu hh).1, ?_⟩
      rintro ⟨v, rfl⟩
      refine ⟨isSmoothPair_radialPair _ v, ?_⟩
      rw [extendedHessian_radialPair h0 (h1.trans (by norm_num)), he]
      simp [d]
    · refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      obtain ⟨hu, hh⟩ := (hD t μ u).1 hu
      exact (mem_range_radialPair h0 h1 hμ' hu hh).2 fun e => he (by simp only [d]; linarith)
  have hspan : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, -a ≤ x → y ≤ a →
      SpectralFlow.spectralSubspace (D t) (Icc x y) =
        if d t ∈ Icc x y then LinearMap.range (radialPair (t * s)) else ⊥ := fun t ht x y hx hy => by
    have hsub : ∀ μ ∈ Icc x y, μ ∈ Icc (-a) a := fun μ hμ => ⟨hx.trans hμ.1, hμ.2.trans hy⟩
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) ?_
    · rw [heig t ht μ (hsub μ hμ)]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1 ▸ hμ) h2
      all_goals exact bot_le
    · split_ifs with h1
      · exact le_iSup₂_of_le (d t) h1 (by rw [heig t ht _ (hsub _ h1), if_pos rfl])
      · exact bot_le
  have hcount : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, -a ≤ x → y ≤ a →
      SpectralFlow.eigenCount (D t) (Icc x y) = if d t ∈ Icc x y then 3 else 0 :=
    fun t ht x y hx hy => by
      by_cases h : d t ∈ Icc x y
      · rw [SpectralFlow.eigenCount, (hspan t ht x y hx hy).trans (if_pos h), if_pos h,
          LinearMap.finrank_range_of_inj (radialPair_injective _), Module.finrank_fin_fun]
      · rw [SpectralFlow.eigenCount, (hspan t ht x y hx hy).trans (if_neg h), if_neg h, finrank_bot]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-a) a,
      SpectralFlow.eigenspace (D t) x = ⊥ → d t ≠ x := fun t ht x hx h e => by
    rw [heig t ht x hx, if_pos e.symm, LinearMap.range_eq_bot] at h
    have h2 := radialPair_injective (t * s) (a₁ := fun _ => 1) (a₂ := 0) (by rw [h]; simp)
    simpa using congrFun h2 0
  have hgap : SpectralFlow.IsGapLevel D 0 1 a := by
    refine ⟨by norm_num [ha], fun t ht => ⟨?_, ?_, ?_, fun x hx y hy ex ey => ?_⟩⟩
    · rw [heig t ht a (right_mem_Icc.2 (by norm_num [ha])), if_neg]
      exact fun e => by linarith [(abs_lt.1 (hd t ht)).2]
    · rw [heig t ht (-a) (left_mem_Icc.2 (by norm_num [ha])), if_neg]
      exact fun e => by linarith [(abs_lt.1 (hd t ht)).1]
    · by_cases h : d t ∈ Icc (-a) a
      · rw [(hspan t ht _ _ le_rfl le_rfl).trans (if_pos h)]
        infer_instance
      · rw [(hspan t ht _ _ le_rfl le_rfl).trans (if_neg h)]
        infer_instance
    · have hc : Continuous d :=
        (continuous_radialValue.comp (continuous_id.mul continuous_const)).sub continuous_const
      have hev := SpectralFlow.eventually_mem_Icc_iff_of_tendsto
        (hc.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := t)).tendsto
        (hne t ht x hx ex) (hne t ht y hy ey)
      filter_upwards [hev, self_mem_nhdsWithin] with r hr hrI
      simp only [hcount r hrI x y hx.1 hy.2, hcount t ht x y hx.1 hy.2, hr]
  have key := hgap.isSpectralFlow (zero_le_one (α := ℝ))
  have e1 : SpectralFlow.eigenCount (D 1) (Icc 0 a) = 3 := by
    rw [hcount 1 (right_mem_Icc.2 zero_le_one) 0 a (by norm_num [ha]) le_rfl, if_pos]
    refine ⟨?_, (abs_lt.1 (hd 1 (right_mem_Icc.2 zero_le_one))).2.le⟩
    simp only [d, one_mul]
    linarith
  have e0 : SpectralFlow.eigenCount (D 0) (Icc 0 a) = 0 := by
    rw [hcount 0 (left_mem_Icc.2 zero_le_one) 0 a (by norm_num [ha]) le_rfl, if_neg]
    simp only [d, zero_mul, radialValue_zero, mem_Icc, zero_sub, not_and, not_le]
    intro h
    linarith
  rw [e1, e0] at key
  simpa using key

/-- **A constant family at the trivial connection has flow zero**, whatever its scale and its
shift. -/
theorem isSpectralFlow_constant_trivial {ε δ : ℝ}
    (T : Pair RoundThree →ₗ.[ℝ] Pair RoundThree)
    (hT : ∀ μ u, u ∈ SpectralFlow.eigenspace T μ ↔ IsSmoothPair u ∧
      extendedHessian sphereModel 0 u = ((μ + δ) / ε) • u) :
    SpectralFlow.IsSpectralFlow (fun _ => T) (0 : ℝ) 1 0 := by
  have h0 : IsConnection (0 : Form RoundThree) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  set S := extendedHessianEnd (e := sphereModel) h0 with hS
  have hreg : SpectralFlow.RegularOperator S :=
    (solvableOperator_extendedHessianEnd h0).toRegularOperator
  set C : ℝ := (1 + |δ|) / |ε|
  have := hreg.finiteDimensional_spectralSubspace (-C) C
  have hmap : ∀ μ, SpectralFlow.eigenspace T μ =
      (SpectralFlow.eigenspace (S.toPMap ⊤) ((μ + δ) / ε)).map toPair := fun μ => by
    ext u
    rw [hT, Submodule.mem_map]
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨ofPair sphereModel u hu, SpectralFlow.mem_eigenspace_toPMap_iff.2 ?_,
        toPair_ofPair _ _⟩
      exact toPair_injective (by rw [hS, toPair_extendedHessianEnd, map_smul, toPair_ofPair, he])
    · rintro ⟨v, hv, rfl⟩
      refine ⟨isSmoothPair_toPair v, ?_⟩
      rw [← map_smul, ← SpectralFlow.mem_eigenspace_toPMap_iff.1 hv, hS, toPair_extendedHessianEnd]
  have hfin : FiniteDimensional ℝ (SpectralFlow.spectralSubspace T (Icc (-1) 1)) := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (SpectralFlow.spectralSubspace (S.toPMap ⊤) (Icc (-C) C)).map toPair) ?_
    refine iSup₂_le fun μ hμ => (hmap μ).trans_le (Submodule.map_mono ?_)
    refine SpectralFlow.eigenspace_le_spectralSubspace _ (abs_le.1 ?_)
    rw [abs_div]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    linarith [(abs_le.2 hμ : |μ| ≤ 1)]
  obtain ⟨a, ha, ha1, e1, e2, -⟩ :=
    SpectralFlow.exists_pos_le_forall_eigenspace_eq_bot T T (one_pos (α := ℝ))
  have : FiniteDimensional ℝ (SpectralFlow.spectralSubspace T (Icc (-a) a)) :=
    Submodule.finiteDimensional_of_le (SpectralFlow.spectralSubspace_mono _
      (Icc_subset_Icc (show (-1 : ℝ) ≤ -a by linarith) ha1))
  exact SpectralFlow.isSpectralFlow_constant zero_le_one ha e1 e2 this

end GaugeAnalysis.SphereGrade
