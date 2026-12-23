/-
Regular connections over the product of a surface and a small flat torus.
-/
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ClosedCokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Sides

/-!
# Regular connections over products with a torus

Let a bundle over the product of a closed surface and a flat torus be odd over the fibres.  If the
area of the surface is large compared with the charge of the bundle, then an anti-self-dual
connection has small curvature on some fibres.  So all anti-self-dual connections are irreducible,
and if the area is still larger they are regular.  The surface may have any curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.isIrreducible_of_sides`: the connections
  are irreducible.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.surjective_of_sides`: the connections
  are regular.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Real
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The curvature of anti-self-dual connections and the charge. -/
private theorem sq_norm_curvature_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {A : M → FormSpace} (hA : F.IsSolution 0 A) (x : M) :
    ‖F.curvature A 2 3 x‖ ^ 2 ≤ F.chargeDensity A x := by
  have h1 : F.curvature A 0 1 x = -F.curvature A 2 3 x := by
    have h := hA.selfDualCurvature_add 0 x
    exact eq_neg_of_add_eq_zero_left ((add_zero _).symm.trans h)
  have h2 := hA.energyDensity_eq x
  have h3 : ‖F.curvature A 0 1 x‖ ^ 2 + ‖F.curvature A 2 3 x‖ ^ 2 ≤ F.energyDensity A x := by
    rw [QuaternionBundle.energyDensity, Fin.sum_univ_succ]
    exact le_add_of_nonneg_right (by positivity)
  rw [h1, norm_neg] at h3
  simp at h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B]

/-- Some function of the first factor has a derivative which is not zero at a given point. -/
private theorem exists_mfderiv_ne_zero [FiniteDimensional ℝ E] [Nontrivial E] [T2Space B]
    [CompactSpace B] (x : B) (y : FlatTorus 2) :
    ∃ u : B × FlatTorus 2 → ℝ, ContMDiff (I.prod (𝓡 2)) 𝓘(ℝ) ∞ u ∧
      (∀ p (v : EuclideanSpace ℝ (Fin 2)),
        mfderiv (I.prod (𝓡 2)) 𝓘(ℝ) u p ((0, v) : E × EuclideanSpace ℝ (Fin 2)) = 0) ∧
      mfderiv (I.prod (𝓡 2)) 𝓘(ℝ) u (x, y) ≠ 0 := by
  obtain ⟨n, e, he, -, hei⟩ := exists_embedding_euclidean_of_compact (I := I) (M := B)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let L (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨i, hi⟩ : ∃ i, L i (mfderiv I (𝓡 n) e x v) ≠ 0 := by
    by_contra! h
    refine hv (hei x (Eq.trans ?_ (map_zero (mfderiv I (𝓡 n) e x)).symm))
    exact PiLp.ext h
  have h1 (p : B × FlatTorus 2) (w : E × EuclideanSpace ℝ (Fin 2)) :
      mfderiv (I.prod (𝓡 2)) 𝓘(ℝ) (L i ∘ e ∘ Prod.fst) p w = L i (mfderiv I (𝓡 n) e p.1 w.1) :=
    congrArg (fun L : E × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w)
      ((L i).hasMFDerivAt.comp p ((he.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_fst (I := I) (I' := 𝓡 2) p))).mfderiv
  refine ⟨L i ∘ e ∘ Prod.fst, (L i).contMDiff.comp (he.comp contMDiff_fst), fun p v => ?_,
    fun h => hi ?_⟩
  · exact (h1 p _).trans ((congrArg (L i) (map_zero (mfderiv I (𝓡 n) e p.1))).trans (map_zero _))
  · exact (h1 (x, y) (v, 0)).symm.trans
      (congrArg (fun L : E × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L (v, 0)) h)

variable {S : MetricFrame I B 2} {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
  {T' : MetricFrame (𝓡 2) (FlatTorus 2) 2} (hTS : T.frame = (S.prod T').frame)
  {ψ : ℝ × ℝ → FlatTorus 2} {a b : ℝ} (hψ : T'.HasSides ψ a b)
include hTS hψ

/-- The tangent vectors of the fibres in the frame. -/
private theorem mfderiv_fibre_eq (x : B) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 2)) (fun z => (x, ψ z)) z (1, 0) = a • T.frame 2 (x, ψ z) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 2)) (fun z => (x, ψ z)) z (0, 1) = b • T.frame 3 (x, ψ z) := by
  have h {c : ℝ} {v : ℝ × ℝ} {i : Fin 2}
      (h : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z v = c • T'.frame i (ψ z)) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 2)) (fun z => (x, ψ z)) z v =
        c • T.frame (Fin.natAdd 2 i) (x, ψ z) := by
    have h1 : (S.prod T').frame (Fin.natAdd 2 i) (x, ψ z) =
        ((0, T'.frame i (ψ z)) : E × EuclideanSpace ℝ (Fin 2)) := productFrame_natAdd _ _ i (x, ψ z)
    rw [hTS]
    exact (mfderiv_fibre hψ.contMDiff x z v).trans
      (Eq.trans (Prod.ext (smul_zero c).symm h) (congrArg (c • ·) h1).symm)
  exact ⟨h (hψ.mfderiv_left z), h (hψ.mfderiv_right z)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I B]
  [T2Space B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [ConnectedSpace B]
  {κ : B × FlatTorus 2 → ℝ} (hT : T.HasPlaneFactor κ) {F : QuaternionBundle T}
  {A : B × FlatTorus 2 → FormSpace} (hA : F.IsSolution 0 A)
include hT hA

omit [ConnectedSpace B] in
/-- If the charge is small, then some fibre has small curvature. -/
private theorem exists_setIntegral_lt {δ : ℝ}
    (h : ∫ p, F.chargeDensity 0 p ∂T.volume < a * b * δ * S.volume.real univ) :
    ∃ x, ∫ z in Icc (0 : ℝ × ℝ) 1, ‖F.curvature A 2 3 (x, ψ z)‖ ^ 2 < δ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have hk : Continuous fun p => ‖F.curvature A 2 3 p‖ ^ 2 :=
    (hT.continuous_norm_curvature hA.isConnection).pow 2
  have hi' {k : B × FlatTorus 2 → ℝ} (hk : Continuous k) : Integrable k T.volume :=
    hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi := hi' hk
  have h0 : F.IsConnection 0 := QuaternionBundle.isConnection_zero
  have h1 := integral_mono (μ := T.volume) hi
    (hi' (QuaternionBundle.continuous_chargeDensity hA.isConnection)) (sq_norm_curvature_le hA)
  have h2 := (QuaternionBundle.integral_chargeDensity_sub_eq_zero h0 hA.isConnection
    (.of_compactSpace _)).2
  rw [integral_sub (hi' (QuaternionBundle.continuous_chargeDensity hA.isConnection))
    (hi' (QuaternionBundle.continuous_chargeDensity h0)), sub_eq_zero] at h2
  have hv : T.volume = S.volume.prod T'.volume := by
    rw [← MetricFrame.volume_prod, MetricFrame.volume, hTS]
  rw [h2, hv] at h1
  rw [hv] at h hi
  by_contra! h3
  have hab : 0 < a * b := mul_pos hψ.pos_left hψ.pos_right
  have h4 (x : B) : a * b * δ ≤ ∫ y, ‖F.curvature A 2 3 (x, y)‖ ^ 2 ∂T'.volume := by
    have h5 : Continuous fun y => ‖F.curvature A 2 3 (x, y)‖ ^ 2 :=
      hk.comp (continuous_const.prodMk continuous_id)
    rw [← le_inv_mul_iff₀ hab]
    refine (h3 x).trans ?_
    rw [← integral_map hψ.contMDiff.continuous.aemeasurable h5.aestronglyMeasurable]
    refine (integral_mono_measure hψ.map_le (ae_of_all _ fun y => sq_nonneg _) ?_).trans_eq ?_
    · exact (h5.integrable_of_hasCompactSupport (.of_compactSpace _)).smul_measure (by finiteness)
    · rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have h5 := integral_mono (μ := S.volume) (integrable_const (a * b * δ)) hi.integral_prod_left h4
  rw [← integral_prod _ hi, integral_const, smul_eq_mul] at h5
  linarith

variable (hF : ∀ x, F.IsOddTorus fun z => (x, ψ z))
include hF

/-- **Anti-self-dual connections are irreducible** over the product of a surface and a flat torus
with the sides `a` and `b`, if the area of the surface is large compared with the charge and the
bundle is odd over the fibres. -/
theorem MetricFrame.HasPlaneFactor.isIrreducible_of_sides
    (hc : a * b * ∫ p, F.chargeDensity 0 p ∂T.volume < π ^ 2 * S.volume.real univ) :
    F.IsIrreducible A := by
  intro f hf hf0 h0
  by_contra hne
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have ha := hψ.pos_left
  have hb := hψ.pos_right
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  have h1 (p) : f p ≠ 0 := by
    refine norm_ne_zero_iff.1 ?_
    rw [MetricBundle.norm_eq_of_deriv_eq_zero
      (F := (F.recentre hA.isConnection.1).toMetricBundle) isOpen_univ isPreconnected_univ (y := y)
      (fun p _ => hf.isDiffAt p) (fun p _ i => congrArg (fun a : FormSpace => a i) (congrFun
        ((QuaternionBundle.gradient_recentre hA.isConnection.1 f).trans h0) p)) trivial trivial]
    exact norm_ne_zero_iff.2 hy
  obtain ⟨x, hx⟩ := exists_setIntegral_lt hTS hψ hT hA (δ := (π / (a * b)) ^ 2) (by
    rw [← lt_div_iff₀' (by positivity)] at hc
    refine hc.trans_eq ?_
    field_simp)
  have h2 := (hF x).pi_le_integral_norm_curvatureAlong hA.isConnection hf hf0 h0 (z := 0) (h1 _)
  simp only [QuaternionBundle.norm_curvatureAlong A ha hb (fun z => (mfderiv_fibre_eq hTS hψ x z).1)
    fun z => (mfderiv_fibre_eq hTS hψ x z).2] at h2
  have hk : Continuous fun z => ‖F.curvature A 2 3 (x, ψ z)‖ :=
    (hT.continuous_norm_curvature hA.isConnection).comp
      (continuous_const.prodMk hψ.contMDiff.continuous)
  have hk' : Continuous fun z => ‖F.curvature A 2 3 (x, ψ z)‖ ^ 2 := hk.pow 2
  have hi {k : ℝ × ℝ → ℝ} (hk : Continuous k) : IntegrableOn k (Icc 0 1) :=
    hk.continuousOn.integrableOn_compact isCompact_Icc
  have h3 := setIntegral_mono (hi (hk.const_mul (2 * (π / (a * b)))))
    ((hi hk').add (hi continuous_const)) fun z => by
      show _ ≤ ‖F.curvature A 2 3 (x, ψ z)‖ ^ 2 + (π / (a * b)) ^ 2
      linarith [sq_nonneg (‖F.curvature A 2 3 (x, ψ z)‖ - π / (a * b))]
  rw [integral_const_mul, integral_add' (hi hk') (hi continuous_const), setIntegral_const,
    measureReal_def, volume_unitSquare, ENNReal.toReal_one, one_smul] at h3
  rw [integral_const_mul, ← div_le_iff₀' (by positivity)] at h2
  nlinarith [show 0 < π / (a * b) by positivity]

/-- The cokernel is zero. -/
private theorem eq_zero_of_area (hc : 100 * (a ^ 2 + b ^ 2) ^ 2 *
      ∫ p, F.chargeDensity 0 p ∂T.volume < a * b * S.volume.real univ)
    {w : B × FlatTorus 2 → FormSpace} (hw : F.values.IsSmooth w) (hre : ∀ x i, (w x i).re = 0)
    (h0 : ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      ((F.recentre hA.isConnection.1).values.deriv i w x) = 0) : w = 0 := by
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have ha := hψ.pos_left
  have hb := hψ.pos_right
  have hc0 : 0 < 100 * (a ^ 2 + b ^ 2) ^ 2 := by positivity
  obtain ⟨x₀, hx₀⟩ := exists_setIntegral_lt hTS hψ hT hA (δ := (100 * (a ^ 2 + b ^ 2) ^ 2)⁻¹) (by
    rwa [mul_right_comm, ← div_eq_mul_inv, lt_div_iff₀' hc0])
  have hO : Continuous fun x : B => ∫ z in Icc (0 : ℝ × ℝ) 1, ‖F.curvature A 2 3 (x, ψ z)‖ ^ 2 := by
    have := I.secondCountableTopology
    have := ChartedSpace.secondCountable_of_sigmaCompact H B
    refine continuous_parametric_integral_of_continuous (μ := volume) ?_ isCompact_Icc
    exact ((hT.continuous_norm_curvature hA.isConnection).comp
      (continuous_fst.prodMk (hψ.contMDiff.continuous.comp continuous_snd))).pow 2
  refine QuaternionBundle.eq_zero_of_isOpen hw hA.isConnection h0
    ((isOpen_lt hO continuous_const).prod isOpen_univ) ⟨(x₀, 0), hx₀, mem_univ _⟩ ?_
  rintro ⟨x, y⟩ ⟨hx, -⟩
  obtain ⟨z, hz, rfl⟩ := hψ.surjOn (mem_univ y)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [S.finrank_eq])
  obtain ⟨u, hu, hu0, hu1⟩ := exists_mfderiv_ne_zero (I := I) x (ψ z)
  refine hT.eq_zero_of_isOddTorus hw hre hA h0 T.isExhaustion_zero
    (MetricBundle.IsSmooth.memLp hw 2 (.of_compactSpace _)) (hF x) ha hb
    (fun z => (mfderiv_fibre_eq hTS hψ x z).1) (fun z => (mfderiv_fibre_eq hTS hψ x z).2)
    ?_ hu ?_ hz hu1
  · rw [← lt_inv_mul_iff₀ hc0, mul_one]
    exact hx
  · intro j hj p
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, Fin.natAdd 2 i = j := ⟨Fin.subNat 2 j hj, by simp⟩
    rw [hTS]
    exact (congrArg (mfderiv (I.prod (𝓡 2)) 𝓘(ℝ) u p) (productFrame_natAdd _ _ i p)).trans
      (hu0 p _)

/-- **Anti-self-dual connections are regular** over the product of a surface and a flat torus with
the sides `a` and `b`, if the area of the surface is large compared with the charge and the bundle
is odd over the fibres. -/
theorem MetricFrame.HasPlaneFactor.surjective_of_sides (hc : 100 * (a ^ 2 + b ^ 2) ^ 2 *
      ∫ p, F.chargeDensity 0 p ∂T.volume < a * b * S.volume.real univ) :
    Function.Surjective (F.deformationOperator hA.isConnection
      ((isCompact_range hA.isConnection.1.continuous_norm).bddAbove.imp
        fun _ h x => h ⟨x, rfl⟩)) :=
  QuaternionBundle.surjective_deformationOperator_of_forall hA.isConnection _ fun _ hw hre h0 =>
    eq_zero_of_area hTS hψ hT hA hF hc hw hre h0

end FurtherProofs.InstantonKnot
