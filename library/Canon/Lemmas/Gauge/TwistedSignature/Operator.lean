/-
The twisted operators on the inner product space of pairs.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Space
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# The twisted operators on sections

A smooth coefficient form maps smooth pairs to smooth pairs, so its operator is an endomorphism of
the space of sections, affine in the form.  In the frame of a chart the part that depends on the
form is of order zero: it is the symbol of the operator evaluated at the values of the form on the
frame.

## Main definitions

* `Gauge.coefficientSymbol`: the symbol on four components.
* `Gauge.pairOp`: the operator on sections.

## Main results

* `Gauge.eigenspace_twistedSignature_eq_map`: eigenspaces on sections.
* `Gauge.reading_pairOp_sub`: the dependence on the form in a chart.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The symbol of the operator on four components: for the three values `A` it maps `f` to
`A (i + 1) (f (i + 2)) - A (i + 2) (f (i + 1)) - A i (f 3)` and `∑ i, A i (f i)`. -/
def coefficientMap (A : Fin 3 → W →L[ℝ] W) :
    PiLp 2 (fun _ : Fin 4 => W) →ₗ[ℝ] PiLp 2 (fun _ : Fin 4 => W) where
  toFun f := WithLp.toLp 2 (Fin.snoc
    (fun i => A (i + 1) (f (i + 2).castSucc) - A (i + 2) (f (i + 1).castSucc) -
      A i (f (Fin.last 3)))
    (∑ i : Fin 3, A i (f i.castSucc)))
  map_add' f f' := by
    ext i
    induction i using Fin.lastCases <;>
      simp only [PiLp.add_apply, Fin.snoc_last, Fin.snoc_castSucc, map_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    ext i
    induction i using Fin.lastCases <;>
      simp only [RingHom.id_apply, PiLp.smul_apply, Fin.snoc_last, Fin.snoc_castSucc, map_smul,
        Finset.smul_sum, smul_sub]

variable [FiniteDimensional ℝ W]

/-- The symbol as a linear map of the three values. -/
def coefficientSymbol : (Fin 3 → W →L[ℝ] W) →ₗ[ℝ]
    (PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)) where
  toFun A := LinearMap.toContinuousLinearMap (coefficientMap A)
  map_add' A A' := by
    ext f i
    induction i using Fin.lastCases <;>
      simp only [LinearMap.coe_toContinuousLinearMap', coefficientMap, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.snoc_last, Fin.snoc_castSucc, Pi.add_apply, add_apply, PiLp.add_apply,
        Finset.sum_add_distrib]
    abel
  map_smul' r A := by
    ext f i
    induction i using Fin.lastCases <;>
      simp only [LinearMap.coe_toContinuousLinearMap', coefficientMap, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, smul_apply,
        RingHom.id_apply, PiLp.smul_apply, Finset.smul_sum, smul_sub]

/-- The first three components of the symbol. -/
theorem coefficientSymbol_castSucc (A : Fin 3 → W →L[ℝ] W) (f : PiLp 2 (fun _ : Fin 4 => W))
    (i : Fin 3) : coefficientSymbol A f i.castSucc =
      A (i + 1) (f (i + 2).castSucc) - A (i + 2) (f (i + 1).castSucc) - A i (f (Fin.last 3)) := by
  simp only [coefficientSymbol, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_toContinuousLinearMap', coefficientMap, Fin.snoc_castSucc]

/-- The last component of the symbol. -/
theorem coefficientSymbol_last (A : Fin 3 → W →L[ℝ] W) (f : PiLp 2 (fun _ : Fin 4 => W)) :
    coefficientSymbol A f (Fin.last 3) = ∑ i : Fin 3, A i (f i.castSucc) := by
  simp only [coefficientSymbol, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_toContinuousLinearMap', coefficientMap, Fin.snoc_last]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

variable (g o) in
include g o in
/-- The twisted derivative of a smooth form by a smooth coefficient form is smooth. -/
theorem isSmoothForm_twistedExtDeriv
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) :
    Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv Φ η) := by
  refine hη.extDeriv.add ((isSmoothForm_iff_chartBasis (g := g) (o := o) _).2 fun c t => ?_)
  refine ContDiffOn.congr (f := fun z => ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
    Φ ((extChartAt (𝓡 3) c).symm z)
      (fun j => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (![t i] j))
      (η ((extChartAt (𝓡 3) c).symm z)
        fun j => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (i.removeNth t j)))
    ?_ fun z _ => ?_
  · exact ContDiffOn.sum fun i _ =>
      (((isSmoothForm_iff_chartBasis (g := g) (o := o) Φ).1 hΦ c ![t i]).clm_apply
        ((isSmoothForm_iff_chartBasis (g := g) (o := o) η).1 hη c (i.removeNth t))).const_smul _
  · rw [Manifold.wedgeOne_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have h1 : (fun j => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (![t i] j)) =
        ![chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (t i)] :=
      funext fun j => by fin_cases j; rfl
    rw [h1]
    rfl

omit [FiniteDimensional ℝ W] in
/-- The twisted derivative is affine in the coefficient form. -/
theorem twistedExtDeriv_add_smul
    (Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (r : ℝ) {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W) :
    twistedExtDeriv (Φ + r • Ψ) η =
      twistedExtDeriv Φ η + r • (twistedExtDeriv Ψ η - twistedExtDeriv 0 η) := by
  funext x
  ext v
  simp only [twistedExtDeriv_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.coe_zero, add_apply,
    smul_apply, zero_apply, smul_zero, Finset.sum_const_zero, add_zero, add_sub_cancel_left,
    smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm r]
  abel

omit [FiniteDimensional ℝ W] in
/-- What the coefficient form adds to the twisted derivative. -/
theorem twistedExtDeriv_sub_zero_apply
    (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W) :
    twistedExtDeriv Φ η - twistedExtDeriv 0 η =
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ η := by
  rw [twistedExtDeriv, twistedExtDeriv, Manifold.wedgeOne_zero_left, add_zero,
    add_sub_cancel_left]

variable (g o) in
/-- The twisted operator of a smooth form maps smooth pairs to smooth pairs. -/
theorem twistedSignature_mem_twistedPairs
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (p : twistedPairs g o W) :
    twistedSignature Φ g o p ∈ twistedPairs g o W := by
  obtain ⟨⟨h1, -⟩, h2, h0⟩ := p.2
  rw [mem_twistedPairs_iff]
  have hd := isSmoothForm_twistedExtDeriv g o hΦ h1
  have hs : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar g o 1 (twistedExtDeriv Φ p.1.1)) := by
    refine (isSmoothForm_iff_chartBasis (g := g) (o := o) _).2 fun c t => ?_
    refine ((isSmoothForm_iff_chartBasis (g := g) (o := o) _).1 hd c ![t 0 + 1, t 0 + 2]).congr
      fun z hz => ?_
    obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
    rw [show (fun i => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (t i)) =
        ![chartBasis g o c ((extChartAt (𝓡 3) c).symm z) (t 0)] from
      funext fun i => by fin_cases i; rfl]
    rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin _
      hB ho _ (t 0)]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  exact ⟨hs.sub (isSmoothForm_twistedExtDeriv g o hΦ h0),
    isSmoothForm_twistedExtDeriv g o hΦ h2⟩

variable (g o) in
open Classical in
/-- The twisted operator on sections; zero when the coefficient form is not smooth. -/
def pairOp (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) :
    Module.End ℝ (pairCharts g o W).SmoothSection :=
  if h : Manifold.IsSmoothForm (𝓡 3) Φ then
    (LinearEquiv.ofInjective (pairEmbed g o W) pairEmbed_injective).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (LinearMap.range (pairEmbed g o W))
        ((twistedSignature Φ g o).toFun ∘ₗ
          LinearMap.codRestrict (twistedPairs g o W) (pairEmbed g o W)
            fun q => range_pairEmbed.le ⟨q, rfl⟩)
        fun _ => range_pairEmbed.ge (twistedSignature_mem_twistedPairs g o h _)
  else 0

/-- The operator on sections is the twisted operator on pairs of forms. -/
theorem pairEmbed_pairOp {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (p : (pairCharts g o W).SmoothSection) :
    pairEmbed g o W (pairOp g o Φ p) =
      twistedSignature Φ g o ⟨pairEmbed g o W p, range_pairEmbed.le ⟨p, rfl⟩⟩ := by
  rw [pairOp, dif_pos hΦ]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective (pairEmbed g o W)
    pairEmbed_injective).apply_symm_apply _)

/-- **Eigenspaces on sections.** -/
theorem eigenspace_twistedSignature_eq_map
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (μ : ℝ) :
    SpectralFlow.eigenspace (twistedSignature Φ g o) μ =
      (SpectralFlow.eigenspace ((pairOp g o Φ).toPMap ⊤) μ).map (pairEmbed g o W) := by
  ext q
  rw [Submodule.mem_map]
  constructor
  · intro hq
    obtain ⟨hmem, h⟩ := SpectralFlow.mem_eigenspace.mp hq
    obtain ⟨p, rfl⟩ := range_pairEmbed.ge hmem
    refine ⟨p, SpectralFlow.mem_eigenspace.mpr ⟨Submodule.mem_top, pairEmbed_injective ?_⟩, rfl⟩
    show pairEmbed g o W (pairOp g o Φ p) = _
    rw [map_smul, pairEmbed_pairOp hΦ]
    exact h
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨_, h⟩ := SpectralFlow.mem_eigenspace.mp hp
    refine SpectralFlow.mem_eigenspace.mpr ⟨range_pairEmbed.le ⟨p, rfl⟩, ?_⟩
    exact (pairEmbed_pairOp hΦ p).symm.trans
      ((congrArg (pairEmbed g o W) h).trans (map_smul _ μ p))

/-- The operators on sections depend affinely on the form. -/
theorem pairOp_add_smul {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ) (r : ℝ) :
    pairOp g o (Φ + r • Ψ) = pairOp g o Φ + r • (pairOp g o Ψ - pairOp g o 0) := by
  refine LinearMap.ext fun p => pairEmbed_injective ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul,
    map_sub, pairEmbed_pairOp hΦ, pairEmbed_pairOp hΨ,
    pairEmbed_pairOp (hΦ.add (hΨ.const_smul r)), pairEmbed_pairOp Manifold.isSmoothForm_zero]
  change (Manifold.hodgeStar g o 1 _ - _, _) =
    (Manifold.hodgeStar g o 1 _ - _, _) +
      r • ((Manifold.hodgeStar g o 1 _ - _, _) - (Manifold.hodgeStar g o 1 _ - _, _))
  simp only [twistedExtDeriv_add_smul, map_add, map_smul, map_sub, Prod.mk_sub_mk, Prod.smul_mk,
    Prod.mk_add_mk, smul_sub]
  congr 1
  abel

variable (g o) in
/-- The values of a coefficient form on the frame of a chart. -/
def frameValues (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (c : M)
    (z : EuclideanSpace ℝ (Fin 3)) : Fin 3 → W →L[ℝ] W := fun i =>
  Φ ((extChartAt (𝓡 3) c).symm z) ![chartBasis g o c ((extChartAt (𝓡 3) c).symm z) i]

/-- The symbol at the values of a smooth form is smooth. -/
theorem contDiffOn_coefficientSymbol_frameValues
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M) :
    ContDiffOn ℝ ∞ (fun z => coefficientSymbol (frameValues g o Φ c z))
      (extChartAt (𝓡 3) c).target := by
  refine (LinearMap.toContinuousLinearMap (coefficientSymbol (W := W))).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun i => ?_)
  refine ((isSmoothForm_iff_chartBasis (g := g) (o := o) Φ).1 hΦ c ![i]).congr fun z _ => ?_
  exact congrArg _ (funext fun j => by fin_cases j; rfl)

/-- **The dependence on the form in a chart.** -/
theorem reading_pairOp_sub {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M) (p : (pairCharts g o W).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (pairCharts g o W).reading c ((pairOp g o Φ - pairOp g o 0 :
      Module.End ℝ (pairCharts g o W).SmoothSection) p).1 z =
      coefficientSymbol (frameValues g o Φ c z) ((pairCharts g o W).reading c p.1 z) := by
  set x := (extChartAt (𝓡 3) c).symm z
  obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  set B := chartBasis g o c x
  set q := pairEmbed g o W ((pairOp g o Φ - pairOp g o 0 :
    Module.End ℝ (pairCharts g o W).SmoothSection) p) with hq
  set a := (pairEmbed g o W p).1
  set b := (pairEmbed g o W p).2
  have hval : q = (Manifold.hodgeStar g o 1
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ a) -
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ (Manifold.hodgeStar g o 0 b),
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.id ℝ (W →L[ℝ] W)) Φ
        (Manifold.hodgeStar g o 2 a)) := by
    rw [hq, LinearMap.sub_apply, map_sub, pairEmbed_pairOp hΦ,
      pairEmbed_pairOp Manifold.isSmoothForm_zero]
    change (Manifold.hodgeStar g o 1 _ - _, _) - (Manifold.hodgeStar g o 1 _ - _, _) = _
    simp only [← twistedExtDeriv_sub_zero_apply, map_sub, Prod.mk_sub_mk]
    congr 1
    abel
  have h0 : Manifold.hodgeStar g o 0 b x ![] = b x fun j => B j := by
    rw [Manifold.hodgeStar_three_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin B
      hB ho b]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have h2 := Manifold.hodgeStar_one_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin B
    hB ho a
  have hr : ∀ i, (pairCharts g o W).reading c p.1 z i = pairCoord g o c x (p.1 x) i := fun _ => rfl
  have hA : frameValues g o Φ c z = fun i => Φ x ![B i] := rfl
  show pairCoord g o c x (q.1 x, q.2 x) = _
  refine PiLp.ext fun i => ?_
  induction i using Fin.lastCases with
  | cast i =>
    rw [pairCoord_castSucc, coefficientSymbol_castSucc, hA]
    simp only [hr, pairCoord_castSucc, pairCoord_last, hval, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply]
    rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin B hB ho
      _ i, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_zero, h0]
    rfl
  | last =>
    rw [pairCoord_last, coefficientSymbol_last, hA, Fin.sum_univ_three]
    simp only [hr, pairCoord_castSucc, hval]
    have hswap : Manifold.hodgeStar g o 2 a x ![B 0, B 2] = -a x ![B 1] := by
      have h := (Manifold.hodgeStar g o 2 a x).toAlternatingMap.map_swap ![B 2, B 0]
        (show (0 : Fin 2) ≠ 1 by decide)
      rw [show ![B 2, B 0] ∘ Equiv.swap (0 : Fin 2) 1 = ![B 0, B 2] from
        funext fun t => by fin_cases t <;> rfl] at h
      exact h.trans (congrArg Neg.neg (h2 1))
    rw [show (fun j => B j) = ![B 0, B 1, B 2] from funext fun j => by fin_cases j <;> rfl,
      Manifold.wedgeOne_apply_two, hswap, show Manifold.hodgeStar g o 2 a x ![B 1, B 2] = _ from
        h2 0, show Manifold.hodgeStar g o 2 a x ![B 0, B 1] = _ from h2 2]
    simp only [map_neg, sub_neg_eq_add]
    rfl

end Gauge

end
