/-
Propagators and loop contributions of the reversed orientation.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.Vacuum.Contraction
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.StatementNotions.AxelrodSinger.IteratedIntegral

/-!
# The reversed orientation

The codifferential and the Laplacian do not depend on the orientation, and the integral over a
point changes its sign with it.  So the propagator of `-M` is minus that of `M`.  A graph with `2l`
vertices has `3l` edges, and the integral over its `2l` points does not change, so the contribution
of order `l` is multiplied by `(-1)^l`.

## Main results

* `FurtherNotions.Propagator.isPropagatorKernel_neg`: the propagator of the reversed orientation.
* `FurtherNotions.Propagator.isIntegralOverConfigurations_neg`: integrals over `m` points.
* `FurtherNotions.Propagator.isLoopContribution_neg_orientation`: the contribution.
-/

open Bundle Module Gauge Jacobi Jacobi.Diagram MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.Propagator

section Integral

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ}

/-- On the charts the signs of the coordinate frames of `m` points change by `(-1)^m`. -/
theorem configurationSign_neg (o : Manifold.Orientation (𝓡 3) M) {c x : Fin m → M}
    (hx : ∀ v, x v ∈ (extChartAt (𝓡 3) (c v)).source) :
    configurationSign (-o) c x = (-1) ^ m * configurationSign o c x := by
  have h : ∀ v, Manifold.frameSign ((-o).toFun (x v))
      (fun i => configurationChartFrame c x (v, Fin.cast finrank_euclideanSpace_fin i)) =
      -1 * Manifold.frameSign (o.toFun (x v))
        fun i => configurationChartFrame c x (v, Fin.cast finrank_euclideanSpace_fin i) := by
    intro v
    rw [neg_one_mul]
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
    have hb : ∀ i, b i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
      intro i
      simp [b]
    have := Manifold.frameSign_neg_tangentCoordChange (𝓡 3) o b (hx v)
    simp only [hb] at this
    exact this
  rw [configurationSign, Finset.prod_congr rfl fun v _ => h v, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- **Reversing the orientation** multiplies the integrals over `m` points by `(-1)^m`. -/
theorem isIntegralOverConfigurations_neg [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M}
    {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {r : ℝ}
    (h : IsIntegralOverConfigurations o F r) :
    IsIntegralOverConfigurations (-o) F ((-1) ^ m * r) := by
  intro ρ hρ
  have key : ∀ c : Fin m → M, ∀ y ∈ configurationChartDomain c,
      weightedIntegrand (-o) F (fun a b => ρ a b) c y =
        (-1) ^ m * weightedIntegrand o F (fun a b => ρ a b) c y := by
    intro c y hy
    rw [weightedIntegrand, weightedIntegrand, configurationSign_neg o fun v =>
      (extChartAt (𝓡 3) (c v)).map_target (hy.1 v)]
    ring
  have hm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) := fun c =>
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  refine ⟨fun c => ?_, ?_⟩
  · exact IntegrableOn.congr_fun (((h ρ hρ).1 c).const_mul ((-1) ^ m))
      (fun y hy => (key c y hy).symm) (hm c)
  · rw [← (h ρ hρ).2, ← smul_eq_mul, smul_finsum]
    exact finsum_congr fun c => by
      rw [setIntegral_congr_fun (hm c) (key c), integral_const_mul, smul_eq_mul]

end Integral

section Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M)

/-- The Hodge star changes its sign with the orientation. -/
theorem hodgeStar_neg {k : ℕ} (l : ℕ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    Manifold.hodgeStar g (-o) l η = -Manifold.hodgeStar g o l η := by
  funext x
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ContinuousAlternatingMap.ext fun v => ?_
  change (-(o.toFun x)).hodgeStar l (η x) v = -((o.toFun x).hodgeStar l (η x) v)
  simp only [_root_.Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · simp [_root_.Orientation.iteratedCurryLeft_apply_append, _root_.Orientation.volumeFormL,
      _root_.Orientation.volumeForm_neg_orientation]
  · simp

end Star

section Kernel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The star of a form with values in `ad P` changes its sign with the orientation. -/
theorem starAdjoint_neg {k : ℕ} (l : ℕ) (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    starAdjoint g (-o) l η = -starAdjoint g o l η :=
  funext fun p => congrFun (hodgeStar_neg g o l fun _ : M => η p) (P.proj p)

/-- The derivative of the negative of a form. -/
theorem isTwistedDeriv_neg {k : ℕ} {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (h : IsTwistedDeriv Θ η ζ) :
    IsTwistedDeriv Θ (-η) (-ζ) := fun U s hs x hx => by
  have e : sectionForm (-η) s = (-1 : ℝ) • sectionForm η s :=
    funext fun y => (neg_one_smul ℝ (η (s y))).symm
  rw [e, Manifold.extDeriv_smul]
  exact (congrArg Neg.neg (h U s hs x hx)).trans (neg_one_smul ℝ _).symm

/-- The codifferential does not depend on the orientation. -/
theorem isTwistedCodiff_neg {k : ℕ} {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {ξ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (h : IsTwistedCodiff Θ g o η ξ) :
    IsTwistedCodiff Θ g (-o) η ξ := by
  obtain ⟨ζ, hζ, hξ⟩ := h
  refine ⟨-ζ, by rw [starAdjoint_neg]; exact isTwistedDeriv_neg hζ, fun p => ?_⟩
  have e : starAdjoint g o k (-ζ) = -starAdjoint g o k ζ := funext fun q =>
    congrFun ((Manifold.hodgeStar g o k).map_neg fun _ : M => ζ q) (P.proj q)
  rw [starAdjoint_neg, e, neg_neg, hξ p]

/-- The Laplacian does not depend on the orientation. -/
theorem isTwistedLaplacian_neg {k : ℕ} {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (h : IsTwistedLaplacian Θ g o φ ψ) : IsTwistedLaplacian Θ g (-o) φ ψ := by
  cases k with
  | zero =>
    obtain ⟨b, hb, hψ⟩ := h
    exact ⟨b, hb, isTwistedCodiff_neg hψ⟩
  | succ k =>
    obtain ⟨a, b, c, d, ha, hb, hc, hd, e⟩ := h
    exact ⟨a, b, c, d, isTwistedCodiff_neg ha, hb, hc, isTwistedCodiff_neg hd, e⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairing with a form changes its sign with the kernel. -/
theorem kernelPairing_neg {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (p q : P.E) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing (-L) ψ p q ξ v w = -kernelPairing L ψ p q ξ v w := by
  rw [kernelPairing, kernelPairing, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => mul_neg _ _)

/-- **The propagator of the reversed orientation** is minus the propagator. -/
theorem isPropagatorKernel_neg [T2Space M] [CompactSpace M] (h : IsPropagatorKernel Θ g o B L) :
    IsPropagatorKernel Θ g (-o) B (-L) := by
  obtain ⟨hB, hL, hs, hi⟩ := h
  refine ⟨hB, fun a b p q v ξ ζ => congrArg Neg.neg (hL a b p q v ξ ζ), fun U W s t hU hW p₀ => ?_,
    fun k φ ψ η hφ hψ hΔ hd p ξ v q hq => ?_⟩
  · exact (hs U W s t hU hW p₀).neg.congr fun z _ => rfl
  · have h1 := isTwistedLaplacian_neg hΔ
    have h2 := isTwistedCodiff_neg hd
    rw [Manifold.Orientation.neg_neg] at h1 h2
    have h3 := StatementNotions.AxelrodSinger.isIntegralOverConfigurations_const_mul
      (isIntegralOverConfigurations_neg (hi k φ ψ η hφ hψ h1 h2 p ξ v q hq)) (-1)
    rw [pow_one, neg_one_mul, neg_one_mul, neg_neg] at h3
    simpa only [kernelPairing_neg, neg_one_mul] using h3

end Kernel

section Graph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of a graph with `e` edges is multiplied by `(-1)^e` with the sign of the kernel. -/
theorem graphForm_neg {m : ℕ} (D : Diagram (Fin m) Empty) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (q : M → P.E) (x : Fin m → M) (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D B b (-L) q x w = (-1) ^ D.tailSlots.card * graphForm I D B b L q x w := by
  rw [graphForm, graphForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [edgeWedge, edgeWedge, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ => (neg_one_mul _).symm

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- The integral of a graph with `2l` vertices is multiplied by `(-1)^l`. -/
theorem isGraphIntegral_neg {l : ℕ} {D : Diagram (Fin (2 * l)) Empty} {r : ℝ}
    (h : IsGraphIntegral I o D B L r) : IsGraphIntegral I (-o) D B (-L) ((-1) ^ l * r) := by
  refine ⟨h.1, fun b hb q hq => ?_⟩
  have h1 := StatementNotions.AxelrodSinger.isIntegralOverConfigurations_const_mul
    (isIntegralOverConfigurations_neg (h.2 b hb q hq)) ((-1) ^ D.tailSlots.card)
  have h2 : D.tailSlots.card = 2 * l + l := by
    have := Jacobi.Vacuum.two_mul_card_tailSlots D
    omega
  have h3 : (-1 : ℝ) ^ (2 * l) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have h4 : (-1 : ℝ) ^ D.tailSlots.card = (-1) ^ l := by rw [h2, pow_add, h3, one_mul]
  rw [h3, one_mul, h4] at h1
  simpa only [graphForm_neg, h4] using h1

/-- The sum over the graphs with `2l` vertices is multiplied by `(-1)^l`. -/
theorem isKernelLoopSum_neg {l : ℕ} {r : ℝ} (h : IsKernelLoopSum I o B L l r) :
    IsKernelLoopSum I (-o) B (-L) l ((-1) ^ l * r) := by
  obtain ⟨J, hJ, rfl⟩ := h
  refine ⟨fun D => (-1) ^ l * J D, fun D hD => isGraphIntegral_neg (hJ D hD), ?_⟩
  rw [mul_left_comm]
  congr 1
  simp only [← smul_eq_mul (a := (-1 : ℝ) ^ l), smul_finsum]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

omit [T2Space M] [CompactSpace M] in
/-- The smooth part on the diagonal changes its sign with the kernel. -/
theorem hasDiagonalValue_neg (h : HasDiagonalValue Θ L) : HasDiagonalValue Θ (-L) := by
  have e : ∀ a b : ℝ, -((a - b) / 2) = (-a - -b) / 2 := fun a b => by ring
  exact fun U s hs x hx v w ξ ζ => (h U s hs x hx v w ξ ζ).neg.congr fun y => e _ _

/-- The contribution of order `l` for the reversed orientation. -/
theorem isLoopContribution_neg {l : ℕ} {r : ℝ} (h : IsLoopContribution Θ g o B l r) :
    IsLoopContribution Θ g (-o) B l ((-1) ^ l * r) := by
  obtain ⟨hB, hΘ, ⟨L, hL, hd⟩, h⟩ := h
  refine ⟨hB, hΘ, ⟨-L, isPropagatorKernel_neg hL, hasDiagonalValue_neg hd⟩, fun K hK hKd => ?_⟩
  have h1 := isPropagatorKernel_neg hK
  rw [Manifold.Orientation.neg_neg] at h1
  have h2 := isKernelLoopSum_neg (h _ h1 (hasDiagonalValue_neg hKd))
  rwa [neg_neg] at h2

/-- **Reversing the orientation** multiplies the contribution of order `l` by `(-1)^l`. -/
theorem isLoopContribution_neg_orientation {l : ℕ} {r : ℝ} :
    IsLoopContribution Θ g (-o) B l ((-1) ^ l * r) ↔ IsLoopContribution Θ g o B l r := by
  refine ⟨fun h => ?_, isLoopContribution_neg⟩
  have h1 := isLoopContribution_neg h
  rwa [Manifold.Orientation.neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul] at h1

end Graph

end FurtherNotions.Propagator
