/-
Components of pairs of a section and a one-form in the charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian

/-!
# Components of pairs

The components of the pairs of a section and a one-form on a three-dimensional bifold in each of its
charts are components of the pairs over the orbifold, also at singular points.

## Main result

* `FurtherProofs.Orbifold.Official.isReadAt_toPair`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot (pairsIn valuesIn imaginary)
open FurtherProofs.InstantonKnot.Official (quaternionTurn quaternionTurn_mul skewOf_spinValue)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

private theorem contDiffAt_clm_prod {Z U V W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Z → U →L[ℝ] V} {L : Z → U →L[ℝ] W} {z : Z}
    (hK : ContDiffAt ℝ ∞ K z) (hL : ContDiffAt ℝ ∞ L z) :
    ContDiffAt ℝ ∞ (fun y => (K y).prod (L y)) z := by
  have h (y : Z) : (K y).prod (L y) = .inl ℝ V W ∘L K y + .inr ℝ V W ∘L L y := by ext <;> simp
  simp only [h]
  exact (contDiffAt_const.clm_comp hK).add (contDiffAt_const.clm_comp hL)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B)

set_option maxSynthPendingDepth 3 in
/-- Products on both sides. -/
private def conj (a b : End3) : End3 →L[ℝ] End3 :=
  ContinuousLinearMap.mul ℝ End3 a ∘L (ContinuousLinearMap.mul ℝ End3).flip b

set_option maxSynthPendingDepth 3 in
private theorem contDiffOn_conj {a b : Coord 3 → End3} {U : Set (Coord 3)} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) : ContDiffOn ℝ ∞ (fun y => conj (a y) (b y)) U :=
  ((ContinuousLinearMap.mul ℝ End3).contDiff.comp_contDiffOn ha).clm_comp
    ((ContinuousLinearMap.mul ℝ End3).flip.contDiff.comp_contDiffOn hb)

/-- The components of sections along a map to the manifold over the bifold. -/
private theorem exists_components_toSection {i : A.Index} {z : Coord 3} (hz : z ∈ A.domain i)
    {φ : Coord 3 → Over A} (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ z)
    {k : (metricFrame g ho hA).cover.Index} (hk : φ z ∈ (metricFrame g ho hA).cover.source k)
    (h : ∀ᶠ y in 𝓝 z, proj (φ y) = (A.chart i y : Bifold A)) :
    ∃ (L : Coord 3 → ℍ[ℝ] →L[ℝ] End3) (L' : Coord 3 → End3 →L[ℝ] ℍ[ℝ]), ContDiffAt ℝ ∞ L z ∧
      ContDiffAt ℝ ∞ L' z ∧ ∀ᶠ y in 𝓝 z, ∀ γ, P.IsZeroForm γ →
        γ i y = L y ((quaternionBundle g ho hA hB).cover.read k (toSection γ ∘ proj) (φ y)) ∧
        (quaternionBundle g ho hA hB).cover.read k (toSection γ ∘ proj) (φ y) = L' y (γ i y) := by
  set l := (overFrame g hA).index (φ z)
  obtain ⟨τ, σ, hτ, hσ, hr⟩ := (isInvariant_overQuaternions g ho hA hB).exists_read_pullSection
    (fun _ _ => quaternionTurn_mul _) k l
  have hO := (((metricFrame g ho hA).cover.isOpen_source k).inter
    ((overFrame g hA).isOpen_source l)).mem_nhds ⟨hk, (overFrame g hA).mem_source_index _⟩
  have hc : ContinuousAt φ z := hφ.contMDiffAt.continuousAt
  obtain ⟨Φ, hzΦ, hΦ⟩ := hφ
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (((A.isOpen_domain i).eventually_mem hz).and
    ((Φ.open_source.eventually_mem hzΦ).and (h.and
      ((hc.eventually (Over.eventually_index (φ z))).and (hc.eventually hO)))))
  have hφU : ContMDiffOn 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ φ U :=
    (Φ.contMDiffOn_toFun.mono fun y hy => (hU y hy).2.1).congr fun y hy => hΦ (hU y hy).2.1
  have hm : MapsTo φ U ((metricFrame g ho hA).cover.source k ∩ (overFrame g hA).source l) :=
    fun y hy => (hU y hy).2.2.2.2
  obtain ⟨w, hw⟩ := exists_isFrameChange P (i := i) (j := (φ z).index) (U := U)
    (ψ := fun y => (φ y).coord) ⟨hUo, fun y hy => (hU y hy).1, fun y hy =>
      (hU y hy).2.2.2.1 ▸ (φ y).coord_mem, (Over.contMDiff_coord.comp_contMDiffOn hφU).contDiffOn,
        fun y hy => (hU y hy).2.2.2.1 ▸ (hU y hy).2.2.1⟩
  have hw' : ContDiffOn ℝ ∞ (fun y => star (w y)) U :=
    (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hw.contDiffOn
  refine ⟨fun y => conj (star (w y)) (w y) ∘L skewOf ∘L τ (φ y),
    fun y => σ (φ y) ∘L spinCLM ∘L conj (w y) (star (w y)), ?_, ?_, ?_⟩
  · exact ((contDiffOn_conj hw' hw.contDiffOn).clm_comp (contDiffOn_const.clm_comp
      (hτ.comp hφU hm).contDiffOn)).contDiffAt (hUo.mem_nhds hzU)
  · exact ((hσ.comp hφU hm).contDiffOn.clm_comp (contDiffOn_const.clm_comp
      (contDiffOn_conj hw.contDiffOn hw'))).contDiffAt (hUo.mem_nhds hzU)
  · filter_upwards [hUo.mem_nhds hzU] with y hy γ hγ
    have h1 := hr (toSection γ) (φ y)
    have h2 : (overQuaternions g hA hB).read l (pullSection
        (fun m y => quaternionTurn (rotation P m y)) (toSection γ)) (φ y) =
          spinValue (γ (φ z).index (φ y).coord) := by
      rw [InstantonKnot.MetricBundle.read, turn_overQuaternions, pullSection_toSection hγ,
        (hU y hy).2.2.2.1]
      rfl
    have h3 := hw.mul_zeroForm hγ hy
    have h4 : w y * star (w y) = 1 :=
      FarTopology.Excision.FrameHolonomy.mul_star_of_isRotation (hw.isRotation hy)
    rw [h2] at h1
    constructor
    · refine Eq.trans ?_ (congrArg (fun q => star (w y) * (skewOf q * w y)) h1.1).symm
      rw [skewOf_spinValue (hγ.2.2.1 _ _), h3, ← mul_assoc, (hw.isRotation hy).1, one_mul]
    · refine h1.2.symm.trans (congrArg (fun v => σ (φ y) (spinValue v)) ?_)
      change _ = w y * (γ i y * star (w y))
      rw [← mul_assoc, ← h3, mul_assoc, h4, mul_one]

/-- **The components of pairs** in the charts of a bifold. -/
theorem isReadAt_toPair {i : A.Index} {z : Coord 3} (hz : z ∈ A.domain i) :
    (quaternionBundle g ho hA hB).imaginaryPairs.IsReadAt (fun u : pairForms P => toPair g hA u.1)
      (fun z => (A.chart i z : Bifold A)) (fun u z => (u.1.1 i z, u.1.2 i z)) z := by
  obtain ⟨φ, L, L', hφ, hφz, hL, hL', h⟩ := isReadAt_toForm g ho hA hB (P := P) hz
  obtain ⟨K, K', hK, hK', h'⟩ := exists_components_toSection g ho hA hB (P := P) hz hφ
    (k := (metricFrame g ho hA).cover.index (lift (A.chart i z : Bifold A)))
      (by rw [hφz]; exact (metricFrame g ho hA).cover.mem_source_index _) (h.mono fun y hy => hy.1)
  let N := pairsIn imaginary (valuesIn 3 imaginary)
  let V := PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  let R : ℍ[ℝ] × V →L[ℝ] N := N.orthogonalProjectionOnto ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] V).symm.toContinuousLinearMap
  refine ⟨φ, fun y => (K y ∘L WithLp.fstL 2 ℝ ℍ[ℝ] V ∘L N.subtypeL).prod
      (L y ∘L WithLp.sndL 2 ℝ ℍ[ℝ] V ∘L N.subtypeL),
    fun y => R ∘L ((K' y ∘L .fst ℝ _ _).prod (L' y ∘L .snd ℝ _ _)), hφ, hφz, ?_, ?_, ?_⟩
  · exact contDiffAt_clm_prod (hK.clm_comp contDiffAt_const) (hL.clm_comp contDiffAt_const)
  · exact contDiffAt_const.clm_comp
      (contDiffAt_clm_prod (hK'.clm_comp contDiffAt_const) (hL'.clm_comp contDiffAt_const))
  · filter_upwards [h, h'] with y hy hy'
    refine ⟨hy.1, fun u => ⟨Prod.ext (hy' u.1.1 u.2.1).1 (hy.2 ⟨u.1.2, u.2.2⟩).1, ?_⟩⟩
    refine (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm.trans
      (congrArg N.orthogonalProjectionOnto (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
    · exact (hy' u.1.1 u.2.1).2
    · exact (hy.2 ⟨u.1.2, u.2.2⟩).2

end FurtherProofs.Orbifold.Official
