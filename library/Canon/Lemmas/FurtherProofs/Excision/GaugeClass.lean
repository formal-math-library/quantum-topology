/-
Gauge transformations of a Sobolev class over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.GaugeDerivative
import Canon.Lemmas.FurtherProofs.Excision.SobolevSolutions

/-!
# Gauge transformations of class `L²_{k+1}`

The gauge group of the moduli spaces of singular instanton homology consists of the sections `g` of
the bundle with fibre `SU(2)` whose covariant derivative `∇g` for the smooth connection `A₀` lies in
`L²_k`.  A gauge transformation between two connections in `A₀ + L²_k` satisfies an equation
`∇g = g b - b' g` with forms `b` and `b'` in `L²_k`.  So it belongs to this group.

## Main definitions

* `FarTopology.Excision.CobordismData.IsSobolevGauge`: gauge transformations of class `L²_{k+1}`.

## Main results

* `FarTopology.Excision.CobordismData.isSobolevGauge`: gauge transformations between connections of
  class `L²_k`.
* `FarTopology.Excision.CobordismData.IsSobolevSolution.exists_isSobolevGauge`: solutions of class
  `L²_k` are instantons up to gauge transformations of class `L²_{k+1}`.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FarTopology.Excision.ParallelFrame (conjTurn)

noncomputable section

namespace FarTopology.Excision

section Bounds

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
  {g : BifoldMetric A} {K w : Set M} {K' w' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' K'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}
  {α : MarkedConnection A₃ univ w} {β : MarkedConnection A₃' univ w'}
  {c : MarkedConnection A univ w₄}

/-- A connection with limits at the ends is bounded over the parts, with all derivatives. -/
theorem CovariantNorm.IsPart.exists_bound_form (hc : Supplements.IsBetween e e' α β c)
    {i : A.Index} {D : Set (Coord 4)} (hD : IsPart e e' i D) (j : ℕ) :
    ∃ b : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (c.form i) z‖ ≤ b := by
  have h (μ : Fin 4) : ∃ b : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (fun z => c.form i z μ) z‖ ≤ b := by
    cases hD with
    | compact h hC =>
      exact exists_bound_of_isCompact (A.isOpen_domain i) h hC (c.isConnection.1 i μ) j
    | left h hC =>
      exact CovariantNorm.exists_bound_form e hc.1 isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) hC h
        j μ
    | right h hC =>
      exact CovariantNorm.exists_bound_form e' hc.2 isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) hC h
        j μ
  choose b hb using h
  refine ⟨∑ μ, |b μ|, fun z hz => GaugeAnalysis.ExcisionWeights.norm_iteratedFDeriv_le_of_apply
    (fun μ => (c.isConnection.1 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds (hD.subset hz)))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun μ => (hb μ z hz).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun μ _ => abs_nonneg (b μ)) (Finset.mem_univ μ)))⟩

end Bounds

namespace CobordismData

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄) (c : MarkedConnection X.atlas univ w₄)

/-- The gauge transformation `q` is of class `L²_{k+1}`: its covariant derivative for the connection
`c` is the limit in `L²_k` of smooth forms with compact support.  These need not agree on the
overlaps of the charts, since functions that vanish outside a chart cut them out. -/
structure IsSobolevGauge (k : ℕ) (q : X.atlas.Index → Coord 4 → ℍ[ℝ]) : Prop
    extends IsGaugeTransformation c.bundle q where
  exists_tendsToIn : ∃ η : ℕ → X.atlas.Index → Coord 4 → Fin 4 → ℍ[ℝ],
    (∀ n, (∀ i, ContDiffOn ℝ ∞ (η n i) (X.atlas.domain i)) ∧ IsCompactlySupported (η n)) ∧
      TendsToIn X.leftEnd X.rightEnd 0 k η (gaugeDeriv c.form q)

variable {X c} {α : MarkedConnection a.atlas univ L.curve}
  {β : MarkedConnection b.atlas univ L'.curve}

/-- **Gauge transformations between connections of class `L²_k`** are of class `L²_{k+1}`. -/
theorem isSobolevGauge (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c) {k : ℕ}
    (hk : 3 ≤ k) {q : X.atlas.Index → Coord 4 → ℍ[ℝ]} (hq : IsGaugeTransformation c.bundle q)
    {B C : FrameOneForm X.atlas} (h : Carries (fun i z => conjTurn (q i z)) B C)
    {φ ψ : ℕ → FrameOneForm X.atlas} (hφ : X.TendsToInSobolev c k φ (B - c.form))
    (hψ : X.TendsToInSobolev c k ψ (C - c.form)) : X.IsSobolevGauge c k q := by
  obtain ⟨η, hη, h0, h1, h2⟩ := hq.exists_tendsto_gaugeDeriv
    (isNormFamily_isPart X.leftEnd X.rightEnd) hk c.isConnection
      (fun i D hD j => hD.exists_bound_form hc j) h (fun n => (hφ.1 n).1) (fun n => (hψ.1 n).1)
        (fun n i D hD => hD.normSq_lt_top X.isEndPair (contDiffOn_of_isOneForm (hφ.1 n).1 i)
          (hφ.1 n).2)
        (fun n i D hD => hD.normSq_lt_top X.isEndPair (contDiffOn_of_isOneForm (hψ.1 n).1 i)
          (hψ.1 n).2) hφ.2.1 hψ.2.1 ((tendsToIn_iff _ _).1 hφ.2).2 ((tendsToIn_iff _ _).1 hψ.2).2
  refine ⟨hq, η, fun n => ⟨hη n, ?_⟩, (tendsToIn_iff _ _).2 ⟨h1, h2⟩⟩
  obtain ⟨K, hK, h3⟩ := (hφ.1 n).2
  obtain ⟨K', hK', h4⟩ := (hψ.1 n).2
  exact ⟨K ∪ K', hK.union hK', fun i z hz hn => h0 n i z (h3 i z hz fun h => hn (.inl h))
    (h4 i z hz fun h => hn (.inr h))⟩

/-- **Solutions of class `L²_k` are instantons up to gauge transformations of class `L²_{k+1}`.** -/
theorem IsSobolevSolution.exists_isSobolevGauge [Nonempty L.Y] [Nonempty L'.Y]
    (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c) {k : ℕ} (hk : 3 ≤ k)
    (hα : α.form ∈ criticalForms a.metric a.perturbation α.spin)
    (hβ : β.form ∈ criticalForms b.metric b.perturbation β.spin)
    (hW : ∀ x : W, ¬IsCompact (connectedComponent x)) {A : FrameOneForm X.atlas}
    (h : X.IsSobolevSolution α β c k A) :
    ∃ (C : {C // c.bundle.IsConnection C}) (q : X.atlas.Index → Coord 4 → ℍ[ℝ]),
      X.IsSobolevGauge c k q ∧ Carries (fun i x => conjTurn (q i x)) A C.1 ∧
        X.IsInstanton α β (c.withForm C) := by
  obtain ⟨C, q, hq, hqC, hC⟩ := h.exists_carries_isInstanton hc hk hα hβ hW
  obtain ⟨φ, hφ⟩ := h.exists_tendsToInSobolev
  obtain ⟨ψ, hψ⟩ := X.exists_tendsToInSobolev hc (C := C) ⟨hC.1, hC.2.1⟩ k
  exact ⟨C, q, isSobolevGauge hc hk hq hqC hφ hψ, hqC, hC⟩

end CobordismData

end FarTopology.Excision
