/-
The linearised monopole equations on four-manifolds which are cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedWhole
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TwoEnds

/-!
# Operators on cylinders

A four-manifold with ends may be identified with the cylinder over one of its slices.  If the ends
are halves of this cylinder, then they are cut like the cylinder, and the operators over the
cylinder have their limits at the ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.carriedOperator`: an operator over the cylinder, on the
  four-manifold.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isCarried_pieces`: the end is cut like the
  cylinder.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isSplitting_carriedOperator`: operators over the
  cylinder have their limits at the end.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.multiplies_carried`: signs which multiply at the
  end.
-/

open scoped ContDiff
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

section Operators

variable {D : SliceDatum} {j : OpenPartialHomeomorph (ℝ × D.Slice) M}
  (hj : D.spinc.pairs.IsIdentification S.pairs j) (hs : j.source = univ) (ht : j.target = univ)

/-- An operator over the cylinder as one over the four-manifold. -/
def carriedOperator (K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume) :
    S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume :=
  (hj.toIsIdentification.lpEquiv PairSpace hs ht).symm.toContinuousLinearEquiv ∘L K ∘L
    (hj.jetEquiv hs ht).toContinuousLinearEquiv.toContinuousLinearMap

/-- Operators of Dirac type are carried to such operators. -/
private theorem carriedOperator_diracOperator
    (B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume) :
    carriedOperator hj hs ht (D.spinc.pairs.diracOperator pairSymbol B) =
      S.pairs.diracOperator pairSymbol
        ((hj.toIsIdentification.lpEquiv PairSpace hs ht).symm.toContinuousLinearEquiv ∘L B ∘L
          (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv) := by
  have h0 := hj.isSharedCutoff hs ht
  have h1 (J : S.pairs.jets) : D.spinc.pairs.diracOperator pairSymbol 0 (hj.jetEquiv hs ht J) =
      hj.toIsIdentification.lpEquiv PairSpace hs ht (S.pairs.diracOperator pairSymbol 0 J) := by
    have h2 := (h0.intertwines_symbol hj (symbolMap pairSymbol)).comm_cut J
    rw [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero, hj.cutLp_isSharedCutoff hs ht,
      hj.cutJets_isSharedCutoff hs ht] at h2
    simpa [MetricBundle.diracOperator] using h2
  refine ContinuousLinearMap.ext fun J => ?_
  refine (congrArg (hj.toIsIdentification.lpEquiv PairSpace hs ht).symm
    ((MetricBundle.diracOperator_eq_add _).trans (congrArg₂ (· + ·) (h1 J)
      (congrArg B (hj.jetValue_jetEquiv hs ht J))))).trans ?_
  refine (map_add (hj.toIsIdentification.lpEquiv PairSpace hs ht).symm _ _).trans ?_
  refine Eq.trans ?_ (MetricBundle.diracOperator_eq_add J).symm
  exact congrArg (· + _) ((hj.toIsIdentification.lpEquiv PairSpace hs ht).symm_apply_apply _)

/-- Operators of Dirac type over the cylinder which split far out on all ends have these limits. -/
theorem carriedOperator_mem_operators {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    {W : S.Ends N ε} {x : ∀ k, (N k).Label}
    {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K = D.spinc.pairs.diracOperator pairSymbol B)
    (h : ∀ k, IsSplitting atTop (W.pieces k) (fun _ => carriedOperator hj hs ht K)
      ((carriedOperator hj hs ht K).prodMap (x k).operator)) :
    carriedOperator hj hs ht K ∈ W.operators x 1 := by
  have h1 : S.metricOperator 1 = S.pairs.diracOperator pairSymbol 0 :=
    MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one
  subst hK
  rw [carriedOperator_diracOperator] at h ⊢
  have h2 := W.isEndSystem.mem_endClass_of_isSplitting _ _ h
  exact (congrArg (fun D => _ ∈ endClass atTop W.pieces D fun k => (x k).operator) h1).mpr h2

end Operators

namespace Ends

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) {k : κ}
  {j : OpenPartialHomeomorph (ℝ × (N k).Slice) M}
  (hj : (N k).spinc.pairs.IsIdentification S.pairs j) (hs : j.source = univ) (ht : j.target = univ)
  {c : ℝ} (hc : ∀ p, 0 < ε k * p.1 → W.map k p = j (p.1 + ε k * c, p.2))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hs ht hc in
private theorem neckLeft_eq {r : ℝ} (hr : 0 < r) (p : ℝ × (N k).Slice) :
    PropertyP.neckLeft ((ε k * p.1 + 2 * (-(3 + c) / 2)) / r - 1) =
      PropertyP.neckLeft
        (lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k} (j p) / r - 1) := by
  have h0 (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hj' (q) : j.symm (j q) = q := j.left_inv (hs ▸ mem_univ q)
  have h1 := W.isEndSystem.neckLeft_lateTimeOn (k := k)
    (s := fun y => ε k * (j.symm y).1 + (1 - c)) (fun q hq => ?_) (fun y hy => ?_) hr (j p)
  · refine (h1.trans (congrArg _ ?_)).symm
    rw [hj']
    ring
  · show ε k * (j.symm (W.map k q)).1 + (1 - c) = ε k * q.1 + 1
    rw [hc q ((W.mem_source_map k q).1 hq), hj', mul_add, h0]
    ring
  · have h2 : 0 < ε k * ((j.symm y).1 - ε k * c) := by
      rw [mul_sub, h0]
      linarith
    have h3 := hc ((j.symm y).1 - ε k * c, (j.symm y).2) h2
    rw [sub_add_cancel, j.right_inv (ht ▸ mem_univ y)] at h3
    exact h3 ▸ (W.map k).map_source ((W.mem_source_map k _).2 h2)

include hc in
/-- **The end is cut like the cylinder.** -/
theorem isCarried_pieces (r : Ioi (0 : ℝ)) : (W.pieces k r).IsCarried
    ((N k).cuts (ε k) (W.sign_mul_self k) (-(3 + c) / 2) r)
    (hj.jetEquiv hs ht).toContinuousLinearEquiv
    (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv
    ((hj.jetEquiv hs ht).toContinuousLinearEquiv.prodCongr (.refl ℝ _))
    ((hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv.prodCongr
      (.refl ℝ _)) := by
  have h1 := hj.isCarriedAlong hs ht PairSpace
  have h2 : IsCarriedAlong (F := (N k).spinc.pairs) (F₁ := (N k).spinc.pairs)
    (.refl ℝ (N k).spinc.pairs.jets) (.refl ℝ (Lp PairSpace 2 (N k).metric.cylinder.volume)) id
      (fun _ => .id ℝ _) fun _ => .id ℝ _ := ⟨tendsto_id, fun _ => .rfl, fun _ => .rfl⟩
  refine LongNeck.isCarried_pieces h1 h1 h2 (fun p => W.neckLeft_eq hs ht hc r.2 p)
    (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) fun p hp => ⟨?_, rfl, rfl⟩
  have h3 : -ε k * p.1 < 3 / 2 * r := hp
  have h4 : 0 < (r : ℝ) := r.2
  refine Eq.trans ?_ (hc (p.1 + ε k * (2 * r + 3), p.2) ?_).symm
  · exact congrArg (fun t => j (t, p.2))
      (show p.1 + ε k * (2 * r - 2 * (-(3 + c) / 2)) = p.1 + ε k * (2 * r + 3) + ε k * c by ring)
  · dsimp only
    rw [mul_add, ← mul_assoc, W.sign_mul_self]
    linarith

include hc in
/-- **An operator over the cylinder** is an operator with limits at the ends. -/
theorem isSplitting_carriedOperator {β : (N k).ZeroTerm} {s : (N k).Label}
    {K : (N k).spinc.pairs.jets →L[ℝ] Lp PairSpace 2 (N k).metric.cylinder.volume}
    (hK : K ∈ (N k).lines (ε k) (W.sign_mul_self k) β s.term) :
    IsSplitting atTop (W.pieces k) (fun _ => carriedOperator hj hs ht K)
      ((carriedOperator hj hs ht K).prodMap s.operator) := by
  have h1 : IsSplitting atTop ((N k).cuts (ε k) (W.sign_mul_self k) (-(3 + c) / 2)) (fun _ => K)
      (K.prodMap s.operator) :=
    MetricBundle.isSplitting_of_mem_lineOperators (N k).isIdentification_pairs hK
  have h2 := h1.carried (.of_forall fun r => (W.isCarried_pieces hj hs ht hc r).symm)
  have h3 : ((hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv.prodCongr
      (.refl ℝ _)).symm.toContinuousLinearMap ∘L K.prodMap s.operator ∘L
        ((hj.jetEquiv hs ht).toContinuousLinearEquiv.prodCongr
          (.refl ℝ _)).symm.symm.toContinuousLinearMap =
      (carriedOperator hj hs ht K).prodMap s.operator := ContinuousLinearMap.ext fun u => rfl
  rw [h3] at h2
  exact h2

include hc in
/-- **Signs which multiply** far out on the end do so over the cylinder. -/
theorem multiplies_carried {χ : ℤ}
    {𝒟 𝒟₁ : Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)}
    {σ σ₁ : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
    {𝒟' 𝒟₁' 𝒟₂ : Set ((N k).spinc.pairs.jets →L[ℝ] Lp PairSpace 2 (N k).metric.cylinder.volume)}
    {σ₂ : BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
    (h : Multiplies atTop (W.pieces k) χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (h𝒟 : ∀ K ∈ 𝒟', carriedOperator hj hs ht K ∈ 𝒟)
    (h𝒟₁ : ∀ K ∈ 𝒟₁', carriedOperator hj hs ht K ∈ 𝒟₁) :
    Multiplies atTop ((N k).cuts (ε k) (W.sign_mul_self k) (-(3 + c) / 2)) χ
      𝒟' (σ.carried (hj.jetEquiv hs ht).toContinuousLinearEquiv
        (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv)
      𝒟₁' (σ₁.carried (hj.jetEquiv hs ht).toContinuousLinearEquiv
        (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv) 𝒟₂ σ₂ := by
  have h1 := h.carried (.of_forall fun r => W.isCarried_pieces hj hs ht hc r)
  intro p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂
  obtain ⟨ε, hε, h2⟩ := h1 S₁ S₂ (h𝒟₁ _ h₁) h₂ i₁ i₂
  exact ⟨ε, hε, h2.mono fun i hi K hK hKs => hi K (h𝒟 K hK) hKs⟩

end Ends

end FurtherProofs.MonopoleKnot.SpincBundle
