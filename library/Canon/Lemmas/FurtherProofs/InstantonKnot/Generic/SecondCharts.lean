/-
Charts of spaces of solutions from slice maps on variations of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Solutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Injective
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections

/-!
# Charts from slice maps on variations of class `L²_2`

The derivative of the slice map at a small variation is the linearised problem at the sum, except
for the terms which fix the gauge.  These do not matter if the linearised problem takes all values
of this kind.  So the slice maps are charts of the solutions which show the regular ones.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSecondSliceMap.ae_fderiv_apply_eq`: the derivative of the
  slice map.
* `FurtherProofs.InstantonKnot.Problem.IsSecondSliceMap.isRestrictedChart`: the charts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

/-- An operator on a product and its restriction to smoother vectors of one factor. -/
private theorem isRegularRestriction_prodMap {X Y F G Y₁ F₁ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y₁]
    [NormedSpace ℝ Y₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {i : Y₁ →L[ℝ] Y} {q : F₁ →L[ℝ] F}
    {L : X × Y →L[ℝ] F × G} {L₁ : X × Y₁ →L[ℝ] F₁ × G} (hi : Injective i) (hq : Injective q)
    (hd : DenseRange q) (h : ∀ x y, (q (L₁ (x, y)).1, (L₁ (x, y)).2) = L (x, i y))
    (hreg : ∀ y z, (L (0, y)).1 = q z → ∃ y₁, i y₁ = y) :
    IsRegularRestriction ((ContinuousLinearMap.id ℝ X).prodMap i) (q.prodMap (.id ℝ G)) L L₁ where
  injective_left := injective_id.prodMap hi
  injective_right := hq.prodMap injective_id
  denseRange := hd.prodMap denseRange_id
  apply_eq v := h v.1 v.2
  exists_eq := by
    rintro ⟨x, y⟩ z hz
    obtain ⟨y₁, rfl⟩ := hreg y (z.1 - (L₁ (x, 0)).1) (by
      have h1 : q (L₁ (x, 0)).1 = (L (x, i 0)).1 := congrArg Prod.fst (h x 0)
      have h2 : (x, y) = (x, i 0) + (0, y) := by simp
      rw [map_sub, eq_sub_iff_add_eq', h1, ← Prod.fst_add, ← map_add, ← h2, hz]
      rfl)
    exact ⟨(x, y₁), rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {F' : MetricBundle T D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {z : Λ × (M → V)} {Ψ : Λ × 𝒯.bundle.secondJets → F'.jets × Φ} {V' : Type*}
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] {π : V →L[ℝ] V'}

/-- Linear maps of integrable functions. -/
private theorem ae_apply_eq_iff {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (f g : Lp X 2 μ) : (∀ᵐ x ∂μ, A (f x) = A (g x)) ↔ A.compLpL 2 μ f = A.compLpL 2 μ g := by
  have h1 := A.coeFn_compLpL (p := 2) (μ := μ)
  rw [Lp.ext_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, h1 f, h1 g] with p h2 h3 h4
    exact h3.trans (h2.trans h4.symm)
  · filter_upwards [h, h1 f, h1 g] with p h2 h3 h4
    exact h3.symm.trans (h2.trans h4)

/-- The derivative of the slice map in the direction of a smooth variation. -/
private theorem IsSecondSliceMap.ae_eq_of_hasDerivAt_add (h : P.IsSecondSliceMap F' z Ψ)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0) {x y : Λ × 𝒯.bundle.secondJets} {w u : M → D}
    {q : F'.jets × Φ} (hq : HasDerivAt (fun s : ℝ => Ψ (x + s • y)) q 0)
    (hw : 𝒯.bundle.IsSecondJet x.2.1 w) (hu : 𝒯.bundle.IsSecondJet y.2.1 u)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization (z + (x.1, fun p => 𝒯.inclusion (w p))) L) :
    (∀ᵐ p ∂T.volume, π (𝒯.inclusion (F'.jetValue q.1 p)) =
      π (𝒯.inclusion ((L (y.1, 𝒯.bundle.toJet y.2)).1 p))) ∧
        q.2 = (L (y.1, 𝒯.bundle.toJet y.2)).2 := by
  have h0 (z y : Λ × (M → V)) (p : M) : π (P.sliceEquation z y p) = π (P.equation (z + y) p) := by
    rw [sliceEquation, map_add, hπ, add_zero]
  have h0' (l : Λ) (a : M → V) (p : M) :
      π (P.sliceEquation (z.1 + l, z.2) (0, a) p) = π (P.equation (z + (l, a)) p) := by
    rw [P.sliceEquation_add, map_add, hπ, add_zero]
  have h2 (s : ℝ) := h.apply_eq (x.1 + s • y.1) (J := x.2 + s • y.2) (hw.add (hu.smul s))
  have h3 (s : ℝ) : z + (x.1 + s • y.1, fun p => 𝒯.inclusion (w p + s • u p)) =
      z + (x.1, fun p => 𝒯.inclusion (w p)) + s • (y.1, fun p => 𝒯.inclusion (u p)) :=
    Prod.ext (add_assoc _ _ _).symm <| funext fun p => by
      show z.2 p + 𝒯.inclusion (w p + s • u p) = z.2 p + 𝒯.inclusion (w p) + s • 𝒯.inclusion (u p)
      rw [map_add, map_smul, add_assoc]
  obtain ⟨h4, h5⟩ := hL y.1 (𝒯.bundle.toJet y.2) u hu.fst
  exact ⟨ae_eq_of_hasDerivAt (F'.jetValue.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq.fst)
    (π ∘L 𝒯.inclusion.toContinuousLinearMap)
    (fun s => (h2 s).1.mono fun p hp => (congrArg π hp).trans ((h0' _ _ p).trans
      (congrArg (fun y => π (P.equation y p)) (h3 s))))
    (h4.mono fun p hp => (π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp).congr_of_eventuallyEq
      (.of_forall fun s => (h0 _ _ p).symm)),
    ((ContinuousLinearMap.snd ℝ F'.jets Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq).unique
      (h5.congr_of_eventuallyEq (.of_forall fun s => (h2 s).2.trans
        (congrArg (fun y => P.condition y.1 y.2) (h3 s))))⟩

/-- **The derivative of the slice map at a variation** is the linearised problem at the sum, up to
the terms which fix the gauge. -/
theorem IsSecondSliceMap.ae_fderiv_apply_eq (h : P.IsSecondSliceMap F' z Ψ)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0) {x : Λ × 𝒯.bundle.secondJets}
    (hΨ : DifferentiableAt ℝ Ψ x) {w : M → D} (hw : 𝒯.bundle.IsSecondJet x.2.1 w)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization (z + (x.1, fun p => 𝒯.inclusion (w p))) L)
    (l : Λ) (J : 𝒯.bundle.secondJets) :
    (∀ᵐ p ∂T.volume, π (𝒯.inclusion (F'.jetValue (fderiv ℝ Ψ x (l, J)).1 p)) =
      π (𝒯.inclusion ((L (l, 𝒯.bundle.toJet J)).1 p))) ∧
        (fderiv ℝ Ψ x (l, J)).2 = (L (l, 𝒯.bundle.toJet J)).2 := by
  have key (J : 𝒯.bundle.secondJets) (u : M → D) (hJ : 𝒯.bundle.IsSecondJet J.1 u) :=
    h.ae_eq_of_hasDerivAt_add hπ (y := (l, J)) (hΨ.hasFDerivAt.hasLineDerivAt (l, J)) hw hJ hL
  have h1 : Continuous fun J : 𝒯.bundle.secondJets => fderiv ℝ Ψ x (l, J) :=
    (fderiv ℝ Ψ x).continuous.comp (Continuous.prodMk_right l)
  have h2 : Continuous fun J : 𝒯.bundle.secondJets => L (l, 𝒯.bundle.toJet J) :=
    L.continuous.comp ((Continuous.prodMk_right l).comp 𝒯.bundle.toJet.continuous)
  have h3 := ae_apply_eq_iff (μ := T.volume) (π ∘L 𝒯.inclusion.toContinuousLinearMap)
  refine ⟨(h3 _ _).2 ?_, MetricBundle.secondJets_induction (isClosed_eq h1.snd h2.snd)
    (fun J w _ hJ => (key J w hJ).2) J⟩
  exact MetricBundle.secondJets_induction (isClosed_eq
    ((ContinuousLinearMap.continuous _).comp (F'.jetValue.continuous.comp h1.fst))
    ((ContinuousLinearMap.continuous _).comp h2.fst)) (fun J w _ hJ => (h3 _ _).1 (key J w hJ).1) J

/-- The derivative of the slice map at a variation, up to terms in the range. -/
private theorem IsSecondSliceMap.sub_mem_range (h : P.IsSecondSliceMap F' z Ψ)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0) {x : Λ × 𝒯.bundle.secondJets}
    (hΨ : DifferentiableAt ℝ Ψ x) {w : M → D} (hw : 𝒯.bundle.IsSecondJet x.2.1 w)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization (z + (x.1, fun p => 𝒯.inclusion (w p))) L)
    (hf : ∀ f, (∀ᵐ p ∂T.volume, π (𝒯.inclusion (f p)) = 0) →
      (f, 0) ∈ (L ∘L .inr ℝ Λ 𝒯.bundle.jets).range) (l : Λ) (J : 𝒯.bundle.secondJets) :
    F'.jetValue.prodMap (.id ℝ Φ) (fderiv ℝ Ψ x (l, J)) - L (l, 𝒯.bundle.toJet J) ∈
      (L ∘L .inr ℝ Λ 𝒯.bundle.jets).range := by
  obtain ⟨h1, h2⟩ := h.ae_fderiv_apply_eq hπ hΨ hw hL l J
  convert hf (F'.jetValue (fderiv ℝ Ψ x (l, J)).1 - (L (l, 𝒯.bundle.toJet J)).1) ?_ using 1
  · exact Prod.ext rfl (sub_eq_zero.2 h2)
  · filter_upwards [h1, Lp.coeFn_sub (F'.jetValue (fderiv ℝ Ψ x (l, J)).1)
      (L (l, 𝒯.bundle.toJet J)).1] with p h3 h4
    rw [h4, Pi.sub_apply, map_sub, map_sub, h3, sub_self]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- If the slice map is regular at a variation, so is the linearised problem at the sum. -/
private theorem IsSecondSliceMap.isOntoOver (h : P.IsSecondSliceMap F' z Ψ)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0) {x : Λ × 𝒯.bundle.secondJets}
    (hΨ : DifferentiableAt ℝ Ψ x) {w : M → D} (hw : 𝒯.bundle.IsSecondJet x.2.1 w)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization (z + (x.1, fun p => 𝒯.inclusion (w p))) L)
    (hF : (L ∘L .inr ℝ Λ 𝒯.bundle.jets).IsFredholm)
    (hf : ∀ f, (∀ᵐ p ∂T.volume, π (𝒯.inclusion (f p)) = 0) →
      (f, 0) ∈ (L ∘L .inr ℝ Λ 𝒯.bundle.jets).range) {V : Submodule ℝ Λ}
    (hV : IsOntoOver (fderiv ℝ Ψ x) V) : IsOntoOver L V :=
  hV.of_sub_mem_range (F'.denseRange_jetValue.prodMap denseRange_id) hF
    (h.sub_mem_range hπ hΨ hw hL hf)

/-- **Slice maps are charts** of the solutions in `K` near `y`, if these are equivalent to small
zeros of the slice map, at which the linearised problem takes all values that fix the gauge. -/
theorem IsSecondSliceMap.isRestrictedChart (h : P.IsSecondSliceMap F' z Ψ)
    (hz : P.HasContinuousFixing z) {k : ℕ} (hΨ : ContDiff ℝ (k + 1) Ψ)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization z L)
    (hF : (L ∘L .inr ℝ Λ 𝒯.bundle.jets).IsFredholm)
    (hreg : ∀ J (J' : F'.jets), (L (0, J)).1 = F'.jetValue J' → ∃ J'', 𝒯.bundle.toJet J'' = J)
    (hπ : ∀ G A a p, π (𝒯.fixing G A a p) = 0) {v : M → V} {K : Set (Λ × 𝒯.bundle.secondJets)}
    {y : Λ × 𝒯.bundle.secondJets} (hnear : ∀ N ∈ 𝓝 (0 : 𝒯.bundle.secondJets), ∀ᶠ y' in 𝓝[K] y,
      ∃ J ∈ N, Ψ (y'.1 - y.1, J) = 0 ∧ ∃ w L₁, 𝒯.bundle.IsSecondJet J.1 w ∧
        P.IsLinearization (z + (y'.1 - y.1, fun x => 𝒯.inclusion (w x))) L₁ ∧
        (L₁ ∘L .inr ℝ Λ 𝒯.bundle.jets).IsFredholm ∧
        (∀ f, (∀ᵐ p ∂T.volume, π (𝒯.inclusion (f p)) = 0) →
          (f, 0) ∈ (L₁ ∘L .inr ℝ Λ 𝒯.bundle.jets).range) ∧
        ∀ L' V, P.IsLinearizationAt v y' L' → IsOntoOver L₁ V → IsOntoOver L' V) :
    IsRestrictedChart 𝒯.bundle.toJet (F'.jetValue.prodMap (ContinuousLinearMap.id ℝ Φ)) k Prod.fst
      (P.IsLinearizationAt v) K y L Ψ := by
  refine ⟨hΨ, hF, isRegularRestriction_prodMap 𝒯.bundle.injective_toJet F'.injective_jetValue
    F'.denseRange_jetValue (h.apply_fderiv hz (hΨ.differentiable (by simp) 0).hasFDerivAt hL) hreg,
    fun N hN => (hnear N hN).mono ?_⟩
  rintro y' ⟨J, hJN, hJ0, w, L₁, hw, hL₁, hF₁, hf, hV⟩
  exact ⟨J, hJN, hJ0, fun L' V hL' hVΨ => hV L' V hL'
    (h.isOntoOver hπ (hΨ.differentiable (by simp) _) (x := (y'.1 - y.1, J)) hw hL₁ hF₁ hf hVΨ)⟩

end FurtherProofs.InstantonKnot.Problem
