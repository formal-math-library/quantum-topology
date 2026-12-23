/-
Gradient lines of the perturbed Chern-Simons function on a marked bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear

/-!
# Paths of connections and gradient lines

A smooth path of one-forms with values in the adjoint bundle of a marked bundle is a smooth path of
sections of the quaternion bundle, and the official gradient lines are the gradient lines of the
slice term.

## Main results

* `isSmooth_cylinder_toForm`, `contDiffOn_ofForm`: smooth paths of one-forms.
* `isConnectionPath_toForm`: smooth paths of connections.
* `isFlowLine_toForm`, `isFlowLine_ofForm`: gradient lines.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

private theorem neg_one_smul_add {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (-1 : ℝ) • v + v = 0 := by
  rw [neg_one_smul, neg_add_cancel]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- **A smooth path of one-forms is a smooth path of functions.** -/
theorem isSmooth_cylinder_toForm (hB : P.IsConnection B) {b : ℝ → FrameOneForm A}
    (hb : ∀ t, P.IsOneForm (b t)) (hs : ∀ i μ, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => b q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    (quaternionBundle (I := I) g ho hA hB).forms.cylinder.IsSmooth
      fun q : ℝ × M => toForm (I := I) g ho hA (b q.1) q.2 := by
  rintro k ⟨t, x⟩ hx
  have hx : x ∈ A.chart k.1 '' A.domain k.1 := hx
  have hs' := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => WithLp.toLp 2 fun i =>
      spinCLM (∑ μ, column g k.1 i q.2 μ • b q.1 k.1 q.2 μ)) (t, inv A k.1 x) :=
    (PiLp.contDiff_toLp (n := ∞)).contDiffAt.comp _ (contDiffAt_pi.2 fun i =>
      spinCLM.contDiff.contDiffAt.comp _ (ContDiffAt.sum fun μ _ => (((contDiffAt_euclidean.1
        ((contDiffOn_column g k.1 i).contDiffAt hd) μ).comp (t, inv A k.1 x)
          contDiffAt_snd).smul ((hs k.1 μ).contDiffAt
            (prod_mem_nhds univ_mem hd)))))
  refine ((h.contMDiffAt.comp (t, x) (contMDiffAt_fst.prodMk_space (hs'.comp (t, x)
    contMDiffAt_snd))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hn : Prod.snd ⁻¹' (A.chart k.1 '' A.domain k.1) ∈ 𝓝 (t, x) :=
    continuousAt_snd.preimage_mem_nhds ((wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx)
  filter_upwards [hn] with y hy
  exact PiLp.ext fun i => read_toForm g ho hA hB (hb y.1) hy i

/-- A smooth path of sections in a chart. -/
theorem contDiffAt_skewOf_path (hB : P.IsConnection B) {f : ℝ → M → ℍ[ℝ]} {i : A.Index} {t : ℝ}
    {x : Coord n} (hx : x ∈ A.domain i) {k : (frameCover (I := I) g ho hA).Index}
    (hk : A.chart i x ∈ A.chart k.1 '' A.domain k.1)
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : ℝ × M => (quaternionBundle g ho hA hB).read k (f q.1) q.2) (t, A.chart i x)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coord n =>
      skewOf (chartTurn (I := I) g ho hA P i (A.chart i q.2) (f q.1 (A.chart i q.2)))) (t, x) := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ × Coord n) I ∞ (fun q : ℝ × Coord n => A.chart i q.2) (t, x) :=
    (A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)).comp (t, x)
      contDiffAt_snd.contMDiffAt
  have h1 := (contMDiffAt_change P hA ⟨x, hx, rfl⟩ hk).comp (t, x) hc
  have h2 := skewOf.contMDiff.contMDiffAt.comp (t, x)
    (hf.comp (t, x) (contDiffAt_fst.contMDiffAt.prodMk hc))
  have h3 := (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contMDiff.contMDiffAt.comp (t, x) h1
  refine (h1.clm_comp (h2.clm_comp h3)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx),
    hc.continuousAt.preimage_mem_nhds
      ((A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk)] with y hy hyk
  have hq := isRotation_change (I := I) P hA ⟨y.2, hy.2, rfl⟩ hyk
  have e := skewOf_quaternionTurn hq
    ((quaternionBundle g ho hA hB).read k (f y.1) (A.chart i y.2))
  show _ = change P hA i k.1 (A.chart i y.2) *
    (skewOf ((quaternionBundle g ho hA hB).read k (f y.1) (A.chart i y.2)) *
      star (change P hA i k.1 (A.chart i y.2)))
  rw [← mul_assoc, ← e, mul_assoc, FrameHolonomy.mul_star_of_isRotation hq, mul_one,
    ← quaternionTurn_chartTurn g ho hA ⟨y.2, hy.2, rfl⟩ hyk, ← turn_eq_chartTurn g ho hA hB hyk]
  rfl

/-- **A smooth path of functions is a smooth path of one-forms.** -/
theorem contDiffOn_ofForm (hB : P.IsConnection B) {a : ℝ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle (I := I) g ho hA hB).forms.cylinder.IsSmooth fun q : ℝ × M => a q.1 q.2)
    (i : A.Index) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord n => ofForm (I := I) g ho hA P (a q.1) i q.2 μ)
      (univ ×ˢ A.domain i) := by
  rintro ⟨t, x⟩ hx
  have hx : x ∈ A.domain i := hx.2
  have hk := mem_baseChart (I := I) g ho hA (A.chart i x)
  set k := (frameCover (I := I) g ho hA).first (A.chart i x)
  have hks := (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk
  have hkt : Prod.snd ⁻¹' (A.chart k.1 '' A.domain k.1) ∈ 𝓝 (t, A.chart i x) :=
    continuousAt_snd.preimage_mem_nhds hks
  have h (j : Fin n) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M =>
      ((frameCover (I := I) g ho hA).isLocalFrameOn k).coeff j q.2 (coordField A i μ q.2) •
        (quaternionBundle g ho hA hB).forms.read k (a q.1) q.2 j) (t, A.chart i x) :=
    ((contMDiffAt_coeff ((frameCover (I := I) g ho hA).isLocalFrameOn k)
      (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl) hk
        (contMDiffAt_coordField hA ⟨x, hx, rfl⟩ μ) j).comp (t, A.chart i x) contMDiffAt_snd).smul
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp _
        ((ha k).contMDiffAt hkt))
  have hs := (contMDiffAt_finsetSum fun j (_ : j ∈ Finset.univ) => h j).congr_of_eventuallyEq
    (f₁ := fun q : ℝ × M => (quaternionBundle g ho hA hB).read k (fun y =>
      vectorValue g ho hA (a q.1 y) y (coordField A i μ y)) q.2) (by
    filter_upwards [hkt] with q hq using turn_vectorValue g ho hA hB (a q.1) hq _)
  refine ((contDiffAt_skewOf_path g ho hA hB (f := fun t y =>
    vectorValue g ho hA (a t y) y (coordField A i μ y)) hx hk hs).congr_of_eventuallyEq
      ?_).contDiffWithinAt
  filter_upwards [prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx)] with y hy
    using if_pos hy.2

/-- **A smooth path of connections.** -/
theorem isConnectionPath_toForm (hB : P.IsConnection B) {C : ℝ → FrameOneForm A}
    (hC : ∀ t, P.IsConnection (C t)) (hs : ∀ i μ, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => C q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    (quaternionBundle (I := I) g ho hA hB).IsConnectionPath
      fun t => toForm (I := I) g ho hA (C t - B) := by
  have h (i : A.Index) (μ : Fin n) : ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => (C q.1 - B) i q.2 μ) (univ ×ˢ A.domain i) := by
    have h := (hs i μ).sub ((hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2)
    exact h
  have h1 := isSmooth_cylinder_toForm g ho hA hB (fun t => isOneForm_sub (hC t) hB) h
  exact ⟨h1, fun _ _ _ => spin_re _⟩

section Flow

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  {U w : Set M} {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))}
  (hB : P.IsConnection B)
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)

include hS

/-- The gradient of the perturbed Chern-Simons function. -/
theorem toForm_vectorField_eq {B' : FrameOneForm A} (hB' : P.IsConnection B') :
    toForm (I := I) g ho hA (vectorField g π L B') =
      S.gradient (toForm (I := I) g ho hA (B' - B)) :=
  funext fun p => PiLp.ext fun i => toForm_vectorField g ho hA hB hS hB' i p

/-- **Official gradient lines** are gradient lines. -/
theorem isFlowLine_toForm {C : ℝ → FrameOneForm A} (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (hd : ∀ t i μ, ∀ x ∈ A.domain i,
      deriv (fun s => C s i x μ) t + vectorField g π L (C t) i x μ = 0) :
    S.IsFlowLine univ fun t => toForm (I := I) g ho hA (C t - B) where
  isConnectionPath := isConnectionPath_toForm g ho hA hB hC hs
  hasDerivAt t _ p := by
    have h1 : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun s => (C s - B) i x μ)
        (((-1 : ℝ) • vectorField g π L (C t)) i x μ) t := fun i x hx μ => by
      have h2 : DifferentiableAt ℝ (fun s => C s i x μ) t :=
        (((hs i μ).contDiffAt (prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h3 := h2.hasDerivAt.sub_const (B i x μ)
      rw [eq_neg_of_add_eq_zero_left (hd t i μ x hx)] at h3
      exact h3.congr_deriv (neg_one_smul ℝ (vectorField g π L (C t) i x μ)).symm
    have h4 := hasDerivAt_toForm (I := I) g ho hA h1 p
    rw [toForm_smul, toForm_vectorField_eq g ho hA hB hS (hC t), neg_one_smul] at h4
    exact h4

/-- **Gradient lines** are official gradient lines. -/
theorem isFlowLine_ofForm [T2Space M] {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsFlowLine univ a) :
    (∀ t, P.IsConnection (B + ofForm (I := I) g ho hA P (a t))) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 =>
        (B + ofForm (I := I) g ho hA P (a q.1)) i q.2 μ) (univ ×ˢ A.domain i)) ∧
      ∀ t i μ, ∀ x ∈ A.domain i,
        deriv (fun s => (B + ofForm (I := I) g ho hA P (a s)) i x μ) t +
          vectorField g π L (B + ofForm (I := I) g ho hA P (a t)) i x μ = 0 := by
  have h1 (t : ℝ) := isOneForm_ofForm g ho hA hB (ha.isConnectionPath.isConnection t).1
  have h2 (t : ℝ) := isConnection_add hB (h1 t)
  refine ⟨h2, fun i μ => ?_, fun t i μ x hx => ?_⟩
  · have h3 := ((hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2).add
      (contDiffOn_ofForm g ho hA hB ha.isConnectionPath.isSmooth i μ)
    exact h3
  · have h3 := (hasDerivAt_ofForm (P := P) g ho hA (fun p => ha.hasDerivAt t (mem_univ t) p) i x
      μ).const_add (B i x μ)
    have h4 := isOneForm_vectorField g ho hA π L (h2 t)
    have h5 : toForm (I := I) g ho hA (B + ofForm (I := I) g ho hA P (a t) - B) = a t := by
      rw [add_sub_cancel_left, toForm_ofForm]
      exact (ha.isConnectionPath.isConnection t).2
    have h6 := toForm_vectorField_eq g ho hA hB hS (h2 t)
    rw [h5, ← toForm_indicator] at h6
    have h7 : (fun p => -S.gradient (a t) p) = toForm (I := I) g ho hA ((-1 : ℝ) • fun i =>
        (A.domain i).indicator (vectorField g π L (B + ofForm (I := I) g ho hA P (a t)) i)) := by
      rw [toForm_smul, h6, neg_one_smul]
      rfl
    rw [h7, ofForm_toForm g ho hA hB (isOneForm_smul (-1) h4)] at h3
    refine (congrArg (· + _) h3.deriv).trans ?_
    show (-1 : ℝ) • (A.domain i).indicator (vectorField g π L _ i) x μ + _ = 0
    rw [indicator_of_mem hx]
    exact neg_one_smul_add _

end Flow

end FurtherProofs.InstantonKnot.Official
