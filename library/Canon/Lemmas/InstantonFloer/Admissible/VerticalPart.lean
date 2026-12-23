/-
The vertical parts of the derivatives of a smooth family of irreducible connections.
-/
import Canon.Lemmas.GaugeAnalysis.WeightedSubmodule
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Families
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Horizontal

/-!
# Vertical parts along families of connections

A tangent vector `b` at an irreducible connection `B` is the sum of the horizontal vector and of
the exact form `d_B θ` of exactly one section `θ`, the vertical part.  Along a smooth family of
irreducible connections the vertical parts of the derivatives are a one-form on the parameters with
values in the sections, smooth in the parameter and the point together, and its curvature is that
of the universal connection.

## Main definition

* `InstantonFloer.Admissible.IsVerticalPart`: the vertical part of a tangent vector.

## Main results

* `InstantonFloer.Admissible.isVerticalPart_ofSection`: the vertical part exists.
* `InstantonFloer.Admissible.IsVerticalPart.unique`: it is unique.
* `InstantonFloer.Admissible.exists_verticalForm`: the one-form of a family and its curvature.
* `InstantonFloer.Admissible.IsVerticalPart.change`: vertical parts under isomorphisms of bundles.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
  GaugeAnalysis.ConvexCharts FarTopology.Excision FarTopology.Excision.ParallelFrame
  InstantonWeb.FlatModel
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- Skew maps of commutators. -/
private theorem skewOf_lie (p q : ℍ[ℝ]) :
    skewOf ⁅p, q⁆ = skewOf p * skewOf q - skewOf q * skewOf p := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  rw [show (skewOf p * skewOf q - skewOf q * skewOf p) v =
    skewOf p (skewOf q v) - skewOf q (skewOf p v) from rfl,
    show ∀ u v, imQuaternion (u - v) = imQuaternion u - imQuaternion v from
      map_sub imQuaternionCLM]
  simp only [imQuaternion_skewOf, Ring.lie_def]
  noncomm_ring

/-- The section `θ` is the vertical part at the connection `B` of the 1-form `b`:
`d_B^* (b - d_B θ) = 0`.  At an irreducible connection there is exactly one. -/
def IsVerticalPart (g : BifoldMetric A) (P : BifoldBundle A) (B b : FrameOneForm A)
    (θ : FrameZeroForm A) : Prop :=
  P.IsZeroForm θ ∧ ∀ i, ∀ x ∈ A.domain i, covAdjoint g B (b - covDeriv B θ) i x = 0

/-- A one-form less the exact form of its vertical part is horizontal. -/
theorem IsVerticalPart.isHorizontalPart {g : BifoldMetric A} {P : BifoldBundle A}
    {B b : FrameOneForm A} {θ : FrameZeroForm A} (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (h : IsVerticalPart g P B b θ) :
    IsHorizontalPart g P B b (b - fun i => (A.domain i).indicator (covDeriv B θ i)) := by
  have hbh := isOneForm_sub (isConnection_add hB hb)
    (isConnection_add hB (isOneForm_covDeriv hB h.1))
  rw [add_sub_add_left_eq_sub] at hbh
  have he {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
      (b - fun i => (A.domain i).indicator (covDeriv B θ i)) i x = (b - covDeriv B θ) i x :=
    congrArg (b i x - ·) (indicator_of_mem hx _)
  refine ⟨hbh, θ, h.1, fun i x hx => ⟨fun μ => congrFun (he hx) μ, ?_⟩⟩
  rw [← h.2 i x hx]
  exact covAdjoint_congr g B (Filter.mem_of_superset ((A.isOpen_domain i).mem_nhds hx)
    fun y hy => he hy)

section Families

variable {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [LindelofSpace M']
  {A' : BifoldAtlas n I' M' (∅ : Set M')} (g : BifoldMetric A') (ho : A'.IsOriented)
  (hA : ∀ i, Convex ℝ (A'.domain i)) {P : BifoldBundle A'} {B : FrameOneForm A'}
  (hB : P.IsConnection B) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q}

/-- **A smooth family of one-forms is a smooth family of functions.** -/
theorem isSmoothFamily_toForm (hU : IsOpen U) {b : Q → FrameOneForm A'}
    (hb : ∀ q ∈ U, P.IsOneForm (b q))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun z : Q × Coord n => b z.1 i z.2 μ) (U ×ˢ A'.domain i)) :
    (quaternionBundle (I := I') g ho hA hB).forms.IsSmoothFamily U
      fun q => toForm (I := I') g ho hA (b q) := by
  rintro k ⟨q, x⟩ ⟨hq, hx⟩
  have hx' := (inv_spec hx).1
  have hsx := (wholeSection (I := I') (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have hd : U ×ˢ A'.domain k.1 ∈ 𝓝 (q, inv A' k.1 x) :=
    prod_mem_nhds (hU.mem_nhds hq) ((A'.isOpen_domain k.1).mem_nhds hx')
  have h : ContDiffAt ℝ ∞ (fun z : Q × Coord n => WithLp.toLp 2 fun i =>
      spinCLM (∑ μ, column g k.1 i z.2 μ • b z.1 k.1 z.2 μ)) (q, inv A' k.1 x) :=
    (PiLp.contDiff_toLp (n := ∞)).contDiffAt.comp _ (contDiffAt_pi.2 fun i =>
      spinCLM.contDiff.contDiffAt.comp _ (ContDiffAt.sum fun μ _ => ((contDiffAt_euclidean.1
        (((contDiffOn_column g k.1 i).contDiffAt
          ((A'.isOpen_domain k.1).mem_nhds hx')).comp (q, inv A' k.1 x) contDiffAt_snd) μ).smul
            ((hs k.1 μ).contDiffAt hd))))
  have hc : ContMDiffAt (𝓘(ℝ, Q).prod I') 𝓘(ℝ, Q × Coord n) ∞
      (fun z : Q × M' => (z.1, inv A' k.1 z.2)) (q, x) :=
    contMDiffAt_fst.prodMk_space (hsx.comp (q, x) contMDiffAt_snd)
  refine ((h.contMDiffAt.comp (q, x) hc).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [prod_mem_nhds (hU.mem_nhds hq)
    ((wholeSection (I := I') (hA k.1)).isOpen_baseSet.mem_nhds hx)] with y hy
  exact PiLp.ext fun i => read_toForm g ho hA hB (hb _ hy.1) hy.2 i

end Families

section Connection

variable [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' b : FrameOneForm A} {θ θ' : FrameZeroForm A} (hB : P.IsConnection B)
  (hB' : P.IsConnection B')
  (hirr : (quaternionBundle (I := I) g ho hA hB).IsIrreducible (toForm (I := I) g ho hA (B' - B)))
include hB' hirr

/-- **The vertical part** as a function. -/
theorem toSection_of_isVerticalPart (hb : P.IsOneForm b) (h : IsVerticalPart g P B' b θ) :
    toSection (I := I) g ho hA θ = (quaternionBundle (I := I) g ho hA hB).gaugePart
      (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA b) := by
  set F := quaternionBundle (I := I) g ho hA hB
  set a := toForm (I := I) g ho hA (B' - B)
  set f := toSection (I := I) g ho hA θ
  have ha : F.forms.IsSmooth a := isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)
  have hf : F.IsSmooth f := isSmooth_toSection g ho hA hB h.1
  obtain ⟨hbh, _, _, h3⟩ := h.isHorizontalPart hB' hb
  have hs := isSmooth_toForm g ho hA hB hbh
  have h1 : toForm (I := I) g ho hA b = toForm (I := I) g ho hA
      (b - fun i => (A.domain i).indicator (covDeriv B' θ i)) + F.covForm a f := by
    rw [covForm_toSection g ho hA hB hB' h.1, toForm_sub, toForm_indicator, sub_add_cancel]
  have h2 (p : M) : F.covDivergence a (toForm (I := I) g ho hA
      (b - fun i => (A.domain i).indicator (covDeriv B' θ i))) p = 0 := by
    refine (divergence_toForm_add g ho hA hB hB' hbh p).trans (neg_eq_zero.2
      ((congrArg spinCLM (h3 _ _ (inv_spec (mem_baseChart (I := I) g ho hA p)).1).2).trans
        (map_zero spinCLM)))
  refine QuaternionBundle.eq_green ha hirr hf (re_toSection g ho hA θ) fun p => ?_
  rw [h1, QuaternionBundle.covDivergence_add (hs.isDiffAt p)
    ((QuaternionBundle.isSmooth_covForm ha hf).isDiffAt p), h2, zero_add]

/-- **The vertical part exists.** -/
theorem isVerticalPart_ofSection (hb : P.IsOneForm b) : IsVerticalPart g P B' b
    (ofSection (I := I) g ho hA P ((quaternionBundle (I := I) g ho hA hB).gaugePart
      (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA b))) := by
  obtain ⟨-, θ, hθ, h⟩ := isHorizontalPart_ofForm (I := I) g ho hA hB hB' hirr hb
  have h1 : IsVerticalPart g P B' b θ := ⟨hθ, fun i x hx => by
    rw [← (h i x hx).2]
    exact covAdjoint_congr g B' (Filter.mem_of_superset ((A.isOpen_domain i).mem_nhds hx)
      fun y hy => funext fun μ => ((h i y hy).1 μ).symm)⟩
  rwa [← toSection_of_isVerticalPart g ho hA hB hB' hirr hb h1, ofSection_toSection g ho hA hθ]

omit hB' hirr in
include ho hA in
/-- **The vertical part** at an irreducible connection **is unique**. -/
theorem IsVerticalPart.unique (hB : P.IsIrreducible B) (hb : P.IsOneForm b)
    (h : IsVerticalPart g P B b θ) (h' : IsVerticalPart g P B b θ') : θ = θ' := by
  have hi := (isIrreducible_toForm_iff (I := I) g ho hA hB.1 hB.1).2 hB
  rw [← ofSection_toSection (I := I) g ho hA h.1, ← ofSection_toSection (I := I) g ho hA h'.1,
    toSection_of_isVerticalPart g ho hA hB.1 hB.1 hi hb h,
    toSection_of_isVerticalPart g ho hA hB.1 hB.1 hi hb h']

end Connection

section Family

variable [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] (g : BifoldMetric A)
  {P : BifoldBundle A} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {U : Set Q} {B : Q → FrameOneForm A}

/-- **The vertical parts of a smooth family of irreducible connections** are a smooth one-form on
the parameters with values in the sections.  Its curvature is the vertical curvature of the
horizontal parts. -/
theorem exists_verticalForm (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (hU : IsOpen U)
    (hB : ∀ q ∈ U, P.IsIrreducible (B q))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => B z.1 i z.2 μ) (U ×ˢ A.domain i)) :
    ∃ Θ : Q → A.Index → Coord 3 → Q →L[ℝ] End3,
      (∀ i, ContDiffOn ℝ ∞ (fun z : Q × Coord 3 => Θ z.1 i z.2) (U ×ˢ A.domain i)) ∧
      (∀ q ∈ U, ∀ v, P.IsOneForm (fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) ∧
        IsVerticalPart g P (B q) (fun i x μ => fderiv ℝ (fun s => B s i x μ) q v)
          fun i x => Θ q i x v) ∧
      ∀ q ∈ U, ∀ v w, ∀ b c : FrameOneForm A,
        IsHorizontalPart g P (B q) (fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) b →
        IsHorizontalPart g P (B q) (fun i x μ => fderiv ℝ (fun s => B s i x μ) q w) c →
          IsVerticalCurvature g P (B q) b c fun i x =>
            fderiv ℝ (fun s => Θ s i x w) q v - fderiv ℝ (fun s => Θ s i x v) q w +
              (Θ q i x v * Θ q i x w - Θ q i x w * Θ q i x v) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨fun _ _ _ => 0, fun i => by simp, fun q hq => hq.elim, fun q hq => hq.elim⟩
  have hB₀ := (hB q₀ hq₀).1
  set F := quaternionBundle (I := I) g ho hA hB₀
  set a : Q → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun q => toForm (I := I) g ho hA (B q - B q₀)
  have ha : F.forms.IsSmoothFamily U a := isSmoothFamily_toForm g ho hA hB₀ hU
    (fun q hq => isOneForm_sub (hB q hq).1 hB₀) fun i μ => (hs i μ).sub
      ((hB₀.1 i μ).comp contDiffOn_snd fun z hz => hz.2)
  have ha0 : ∀ q ∈ U, ∀ x i, (a q x i).re = 0 := fun q hq =>
    (isConnection_toForm g ho hA hB₀ (isOneForm_sub (hB q hq).1 hB₀)).2
  have hirr : ∀ q ∈ U, F.IsIrreducible (a q) := fun q hq =>
    (isIrreducible_toForm_iff g ho hA hB₀ (hB q hq).1).2 (hB q hq)
  -- the derivatives of the family
  have hder : ∀ q ∈ U, ∀ v, (fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) =
      ofForm (I := I) g ho hA P fun y => fderiv ℝ (fun s => a s y) q v := by
    intro q hq v
    funext i x μ
    by_cases hx : x ∈ A.domain i
    · rw [← fderiv_ofForm g ho hA hB₀ hU ha hq v hx μ]
      have h : (fun s => ofForm (I := I) g ho hA P (a s) i x μ) =ᶠ[𝓝 q]
          fun s => B s i x μ - B q₀ i x μ := by
        filter_upwards [hU.mem_nhds hq] with s hs
        exact congrFun (congrFun (congrFun (ofForm_toForm g ho hA hB₀
          (isOneForm_sub (hB s hs).1 hB₀)) i) x) μ
      rw [h.fderiv_eq, fderiv_sub_const]
    · have h : (fun s => B s i x μ) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hq] with s hs
        exact congrFun ((hB s hs).1.2.1 i x hx) μ
      rw [h.fderiv_eq, ofForm, if_neg hx]
      simp
  have hone : ∀ q ∈ U, ∀ v, P.IsOneForm fun i x μ => fderiv ℝ (fun s => B s i x μ) q v :=
    fun q hq v => by
      rw [hder q hq v]
      exact isOneForm_ofForm g ho hA hB₀
        (QuaternionBundle.isConnection_fderiv hU ha ha0 hq v).1
  have hform : ∀ q ∈ U, ∀ v, toForm (I := I) g ho hA
      (fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) = fun y => fderiv ℝ (fun s => a s y) q v :=
    fun q hq v => by
      rw [hder q hq v]
      exact toForm_ofForm g ho hA P (QuaternionBundle.isConnection_fderiv hU ha ha0 hq v).2
  let L : (i : A.Index) → Coord 3 → ℍ[ℝ] →L[ℝ] End3 := fun i x =>
    skewOf.comp
      (chartTurn (I := I) g ho hA P i (A.chart i x)).toContinuousLinearEquiv.toContinuousLinearMap
  let Θ : Q → A.Index → Coord 3 → Q →L[ℝ] End3 := fun q i x =>
    if x ∈ A.domain i then (L i x).comp (F.gaugeForm a q (A.chart i x)) else 0
  have hΘ : ∀ q v, (fun i x => Θ q i x v) =
      ofSection (I := I) g ho hA P fun p => F.gaugeForm a q p v := by
    intro q v
    funext i x
    simp only [Θ, ofSection]
    split_ifs <;> rfl
  have hsm := QuaternionBundle.isSmoothFamily_gaugeForm hU ha ha0 hirr
  refine ⟨Θ, fun i => contDiffOn_clm_apply.2 fun v => ?_, fun q hq v => ⟨hone q hq v, ?_⟩,
    fun q hq v w b c hb hc => ?_⟩
  · refine (contDiffOn_ofSection_family (I := I) g ho hA hB₀ hU (hsm v) i).congr fun z _ => ?_
    exact congrFun (congrFun (hΘ z.1 v) i) z.2
  · have h : (fun p => F.gaugeForm a q p v) = F.gaugePart (a q)
        (toForm (I := I) g ho hA fun i x μ => fderiv ℝ (fun s => B s i x μ) q v) := by
      rw [hform q hq v]
      exact funext fun p => QuaternionBundle.gaugeForm_apply hU ha ha0 hirr hq p v
    rw [hΘ, h]
    exact isVerticalPart_ofSection g ho hA hB₀ (hB q hq).1 (hirr q hq) (hone q hq v)
  · have hb' := toForm_of_isHorizontalPart g ho hA hB₀ (hB q hq).1 (hirr q hq) hb
    have hc' := toForm_of_isHorizontalPart g ho hA hB₀ (hB q hq).1 (hirr q hq) hc
    have h := isVerticalCurvature_ofSection g ho hA hB₀ (hB q hq).1 (hirr q hq) hb.1 hc.1
    rw [hb', hc', hform q hq v, hform q hq w,
      ← QuaternionBundle.localCurvature_gaugeForm hU ha ha0 hirr hq v w] at h
    refine (congrArg (IsVerticalCurvature g P (B q) b c) (funext fun i => funext fun x => ?_)).mp h
    have hd (w : Q) (p : M) : DifferentiableAt ℝ (fun s => F.gaugeForm a s p w) q :=
      (((hsm w).contDiffOn p).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    by_cases hx : x ∈ A.domain i
    · have hL : ∀ s v, Θ s i x v = L i x (F.gaugeForm a s (A.chart i x) v) := fun s v =>
        congrArg (fun T : Q →L[ℝ] End3 => T v) (if_pos hx)
      have hf (v w : Q) : fderiv ℝ (fun s => Θ s i x w) q v =
          L i x (fderiv ℝ (fun s => F.gaugeForm a s (A.chart i x) w) q v) := by
        simp only [hL]
        exact congrArg (fun T : Q →L[ℝ] End3 => T v)
          ((L i x).hasFDerivAt.comp q (hd w (A.chart i x)).hasFDerivAt).fderiv
      have hlie (r s : ℍ[ℝ]) : L i x ⁅r, s⁆ = L i x r * L i x s - L i x s * L i x r :=
        (congrArg skewOf ((map_sub _ _ _).trans (congrArg₂ (· - ·) (quaternionTurn_mul _ _ _)
          (quaternionTurn_mul _ _ _)))).trans (skewOf_lie _ _)
      rw [ofSection, if_pos hx, hf, hf, hL, hL, ← hlie, ← map_sub, ← map_add,
        ← QuaternionBundle.localCurvature_eq hU hsm hq]
      rfl
    · have h0 : ∀ s v, Θ s i x v = 0 := fun s v =>
        congrArg (fun T : Q →L[ℝ] End3 => T v) (if_neg hx)
      rw [ofSection, if_neg hx]
      simp [h0]

end Family

section Change

variable {g : BifoldMetric A} {P P' : BifoldBundle A} {τ σ θ : FrameZeroForm A}
  {B B' b b' : FrameOneForm A}

/-- **The vertical part under an isomorphism of bundles** that carries `B` to `B'`, for tangent
vectors which correspond up to an exact form. -/
theorem IsVerticalPart.change (hτ : P.IsBundleIso P' τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hb : P.IsOneForm b) (hσ : P'.IsZeroForm σ)
    (hb' : ∀ i, ∀ x ∈ A.domain i, ∀ μ, b' i x μ = conjForm τ b i x μ - covDeriv B' σ i x μ)
    (h : IsVerticalPart g P B b θ) :
    IsVerticalPart g P' B' b' (conjSection τ θ - σ) := by
  have hθ := isZeroForm_conjSection hτ h.1
  have e : conjSection τ θ - σ = conjSection τ θ + (-1 : ℝ) • σ := by
    funext i x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  refine ⟨e ▸ isZeroForm_add_smul hθ hσ (-1), fun i x hx => ?_⟩
  · obtain ⟨hbh, _, _, h1⟩ := h.isHorizontalPart hB hb
    have hx' := (A.isOpen_domain i).mem_nhds hx
    have h2 := covAdjoint_conj g hτ hc hbh hx
    rw [(h1 i x hx).2, mul_zero, zero_mul] at h2
    rw [← h2]
    refine covAdjoint_congr g B' (Filter.mem_of_superset hx' fun y hy => funext fun μ => ?_)
    have hy' := (A.isOpen_domain i).mem_nhds hy
    have h3 := covDeriv_conj hτ hc h.1 hy μ
    have h4 : covDeriv B' (conjSection τ θ - σ) i y μ =
        covDeriv B' (conjSection τ θ) i y μ - covDeriv B' σ i y μ := by
      have e : pderiv μ (conjSection τ θ i - σ i) y =
          pderiv μ (conjSection τ θ i) y - pderiv μ (σ i) y :=
        congrArg (fun T : Coord 3 →L[ℝ] End3 => T (EuclideanSpace.single μ 1))
          (fderiv_sub (((hθ.1 i).contDiffAt hy').differentiableAt (by simp))
            (((hσ.1 i).contDiffAt hy').differentiableAt (by simp)))
      simp only [covDeriv, e, Pi.sub_apply, mul_sub, sub_mul]
      abel
    have h5 : (b - fun i => (A.domain i).indicator (covDeriv B θ i)) i y μ =
        b i y μ - covDeriv B θ i y μ :=
      congrArg (b i y μ - ·) (congrFun (indicator_of_mem hy _) μ)
    show b' i y μ - covDeriv B' (conjSection τ θ - σ) i y μ = conjForm τ _ i y μ
    rw [hb' i y hy, h4, h3, conjForm, conjForm, h5, mul_sub, sub_mul]
    abel

end Change

end InstantonFloer.Admissible
