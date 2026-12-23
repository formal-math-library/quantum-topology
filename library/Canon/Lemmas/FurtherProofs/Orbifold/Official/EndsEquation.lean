/-
The equation of anti-self-duality over bifolds with cylindrical ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SelfDual
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates

/-!
# Anti-self-duality over a bifold with ends

A connection over a bifold with cylindrical ends is anti-self-dual at a point if and only if it is
over the orbifold.  On the ends the self-dual part of its curvature is the left side of the equation
of gradient lines.

## Main definition

* `FurtherProofs.Orbifold.Official.flowForm`: the left side of the equation of gradient lines.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.isOneForm_flowForm`: it is a one-form.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.selfDualCurvature_read_eq_zero_iff`
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.read_map`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.selfDualCurvature_read_map`: connections and
  the equation on the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open FarTopology.Excision.EndOperators (pderiv_succ pderiv_zero)
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

section Congr

variable {n : ℕ} {A : BifoldAtlas n I W R} [LindelofSpace W] [T2Space W] (g : BifoldMetric A)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- The function of a one-form only depends on its components on the domains of the charts. -/
theorem toForm_congr {b b' : FrameOneForm A} (h : ∀ i, EqOn (b i) (b' i) (A.domain i)) :
    toForm g hA b = toForm g hA b' := by
  rw [← toForm_indicator, ← toForm_indicator g hA b']
  exact congrArg _ (funext fun i => indicator_congr (h i))

/-- The function of a two-form only depends on its components on the domains of the charts. -/
theorem toTwoForm_congr {β β' : FrameTwoForm A}
    (h : ∀ i, EqOn (β i) (β' i) (A.domain i)) : toTwoForm g hA β = toTwoForm g hA β' := by
  funext j k p
  have h1 := h _ (ConvexCharts.inv_spec (InstantonKnot.Official.mem_baseChart
    (I := 𝓘(ℝ, Coord n)) (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1)
      (OrbifoldSpace.lift p))).1
  unfold toTwoForm InstantonKnot.Official.toTwoForm
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    congrArg (HSMul.hSMul _) (congrArg (fun x : Fin n → Fin n → End3 => spinValue (x μ ν)) h1)

end Congr

/-- The derivative of a path of one-forms is a one-form. -/
private theorem isOneForm_of_hasDerivAt {n : ℕ} {A : BifoldAtlas n I W R} {P : BifoldBundle A}
    {b : ℝ → FrameOneForm A} {c : FrameOneForm A} {t : ℝ} (hb : ∀ᶠ s in 𝓝 t, P.IsOneForm (b s))
    (hc : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun s => b s i x μ) (c i x μ) t)
    (h0 : ∀ i, ∀ x ∉ A.domain i, c i x = 0)
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun x => c i x μ) (A.domain i)) : P.IsOneForm c := by
  refine ⟨hs, h0, fun i x μ => ?_, fun i j V ψ hV r hr hf μ => ?_⟩
  · by_cases hx : x ∈ A.domain i
    · exact ((hc i x hx μ).star.congr_of_eventuallyEq (hb.mono fun s hs =>
        (hs.2.2.1 i x μ).symm)).unique (hc i x hx μ).neg
    · rw [h0 i x hx]
      exact FlatModel.star_zero_end.trans neg_zero.symm
  · have d1 := (HasDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
      (hc j _ (hV.2.2.1 hr) ν).const_smul (jacobian ψ r ν μ)).mul_const (P.transition i j r (ψ r))
    exact (d1.congr_of_eventuallyEq (hb.mono fun s hs =>
      (hs.2.2.2 i j V ψ hV r hr hf μ).symm)).unique
        ((hc i r (hV.2.1 hr) μ).const_mul (P.transition i j r (ψ r)))

/-- The left side of the equation of gradient lines, without a perturbation, at the time `t` for a
connection over a piece. -/
def flowForm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} (k : A'.Index → A.Index)
    (g : BifoldMetric A') (B : FrameOneForm A) (t : ℝ) : FrameOneForm A' := fun i x μ =>
  curvature B (k i) (timeCons t x) 0 μ.succ + starTwo g (curvature (slicePart k B t)) i x μ

section Piece

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {K : Set M}
  {A' : BifoldAtlas 3 J M K} {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'} {t : ℝ}
  (h : IsPiece g g' T c k) (ht : t ∈ T) {B : FrameOneForm A} (hB : P.IsConnection B)
include h ht hB

/-- The derivative of the slices in time. -/
private theorem hasDerivAt_slicePart {i : A'.Index} {x : Coord 3} (hx : x ∈ A'.domain i)
    (μ : Fin 3) : HasDerivAt (fun s => slicePart k B s i x μ)
      (pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x)) t := by
  have h1 : DifferentiableAt ℝ (fun z => B (k i) z μ.succ) (timeCons t x) :=
    ((hB.1 (k i) μ.succ).contDiffAt ((A.isOpen_domain _).mem_nhds (h.timeCons_mem ht hx)))
      |>.differentiableAt (by simp)
  rw [pderiv_zero h1]
  refine DifferentiableAt.hasDerivAt ?_
  exact DifferentiableAt.comp t (f := fun s => timeCons s x) h1
    (timeEquiv.differentiableAt.comp t (differentiableAt_id.prodMk (differentiableAt_const x)))

variable [LindelofSpace M] [T2Space M] (hA' : ∀ i, Convex ℝ (A'.domain i))

omit [LindelofSpace M] [T2Space M] in
/-- The derivative in time, a covariant derivative and the curvature. -/
private theorem flowForm_eq {i : A'.Index} {x : Coord 3} (hx : x ∈ A'.domain i) :
    flowForm k g' B t i x = (fun μ => pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x)) -
      covDeriv (slicePart k B t) (timePart k B t) i x +
        starTwo g' (curvature (slicePart k B t)) i x := by
  refine funext fun μ => congrArg (· + _) ?_
  have h1 : DifferentiableAt ℝ (fun z => B (k i) z 0) (timeCons t x) :=
    ((hB.1 (k i) 0).contDiffAt ((A.isOpen_domain _).mem_nhds (h.timeCons_mem ht hx)))
      |>.differentiableAt (by simp)
  show _ = pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x) -
    (pderiv μ (fun y => B (k i) (timeCons t y) 0) x +
      (B (k i) (timeCons t x) μ.succ * B (k i) (timeCons t x) 0 -
        B (k i) (timeCons t x) 0 * B (k i) (timeCons t x) μ.succ))
  rw [← pderiv_succ h1 μ, curvature]
  abel

/-- The function of the left side of the equation. -/
private theorem toForm_flowForm (y : Bifold A') (a : Fin 3) :
    toForm g' hA' (flowForm k g' B t) y a =
      toForm g' hA' (fun i x μ => pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x)) y a -
          toForm g' hA' (covDeriv (slicePart k B t) (timePart k B t)) y a +
        toTwoForm g' hA' (curvature (slicePart k B t)) (a + 1) (a + 2) y := by
  have h1 : toForm g' hA' (flowForm k g' B t) =
      toForm g' hA' (fun i x μ => pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x)) -
          toForm g' hA' (covDeriv (slicePart k B t) (timePart k B t)) +
        toForm g' hA' (starTwo g' (curvature (slicePart k B t))) := by
    rw [← toForm_sub, ← toForm_add]
    exact toForm_congr g' hA' fun i x hx => flowForm_eq h ht hB hx
  refine (congrArg (fun f : Bifold A' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => f y a) h1).trans
    (congrArg (_ + ·) (toForm_starTwo g' hA' (fun i x μ ν => ?_) a y))
  rw [curvature, curvature]
  abel

include hA' in
/-- **The left side of the equation is a one-form** on the slice. -/
theorem IsPiece.isOneForm_flowForm (hPQ : IsPullBack P Q T k) (ho' : A'.IsOriented) :
    Q.IsOneForm fun i => (A'.domain i).indicator (flowForm k g' B t i) := by
  obtain ⟨hφ, hα⟩ := h.isConnection_slicePart hPQ ht hB
  have h1 : Q.IsOneForm fun i => (A'.domain i).indicator fun x μ =>
      pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x) := by
    refine isOneForm_of_hasDerivAt (b := fun s => slicePart k B s - slicePart k B t) (t := t)
      ?_ (fun i x hx μ => ?_) (fun i x hx => indicator_of_notMem hx _) fun i μ => ?_
    · filter_upwards [h.isOpen.mem_nhds ht] with s hs
      exact isOneForm_sub (h.isConnection_slicePart hPQ hs hB).2 hα
    · simp only [indicator_of_mem hx]
      exact (hasDerivAt_slicePart h ht hB hx μ).sub_const _
    · refine ContDiffOn.congr (f := fun x => pderiv 0 (fun z => B (k i) z μ.succ) (timeCons t x))
        ?_ fun x hx => congrFun (indicator_of_mem hx _) μ
      exact (((hB.1 (k i) μ.succ).fderiv_of_isOpen (A.isOpen_domain _) le_rfl).clm_apply
        contDiffOn_const).comp (timeEquiv.contDiff.comp (contDiff_const.prodMk
          contDiff_id)).contDiffOn fun _ hx => h.timeCons_mem ht hx
  convert isOneForm_add (isOneForm_add h1 (isOneForm_smul (-1) (isOneForm_covDeriv hα hφ)))
    (isOneForm_starTwo g' ho' (isTwoForm_curvature g' ho' hA' hα)) using 1
  have h2 (x : End3) : (-1 : ℝ) • x = -x := neg_one_smul ℝ x
  funext i x μ
  by_cases hx : x ∈ A'.domain i
  · have h3 := congrFun (flowForm_eq h ht hB hx (g' := g')) μ
    simp only [indicator_of_mem hx, h3, starTwo, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h2,
      ← sub_eq_add_neg]
  · simp [indicator_of_notMem hx, h2]

omit ht in
/-- **The self-dual curvature on a piece** is the left side of the equation of gradient lines. -/
private theorem selfDualCurvature_cylinder (hPQ : IsPullBack P Q T k) (ho' : A'.IsOriented)
    {B' : FrameOneForm A'} (hB' : Q.IsConnection B') {τ : ℝ} (ht : t + τ ∈ T) {y : Bifold A'}
    {G : ℝ × Bifold A' → FormSpace}
    (hG : (quaternionBundle g' ho' hA' hB').cylinder.forms.IsDiffAt G (t, y))
    (hG' : ∀ᶠ s in 𝓝 t, ∀ y, G (s, y) = consForm 3 ℍ[ℝ] (WithLp.toLp 2
      (toSection (timePart k B (s + τ)) y, toForm g' hA' (slicePart k B (s + τ) - B') y)))
    (a : Fin 3) : (quaternionBundle g' ho' hA' hB').cylinder.selfDualCurvature G a (t, y) =
      toForm g' hA' (flowForm k g' B (t + τ)) y a := by
  obtain ⟨hφ, hα⟩ := h.isConnection_slicePart hPQ ht hB
  have h0 := hG'.self_of_nhds
  have h1 : HasDerivAt (fun s => G (s, y) a.succ) (toForm g' hA'
      (fun i x μ => pderiv 0 (fun z => B (k i) z μ.succ) (timeCons (t + τ) x)) y a) t := by
    have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) a).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_toForm g' hA' (b := fun s => slicePart k B (s + τ) - B') (t := t)
        (fun i x hx μ => ((hasDerivAt_slicePart h ht hB hx μ).comp_add_const t τ).sub_const _) y)
    exact h2.congr_of_eventuallyEq (hG'.mono fun s hs =>
      congrArg (fun v : FormSpace => v a.succ) (hs y))
  have h2 : (fun y => G (t, y) 0) = toSection (timePart k B (t + τ)) :=
    funext fun y => congrArg (fun v : FormSpace => v 0) (h0 y)
  have h3 : (fun y => WithLp.toLp 2 fun j : Fin 3 => G (t, y) j.succ) =
      toForm g' hA' (slicePart k B (t + τ) - B') := funext fun y => PiLp.ext fun j =>
    congrArg (fun v : FormSpace => v j.succ) (h0 y)
  have h4 := congrFun (covForm_toSection g' ho' hA' hB' hα hφ) y
  rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual,
    QuaternionBundle.curvature_cylinder_zero hG a, h1.deriv, h2,
    QuaternionBundle.curvature_cylinder_succ hG (a + 1) (a + 2), h3,
    curvature_toForm g' ho' hA' hB' hα, toForm_flowForm h ht hB hA', ← h4, h0]
  refine congrArg (· + _) ?_
  change _ - _ + ⁅toSection _ y, toForm g' hA' _ y a⁆ =
    _ - (_ + ⁅toForm g' hA' _ y a, toSection _ y⁆)
  rw [Ring.lie_def, Ring.lie_def]
  abel

end Piece

namespace BifoldEnds.Model

variable [LindelofSpace W] [T2Space W] {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ) {B : FrameOneForm A} (hB : P.IsConnection B)
include hB

/-- **Anti-self-dual connections** over the bifold and over the orbifold. -/
theorem selfDualCurvature_read_eq_zero_iff {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    (∀ a, m.bundle.selfDualCurvature (m.read (B - m.form)) a (A.chart i z : Bifold A) = 0) ↔
      ∀ μ ν, selfDual g (curvature B) i z μ ν = 0 := by
  have h (p : Bifold A) : (∀ a, m.bundle.selfDualCurvature (m.read (B - m.form)) a p = 0) ↔
      ∀ a, PropertyP.selfDual (fun j k => toTwoForm g hA
        (fun i => (A.domain i).indicator (curvature B i)) j k p) a = 0 := by
    have hR (x : Bifold A) := m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)
    have h1 (a : Fin 3) := m.isBundleMap.selfDualCurvature_eq (fun x _ => hR x) (mem_univ p)
      ((isSmooth_toForm g ho hA m.isConnection (isOneForm_sub hB m.isConnection)).isDiffAt p) a
    simp only [Pi.zero_apply, add_zero] at h1
    have h2 (a : Fin 3) : PropertyP.selfDual (fun j k => toTwoForm g hA
        (fun i => (A.domain i).indicator (curvature B i)) j k p) a =
          (quaternionBundle g ho hA m.isConnection).selfDualCurvature (toForm g hA (B - m.form)) a
            p := by
      rw [toTwoForm_congr g hA (β' := curvature B) fun i x hx => indicator_of_mem hx _]
      exact congrArg (PropertyP.selfDual · a) (funext₂ fun j k =>
        (curvature_toForm g ho hA m.isConnection hB j k p).symm)
    simp only [h2]
    refine ⟨fun h => congrFun (PropertyP.eq_zero_of_sum_selfDualTurn (hR p) fun a => ?_),
      fun h a => (h1 a).trans ?_⟩
    · exact (LinearIsometryEquiv.map_eq_zero_iff _).1 ((h1 a).symm.trans (h a))
    · simp [h]
  refine (h _).trans ((selfDual_eq_zero_iff g ho hA (isTwoForm_curvature g ho hA hB) hz).symm.trans
    (forall₂_congr fun μ ν => ?_))
  simp only [selfDual, indicator_of_mem hz]

/-- **Connections on the ends** of the orbifold. -/
theorem read_map (e : κ) {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) :
    m.read (B - m.form) ((m.ends.endAt e).map p) = consForm 3 ℍ[ℝ] (WithLp.toLp 2
      (toSection (timePart (D.index e) B (D.time δ e p.1)) p.2,
        toForm (N e).metric (N e).convex_domain
          (slicePart (D.index e) B (D.time δ e p.1) - (N e).form) p.2)) := by
  obtain ⟨h1, h2⟩ := m.isConstantAfter e (D.time δ e p.1) (by rw [D.sign_mul_time]; linarith)
  have h3 : timePart (D.index e) (B - m.form) (D.time δ e p.1) =
      timePart (D.index e) B (D.time δ e p.1) := by
    rw [← sub_zero (timePart (D.index e) B _), ← h1]
    rfl
  have h4 : slicePart (D.index e) (B - m.form) (D.time δ e p.1) =
      slicePart (D.index e) B (D.time δ e p.1) - (N e).form := by
    rw [← h2]
    rfl
  have h5 := m.formMap_toForm e p (isOneForm_sub hB m.isConnection) hp
  rwa [h3, h4] at h5

/-- **The equation on the ends** is that of gradient lines. -/
theorem selfDualCurvature_read_map (hδ : 0 ≤ δ) (e : κ) {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1)
    (a : Fin 3) : m.bundle.selfDualCurvature (m.read (B - m.form)) a ((m.ends.endAt e).map p) =
      toForm (N e).metric (N e).convex_domain
        (flowForm (D.index e) (N e).metric B (D.time δ e p.1)) p.2 a := by
  have hj := ((m.ends.endAt e).mem_source_map p).2 hp
  have hd : m.bundle.forms.IsDiffAt (m.read (B - m.form)) ((m.ends.endAt e).map p) :=
    m.isBundleMap.isFibreMap_forms.isDiffAt (mem_univ _)
      ((isSmooth_toForm g ho hA m.isConnection (isOneForm_sub hB m.isConnection)).isDiffAt _)
  have hid := (m.ends.endAt e).isIdentification
  refine (QuaternionBundle.selfDualCurvature_comp hid hj hd a).symm.trans
    (selfDualCurvature_cylinder (D.isPiece e) hB (N e).convex_domain (D.isPullBack e)
      (N e).isOriented (N e).isConnection (τ := ε e * (ρ e + δ)) ?_
        ((hid.forms.isDiffAt_comp_iff hj).2 hd) ?_ a)
  · have h1 := D.sign_mul_time δ e p.1
    show ρ e < ε e * D.time δ e p.1
    linarith
  · filter_upwards [(isOpen_lt continuous_const (continuous_const_mul (ε e))).mem_nhds hp]
      with t h y
    exact m.read_map hB e h

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official
