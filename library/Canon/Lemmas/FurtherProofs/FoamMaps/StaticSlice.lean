/-
Slices of bundles which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticTube

/-!
# Slices of static bundles

A bifold bundle on the product of an interval of times with a bifold of dimension three, whose
changes of frames do not depend on the time, is the pull-back of a bundle.

## Main definition

* `FurtherProofs.FoamMaps.Composite.IsStatic`: bundles which are products on the tube of a
  composite.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.exists_isPullBack`: the slice.
* `FurtherProofs.FoamMaps.Composite.exists_isStatic`: bundles over composites.
-/

open scoped Manifold ContDiff Topology
open Set Function InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.Official (IsPiece IsPullBack timeEquiv exists_isFrameChange)

noncomputable section

/-- **Slices of static bundles.** -/
theorem FurtherProofs.Orbifold.Official.IsPiece.exists_isPullBack {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
    {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A}
    {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W} {k : A'.Index → A.Index}
    (h : IsPiece g g' T c k) {P : BifoldBundle A} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hP : ∀ i j x y, A'.IsRegularPoint i x → A'.IsRegularPoint j y → A'.chart i x = A'.chart j y →
      ∀ t ∈ T, P.transition (k i) (k j) (timeCons t x) (timeCons t y) =
        P.transition (k i) (k j) (timeCons t₀ x) (timeCons t₀ y)) :
    ∃ Q, IsPullBack P Q T k := by
  have hr {i : A'.Index} {x : Coord 3} (hx : A'.IsRegularPoint i x) :
      A.IsRegularPoint (k i) (timeCons t₀ x) := ⟨h.timeCons_mem ht₀ hx.1, h.isFree_iff.2 hx.2⟩
  have hc {i j : A'.Index} {x y : Coord 3} (hx : A'.IsRegularPoint i x)
      (hy : A'.IsRegularPoint j y) (e : A'.chart i x = A'.chart j y) :
      A.chart (k i) (timeCons t₀ x) = A.chart (k j) (timeCons t₀ y) := by
    rw [h.chart_timeCons i ht₀ hx.1, h.chart_timeCons j ht₀ hy.1, e]
  have h1 : Continuous (spacePart : Coord 4 → Coord 3) :=
    continuous_snd.comp timeEquiv.symm.continuous
  exact ⟨{
    transition i j x y := P.transition (k i) (k j) (timeCons t₀ x) (timeCons t₀ y)
    isRotation := fun i j x y hx hy e => P.isRotation _ _ _ _ (hr hx) (hr hy) (hc hx hy e)
    transition_self := fun i x hx => P.transition_self _ _ (hr hx)
    transition_comp := fun i j l x y z hx hy hz e e' => P.transition_comp _ _ _ _ _ _ (hr hx)
      (hr hy) (hr hz) (hc hx hy e) (hc hy hz e')
    exists_extension := fun i j U ψ hψ => by
      obtain ⟨f, hf⟩ := exists_isFrameChange P (h.isLift hψ)
      exact ⟨fun x => f (timeCons t₀ x), hf.contDiffOn.comp (timeEquiv.contDiff.comp
        (contDiff_const.prodMk contDiff_id)).contDiffOn fun x hx => ⟨ht₀, hx⟩, fun x hx hfx =>
          hf.apply_eq (r := timeCons t₀ x) ⟨ht₀, hx⟩ (h.isFree_iff.2 hfx)⟩
    nontrivial_action := fun i x hx s hs hs1 hsx hst U f hU hxU hf hf' => by
      have hact (σ : Fin 3 → ℤˣ) (z : Coord 4) :
          signAct (Fin.cons 1 σ) z = timeCons (z 0) (signAct σ (spacePart z)) := by
        ext k
        cases k using Fin.cases <;> simp [signAct, timeCons, spacePart]
      have h2 := P.nontrivial_action (k i) (timeCons t₀ x) (h.timeCons_mem ht₀ hx) (Fin.cons 1 s)
        (by
          rw [h.axes_eq]
          exact WebProductCylinder.mem_signGroup_map.2 ⟨rfl, by simpa using hs⟩)
        (fun e => hs1 (funext fun k => by simpa using congrFun e k.succ))
        ((hact _ _).trans (congrArg (timeCons t₀) hsx)) (fun σ hσ hσx => by
          rw [h.axes_eq] at hσ
          obtain ⟨h0, hσ'⟩ := WebProductCylinder.mem_signGroup_map.1 hσ
          have h3 (a : Fin 4 → ℤˣ) (ha : a 0 = 1)
              (e : (fun k : Fin 3 => σ k.succ) = fun k => a k.succ) : σ = a := by
            funext k
            cases k using Fin.cases
            exacts [h0.trans ha.symm, congrFun e _]
          exact (hst _ hσ' ((WebProductCylinder.signAct_eq_iff h0).1 hσx.symm).2.symm).imp
            (h3 1 rfl) (h3 (Fin.cons 1 s) rfl)) {z | z 0 ∈ T ∧ spacePart z ∈ U}
        (fun z => f (spacePart z))
        ((h.isOpen.prod hU).preimage timeEquiv.symm.continuous) ⟨ht₀, hxU⟩
        (hf.comp h1.continuousOn fun z hz => hz.2) fun z hz hz' => by
          have h3 : A'.IsRegularPoint i (spacePart z) :=
            ⟨(h.domain_eq i ▸ hz'.1).2, h.isFree_iff.1 hz'.2⟩
          have h4 := (A'.chart_eq_iff i _ h3.1 _ (A'.stable_domain i s hs h3.1)).2 ⟨s, hs, rfl⟩
          rw [hact, hf' _ hz.2 h3, ← hP i i _ _ h3 (isRegularPoint_of_chart_eq h3
            (A'.stable_domain i s hs h3.1) h4) h4 _ hz.1]
          exact congrArg (P.transition (k i) (k i) · _) (timeEquiv.apply_symm_apply z)
      exact h2 }, hP⟩

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)

/-- In the tube the bundle `P` over the composite is the pull-back of the bundle `Q`, with one frame
for the charts of the slice which `r` carries to one chart. -/
def IsStatic (r : A'.Index → A'.Index) (P : BifoldBundle Z.atlas) (Q : BifoldBundle A') : Prop :=
  ∀ {p q : TubePart} {i j i' j' : A'.Index} {z z' : Coord 4}, r i = r i' → r j = r j' →
    Z.atlas.IsRegularPoint (h.tube p i) z → Z.atlas.IsRegularPoint (h.tube q j) z' →
      Z.atlas.chart (h.tube p i) z = Z.atlas.chart (h.tube q j) z' →
        P.transition (h.tube p i) (h.tube q j) z z' =
          Q.transition i' j' (spacePart z) (spacePart z')

/-- The regular points of the tube. -/
theorem isRegularPoint_tube_iff {p : TubePart} {i : A'.Index} {z : Coord 4} :
    Z.atlas.IsRegularPoint (h.tube p i) z ↔ z 0 ∈ p.times ∧ A'.IsRegularPoint i (spacePart z) := by
  rw [BifoldAtlas.IsRegularPoint, h.domain_tube, h.isFree_tube]
  exact and_assoc

theorem chart_tube_eq {p : TubePart} {i : A'.Index} {z : Coord 4} (hz : z 0 ∈ p.times)
    (hz' : spacePart z ∈ A'.domain i) :
    Z.atlas.chart (h.tube p i) z = (h.time p (z 0), A'.chart i (spacePart z)) :=
  (congrArg _ (timeEquiv.apply_symm_apply z)).symm.trans (h.chart_tube hz hz')

/-- **Bundles over composites** are static in suitable frames. -/
theorem exists_isStatic {P : BifoldBundle Z.atlas} {B : FrameOneForm Z.atlas}
    {r : A'.Index → A'.Index} (hr : IsChartChoice A' r) (hB : P.IsConnection B) :
    ∃ Q τ Q', P.IsBundleIso Q τ ∧ (∀ a, (∀ p i, h.tube p i ≠ a) → τ a = 1) ∧
      h.IsStatic r Q Q' := by
  obtain ⟨Q, τ, b, h1, h2, h3⟩ := h.exists_static hr hB
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have h4 {i j : A'.Index} {x y : Coord 3} (hx : A'.IsRegularPoint i x)
      (hy : A'.IsRegularPoint j y) (e : A'.chart i x = A'.chart j y) {t : ℝ}
      (ht : t ∈ Ioo (-1) 1) : Q.transition (h.index (.inr (.inr i))) (h.index (.inr (.inr j)))
        (timeCons t x) (timeCons t y) = b (r i) (r j) x y :=
    h3 .neck .neck i j _ _ (h.isRegularPoint_tube_iff.2 ⟨ht, hx⟩)
      (h.isRegularPoint_tube_iff.2 ⟨ht, hy⟩) (by
        rw [h.chart_tube (p := .neck) ht hx.1, h.chart_tube (p := .neck) ht hy.1, e])
  obtain ⟨Q', hQ'⟩ := h.isPiece_middle.exists_isPullBack (P := Q) h0 fun i j x y hx hy e t ht => by
    rw [h4 hx hy e ht, h4 hx hy e h0]
  refine ⟨Q, τ, Q', h1, h2, fun {p q i j i' j' z z'} hi hj hz hz' e => ?_⟩
  obtain ⟨ht, hx⟩ := h.isRegularPoint_tube_iff.1 hz
  obtain ⟨ht', hy⟩ := h.isRegularPoint_tube_iff.1 hz'
  have hx' : A'.IsRegularPoint i' (spacePart z) := by
    rwa [← hr.isRegularPoint_iff, ← hi, hr.isRegularPoint_iff]
  have hy' : A'.IsRegularPoint j' (spacePart z') := by
    rwa [← hr.isRegularPoint_iff, ← hj, hr.isRegularPoint_iff]
  have e' := e
  rw [h.chart_tube_eq ht hx.1, h.chart_tube_eq ht' hy.1] at e'
  have e'' : A'.chart i' (spacePart z) = A'.chart j' (spacePart z') := by
    rw [← hr.chart_eq _ hx'.1, ← hr.chart_eq _ hy'.1, ← hi, ← hj, hr.chart_eq _ hx.1,
      hr.chart_eq _ hy.1]
    exact congrArg Prod.snd e'
  rw [h3 p q i j z z' hz hz' e, ← hQ' _ _ _ _ hx' hy' e'' 0 h0, h4 hx' hy' e'' h0, hi, hj]

end FurtherProofs.FoamMaps.Composite
