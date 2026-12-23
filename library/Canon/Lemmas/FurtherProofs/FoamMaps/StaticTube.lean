/-
Bundles over a composite which do not depend on the time in the tube.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.FoamMaps.TemporalFrames
import Canon.Lemmas.FurtherProofs.FoamMaps.Tube

/-!
# Static frames in the tube

Every bifold bundle over a composite of two cobordisms is isomorphic to one whose changes of frames
in the tube between them do not depend on the time.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_static`
-/

open scoped Manifold ContDiff Topology
open Set Function InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.Official (IsPiece timeEquiv exists_isFrameChange)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z) {P : BifoldBundle Z.atlas}
  {B : FrameOneForm Z.atlas}

theorem isFree_tube {p : TubePart} {i : A'.Index} {z : Coord 4} :
    IsFree (Z.atlas.axes (h.tube p i)) z ↔ IsFree (A'.axes i) (spacePart z) := by
  rw [h.axes_tube]
  exact WebProductCylinder.isFree_map

theorem isRegularPoint_tube {p : TubePart} {i : A'.Index} {x : Coord 3}
    (hx : A'.IsRegularPoint i x) {t : ℝ} (ht : t ∈ p.times) :
    Z.atlas.IsRegularPoint (h.tube p i) (timeCons t x) :=
  ⟨h.domain_tube.ge ⟨ht, hx.1⟩, h.isFree_tube.2 hx.2⟩

/-- Changes of charts of the slice are changes of charts of the tube. -/
theorem isLift_tube {p q : TubePart} {i j : A'.Index} {O : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hψ : A'.IsLift i j O ψ) {T : Set ℝ} {θ : ℝ → ℝ} (hT : IsOpen T) (hTp : T ⊆ p.times)
    (hθ : ContDiffOn ℝ ∞ θ T) (hθq : MapsTo θ T q.times)
    (e : ∀ t ∈ T, h.time p t = h.time q (θ t)) :
    Z.atlas.IsLift (h.tube p i) (h.tube q j) {z | z 0 ∈ T ∧ spacePart z ∈ O}
      fun z => timeCons (θ (z 0)) (ψ (spacePart z)) := by
  refine ⟨(hT.prod hψ.1).preimage timeEquiv.symm.continuous, fun z hz => ?_, fun z hz => ?_,
    timeEquiv.contDiff.comp_contDiffOn ((hθ.comp (contDiff_fst.comp
      timeEquiv.symm.contDiff).contDiffOn fun z hz => hz.1).prodMk (hψ.2.2.2.1.comp
        (contDiff_snd.comp timeEquiv.symm.contDiff).contDiffOn fun z hz => hz.2)), fun z hz => ?_⟩
  · rw [h.domain_tube]
    exact ⟨hTp hz.1, hψ.2.1 hz.2⟩
  · rw [h.domain_tube]
    exact ⟨hθq hz.1, hψ.2.2.1 hz.2⟩
  · rw [h.chart_tube (hθq hz.1) (hψ.2.2.1 hz.2), hψ.2.2.2.2 _ hz.2, ← e _ hz.1,
      ← h.chart_tube (hTp hz.1) (hψ.2.1 hz.2)]
    exact congrArg _ (timeEquiv.apply_symm_apply z)

/-- **Frames which are parallel along the time** in the tube. -/
private theorem exists_temporal (hB : P.IsConnection B) : ∃ Q B' τ, P.IsBundleIso Q τ ∧
    Q.IsConnection B' ∧ (∀ a, (∀ p i, h.tube p i ≠ a) → τ a = 1) ∧
      ∀ p i, ∀ z ∈ Z.atlas.domain (h.tube p i), B' (h.tube p i) z 0 = 0 := by
  obtain ⟨Q, τ, h1, h2, h3⟩ := FoamMaps.exists_temporal hB (K := {a | ∃ p i, h.tube p i = a}) (by
    rintro _ ⟨p, i, rfl⟩
    exact ⟨_, _, p.isOpen_times, p.convex_times, A'.isOpen_domain i, h.domain_tube⟩)
  exact ⟨Q, _, τ, h1, Marking.isConnection_carriedForm h1 hB,
    fun a ha => h2 a fun ⟨p, i, e⟩ => ha p i e, fun p i => h3 _ ⟨p, i, rfl⟩⟩

/-- **Changes of parallel frames** do not depend on the time. -/
private theorem transition_timeCons {p : TubePart} (hB : P.IsConnection B)
    (h0 : ∀ i, ∀ z ∈ Z.atlas.domain (h.tube p i), B (h.tube p i) z 0 = 0) {i j : A'.Index}
    {x y : Coord 3} (hx : A'.IsRegularPoint i x) (hy : A'.IsRegularPoint j y)
    (e : A'.chart i x = A'.chart j y) {t t' : ℝ} (ht : t ∈ p.times) (ht' : t' ∈ p.times) :
    P.transition (h.tube p i) (h.tube p j) (timeCons t x) (timeCons t y) =
      P.transition (h.tube p i) (h.tube p j) (timeCons t' x) (timeCons t' y) := by
  obtain ⟨O, ψ, hO, hxO, hOi, rfl, hψj, hψ, hψe⟩ := A'.exists_lift i j x hx.1 y hy.1 e
  obtain ⟨f, hf⟩ := exists_isFrameChange P (h.isLift_tube (p := p) (q := p)
    ⟨hO, hOi, hψj, hψ, hψe⟩ p.isOpen_times Subset.rfl contDiffOn_id (mapsTo_id _) fun _ _ => rfl)
  have h1 {t : ℝ} (ht : t ∈ p.times) := hf.apply_eq (r := timeCons t x) ⟨ht, hxO⟩
    (h.isFree_tube.2 hx.2)
  exact (h1 ht).symm.trans ((hf.timeCons_eq hB (h0 i) (h0 j) p.convex_times ht ht' hxO).trans
    (h1 ht'))

private theorem mul_right_cancel_of_isRotation {a b t : End3} (ht : IsRotation t)
    (e : a * t = b * t) : a = b := by
  rw [← mul_one a, ← mul_star_of_isRotation ht, ← mul_assoc, e, mul_assoc,
    mul_star_of_isRotation ht, mul_one]

/-- **Static frames.** -/
theorem exists_static {r : A'.Index → A'.Index} (hr : IsChartChoice A' r) (hB : P.IsConnection B) :
    ∃ (Q : BifoldBundle Z.atlas) (τ : FrameZeroForm Z.atlas)
      (b : A'.Index → A'.Index → Coord 3 → Coord 3 → End3), P.IsBundleIso Q τ ∧
      (∀ a, (∀ p i, h.tube p i ≠ a) → τ a = 1) ∧
        ∀ p q i j z z', Z.atlas.IsRegularPoint (h.tube p i) z →
          Z.atlas.IsRegularPoint (h.tube q j) z' →
            Z.atlas.chart (h.tube p i) z = Z.atlas.chart (h.tube q j) z' →
              Q.transition (h.tube p i) (h.tube q j) z z' =
                b (r i) (r j) (spacePart z) (spacePart z') := by
  obtain ⟨P₁, B₁, τ₁, h1, hB₁, h2, h0⟩ := h.exists_temporal hB
  have hpt {p : TubePart} {i : A'.Index} {x : Coord 3} (hx : A'.IsRegularPoint i x) {t : ℝ}
      (ht : t ∈ p.times) := h.isRegularPoint_tube hx ht
  have hV (a : Z.atlas.Index) : ∃ V : Coord 3 → End3, ((∀ p i, h.tube p i ≠ a) → V = 1) ∧
      ∀ p i, h.tube p i = a → ContDiffOn ℝ ∞ V (A'.domain i) ∧
        (∀ x ∈ A'.domain i, IsRotation (V x)) ∧ ∀ x, A'.IsRegularPoint i x → ∀ t ∈ p.inner,
          V x = P₁.transition a (h.tube .neck (r i)) (timeCons t x)
            (timeCons (p.neckTime t) x) := by
    by_cases ha : ∃ p i, h.tube p i = a
    · obtain ⟨p, i, rfl⟩ := ha
      obtain ⟨t₀, ht₀⟩ := p.nonempty_inner
      have hl : A'.IsLift i (r i) (A'.domain i) id := ⟨A'.isOpen_domain i, Subset.rfl,
        fun x hx => (hr.domain_eq i).ge hx, contDiffOn_id, fun x hx => hr.chart_eq i hx⟩
      obtain ⟨f, hf⟩ := exists_isFrameChange P₁ (h.isLift_tube (p := p) (q := .neck) hl
        p.isOpen_inner p.inner_subset p.contDiffOn_neckTime p.mapsTo_neckTime
          fun t ht => h.time_eq_middle ht)
      have hf' {x : Coord 3} (hx : x ∈ A'.domain i) :
        timeCons t₀ x ∈ {z : Coord 4 | z 0 ∈ p.inner ∧ spacePart z ∈ A'.domain i} := ⟨ht₀, hx⟩
      refine ⟨fun x => f (timeCons t₀ x), fun ha => absurd rfl (ha p i), fun q j e => ?_⟩
      obtain ⟨rfl, e'⟩ := h.eq_of_tube_eq hr e
      rw [← hr.domain_eq j, e', hr.domain_eq i]
      refine ⟨hf.contDiffOn.comp (timeEquiv.contDiff.comp (contDiff_const.prodMk
        contDiff_id)).contDiffOn fun x hx => hf' hx, fun x hx => hf.isRotation (hf' hx),
          fun x hx t ht => ?_⟩
      have hx' : A'.IsRegularPoint i x := by
        refine ⟨?_, ?_⟩
        · rw [← hr.domain_eq i, ← e', hr.domain_eq j]
          exact hx.1
        · rw [← hr.axes_eq i, ← e', hr.axes_eq j]
          exact hx.2
      exact (hf.timeCons_eq hB₁ (h0 q i) (h0 .neck (r i)) q.convex_inner ht₀ ht hx'.1).trans
        (hf.apply_eq ⟨ht, hx'.1⟩ (h.isFree_tube.2 hx'.2))
    · exact ⟨1, fun _ => rfl, fun p i e => absurd ⟨p, i, e⟩ ha⟩
  choose V hV1 hV using hV
  obtain ⟨Q, hQ⟩ := P₁.exists_isBundleIso (τ := fun a z => V a (spacePart z)) (fun a => by
    by_cases ha : ∃ p i, h.tube p i = a
    · obtain ⟨p, i, rfl⟩ := ha
      rw [h.domain_tube]
      exact (hV _ p i rfl).1.comp (contDiff_snd.comp timeEquiv.symm.contDiff).contDiffOn
        fun z hz => hz.2
    · rw [hV1 a fun p i e => ha ⟨p, i, e⟩]
      exact contDiffOn_const) fun a z hz => by
    by_cases ha : ∃ p i, h.tube p i = a
    · obtain ⟨p, i, rfl⟩ := ha
      rw [h.domain_tube] at hz
      exact (hV _ p i rfl).2.1 _ hz.2
    · rw [hV1 a fun p i e => ha ⟨p, i, e⟩]
      exact FlatModel.isRotation_one
  have key {p q : TubePart} {i j : A'.Index} {t t' : ℝ} {x y : Coord 3} (ht : t ∈ p.inner)
      (ht' : t' ∈ q.inner) (e : p.neckTime t = q.neckTime t') (hx : A'.IsRegularPoint i x)
      (hy : A'.IsRegularPoint j y) (exy : A'.chart i x = A'.chart j y) :
      P₁.transition (h.tube .neck (r i)) (h.tube .neck (r j)) (timeCons 0 x) (timeCons 0 y) *
        V (h.tube p i) x = V (h.tube q j) y *
          P₁.transition (h.tube p i) (h.tube q j) (timeCons t x) (timeCons t' y) := by
    have hx' := hr.isRegularPoint_iff.2 hx
    have hy' := hr.isRegularPoint_iff.2 hy
    have hs : p.neckTime t ∈ TubePart.neck.times := p.mapsTo_neckTime ht
    have h3 : A'.chart (r i) x = A'.chart (r j) y :=
      (hr.chart_eq i hx.1).trans (exy.trans (hr.chart_eq j hy.1).symm)
    have h4 {p : TubePart} {i : A'.Index} {x : Coord 3} {t : ℝ} (ht : t ∈ p.inner)
        (hx : A'.IsRegularPoint i x) : Z.atlas.chart (h.tube p i) (timeCons t x) =
          Z.atlas.chart (h.tube .neck (r i)) (timeCons (p.neckTime t) x) := by
      rw [h.chart_tube (p.inner_subset ht) hx.1, h.time_eq_middle ht,
        h.chart_tube (p := .neck) (p.mapsTo_neckTime ht) (hr.isRegularPoint_iff.2 hx).1,
        hr.chart_eq i hx.1]
      rfl
    have h5 : Z.atlas.chart (h.tube p i) (timeCons t x) =
        Z.atlas.chart (h.tube q j) (timeCons t' y) := by
      rw [h.chart_tube (p.inner_subset ht) hx.1, h.chart_tube (q.inner_subset ht') hy.1,
        h.time_eq_middle ht, h.time_eq_middle ht', e, exy]
    rw [(hV _ p i rfl).2.2 x hx t ht, (hV _ q j rfl).2.2 y hy t' ht',
      P₁.transition_comp _ _ _ _ _ _ (hpt hx (p.inner_subset ht)) (hpt hy (q.inner_subset ht'))
        (hpt (p := .neck) hy' (q.mapsTo_neckTime ht')) h5 (h4 ht' hy),
      h.transition_timeCons (p := .neck) hB₁ (h0 .neck) hx' hy' h3 (t := 0) (t' := p.neckTime t)
        (by exact ⟨by norm_num, by norm_num⟩) hs,
      P₁.transition_comp _ _ _ _ _ _ (hpt hx (p.inner_subset ht)) (hpt (p := .neck) hx' hs)
        (hpt (p := .neck) hy' hs) (h4 ht hx) ((h4 ht hx).symm.trans (h5.trans ((h4 ht' hy).trans
          (by rw [e])))), e]
  refine ⟨Q, _, fun i j x y => P₁.transition (h.tube .neck i) (h.tube .neck j) (timeCons 0 x)
    (timeCons 0 y), BifoldConnection.isBundleIso_trans h1 hQ, fun a ha => ?_,
      fun p q i j z z' hz hz' e => ?_⟩
  · funext z
    beta_reduce
    rw [hV1 a ha, h2 a ha]
    exact one_mul _
  · obtain ⟨t, x, rfl⟩ : ∃ t x, timeCons t x = z := ⟨_, _, timeEquiv.apply_symm_apply z⟩
    obtain ⟨t', y, rfl⟩ : ∃ t x, timeCons t x = z' := ⟨_, _, timeEquiv.apply_symm_apply z'⟩
    have hxd : t ∈ p.times ∧ x ∈ A'.domain i := h.domain_tube.le hz.1
    have hyd : t' ∈ q.times ∧ y ∈ A'.domain j := h.domain_tube.le hz'.1
    have hx : A'.IsRegularPoint i x := ⟨hxd.2, h.isFree_tube.1 hz.2⟩
    have hy : A'.IsRegularPoint j y := ⟨hyd.2, h.isFree_tube.1 hz'.2⟩
    have e' := e
    rw [h.chart_tube hxd.1 hxd.2, h.chart_tube hyd.1 hyd.2] at e'
    have exy := congrArg Prod.snd e'
    refine mul_right_cancel_of_isRotation ((hV _ p i rfl).2.1 x hx.1)
      ((hQ.2.2 _ _ _ _ hz hz' e).trans ?_)
    rcases h.time_eq_time (A'.chart i x) hxd.1 hyd.1 (congrArg Prod.fst e') with
      ⟨rfl, rfl⟩ | ⟨ht, ht', h6⟩
    · obtain ⟨t₀, ht₀⟩ := p.nonempty_inner
      rw [h.transition_timeCons hB₁ (h0 p) hx hy exy hxd.1 (p.inner_subset ht₀)]
      exact (key ht₀ ht₀ rfl hx hy exy).symm
    · exact (key ht ht' h6 hx hy exy).symm

end FurtherProofs.FoamMaps.Composite
