/-
Bundles which are the same on the ends as that of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsWithBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChangedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoOff
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceReadings

/-!
# Bundles which are the same on the ends

A bundle of quaternion algebras over the orbifold of a bifold with ends which is locally that of
the bifold, and is the same on the ends, is the bundle of another bifold bundle.  That one is
isomorphic to the first one off a set which does not meet the ends.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isIsoOff`
-/

open scoped Manifold Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul_apply)

noncomputable section

namespace FurtherProofs.Orbifold

namespace Official

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index} {P Q : BifoldBundle A} {K : Set W} {τ : FrameZeroForm A}

/-- Isomorphisms off a set between two bundles on a piece which does not meet it. -/
theorem IsIsoOff.pieceTurn_eq (hτ : IsIsoOff P Q K τ) (h : IsPiece g g' T c k)
    (hk : ∀ i, Disjoint (A.chart (k i) '' A.domain (k i)) K) {q : ℝ × Bifold A'} (hq : q.1 ∈ T)
    (hS : q.2 ∉ S) : pieceTurn Q k q = (pieceTurn P k q).trans (turn τ (h.map q)) := by
  set y : Over A' := lift q.2 with hy
  set u : Over A := lift (h.map q) with hu
  have hx : A.IsRegularPoint (k y.index) (timeCons q.1 y.coord) := by
    refine ⟨h.timeCons_mem hq y.coord_mem, ?_⟩
    rw [h.axes_eq, GaugeAnalysis.WebProductCylinder.isFree_map]
    exact mem_regular_iff.1 ((lift_mem_regular_iff_notMem q.2).2 hS)
  have hc : A.chart (k y.index) (timeCons q.1 y.coord) = h.map q := by
    rw [h.chart_timeCons _ hq y.coord_mem, chart_coord, hy, proj_lift]
    rfl
  have hcu : chosen (k y.index) (timeCons q.1 y.coord) = u := congrArg (lift (X := Bifold A)) hc
  have hu' : A.chart u.index u.coord = h.map q :=
    (chart_coord u).trans (proj_lift (X := Bifold A) _)
  have h1 (P : BifoldBundle A) : turnChosen P (k y.index) (timeCons q.1 y.coord) =
      P.transition (k y.index) u.index (timeCons q.1 y.coord) u.coord := by
    obtain ⟨U, t, ht, hU, h2, h3⟩ := exists_isFrameChange_toChosen P hx.1
    rw [← h3, ht.apply_eq hU hx.2, h2, hcu]
  have h2 := hcu ▸ isRegularPoint_chosen hx
  have h3 := disjoint_left.1 (hk _) (mem_image_of_mem _ hx.1)
  have h4 := hτ.transition_mul _ _ _ _ hx h2 (hc.trans hu'.symm) h3
  rw [hτ.eq_one _ (hk _), Pi.one_apply, mul_one] at h4
  refine LinearIsometryEquiv.ext fun v => ?_
  rw [pieceTurn, ← hy, h1, h4, quaternionTurn_mul_apply (hτ.isRotation _ _ h2.1 (hu' ▸ hc ▸ h3))
    (P.isRotation _ _ _ _ hx h2 (hc.trans hu'.symm)), ← h1]
  rfl

end Pieces

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- **Bundles which are the same on the ends** as that of a bifold are those of other bifold
bundles. -/
theorem Model.exists_isIsoOff (m : D.Model ho hA S δ) (hδ : 0 ≤ δ) {C : Set (Bifold A)}
    (hCD : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → (D.collar e p : W) ∈ (C : Set W))
    (hCm : ∀ x, 0 < m.ends.time x → x ∈ C) {T' : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4}
    {F' : QuaternionBundle T'} (h : F'.IsRelative m.bundle C) :
    ∃ (K : Set W) (Q : BifoldBundle A) (τ : FrameZeroForm A)
      (hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e))
      (m' : (D.withBundle hQ).Model ho hA S δ), Disjoint K C ∧ IsIsoOff P Q K τ ∧
        (⟨m'.frame, m'.bundle, m'.ends⟩ : (T : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4) ×
          (F : QuaternionBundle T) × F.Ends (fun e => (N e).datum (S e)) ε) =
            ⟨T', F', h.ends m.ends hCm⟩ := by
  obtain ⟨K, hK, -, hKC, hid⟩ := h.exists_isIdentification
  have hI : T'.IsIsometry (metricFrame g ho hA) (.refl (Bifold A)) := by
    have h1 := h.isIdentification_frame.isIsometry.trans m.isIsometry
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  have h1 : F'.IsBundleMap (quaternionBundle g ho hA m.isConnection) (.ofSet Kᶜ hK.isOpen_compl)
      m.turn m.matrix 0 := by
    have h1 := (QuaternionBundle.isBundleMap_of_isIdentification hid).trans m.isBundleMap
    rw [OpenPartialHomeomorph.trans_refl] at h1
    convert h1 using 1 <;> funext p <;> simp
  have h2 (p : Bifold A) : ∃ (O : Set (Bifold A)) (hO : IsOpen O) (U : _) (b : _), p ∈ O ∧
      F'.IsBundleMap (quaternionBundle g ho hA m.isConnection) (.ofSet O hO) U m.matrix b := by
    obtain ⟨O, hO, U, b, hp, hU⟩ := h.exists_isBundleMap p
    have h2 := hU.trans m.isBundleMap
    simp only [OpenPartialHomeomorph.trans_refl, one_mul] at h2
    exact ⟨O, hO, _, _, hp, h2⟩
  obtain ⟨Q, B', hB', τ, U, hτ, hU, hF⟩ :=
    Official.exists_isIsoOff g ho hA m.isConnection hI.isPositive hK h1 h2
  have hKD (e : κ) {p : ℝ × (N e).Space} (hp : ρ e < ε e * p.1) : D.collar e p ∉ K :=
    fun hK => disjoint_left.1 hKC hK (hCD e p hp)
  have hk (e : κ) (i : (N e).atlas.Index) :
      Disjoint (A.chart (D.index e i) '' A.domain (D.index e i)) K := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [(D.isPiece e).domain_eq] at hx
    have h3 := (D.isPiece e).chart_timeCons i hx.1 hx.2
    rw [show timeCons (x 0) (spacePart x) = x from timeEquiv.apply_symm_apply x] at h3
    exact h3 ▸ hKD e hx.1
  have hQ (e : κ) : IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e) := by
    intro i j x y hx hy hxy t ht
    have h3 {i : (N e).atlas.Index} {x : Coord 3} (hx : (N e).atlas.IsRegularPoint i x) :
        A.IsRegularPoint (D.index e i) (timeCons t x) := by
      refine ⟨(D.isPiece e).timeCons_mem ht hx.1, ?_⟩
      rw [(D.isPiece e).axes_eq, GaugeAnalysis.WebProductCylinder.isFree_map]
      exact hx.2
    have h4 := hτ.transition_mul _ _ _ _ (h3 hx) (h3 hy) (by
      rw [(D.isPiece e).chart_timeCons i ht hx.1, (D.isPiece e).chart_timeCons j ht hy.1, hxy])
        (disjoint_left.1 (hk e i) (mem_image_of_mem _ (h3 hx).1))
    rwa [hτ.eq_one _ (hk e i), hτ.eq_one _ (hk e j), Pi.one_apply, Pi.one_apply, mul_one, one_mul,
      D.isPullBack e i j x y hx hy hxy t ht] at h4
  -- the ends
  have hO (e : κ) : IsOpen {t : ℝ | ρ e + δ < ε e * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hOT (e : κ) : {t : ℝ | ρ e + δ < ε e * t} ⊆ {t | ρ e < ε e * t} :=
    fun t ht => (le_add_of_nonneg_right hδ).trans_lt ht
  have hε (e : κ) (t : ℝ) : ε e * (t + -(ε e * (ρ e + δ))) = ε e * t - (ρ e + δ) := by
    rw [mul_add, mul_neg, ← mul_assoc, D.sign_mul_self, one_mul, sub_eq_add_neg]
  have hC (e : κ) : (N e).quaternions.cylinder.IsBundleMap (quaternionBundle g ho hA hB')
      ((D.isPiece e).map.restrOpen _ ((hO e).preimage continuous_fst))
        (fun q => U ((D.isPiece e).map q)) (fun q => m.matrix ((D.isPiece e).map q)) 0 := by
    have h3 : (N e).quaternions.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle
        ((D.isPiece e).map.restrOpen _ ((hO e).preimage continuous_fst)) := by
      refine (((N e).quaternions.toMetricBundle.isIdentification_translate
        (-(ε e * (ρ e + δ)))).trans (h.isIdentification_endAt m.ends hCm e)).of_eqOnSource ⟨?_, ?_⟩
      · ext q
        refine ⟨fun hq => ⟨mem_univ _, ((m.ends.endAt e).mem_source_map _).2 ?_⟩, fun hq => ?_⟩
        · have h3 : ρ e + δ < ε e * q.1 := hq.2
          show 0 < ε e * (q.1 + -(ε e * (ρ e + δ)))
          linarith [hε e q.1]
        · have h3 : 0 < ε e * (q.1 + -(ε e * (ρ e + δ))) :=
            ((m.ends.endAt e).mem_source_map _).1 hq.2
          have h4 : ρ e + δ < ε e * q.1 := by linarith [hε e q.1]
          exact ⟨⟨hOT e h4, mem_univ _⟩, h4⟩
      · intro q hq
        have h3 : ρ e + δ < ε e * q.1 := hq.2
        have h4 := m.map_eq e (q.1 + -(ε e * (ρ e + δ)), q.2) (by linarith [hε e q.1])
        rw [time, neg_add_cancel_right] at h4
        exact h4.symm
    have h4 := (QuaternionBundle.isBundleMap_of_isIdentification
      (F' := (N e).quaternions.cylinder) h3).trans hF
    rw [OpenPartialHomeomorph.trans_refl] at h4
    convert h4 using 1 <;> funext p <;> simp
  have hV (e : κ) (q : ℝ × (N e).Slice) (hq : ρ e + δ < ε e * q.1) (hS : q.2 ∉ (N e).singular) :
      U ((D.isPiece e).map q) = pieceTurn Q (D.index e) q := by
    rw [hU ((D.isPiece e).map q) (hKD e (hOT e hq)), m.turn_eq e hq (hOT e hq) hS,
      hτ.pieceTurn_eq (D.isPiece e) (hk e) (hOT e hq) hS]
  have hp (e : κ) {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) : ρ e + δ < ε e * D.time δ e p.1 ∧
      ((m.ends.endAt e).map p : Bifold A) = (D.isPiece e).map (D.time δ e p.1, p.2) :=
    ⟨by linarith [D.sign_mul_time δ e p.1], m.map_eq e p hp⟩
  refine ⟨K, Q, τ, hQ, {
    form := B'
    isConnection := hB'
    isConstantAfter := fun e t ht => (D.isPiece e).eq_of_isBundleMap_zero (hQ e) ho hA
      (N e).isOriented (N e).convex_domain hB' (N e).isConnection (hO e) (hOT e) (hC e) (hV e) rfl
        ht
    frame := T'
    bundle := F'
    isIsometry := hI
    turn := U
    matrix := m.matrix
    isBundleMap := hF
    ends := h.ends m.ends hCm
    map_eq := m.map_eq
    turn_toSection := fun e p γ hγ hp0 => ?_
    formMap_toForm := fun e p b hb hp0 => ?_
    formMap_toValue := fun e p v h₁ h₂ hv hp0 => ?_ }, hKC, hτ, rfl⟩
  · have h3 := (D.isPiece e).symm_toSection (hQ e) ho hA (N e).isOriented (N e).convex_domain hB'
      (N e).isConnection (hO e) (hOT e) (hC e) (hV e) hγ (q := (D.time δ e p.1, p.2)) (hp e hp0).1
    rw [← (hp e hp0).2] at h3
    exact h3
  · have h3 := (D.isPiece e).formMap_toForm_of_eq (hQ e) ho hA (N e).isOriented (N e).convex_domain
      hB' (N e).isConnection (hO e) (hOT e) (hC e) (hV e) hb (q := (D.time δ e p.1, p.2))
        (hp e hp0).1
    rw [← (hp e hp0).2] at h3
    exact h3
  · have h3 := (D.isPiece e).formMap_toValue_of_eq (hQ e) ho hA (N e).isOriented (N e).convex_domain
      hB' (N e).isConnection (hO e) (hOT e) (hC e) (hV e) (fun _ =>
        m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ _)) h₁ h₂ hv
          (q := (D.time δ e p.1, p.2)) (hp e hp0).1
    rw [← (hp e hp0).2] at h3
    exact h3

end BifoldEnds

end Official

end FurtherProofs.Orbifold
