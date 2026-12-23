/-
Lifts of bifold bundles to SU(2), restricted and glued.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPush
import Canon.Lemmas.GaugeAnalysis.Marking.FiniteClasses
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Reading
import Canon.Lemmas.FurtherTheorems.DottedFoams.OpenPart

/-!
# Gluing of lifts

A lift of a bifold bundle to `SU(2)` restricts to open subsets, and two lifts that are isomorphic
where both live glue to one.  Pieces in the subset, and the pieces of the first of the two lifts,
are kept as they are.  Isomorphisms of lifts over the identity glue too, if the sets on which they
live meet in a connected set.  Being a marking can be seen near `w`.

## Main results

* `GaugeAnalysis.Marking.exists_innerLift`: restriction.
* `GaugeAnalysis.Marking.exists_gluedLift`: gluing.
* `GaugeAnalysis.Marking.isCompatible_of_simplyConnected`, `GaugeAnalysis.Marking.isCompatible_union`:
  isomorphisms over simply connected sets and over unions.
* `GaugeAnalysis.Marking.isMarking_of_isCompatible_near`: markings near `w`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb
open GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_star)
open FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {R R' R₀ R₁ T T₁ T₂ U U' w : Set M}

/-- Over no points there is nothing to compare. -/
theorem isCompatible_empty {Q : BifoldBundle A} (L : SpinLift P R) (L' : SpinLift Q R')
    (τ : FrameZeroForm A) : L.IsCompatible L' ∅ τ :=
  ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ => continuousOn_const⟩

/-- Isomorphisms of lifts over the identity have inverses. -/
theorem isCompatible_one_symm {L : SpinLift P R} {L' : SpinLift P R'}
    (h : L.IsCompatible L' T fun _ _ => 1) : L'.IsCompatible L T fun _ _ => 1 := by
  simpa using isCompatible_symm (isBundleIso_refl P) h

/-- Isomorphisms of lifts over the identity compose. -/
theorem isCompatible_one_trans {L : SpinLift P R} {L' : SpinLift P R'} {L'' : SpinLift P U}
    (hT : T ⊆ R') (h : L.IsCompatible L' T fun _ _ => 1) (h' : L'.IsCompatible L'' T fun _ _ => 1) :
    L.IsCompatible L'' T fun _ _ => 1 := by
  simpa using isCompatible_trans (isBundleIso_refl P) hT h h'

/-- A lift that has the pieces of another, with the same changes of frames, is isomorphic to it. -/
theorem isCompatible_of_pieces_subset {L : SpinLift P R} {L' : SpinLift P R'}
    (h : L'.pieces ⊆ L.pieces) (hl : ∀ p ∈ L'.pieces, ∀ q ∈ L'.pieces, L.lift p q = L'.lift p q)
    (T : Set M) : L.IsCompatible L' T fun _ _ => 1 := by
  obtain ⟨u, h1, h2, h3⟩ := isCompatible_refl (T := T) L
  refine ⟨L.lift, fun p hp q hq x hx y hy e _ => by
    simpa using L.liftsRotation p hp q (h hq) x hx y hy e,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => ?_,
    fun p hp q hq U ψ hψ => (L.continuousOn_lift p hp q (h hq) U ψ hψ).mono fun r hr =>
      ⟨hr.1, hr.2.1⟩⟩
  rw [← hl q hq q' hq', L.lift_comp p hp p' hp' q' (h hq') x hx x' hx' y' hy' e (e.symm.trans e''),
    L.lift_comp p hp q (h hq) q' (h hq') x hx y hy y' hy' e' (e'.symm.trans e'')]

open Classical in
/-- **Lifts restrict** to open subsets.  The pieces that lie over the subset are kept. -/
theorem exists_innerLift (L : SpinLift P R) (hR' : IsOpen R') (h : R' ⊆ R) :
    ∃ L' : SpinLift P R', (∀ p ∈ L.pieces, (∀ x ∈ p.2, A.chart p.1 x ∈ R') → p ∈ L'.pieces) ∧
      (∀ p ∈ L.pieces, ∀ q ∈ L.pieces, L'.lift p q = L.lift p q) ∧
        L.IsCompatible L' R' fun _ _ => 1 := by
  let good : Set (A.Index × Set (Coord n)) := {p | (IsOpen p.2 ∧ ∀ x ∈ p.2, A.chart p.1 x ∈ R') ∧
    ∃ V, (p.1, V) ∈ L.pieces ∧ p.2 ⊆ V}
  let par : A.Index × Set (Coord n) → A.Index × Set (Coord n) := fun p =>
    if p ∈ L.pieces then p else
      if h : ∃ V, (p.1, V) ∈ L.pieces ∧ p.2 ⊆ V then (p.1, h.choose) else p
  have hpar : ∀ p ∈ good, ∃ V, par p = (p.1, V) ∧ (p.1, V) ∈ L.pieces ∧ p.2 ⊆ V := fun p hp => by
    by_cases h1 : p ∈ L.pieces
    · exact ⟨p.2, if_pos h1, h1, subset_rfl⟩
    · exact ⟨hp.2.choose, (if_neg h1).trans (dif_pos hp.2), hp.2.choose_spec⟩
  let L' : SpinLift P R' :=
  { pieces := good
    isOpen_piece := fun p hp => by
      obtain ⟨V, -, hV, hpV⟩ := hpar p hp
      exact ⟨hp.1.1, fun x hx => ⟨((L.isOpen_piece _ hV).2 x (hpV hx)).1, hp.1.2 x hx⟩⟩
    exists_piece := fun m hm => by
      obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (h hm)
      obtain ⟨ho, hp'⟩ := L.isOpen_piece p hp
      exact ⟨(p.1, p.2 ∩ A.chart p.1 ⁻¹' R'),
        ⟨⟨((A.continuousOn_chart p.1).mono fun x hx => (hp' x hx).1.1).isOpen_inter_preimage ho hR',
          fun x hx => hx.2⟩, p.2, hp, inter_subset_left⟩, x, ⟨hx, hm⟩, rfl⟩
    lift := fun p q => L.lift (par p) (par q)
    liftsRotation := fun p hp q hq x hx y hy e => by
      obtain ⟨V, hpV, hV, hpV'⟩ := hpar p hp
      obtain ⟨W, hqW, hW, hqW'⟩ := hpar q hq
      rw [hpV, hqW]
      exact L.liftsRotation _ hV _ hW x (hpV' hx) y (hqW' hy) e
    lift_comp := fun p hp q hq o ho x hx y hy z hz e e' => by
      obtain ⟨V, hpV, hV, hpV'⟩ := hpar p hp
      obtain ⟨W, hqW, hW, hqW'⟩ := hpar q hq
      obtain ⟨X, hoX, hX, hoX'⟩ := hpar o ho
      rw [hpV, hqW, hoX]
      exact L.lift_comp _ hV _ hW _ hX x (hpV' hx) y (hqW' hy) z (hoX' hz) e e'
    continuousOn_lift := fun p hp q hq U ψ hψ => by
      obtain ⟨V, hpV, hV, hpV'⟩ := hpar p hp
      obtain ⟨W, hqW, hW, hqW'⟩ := hpar q hq
      rw [hpV, hqW]
      exact (L.continuousOn_lift _ hV _ hW U ψ hψ).mono fun r hr => ⟨⟨hr.1.1, hpV' hr.1.2⟩,
        hqW' hr.2⟩ }
  refine ⟨L', fun p hp hpR => ⟨⟨(L.isOpen_piece p hp).1, hpR⟩, p.2, hp, subset_rfl⟩,
    fun p hp q hq => congrArg₂ L.lift (if_pos hp) (if_pos hq),
    fun p q => L.lift p (par q), fun p hp q hq x hx y hy e _ => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => ?_,
    fun p hp q hq U ψ hψ => ?_⟩
  · obtain ⟨W, hqW, hW, hqW'⟩ := hpar q hq
    beta_reduce
    rw [hqW, mul_one]
    exact L.liftsRotation p hp _ hW x hx y (hqW' hy) e
  · obtain ⟨W, hqW, hW, hqW'⟩ := hpar q hq
    obtain ⟨W', hqV, hV, hqV'⟩ := hpar q' hq'
    show L.lift p' (par q') x' y' * _ = L.lift (par q) (par q') y y' * L.lift p (par q) x y
    rw [hqW, hqV, L.lift_comp p hp p' hp' _ hV x hx x' hx' y' (hqV' hy') e (e.symm.trans e''),
      L.lift_comp p hp _ hW _ hV x hx y (hqW' hy) y' (hqV' hy') e' (e'.symm.trans e'')]
  · obtain ⟨W, hqW, hW, hqW'⟩ := hpar q hq
    beta_reduce
    rw [hqW]
    exact (L.continuousOn_lift p hp _ hW U ψ hψ).mono fun r hr => ⟨hr.1, hqW' hr.2.1⟩

/-- Quaternions that are continuous along the changes of charts in one direction are so in the
other. -/
theorem continuousOn_flip {p q : A.Index × Set (Coord n)} (hp : ∀ x ∈ p.2, A.IsRegularPoint p.1 x)
    (hq : ∀ y ∈ q.2, A.IsRegularPoint q.1 y) {F : Coord n → Coord n → ℍ[ℝ]}
    (h : ∀ U ψ, A.IsLift p.1 q.1 U ψ →
      ContinuousOn (fun r => F r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T})
    {V : Set (Coord n)} {ψ : Coord n → Coord n} (hl : A.IsLift q.1 p.1 V ψ) :
    ContinuousOn (fun r => F (ψ r) r) {r ∈ V ∩ q.2 | ψ r ∈ p.2 ∧ A.chart q.1 r ∈ T} := by
  intro r₀ hr₀
  obtain ⟨⟨hrV, hrq⟩, hψp, hrT⟩ := hr₀
  obtain ⟨U', φ, hU', hxU', hU'd, hφ0, hφm, hφs, hφc⟩ := A.exists_lift p.1 q.1 (ψ r₀)
    (hp _ hψp).1 r₀ (hl.2.1 hrV) (hl.2.2.2.2 r₀ hrV)
  have hψ : ContinuousAt ψ r₀ := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hrV)
  have hφ : ContinuousAt φ (ψ r₀) := hφs.continuousOn.continuousAt (hU'.mem_nhds hxU')
  have hev : (fun r => φ (ψ r)) =ᶠ[𝓝 r₀] id :=
    eventuallyEq_of_chart_eq continuousAt_id (hφ.comp hψ) (hq r₀ hrq) hφ0 (by
      filter_upwards [hψ.eventually_mem (hU'.mem_nhds hxU'), hl.1.mem_nhds hrV] with r h1 h2
      exact ⟨hφm h1, (hφc _ h1).trans (hl.2.2.2.2 r h2)⟩)
  have hG := h U' φ ⟨hU', hU'd, hφm, hφs, hφc⟩ (ψ r₀) ⟨⟨hxU', hψp⟩, by rw [hφ0]; exact hrq,
    by rw [hl.2.2.2.2 r₀ hrV]; exact hrT⟩
  have hmaps : Tendsto ψ (𝓝[{r ∈ V ∩ q.2 | ψ r ∈ p.2 ∧ A.chart q.1 r ∈ T}] r₀)
      (𝓝[{x ∈ U' ∩ p.2 | φ x ∈ q.2 ∧ A.chart p.1 x ∈ T}] ψ r₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hψ.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hψ.eventually_mem (hU'.mem_nhds hxU')),
      hev.filter_mono nhdsWithin_le_nhds] with r hr h1 h2
    exact ⟨⟨h1, hr.2.1⟩, by rw [show φ (ψ r) = r from h2]; exact hr.1.2,
      by rw [hl.2.2.2.2 r hr.1.1]; exact hr.2.2⟩
  have hlim := hG.tendsto.comp hmaps
  simp only [hφ0] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with r h2
  simp only [Function.comp_apply, show φ (ψ r) = r from h2]

open Classical in
/-- **Lifts glue.**  Two lifts that are isomorphic where both live have a common extension, which
keeps the pieces of the first. -/
theorem exists_gluedLift (L : SpinLift P R₀) (K : SpinLift P R₁)
    (h : L.IsCompatible K (R₀ ∩ R₁) fun _ _ => 1) (hR : R = R₀ ∪ R₁) :
    ∃ L' : SpinLift P R, L.pieces ⊆ L'.pieces ∧
      (∀ p ∈ L.pieces, ∀ q ∈ L.pieces, L'.lift p q = L.lift p q) ∧
        L'.IsCompatible K R₁ fun _ _ => 1 := by
  obtain ⟨u, hu, hu', hu''⟩ := h
  replace hu : ∀ p ∈ L.pieces, ∀ q ∈ K.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      LiftsRotation (u p q x y) (P.transition p.1 q.1 x y) := fun p hp q hq x hx y hy e => by
    simpa using hu p hp q hq x hx y hy e
      ⟨((L.isOpen_piece p hp).2 x hx).2, e ▸ ((K.isOpen_piece q hq).2 y hy).2⟩
  replace hu' : ∀ p ∈ L.pieces, ∀ p' ∈ L.pieces, ∀ q ∈ K.pieces, ∀ q' ∈ K.pieces, ∀ x ∈ p.2,
      ∀ x' ∈ p'.2, ∀ y ∈ q.2, ∀ y' ∈ q'.2, A.chart p.1 x = A.chart p'.1 x' →
        A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart q'.1 y' →
          u p' q' x' y' * L.lift p p' x x' = K.lift q q' y y' * u p q x y :=
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' =>
      hu' p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e''
        ⟨((L.isOpen_piece p hp).2 x hx).2, e' ▸ ((K.isOpen_piece q hq).2 y hy).2⟩
  choose a ha z hz ea using L.exists_piece
  choose b hb y₀ hy₀ eb using K.exists_piece
  have hL1 : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R₀ :=
    fun p hp => (L.isOpen_piece p hp).2
  have hK1 : ∀ p ∈ K.pieces, ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R₁ :=
    fun p hp => (K.isOpen_piece p hp).2
  -- the quaternions of the pieces at a point, against one piece there
  let e : M → A.Index × Set (Coord n) → Coord n → ℍ[ℝ] := fun m q y =>
    if hm : m ∈ R₀ then u (a m hm) q (z m hm) y
    else if hm : m ∈ R₁ then K.lift (b m hm) q (y₀ m hm) y else 1
  let c : M → A.Index × Set (Coord n) → Coord n → ℍ[ℝ] := fun m p x =>
    if p ∈ L.pieces then if hm : m ∈ R₀ then L.lift (a m hm) p (z m hm) x else 1 else e m p x
  have hE : ∀ q ∈ K.pieces, ∀ q' ∈ K.pieces, ∀ y ∈ q.2, ∀ y' ∈ q'.2, ∀ m, A.chart q.1 y = m →
      A.chart q'.1 y' = m → K.lift q q' y y' * e m q y = e m q' y' := by
    rintro q hq q' hq' y hy y' hy' _ rfl h
    by_cases hm : A.chart q.1 y ∈ R₀
    · simp only [e, dif_pos hm]
      rw [← hu' _ (ha _ hm) _ (ha _ hm) q hq q' hq' _ (hz _ hm) _ (hz _ hm) y hy y' hy' rfl
        (ea _ hm) ((ea _ hm).trans h.symm), lift_self L (ha _ hm) (hz _ hm), mul_one]
    · have hm' := (hK1 q hq y hy).2
      simp only [e, dif_neg hm, dif_pos hm']
      exact K.lift_comp _ (hb _ hm') q hq q' hq' _ (hy₀ _ hm') y hy y' hy' (eb _ hm') h.symm
  have hU : ∀ p ∈ L.pieces, ∀ q ∈ K.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ m, A.chart p.1 x = m →
      A.chart q.1 y = m → u p q x y * c m p x = e m q y := by
    rintro p hp q hq x hx y hy _ rfl h
    have hm := (hL1 p hp x hx).2
    simp only [c, e, if_pos hp, dif_pos hm]
    rw [hu' _ (ha _ hm) p hp q hq q hq _ (hz _ hm) x hx y hy y hy (ea _ hm)
      ((ea _ hm).trans h.symm) ((ea _ hm).trans h.symm), lift_self K hq hy, one_mul]
  have hC : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ m, A.chart p.1 x = m →
      A.chart q.1 y = m → L.lift p q x y * c m p x = c m q y := by
    rintro p hp q hq x hx y hy _ rfl h
    have hm := (hL1 p hp x hx).2
    simp only [c, if_pos hp, if_pos hq, dif_pos hm]
    exact L.lift_comp _ (ha _ hm) p hp q hq _ (hz _ hm) x hx y hy (ea _ hm) h.symm
  have hne : ∀ p ∈ L.pieces ∪ K.pieces, ∀ x ∈ p.2, c (A.chart p.1 x) p x ≠ 0 := by
    intro p hp x hx h0
    have h1 : ∀ {q : ℍ[ℝ]} {t : End3}, LiftsRotation q t → q ≠ 0 := fun h h' => by
      simpa [h'] using h.1
    by_cases hpL : p ∈ L.pieces
    · have hm := (hL1 p hpL x hx).2
      simp only [c, if_pos hpL, dif_pos hm] at h0
      exact h1 (L.liftsRotation _ (ha _ hm) p hpL _ (hz _ hm) x hx (ea _ hm)) h0
    have hpK := hp.resolve_left hpL
    have hm' := (hK1 p hpK x hx).2
    simp only [c, e, if_neg hpL] at h0
    split_ifs at h0 with hm
    · exact h1 (hu _ (ha _ hm) p hpK _ (hz _ hm) x hx (ea _ hm)) h0
    · exact h1 (K.liftsRotation _ (hb _ hm') p hpK _ (hy₀ _ hm') x hx (eb _ hm')) h0
  let v : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] := fun p q =>
    if p ∈ L.pieces then if q ∈ L.pieces then L.lift p q else u p q
    else if q ∈ L.pieces then fun x y => star (u q p y x) else K.lift p q
  have hv : ∀ p ∈ L.pieces ∪ K.pieces, ∀ q ∈ L.pieces ∪ K.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ m,
      A.chart p.1 x = m → A.chart q.1 y = m → v p q x y * c m p x = c m q y := by
    intro p hp q hq x hx y hy m h h'
    by_cases hpL : p ∈ L.pieces <;> by_cases hqL : q ∈ L.pieces <;>
      simp only [v, hpL, hqL, if_true, if_false]
    · exact hC p hpL q hqL x hx y hy m h h'
    · rw [hU p hpL q (hq.resolve_left hqL) x hx y hy m h h']
      simp only [c, if_neg hqL]
    · have hpK := hp.resolve_left hpL
      rw [show c m p x = e m p x from if_neg hpL, ← hU q hqL p hpK y hy x hx m h' h, ← mul_assoc,
        (unit_mul_star (hu q hqL p hpK y hy x hx (h'.trans h.symm)).1).2, one_mul]
    · rw [show c m p x = e m p x from if_neg hpL, show c m q y = e m q y from if_neg hqL]
      exact hE p (hp.resolve_left hpL) q (hq.resolve_left hqL) x hx y hy m h h'
  let L' : SpinLift P R :=
  { pieces := L.pieces ∪ K.pieces
    isOpen_piece := fun p hp => by
      rw [hR]
      rcases hp with hp | hp
      · exact ⟨(L.isOpen_piece p hp).1, fun x hx => ⟨(hL1 p hp x hx).1, Or.inl (hL1 p hp x hx).2⟩⟩
      · exact ⟨(K.isOpen_piece p hp).1, fun x hx => ⟨(hK1 p hp x hx).1, Or.inr (hK1 p hp x hx).2⟩⟩
    exists_piece := fun m hm => by
      rw [hR] at hm
      rcases hm with hm | hm
      · exact ⟨_, Or.inl (ha m hm), _, hz m hm, ea m hm⟩
      · exact ⟨_, Or.inr (hb m hm), _, hy₀ m hm, eb m hm⟩
    lift := v
    liftsRotation := fun p hp q hq x hx y hy h => by
      by_cases hpL : p ∈ L.pieces <;> by_cases hqL : q ∈ L.pieces <;>
        simp only [v, hpL, hqL, if_true, if_false]
      · exact L.liftsRotation p hpL q hqL x hx y hy h
      · exact hu p hpL q (hq.resolve_left hqL) x hx y hy h
      · have hpK := hp.resolve_left hpL
        rw [StrongMarking.transition_symm P (hL1 q hqL y hy).1 (hK1 p hpK x hx).1 h.symm]
        exact (lifts_star (hu q hqL p hpK y hy x hx h.symm)).1
      · exact K.liftsRotation p (hp.resolve_left hpL) q (hq.resolve_left hqL) x hx y hy h
    lift_comp := fun p hp q hq o ho x hx y hy z hz h h' => by
      refine mul_right_cancel₀ (hne p hp x hx) ?_
      rw [mul_assoc, hv p hp q hq x hx y hy _ rfl h.symm, hv p hp o ho x hx z hz _ rfl
        (h.trans h').symm, hv q hq o ho y hy z hz _ h.symm (h.trans h').symm]
    continuousOn_lift := fun p hp q hq U ψ hψ => by
      have hc : ∀ r ∈ {r ∈ U ∩ p.2 | ψ r ∈ q.2}, A.chart q.1 (ψ r) = A.chart p.1 r := fun r hr =>
        hψ.2.2.2.2 r hr.1.1
      by_cases hpL : p ∈ L.pieces <;> by_cases hqL : q ∈ L.pieces <;>
        simp only [v, hpL, hqL, if_true, if_false]
      · exact L.continuousOn_lift p hpL q hqL U ψ hψ
      · exact (hu'' p hpL q (hq.resolve_left hqL) U ψ hψ).mono fun r hr => ⟨hr.1, hr.2,
          (hL1 p hpL r hr.1.2).2, hc r hr ▸ (hK1 q (hq.resolve_left hqL) _ hr.2).2⟩
      · have hpK := hp.resolve_left hpL
        exact ((continuousOn_flip (fun y hy => (hL1 q hqL y hy).1) (fun x hx => (hK1 p hpK x hx).1)
          (hu'' q hqL p hpK) hψ).mono fun r hr => ⟨hr.1, hr.2, hc r hr ▸ (hL1 q hqL _ hr.2).2,
            (hK1 p hpK r hr.1.2).2⟩).star
      · exact K.continuousOn_lift p (hp.resolve_left hpL) q (hq.resolve_left hqL) U ψ hψ }
  refine ⟨L', subset_union_left, fun p hp q hq => by simp only [L', v, hp, hq, if_true],
    fun p q => if p ∈ L.pieces then u p q else K.lift p q, ?_, ?_, ?_⟩
  · intro p hp q hq x hx y hy h _
    rw [mul_one]
    by_cases hpL : p ∈ L.pieces <;> simp only [hpL, if_true, if_false]
    · exact hu p hpL q hq x hx y hy h
    · exact K.liftsRotation p (hp.resolve_left hpL) q hq x hx y hy h
  · have key : ∀ p ∈ L.pieces ∪ K.pieces, ∀ q ∈ K.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ m,
        A.chart p.1 x = m → A.chart q.1 y = m →
          (if p ∈ L.pieces then u p q else K.lift p q) x y * c m p x = e m q y := by
      intro p hp q hq x hx y hy m h h'
      by_cases hpL : p ∈ L.pieces <;> simp only [hpL, if_true, if_false]
      · exact hU p hpL q hq x hx y hy m h h'
      · rw [show c m p x = e m p x from if_neg hpL]
        exact hE p (hp.resolve_left hpL) q hq x hx y hy m h h'
    intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' h h' h'' _
    refine mul_right_cancel₀ (hne p hp x hx) ?_
    rw [mul_assoc, mul_assoc, key p hp q hq x hx y hy _ rfl h'.symm,
      hE q hq q' hq' y hy y' hy' _ h'.symm h''.symm]
    refine Eq.trans ?_ (key p' hp' q' hq' x' hx' y' hy' _ h.symm h''.symm)
    exact congrArg _ (hv p hp p' hp' x hx x' hx' _ rfl h.symm)
  · intro p hp q hq U ψ hψ
    by_cases hpL : p ∈ L.pieces <;> simp only [hpL, if_true, if_false]
    · exact (hu'' p hpL q hq U ψ hψ).mono fun r hr => ⟨hr.1, hr.2.1, (hL1 p hpL r hr.1.2).2,
        hr.2.2⟩
    · exact (K.continuousOn_lift p (hp.resolve_left hpL) q hq U ψ hψ).mono fun r hr =>
        ⟨hr.1, hr.2.1⟩

/-- The set of a lift has no singular points. -/
theorem disjoint_singular (L : SpinLift P R) : Disjoint R S := disjoint_left.2 fun m hm hS => by
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
  obtain ⟨h1, h2⟩ := ((L.isOpen_piece p hp).2 x hx).1
  exact (A.chart_mem_iff p.1 x h1).1 hS h2

/-- The set of a lift is open. -/
theorem isOpen_of_lift (L : SpinLift P R) : IsOpen R := isOpen_iff_mem_nhds.2 fun m hm => by
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
  obtain ⟨h1, h2⟩ := L.isOpen_piece p hp
  refine mem_of_superset ((A.isOpen_image p.1 p.2 h1 fun y hy => (h2 y hy).1.1).mem_nhds
    ⟨x, hx, rfl⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (h2 y hy).2

/-- **Being a marking can be seen near `w`.**  A lift that is isomorphic to a marking by `(U, w)`
off `w` in a neighbourhood of `w` is a marking. -/
theorem isMarking_of_isCompatible_near {L : SpinLift P (U \ (S ∪ w))}
    {L' : SpinLift P (U' \ (S ∪ w))} (hL : L.IsMarking U w) (hT : IsOpen T)
    (hTU : T ⊆ (U ∩ U') \ S) (hw : (w ∩ U') \ S ⊆ T)
    (h : L.IsCompatible L' (T \ w) fun _ _ => 1) : L'.IsMarking U' w := by
  refine ⟨rfl, fun m hm => ?_⟩
  have hmT := hw hm
  obtain ⟨⟨-, h1⟩, h2⟩ := hL.2 m ⟨⟨hm.1.1, (hTU hmT).1.1⟩, hm.2⟩
  refine ⟨⟨mem_of_superset (hT.mem_nhds hmT) fun x hx => ⟨(hTU hx).1.2, (hTU hx).2⟩, h1⟩,
    fun N hN hmN hNU K hK => ?_⟩
  obtain ⟨K', -, -, hK'⟩ := exists_innerLift K (hN.inter hT) inter_subset_left
  refine h2 (N ∩ T) (hN.inter hT) ⟨hmN, hmT⟩ (fun x hx => ⟨(hTU hx.2).1.1, (hTU hx.2).2⟩) K' ?_
  have hs : (N ∩ T) \ w ⊆ U' \ (S ∪ w) := fun x hx =>
    ⟨(hTU hx.1.2).1.2, fun h => h.elim (hTU hx.1.2).2 hx.2⟩
  have h3 := isCompatible_one_trans hs
    (isCompatible_mono (sdiff_subset_sdiff_left inter_subset_right) h)
    (isCompatible_mono (sdiff_subset_sdiff_left inter_subset_left) hK)
  exact isCompatible_one_trans (sdiff_subset.trans inter_subset_left) h3
    (isCompatible_mono sdiff_subset hK')

/-- **Markings restrict** to open subsets.  The pieces that lie over the subset are kept. -/
theorem exists_innerMarking {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w) (hU' : IsOpen U')
    (h : U' ⊆ U) : ∃ L' : SpinLift P (U' \ (S ∪ w)), L'.IsMarking U' w ∧
      (∀ p ∈ L.pieces, (∀ x ∈ p.2, A.chart p.1 x ∈ U') → p ∈ L'.pieces) ∧
      (∀ p ∈ L.pieces, ∀ q ∈ L.pieces, L'.lift p q = L.lift p q) ∧
        L.IsCompatible L' (U' \ (S ∪ w)) fun _ _ => 1 := by
  have ho : IsOpen (U' \ (S ∪ w)) := by
    rw [← inter_eq_left.2 h, inter_sdiff_assoc]
    exact hU'.inter (isOpen_of_lift L)
  obtain ⟨L', h1, h2, h3⟩ := exists_innerLift L ho (sdiff_subset_sdiff_left h)
  have hs : (U' ∩ interior (U \ S)) \ w ⊆ U' \ (S ∪ w) := fun x hx =>
    ⟨hx.1.1, fun hx' => hx'.elim (interior_subset hx.1.2).2 hx.2⟩
  exact ⟨L', isMarking_of_isCompatible_near hL (hU'.inter isOpen_interior)
    (fun x hx => ⟨⟨h hx.1, hx.1⟩, (interior_subset hx.2).2⟩)
    (fun m hm => ⟨hm.1.2, mem_interior_iff_mem_nhds.2 (hL.2 m ⟨⟨hm.1.1, h hm.1.2⟩, hm.2⟩).1.1⟩)
    (isCompatible_mono hs h3),
    fun p hp hx => h1 p hp fun x hxp => ⟨hx x hxp, ((L.isOpen_piece p hp).2 x hxp).2.2⟩, h2, h3⟩

/-- **Markings extend.**  A lift that agrees with a marking where both live extends it to a larger
set that has no more of `w`. -/
theorem exists_gluedMarking {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w)
    (K : SpinLift P R₁) (h : L.IsCompatible K ((U \ (S ∪ w)) ∩ R₁) fun _ _ => 1) (hU : U ⊆ U')
    (hR : U' \ (S ∪ w) = U \ (S ∪ w) ∪ R₁) (hw : w ∩ U' ⊆ U) :
    ∃ L' : SpinLift P (U' \ (S ∪ w)), L'.IsMarking U' w ∧ L.pieces ⊆ L'.pieces ∧
      (∀ p ∈ L.pieces, ∀ q ∈ L.pieces, L'.lift p q = L.lift p q) ∧
        L'.IsCompatible K R₁ fun _ _ => 1 := by
  obtain ⟨L', h1, h2, h3⟩ := exists_gluedLift L K h hR
  exact ⟨L', isMarking_of_isCompatible_near hL isOpen_interior
    (fun x hx => ⟨⟨(interior_subset hx).1, hU (interior_subset hx).1⟩, (interior_subset hx).2⟩)
    (fun m hm => mem_interior_iff_mem_nhds.2 (hL.2 m ⟨⟨hm.1.1, hw hm.1⟩, hm.2⟩).1.1)
    (isCompatible_one_symm (isCompatible_of_pieces_subset h1 h2 _)), h1, h2, h3⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Lifts over simply connected sets** are isomorphic. -/
theorem isCompatible_of_simplyConnected (L : SpinLift P R) (L' : SpinLift P R') (hT : IsOpen T)
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] (hR : T ⊆ R) (hR' : T ⊆ R') :
    L.IsCompatible L' T fun _ _ => 1 := by
  let O : Opens M := ⟨T, hT⟩
  have hO : Disjoint (O : Set M) S := (disjoint_singular L).mono_left hR
  have : SimplyConnectedSpace O := ‹SimplyConnectedSpace T›
  have : LocallyPathConnectedSpace O := ‹LocallyPathConnectedSpace T›
  have : SimplyConnectedSpace (univ : Set O) :=
    (Homeomorph.Set.univ O).toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace (univ : Set O) := isOpen_univ.locallyPathConnectedSpace
  obtain ⟨u, hu⟩ := exists_isComparison_of_simplyConnected (openLift hO L) (openLift hO L')
    (O := univ) isOpen_univ (fun m _ => hR m.2) fun m _ => hR' m.2
  have h := isCompatible_of_openLift (hO := hO) (L := L) (L' := L') (T := univ)
    (τ := fun _ _ => 1) (isCompatible_one_iff.2 ⟨u, hu⟩)
  rwa [univ_inter] at h

/-- **Isomorphisms glue** over two open sets that meet in a connected set. -/
theorem isCompatible_union {L : SpinLift P R} {L' : SpinLift P R'} (hT₁ : IsOpen T₁)
    (hT₂ : IsOpen T₂) (hR : T₁ ∪ T₂ ⊆ R) (hR' : T₁ ∪ T₂ ⊆ R') (hc : IsPreconnected (T₁ ∩ T₂))
    (h₁ : L.IsCompatible L' T₁ fun _ _ => 1) (h₂ : L.IsCompatible L' T₂ fun _ _ => 1) :
    L.IsCompatible L' (T₁ ∪ T₂) fun _ _ => 1 := by
  let O : Opens M := ⟨T₁ ∪ T₂, hT₁.union hT₂⟩
  have hO : Disjoint (O : Set M) S := (disjoint_singular L).mono_left hR
  let V : Bool → Set O := fun a => ((↑) : O → M) ⁻¹' cond a T₁ T₂
  have hV : ∀ a, IsOpen (V a) := fun a => by
    cases a
    exacts [hT₂.preimage continuous_subtype_val, hT₁.preimage continuous_subtype_val]
  have h : ∀ a, ∃ u, IsComparison (openLift hO L) (openLift hO L') (V a) u := fun a => by
    refine isCompatible_one_iff.1 (isCompatible_openLift (τ := fun _ _ => 1) ?_)
    cases a
    exacts [isCompatible_mono inter_subset_left h₂, isCompatible_mono inter_subset_left h₁]
  choose u hu using h
  obtain ⟨ε, hε, hε', hεu⟩ := ((hu true).mono (inter_subset_left :
    V true ∩ V false ⊆ _)).exists_relSign ((hu false).mono inter_subset_right)
      (fun m _ => hR m.2) fun m _ => hR' m.2
  have hp : IsPreconnected (V true ∩ V false) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    convert hc using 1
    ext m
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hm => ⟨⟨m, Or.inl hm.1⟩, hm, rfl⟩⟩
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧ ∀ m ∈ V true ∩ V false, ε m = k := by
    rcases (V true ∩ V false).eq_empty_or_nonempty with e | ⟨m, hm⟩
    · exact ⟨1, Or.inl rfl, by simp [e]⟩
    · exact ⟨ε m, hε' m hm, fun m' hm' => sign_eq_of_isPreconnected hp hε hε' hm' hm⟩
  have key : ∀ p ∈ (openLift hO L).pieces, ∀ q ∈ (openLift hO L').pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      (openAtlas A O hO).chart p.1 x = (openAtlas A O hO).chart q.1 y →
        (openAtlas A O hO).chart p.1 x ∈ V true ∩ V false → k • u false p q x y = u true p q x y :=
    fun p hp q hq x hx y hy e hm => by
      rw [hεu p hp q hq x hx y hy e hm, hk' _ hm, smul_smul]
      rcases hk with rfl | rfl <;> simp
  obtain ⟨w, hw⟩ := exists_isComparison_glue (T := univ) hV (fun m _ => mem_iUnion.2 <| by
      rcases m.2 with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩])
    (v := fun a => cond a (u true) fun p q x y => k • u false p q x y) (fun a => by
      cases a
      · exact ((hu false).smul (ε := fun _ => k) continuousOn_const fun _ _ => hk).mono
          inter_subset_right
      · exact (hu true).mono inter_subset_right) fun a b p hp q hq x hx y hy e hm => by
    cases a <;> cases b
    · rfl
    · exact key p hp q hq x hx y hy e ⟨hm.2, hm.1.2⟩
    · exact (key p hp q hq x hx y hy e ⟨hm.1.2, hm.2⟩).symm
    · rfl
  have h := isCompatible_of_openLift (hO := hO) (L := L) (L' := L') (T := univ)
    (τ := fun _ _ => 1) (isCompatible_one_iff.2 ⟨w, hw⟩)
  rwa [univ_inter] at h

/-- **Isomorphisms extend** over a simply connected open set that meets the old one in a connected
set. -/
theorem isCompatible_union_of_simplyConnected {Q : BifoldBundle A} {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) {L : SpinLift P R} {L' : SpinLift Q R'} (hT₁ : IsOpen T₁)
    (hT₂ : IsOpen T₂) [SimplyConnectedSpace T₂] [LocallyPathConnectedSpace T₂] (hR : T₁ ∪ T₂ ⊆ R)
    (hR' : T₁ ∪ T₂ ⊆ R') (hc : IsPreconnected (T₁ ∩ T₂)) (h : L.IsCompatible L' T₁ τ) :
    L.IsCompatible L' (T₁ ∪ T₂) τ := by
  have hτ' := isBundleIso_star hτ
  obtain ⟨K, hK⟩ := exists_spinPush hτ' L'
  have h1 := isCompatible_trans hτ' (subset_union_left.trans hR') h
    (isCompatible_mono (subset_union_left.trans hR') hK)
  have h2 := isCompatible_union hT₁ hT₂ hR hR' hc (isCompatible_congr h1 fun i x hx =>
    (hτ.2.1 i x hx).1) (isCompatible_of_simplyConnected L K hT₂ (subset_union_right.trans hR)
      (subset_union_right.trans hR'))
  have h3 : K.IsCompatible L' R' τ := by simpa using isCompatible_symm hτ' hK
  simpa using isCompatible_trans hτ hR' h2 (isCompatible_mono hR' h3)

end GaugeAnalysis.Marking

end
