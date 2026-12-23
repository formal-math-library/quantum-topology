/-
Isomorphisms of two lifts of one bundle to SU(2), read in local sections of the charts.
-/
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection

/-!
# Comparisons of lifts

Two lifts of one bundle over a set are compatible there for the identity when there are unit
quaternions over the changes of frames between their pieces that commute with the lifts.  Such a
comparison is determined near each point by its values at one pair of sections through pieces, so
comparisons can be composed, inverted and glued, and two of them differ by a locally constant sign.

## Main results

* `GaugeAnalysis.Marking.IsComparison`: the comparisons, with
  `GaugeAnalysis.Marking.isCompatible_one_iff`.
* `GaugeAnalysis.Marking.IsComparison.of_sections`: continuity is checked on one pair of sections.
* `GaugeAnalysis.Marking.exists_isComparison_nhds`: comparisons exist near each point.
* `GaugeAnalysis.Marking.IsComparison.exists_comp`, `GaugeAnalysis.Marking.IsComparison.symm`: the
  composites and inverses.
* `GaugeAnalysis.Marking.IsComparison.exists_relSign`: the relative sign of two comparisons.
* `GaugeAnalysis.Marking.exists_isComparison_glue`: gluing.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb FarTopology.Excision GaugeAnalysis.MarkedExamples

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A}
  {R R' R'' T : Set M} {L : SpinLift P R} {L' : SpinLift P R'} {L'' : SpinLift P R''}

/-- A comparison of two lifts of one bundle over the set `T`: quaternions over the changes of
frames between their pieces that commute with the lifts and are continuous along the changes of
charts. -/
structure IsComparison (L : SpinLift P R) (L' : SpinLift P R') (T : Set M)
    (u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]) : Prop where
  /-- The quaternions lie over the changes of frames. -/
  liftsRotation : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
    A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
      LiftsRotation (u p q x y) (P.transition p.1 q.1 x y)
  /-- They commute with the two lifts. -/
  comp_lift : ∀ p ∈ L.pieces, ∀ p' ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ q' ∈ L'.pieces,
    ∀ x ∈ p.2, ∀ x' ∈ p'.2, ∀ y ∈ q.2, ∀ y' ∈ q'.2, A.chart p.1 x = A.chart p'.1 x' →
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart q'.1 y' → A.chart p.1 x ∈ T →
        u p' q' x' y' * L.lift p p' x x' = L'.lift q q' y y' * u p q x y
  /-- They are continuous along the changes of charts. -/
  continuousOn : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ U ψ, A.IsLift p.1 q.1 U ψ →
    ContinuousOn (fun r => u p q r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T}

/-- Two lifts are compatible for the identity when there is a comparison. -/
theorem isCompatible_one_iff :
    SpinLift.IsCompatible L L' T (fun _ _ => 1) ↔ ∃ u, IsComparison L L' T u := by
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨u, fun p hp q hq x hx y hy e hT => by simpa using h1 p hp q hq x hx y hy e hT, h2, h3⟩
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨u, fun p hp q hq x hx y hy e hT => by simpa using h1 p hp q hq x hx y hy e hT, h2, h3⟩

/-- A unit quaternion is cancelled by its conjugate. -/
theorem eq_mul_star_of_mul_eq {a b c : ℍ[ℝ]} (hb : ‖b‖ = 1) (h : a * b = c) : a = c * star b := by
  rw [← h, mul_assoc, (ParallelFrame.unit_mul_star hb).1, mul_one]

/-- A lift compares with itself. -/
theorem isComparison_self (L : SpinLift P R) : IsComparison L L R L.lift where
  liftsRotation p hp q hq x hx y hy e _ := L.liftsRotation p hp q hq x hx y hy e
  comp_lift p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ := by
    rw [L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
      L.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' (e'.symm.trans e'')]
  continuousOn p hp q hq U ψ h :=
    (L.continuousOn_lift p hp q hq U ψ h).mono fun _ hr => ⟨hr.1, hr.2.1⟩

/-- A comparison restricts. -/
theorem IsComparison.mono {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n →
    Coord n → ℍ[ℝ]} (h : IsComparison L L' T u) {T' : Set M} (hT : T' ⊆ T) :
    IsComparison L L' T' u where
  liftsRotation p hp q hq x hx y hy e hm := h.liftsRotation p hp q hq x hx y hy e (hT hm)
  comp_lift p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm :=
    h.comp_lift p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' (hT hm)
  continuousOn p hp q hq U ψ hψ :=
    (h.continuousOn p hp q hq U ψ hψ).mono fun _ hr => ⟨hr.1, hr.2.1, hT hr.2.2⟩

/-- A section with the given chart gives back the point. -/
theorem ChartSection.chart_eq (σ : ChartSection A) {i : A.Index} (hi : σ.index = i) {m : M}
    (hm : m ∈ σ.baseSet) : A.chart i (σ.toFun m) = m :=
  hi ▸ σ.chart_toFun m hm

/-- The piece `p` and the section `σ` present the point `m` in the lift `L`. -/
structure Presents (L : SpinLift P R) (p : A.Index × Set (Coord n)) (σ : ChartSection A) (m : M) :
    Prop where
  /-- The piece is one of the lift. -/
  mem_pieces : p ∈ L.pieces
  /-- The section is one of the chart of the piece. -/
  index_eq : σ.index = p.1
  /-- The point is in the set of the section. -/
  mem_baseSet : m ∈ σ.baseSet
  /-- The section passes through the piece. -/
  toFun_mem : σ.toFun m ∈ p.2

/-- A presented point is read back by the chart. -/
theorem Presents.chart_eq {p : A.Index × Set (Coord n)} {σ : ChartSection A} {m : M}
    (h : Presents L p σ m) : A.chart p.1 (σ.toFun m) = m :=
  σ.chart_eq h.index_eq h.mem_baseSet

/-- A presentation persists near the point. -/
theorem Presents.eventually {p : A.Index × Set (Coord n)} {σ : ChartSection A} {m : M}
    (h : Presents L p σ m) : ∀ᶠ m' in 𝓝 m, Presents L p σ m' := by
  filter_upwards [σ.isOpen_baseSet.mem_nhds h.mem_baseSet,
    (σ.continuousAt_toFun h.mem_baseSet).preimage_mem_nhds
      ((L.isOpen_piece p h.mem_pieces).1.mem_nhds h.toFun_mem)] with m' h1 h2
  exact ⟨h.mem_pieces, h.index_eq, h1, h2⟩

/-- A presented point lies in the set of the lift. -/
theorem Presents.mem {p : A.Index × Set (Coord n)} {σ : ChartSection A} {m : M}
    (h : Presents L p σ m) : m ∈ R :=
  h.chart_eq ▸ ((L.isOpen_piece p h.mem_pieces).2 _ h.toFun_mem).2

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Through each point of a piece goes a presentation, whose section inverts the chart near it. -/
theorem exists_presents (L : SpinLift P R) {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces)
    {x : Coord n} (hx : x ∈ p.2) :
    ∃ σ : ChartSection A, Presents L p σ (A.chart p.1 x) ∧ σ.toFun (A.chart p.1 x) = x ∧
      ∀ᶠ r in 𝓝 x, A.chart p.1 r ∈ σ.baseSet ∧ σ.toFun (A.chart p.1 r) = r := by
  obtain ⟨σ, hσ, hm, hx', W, hW, -, hWσ⟩ :=
    exists_injOn_chartSection p.1 ((L.isOpen_piece p hp).2 x hx).1.1
  exact ⟨σ, ⟨hp, hσ, hm, hx'.symm ▸ hx⟩, hx', eventually_of_mem hW hWσ⟩

/-- Every point of the set of a lift is presented. -/
theorem exists_presents_of_mem (L : SpinLift P R) {m : M} (hm : m ∈ R) :
    ∃ p σ, Presents L p σ m := by
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
  obtain ⟨σ, hσ, -⟩ := exists_presents L hp hx
  exact ⟨p, σ, hσ⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A section composed with a chart is a change of charts. -/
theorem ChartSection.isLift (σ : ChartSection A) (i : A.Index) :
    A.IsLift i σ.index (A.domain i ∩ A.chart i ⁻¹' σ.baseSet)
      (σ.toFun ∘ A.chart i) := by
  refine ⟨(A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) σ.isOpen_baseSet,
    inter_subset_left, fun r hr => σ.mapsTo hr.2, fun r hr => ?_,
    fun r hr => σ.chart_toFun _ hr.2⟩
  exact (contMDiffAt_iff_contDiffAt.1 ((σ.contMDiffOn_toFun.contMDiffAt
    (σ.isOpen_baseSet.mem_nhds hr.2)).comp r
      (A.contMDiffAt_chart i r hr.1 (isFree_of_mem_domain hr.1)))).contDiffWithinAt

variable {u u' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A comparison is continuous read in presentations. -/
theorem IsComparison.continuousWithinAt (h : IsComparison L L' T u)
    {p q : A.Index × Set (Coord n)} {σ τ : ChartSection A} {m : M} (hσ : Presents L p σ m)
    (hτ : Presents L' q τ m) (hm : m ∈ T) :
    ContinuousWithinAt (fun m' => u p q (σ.toFun m') (τ.toFun m')) T m := by
  have hlift := τ.isLift (A := A) p.1
  rw [hτ.index_eq] at hlift
  have hc := h.continuousOn p hσ.mem_pieces q hτ.mem_pieces _ _ hlift
  have hev := hσ.eventually.and hτ.eventually
  obtain ⟨N, hN, hNo, hmN⟩ := eventually_nhds_iff.1 hev
  refine (continuousWithinAt_inter (hNo.mem_nhds hmN)).1 ?_
  have hmem : ∀ m' ∈ T ∩ N, σ.toFun m' ∈ {r ∈ (A.domain p.1 ∩ A.chart p.1 ⁻¹' τ.baseSet) ∩ p.2 |
      (τ.toFun ∘ A.chart p.1) r ∈ q.2 ∧ A.chart p.1 r ∈ T} := fun m' hm' => by
    obtain ⟨h1, h2⟩ := hN m' hm'.2
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, Function.comp_apply, h1.chart_eq]
    exact ⟨⟨⟨((L.isOpen_piece p h1.mem_pieces).2 _ h1.toFun_mem).1.1, h2.mem_baseSet⟩,
      h1.toFun_mem⟩, h2.toFun_mem, hm'.1⟩
  refine ((hc _ (hmem m ⟨hm, hmN⟩)).comp (σ.continuousAt_toFun hσ.mem_baseSet).continuousWithinAt
    hmem).congr (fun m' hm' => ?_) ?_
  · simp only [Function.comp_apply, (hN m' hm'.2).1.chart_eq]
  · simp only [Function.comp_apply, hσ.chart_eq]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The value of a comparison at any pair of points over a point from that at one pair. -/
theorem IsComparison.eq_lift_mul (h : IsComparison L L' T u)
    {p p' q q' : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) (hp' : p' ∈ L.pieces)
    (hq : q ∈ L'.pieces) (hq' : q' ∈ L'.pieces) {x x' y y' : Coord n} (hx : x ∈ p.2)
    (hx' : x' ∈ p'.2) (hy : y ∈ q.2) (hy' : y' ∈ q'.2) (e : A.chart p.1 x = A.chart p'.1 x')
    (e' : A.chart p.1 x = A.chart q.1 y) (e'' : A.chart p.1 x = A.chart q'.1 y')
    (hT : A.chart p.1 x ∈ T) :
    u p' q' x' y' = L'.lift q q' y y' * u p q x y * star (L.lift p p' x x') :=
  eq_mul_star_of_mul_eq (L.liftsRotation p hp p' hp' x hx x' hx' e).1
    (h.comp_lift p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT)

/-- **Continuity on one pair of sections.**  Quaternions over the changes of frames that commute
with the lifts are a comparison when at each point they are continuous read in one pair of
presentations. -/
theorem IsComparison.of_sections
    (h1 : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
        LiftsRotation (u p q x y) (P.transition p.1 q.1 x y))
    (h2 : ∀ p ∈ L.pieces, ∀ p' ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ q' ∈ L'.pieces,
      ∀ x ∈ p.2, ∀ x' ∈ p'.2, ∀ y ∈ q.2, ∀ y' ∈ q'.2, A.chart p.1 x = A.chart p'.1 x' →
        A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart q'.1 y' → A.chart p.1 x ∈ T →
          u p' q' x' y' * L.lift p p' x x' = L'.lift q q' y y' * u p q x y)
    (h3 : ∀ m ∈ T, m ∈ R → m ∈ R' → ∃ p σ q τ, Presents L p σ m ∧ Presents L' q τ m ∧
      ContinuousWithinAt (fun m' => u p q (σ.toFun m') (τ.toFun m')) T m) :
    IsComparison L L' T u := by
  refine ⟨h1, h2, fun p' hp' q' hq' U ψ hψ r₀ hr₀ => ?_⟩
  obtain ⟨⟨hU, hx'⟩, hy', hT⟩ := hr₀
  set m := A.chart p'.1 r₀ with hm
  have hψc : A.chart q'.1 (ψ r₀) = m := hψ.2.2.2.2 r₀ hU
  obtain ⟨σ', hσ', -, hσ'r⟩ := exists_presents L hp' hx'
  obtain ⟨τ', hτ', -, hτ'r⟩ := exists_presents L' hq' hy'
  rw [hψc] at hτ'
  obtain ⟨p, σ, q, τ, hσ, hτ, hc⟩ := h3 m hT hσ'.mem hτ'.mem
  have c1 := (isComparison_self L).continuousWithinAt hσ hσ' hσ'.mem
  have c2 := (isComparison_self L').continuousWithinAt hτ hτ' hτ'.mem
  have hF : ContinuousWithinAt (fun m' => L'.lift q q' (τ.toFun m') (τ'.toFun m') *
      u p q (σ.toFun m') (τ.toFun m') * star (L.lift p p' (σ.toFun m') (σ'.toFun m'))) T m :=
    ((c2.continuousAt ((isOpen_range L').mem_nhds hτ'.mem)).continuousWithinAt.mul hc).mul
      (c1.continuousAt ((isOpen_range L).mem_nhds hσ'.mem)).continuousWithinAt.star
  have hch : ContinuousAt (A.chart p'.1) r₀ :=
    (A.continuousOn_chart p'.1).continuousAt
      ((A.isOpen_domain p'.1).mem_nhds ((L.isOpen_piece p' hp').2 r₀ hx').1.1)
  have hψat : ContinuousAt ψ r₀ := hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hU)
  refine (hF.comp (t := T) hch.continuousWithinAt fun r hr => hr.2.2).congr_of_eventuallyEq
    (?_ : ∀ᶠ r in 𝓝[_] r₀, _) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hσ'r,
      mem_nhdsWithin_of_mem_nhds (hch.eventually (hσ.eventually.and hτ.eventually)),
      mem_nhdsWithin_of_mem_nhds (hψat.eventually hτ'r)] with r hr hr' hrP hrψ
    obtain ⟨⟨hrU, hrx⟩, hry, hrT⟩ := hr
    obtain ⟨hpσ, hqτ⟩ := hrP
    have hs : σ'.toFun (A.chart p'.1 r) = r := hr'.2
    have ht : τ'.toFun (A.chart p'.1 r) = ψ r := hψ.2.2.2.2 r hrU ▸ hrψ.2
    simp only [Function.comp_apply, hs, ht]
    exact eq_mul_star_of_mul_eq (L.liftsRotation p hpσ.mem_pieces p' hp' _ hpσ.toFun_mem r hrx
      hpσ.chart_eq).1 (h2 p hpσ.mem_pieces p' hp' q hqτ.mem_pieces q' hq' _ hpσ.toFun_mem r hrx _
        hqτ.toFun_mem (ψ r) hry hpσ.chart_eq (hpσ.chart_eq.trans hqτ.chart_eq.symm)
        (hpσ.chart_eq.trans (hψ.2.2.2.2 r hrU).symm) (hpσ.chart_eq.symm ▸ hrT))
  · have hs : σ'.toFun m = r₀ := hσ'r.self_of_nhds.2
    have ht : τ'.toFun m = ψ r₀ := hψc ▸ hτ'r.self_of_nhds.2
    simp only [Function.comp_apply, ← hm, hs, ht]
    exact eq_mul_star_of_mul_eq (L.liftsRotation p hσ.mem_pieces p' hp' _ hσ.toFun_mem r₀ hx'
      hσ.chart_eq).1 (h2 p hσ.mem_pieces p' hp' q hτ.mem_pieces q' hq' _ hσ.toFun_mem r₀ hx' _
        hτ.toFun_mem (ψ r₀) hy' hσ.chart_eq (hσ.chart_eq.trans hτ.chart_eq.symm)
        (hσ.chart_eq.trans hψc.symm) (hσ.chart_eq.symm ▸ hT))

/-- **Comparisons near a point.**  Two lifts have a comparison near each point of their sets. -/
theorem exists_isComparison_nhds (L : SpinLift P R) (L' : SpinLift P R') {m : M} (hm : m ∈ R)
    (hm' : m ∈ R') : ∃ N u, IsOpen N ∧ m ∈ N ∧ IsComparison L L' N u := by
  classical
  obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L hm
  obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' hm'
  obtain ⟨O, hO, hOo, hmO⟩ := eventually_nhds_iff.1 (hσ.eventually.and hτ.eventually)
  obtain ⟨N, c, hNo, hmN, hNO, hc, hcl⟩ := exists_continuousOn_lifts hOo (f := cocycle P τ σ)
    (fun m' h => (contMDiffAt_cocycle (hO m' h).2.mem_baseSet
      (hO m' h).1.mem_baseSet).continuousAt.continuousWithinAt)
    (fun m' h => isRotation_cocycle (hO m' h).2.mem_baseSet (hO m' h).1.mem_baseSet) hmO
  refine ⟨N, fun p' q' x' y' => L'.lift q q' (τ.toFun (A.chart p'.1 x')) y' *
    c (A.chart p'.1 x') * star (L.lift p p' (σ.toFun (A.chart p'.1 x')) x'), hNo, hmN,
    IsComparison.of_sections (fun p' hp' q' hq' x' hx' y' hy' e hT => ?_)
      (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ e e' e'' hT => ?_)
      fun m' hmN' hR hR' => ?_⟩
  · obtain ⟨h1, h2⟩ := hO _ (hNO hT)
    have hl := ParallelFrame.lifts_mul (ParallelFrame.lifts_mul
      (L'.liftsRotation q h2.mem_pieces q' hq' _ h2.toFun_mem y' hy' (h2.chart_eq.trans e))
      (hcl _ hT)) (ParallelFrame.lifts_star
        (L.liftsRotation p h1.mem_pieces p' hp' _ h1.toFun_mem x' hx' h1.chart_eq)).1
    have hr1 := ((L.isOpen_piece p h1.mem_pieces).2 _ h1.toFun_mem).1
    have hr2 := ((L'.isOpen_piece q h2.mem_pieces).2 _ h2.toFun_mem).1
    have hr' := ((L.isOpen_piece p' hp').2 x' hx').1
    have hs : star (P.transition p.1 p'.1 (σ.toFun (A.chart p'.1 x')) x') =
        P.transition p'.1 p.1 x' (σ.toFun (A.chart p'.1 x')) :=
      ParallelFrame.eq_of_lifts
        (ParallelFrame.lifts_star (L.liftsRotation p h1.mem_pieces p' hp' _ h1.toFun_mem x' hx'
          h1.chart_eq)).1
        (by
          have h := L.liftsRotation p' hp' p h1.mem_pieces x' hx' _ h1.toFun_mem h1.chart_eq.symm
          rwa [eq_mul_star_of_mul_eq (L.liftsRotation p h1.mem_pieces p' hp' _ h1.toFun_mem x' hx'
              h1.chart_eq).1 (L.lift_comp p h1.mem_pieces p' hp' p h1.mem_pieces _ h1.toFun_mem x'
                hx' _ h1.toFun_mem h1.chart_eq h1.chart_eq.symm),
            lift_self L h1.mem_pieces h1.toFun_mem, one_mul] at h)
    rw [hs, cocycle, h1.index_eq, h2.index_eq,
      P.transition_comp _ _ _ _ _ _ hr1 hr2 ((L'.isOpen_piece q' hq').2 y' hy').1
        (h1.chart_eq.trans h2.chart_eq.symm) (h2.chart_eq.trans e),
      P.transition_comp _ _ _ _ _ _ hr' hr1 ((L'.isOpen_piece q' hq').2 y' hy').1
        h1.chart_eq.symm (h1.chart_eq.trans e)] at hl
    exact hl
  · obtain ⟨h1, h2⟩ := hO _ (hNO hT)
    simp only [← e]
    rw [← L.lift_comp p h1.mem_pieces p₁ hp₁ p₂ hp₂ _ h1.toFun_mem x₁ hx₁ x₂ hx₂ h1.chart_eq e,
      ← L'.lift_comp q h2.mem_pieces q₁ hq₁ q₂ hq₂ _ h2.toFun_mem y₁ hy₁ y₂ hy₂
        (h2.chart_eq.trans e') (e'.symm.trans e''), star_mul]
    simp only [mul_assoc]
    rw [(ParallelFrame.unit_mul_star (L.liftsRotation p₁ hp₁ p₂ hp₂ x₁ hx₁ x₂ hx₂ e).1).2,
      mul_one]
  · obtain ⟨h1, h2⟩ := hO m' (hNO hmN')
    refine ⟨p, σ, q, τ, h1, h2, (hc m' hmN').congr (fun z hz => ?_) ?_⟩
    · obtain ⟨g1, g2⟩ := hO z (hNO hz)
      simp only [g1.chart_eq, lift_self L' g2.mem_pieces g2.toFun_mem,
        lift_self L g1.mem_pieces g1.toFun_mem, star_one, one_mul, mul_one]
    · simp only [h1.chart_eq, lift_self L' h2.mem_pieces h2.toFun_mem,
        lift_self L h1.mem_pieces h1.toFun_mem, star_one, one_mul, mul_one]

/-- **Inverse.**  A comparison has an inverse. -/
theorem IsComparison.symm (h : IsComparison L L' T u) :
    IsComparison L' L T (fun q p y x => star (u p q x y)) := by
  refine IsComparison.of_sections
    (fun q hq p hp y hy x hx e hT => ?_)
    (fun q hq q' hq' p hp p' hp' y hy y' hy' x hx x' hx' e e' e'' hT => ?_)
    fun m hT hm' hm => ?_
  · have h0 := (ParallelFrame.lifts_star
      (h.liftsRotation p hp q hq x hx y hy e.symm (e ▸ hT))).1
    have hr := ((L.isOpen_piece p hp).2 x hx).1
    have hr' := ((L'.isOpen_piece q hq).2 y hy).1
    have hs : star (P.transition p.1 q.1 x y) = P.transition q.1 p.1 y x :=
      left_inv_eq_right_inv (P.isRotation _ _ _ _ hr hr' e.symm).1
        (by rw [P.transition_comp _ _ _ _ _ _ hr' hr hr' e e.symm, P.transition_self _ _ hr'])
    rwa [hs] at h0
  · have k := h.eq_lift_mul hp hp' hq hq' hx hx' hy hy' (e'.symm.trans e'') e'.symm
      (e'.symm.trans e) (e' ▸ hT)
    simp only [k, star_mul, star_star, mul_assoc]
    rw [(ParallelFrame.unit_mul_star (L'.liftsRotation q hq q' hq' y hy y' hy' e).1).2, mul_one]
  · obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' hm'
    obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L hm
    exact ⟨q, τ, p, σ, hτ, hσ, (h.continuousWithinAt hσ hτ hT).star⟩

/-- **Composite.**  Comparisons compose over a set inside that of the middle lift, and the value
of the composite is the product of the values at any point of the middle lift in between. -/
theorem IsComparison.exists_comp (h : IsComparison L L' T u) (h' : IsComparison L' L'' T u')
    (hT : T ⊆ R') : ∃ v, IsComparison L L'' T v ∧
      ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ o ∈ L''.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ z ∈ o.2,
        A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart o.1 z → A.chart p.1 x ∈ T →
          v p o x z = u' q o y z * u p q x y := by
  classical
  have hex : ∀ m, ∃ b : (A.Index × Set (Coord n)) × Coord n,
      (m ∈ T → b.1 ∈ L'.pieces ∧ b.2 ∈ b.1.2 ∧ A.chart b.1.1 b.2 = m) ∨ m ∉ R' := fun m => by
    by_cases hm : m ∈ R'
    · obtain ⟨p, hp, x, hx, e⟩ := L'.exists_piece m hm
      exact ⟨(p, x), Or.inl fun _ => ⟨hp, hx, e⟩⟩
    · by_cases hne : R'.Nonempty
      · obtain ⟨p, -, x, -, -⟩ := L'.exists_piece _ hne.choose_spec
        exact ⟨(p, x), Or.inr hm⟩
      · obtain ⟨i, x, -, -⟩ := A.exists_chart m
        exact ⟨((i, ∅), x), Or.inr hm⟩
  choose b hb' using hex
  have hb : ∀ m ∈ T, (b m).1 ∈ L'.pieces ∧ (b m).2 ∈ (b m).1.2 ∧
      A.chart (b m).1.1 (b m).2 = m :=
    fun m hm => ((hb' m).resolve_right fun hn => hn (hT hm)) hm
  let v : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] :=
    fun p o x z => u' (b (A.chart p.1 x)).1 o (b (A.chart p.1 x)).2 z *
      u p (b (A.chart p.1 x)).1 x (b (A.chart p.1 x)).2
  have hind : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ o ∈ L''.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ z ∈ o.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart o.1 z → A.chart p.1 x ∈ T →
      v p o x z = u' q o y z * u p q x y := fun p hp q hq o ho x hx y hy z hz e e' hm => by
    obtain ⟨g1, g2, g3⟩ := hb _ hm
    have k1 := h.eq_lift_mul hp hp hq g1 hx hx hy g2 rfl e g3.symm hm
    have k2 := h'.comp_lift q hq _ g1 o ho o ho y hy _ g2 z hz z hz (e.symm.trans g3.symm)
      (e.symm.trans e') (e.symm.trans e') (e ▸ hm)
    rw [lift_self L'' ho hz, one_mul] at k2
    rw [lift_self L hp hx, star_one, mul_one] at k1
    simp only [v]
    rw [k1, ← mul_assoc, k2]
  refine ⟨v, IsComparison.of_sections (fun p hp o ho x hx z hz e hm => ?_)
    (fun p hp p' hp' o ho o' ho' x hx x' hx' z hz z' hz' e e' e'' hm => ?_)
    fun m hm hR hR'' => ?_, hind⟩
  · obtain ⟨g1, g2, g3⟩ := hb _ hm
    have := ParallelFrame.lifts_mul (h'.liftsRotation _ g1 o ho _ g2 z hz (g3.trans e)
      (g3.symm ▸ hm)) (h.liftsRotation p hp _ g1 x hx _ g2 g3.symm hm)
    rwa [P.transition_comp _ _ _ _ _ _ ((L.isOpen_piece p hp).2 x hx).1
      ((L'.isOpen_piece _ g1).2 _ g2).1 ((L''.isOpen_piece o ho).2 z hz).1 g3.symm
      (g3.trans e)] at this
  · obtain ⟨g1, g2, g3⟩ := hb _ hm
    rw [hind p hp _ g1 o ho x hx _ g2 z hz g3.symm e' hm,
      hind p' hp' _ g1 o' ho' x' hx' _ g2 z' hz' (e.symm.trans g3.symm) (e.symm.trans e'')
        (e ▸ hm)]
    have k1 := h.comp_lift p hp p' hp' _ g1 _ g1 x hx x' hx' _ g2 _ g2 e g3.symm g3.symm hm
    rw [lift_self L' g1 g2, one_mul] at k1
    have k2 := h'.comp_lift _ g1 _ g1 o ho o' ho' _ g2 _ g2 z hz z' hz' rfl (g3.trans e')
      (g3.trans e'') (g3.symm ▸ hm)
    rw [lift_self L' g1 g2, mul_one] at k2
    rw [mul_assoc, k1, k2, mul_assoc]
  · obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L hR
    obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' (hT hm)
    obtain ⟨o, θ, hθ⟩ := exists_presents_of_mem L'' hR''
    refine ⟨p, σ, o, θ, hσ, hθ, ((h'.continuousWithinAt hτ hθ hm).mul
      (h.continuousWithinAt hσ hτ hm)).congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hσ.eventually.and (hτ.eventually.and hθ.eventually))] with z hz hz'
      obtain ⟨k1, k2, k3⟩ := hz'
      exact hind p k1.mem_pieces q k2.mem_pieces o k3.mem_pieces _ k1.toFun_mem _ k2.toFun_mem _
        k3.toFun_mem (k1.chart_eq.trans k2.chart_eq.symm) (k1.chart_eq.trans k3.chart_eq.symm)
        (k1.chart_eq.symm ▸ hz)
    · exact hind p hσ.mem_pieces q hτ.mem_pieces o hθ.mem_pieces _ hσ.toFun_mem _ hτ.toFun_mem _
        hθ.toFun_mem (hσ.chart_eq.trans hτ.chart_eq.symm) (hσ.chart_eq.trans hθ.chart_eq.symm)
        (hσ.chart_eq.symm ▸ hm)

/-- A comparison times a continuous sign is a comparison. -/
theorem IsComparison.smul (h : IsComparison L L' T u) {ε : M → ℝ} (hε : ContinuousOn ε T)
    (hε' : ∀ m ∈ T, ε m = 1 ∨ ε m = -1) :
    IsComparison L L' T (fun p q x y => ε (A.chart p.1 x) • u p q x y) := by
  refine IsComparison.of_sections (fun p hp q hq x hx y hy e hm => ?_)
    (fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_)
    fun m hm hR hR' => ?_
  · have h0 := h.liftsRotation p hp q hq x hx y hy e hm
    rcases hε' _ hm with k | k <;> rw [k]
    · rwa [one_smul]
    · simpa using ParallelFrame.lifts_mul FlatModel.liftsRotation_neg_one h0
  · rw [← e, smul_mul_assoc, mul_smul_comm,
      h.comp_lift p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm]
  · obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L hR
    obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' hR'
    refine ⟨p, σ, q, τ, hσ, hτ, ((hε m hm).smul
      (h.continuousWithinAt hσ hτ hm)).congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hσ.eventually] with z hz
      simp only [Pi.smul_apply', hz.chart_eq]
    · simp only [Pi.smul_apply', hσ.chart_eq]

/-- **The relative sign.**  Two comparisons differ by a continuous sign. -/
theorem IsComparison.exists_relSign (h : IsComparison L L' T u) (h' : IsComparison L L' T u')
    (hT : T ⊆ R) (hT' : T ⊆ R') :
    ∃ ε : M → ℝ, ContinuousOn ε T ∧ (∀ m ∈ T, ε m = 1 ∨ ε m = -1) ∧
      ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
        A.chart p.1 x ∈ T → u' p q x y = ε (A.chart p.1 x) • u p q x y := by
  classical
  have key : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
      ((star (u p q x y) * u' p q x y).re = 1 ∨ (star (u p q x y) * u' p q x y).re = -1) ∧
        u' p q x y = (star (u p q x y) * u' p q x y).re • u p q x y := by
    intro p hp q hq x hx y hy e hm
    have k := h.liftsRotation p hp q hq x hx y hy e hm
    rcases CircleModel.eq_or_neg_of_lifts (h'.liftsRotation p hp q hq x hx y hy e hm) k with
      k' | k' <;> rw [k']
    · simp [(ParallelFrame.unit_mul_star k.1).2]
    · simp [(ParallelFrame.unit_mul_star k.1).2]
  let ε : M → ℝ := fun m =>
    if hm : m ∈ T then
      let a := L.exists_piece m (hT hm)
      let b := L'.exists_piece m (hT' hm)
      (star (u a.choose b.choose a.choose_spec.2.choose b.choose_spec.2.choose) *
        u' a.choose b.choose a.choose_spec.2.choose b.choose_spec.2.choose).re
    else 1
  have hspec : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
      ε (A.chart p.1 x) = (star (u p q x y) * u' p q x y).re := by
    intro p hp q hq x hx y hy e hm
    simp only [ε, dif_pos hm]
    set a := L.exists_piece _ (hT hm)
    set b := L'.exists_piece _ (hT' hm)
    obtain ⟨hx₀, hc⟩ := a.choose_spec.2.choose_spec
    obtain ⟨hy₀, hd⟩ := b.choose_spec.2.choose_spec
    have ka := key _ a.choose_spec.1 _ b.choose_spec.1 _ hx₀ _ hy₀ (hc.trans hd.symm)
      (hc.symm ▸ hm)
    have k1 := h.eq_lift_mul a.choose_spec.1 hp b.choose_spec.1 hq hx₀ hx hy₀ hy hc
      (hc.trans hd.symm) (hc.trans e) (hc.symm ▸ hm)
    have k2 := h'.eq_lift_mul a.choose_spec.1 hp b.choose_spec.1 hq hx₀ hx hy₀ hy hc
      (hc.trans hd.symm) (hc.trans e) (hc.symm ▸ hm)
    set r := (star (u a.choose b.choose a.choose_spec.2.choose b.choose_spec.2.choose) *
      u' a.choose b.choose a.choose_spec.2.choose b.choose_spec.2.choose).re with hr
    rw [ka.2, mul_smul_comm, smul_mul_assoc, ← k1] at k2
    rw [k2, mul_smul_comm, (ParallelFrame.unit_mul_star
      (h.liftsRotation p hp q hq x hx y hy e hm).1).2]
    simp
  have hval : ∀ m ∈ T, ε m = 1 ∨ ε m = -1 := fun m hm => by
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (hT hm)
    obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ (hT' hm)
    rw [hspec p hp q hq x hx y hy e.symm hm]
    exact (key p hp q hq x hx y hy e.symm hm).1
  refine ⟨ε, fun m hm => ?_, hval, fun p hp q hq x hx y hy e hm => by
    rw [hspec p hp q hq x hx y hy e hm]; exact (key p hp q hq x hx y hy e hm).2⟩
  obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L (hT hm)
  obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' (hT' hm)
  have hc := Quaternion.continuous_re.continuousAt.comp_continuousWithinAt
    ((h.continuousWithinAt hσ hτ hm).star.mul (h'.continuousWithinAt hσ hτ hm))
  refine hc.congr_of_eventuallyEq (?_ : ∀ᶠ z in 𝓝[T] m, _) ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hσ.eventually.and hτ.eventually)] with z hz hz'
    have := hspec p hz'.1.mem_pieces q hz'.2.mem_pieces _ hz'.1.toFun_mem _ hz'.2.toFun_mem
      (hz'.1.chart_eq.trans hz'.2.chart_eq.symm) (hz'.1.chart_eq.symm ▸ hz)
    rwa [hz'.1.chart_eq] at this
  · have := hspec p hσ.mem_pieces q hτ.mem_pieces _ hσ.toFun_mem _ hτ.toFun_mem
      (hσ.chart_eq.trans hτ.chart_eq.symm) (hσ.chart_eq.symm ▸ hm)
    rwa [hσ.chart_eq] at this

/-- **Gluing.**  Comparisons on the parts of an open cover that agree on the overlaps give a
comparison on the whole. -/
theorem exists_isComparison_glue {ι : Type*} {O : ι → Set M} (hO : ∀ a, IsOpen (O a))
    (hcov : T ⊆ ⋃ a, O a)
    {v : ι → A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (hv : ∀ a, IsComparison L L' (T ∩ O a) (v a))
    (hagree : ∀ a b, ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T ∩ O a ∩ O b →
        v a p q x y = v b p q x y) :
    ∃ w, IsComparison L L' T w := by
  classical
  let w : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] :=
    fun p q x y => if hx : A.chart p.1 x ∈ T then v (mem_iUnion.1 (hcov hx)).choose p q x y else 0
  have hw : ∀ a, ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T ∩ O a → w p q x y = v a p q x y :=
    fun a p hp q hq x hx y hy e hm => by
      simp only [w, dif_pos hm.1]
      exact hagree _ a p hp q hq x hx y hy e
        ⟨⟨hm.1, (mem_iUnion.1 (hcov hm.1)).choose_spec⟩, hm.2⟩
  refine ⟨w, IsComparison.of_sections (fun p hp q hq x hx y hy e hm => ?_)
    (fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_)
    fun m hm hR hR' => ?_⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hm)
    rw [hw a p hp q hq x hx y hy e ⟨hm, ha⟩]
    exact (hv a).liftsRotation p hp q hq x hx y hy e ⟨hm, ha⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hm)
    rw [hw a p hp q hq x hx y hy e' ⟨hm, ha⟩,
      hw a p' hp' q' hq' x' hx' y' hy' (e.symm.trans e'') (e ▸ ⟨hm, ha⟩)]
    exact (hv a).comp_lift p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' ⟨hm, ha⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hm)
    obtain ⟨p, σ, hσ⟩ := exists_presents_of_mem L hR
    obtain ⟨q, τ, hτ⟩ := exists_presents_of_mem L' hR'
    refine ⟨p, σ, q, τ, hσ, hτ, ((continuousWithinAt_inter ((hO a).mem_nhds ha)).1
      ((hv a).continuousWithinAt hσ hτ ⟨hm, ha⟩)).congr_of_eventuallyEq
        (?_ : ∀ᶠ z in 𝓝[T] m, _) ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hO a).mem_nhds ha),
        mem_nhdsWithin_of_mem_nhds (hσ.eventually.and hτ.eventually)] with z hz hza hz'
      exact hw a p hz'.1.mem_pieces q hz'.2.mem_pieces _ hz'.1.toFun_mem _ hz'.2.toFun_mem
        (hz'.1.chart_eq.trans hz'.2.chart_eq.symm) (hz'.1.chart_eq.symm ▸ ⟨hz, hza⟩)
    · exact hw a p hσ.mem_pieces q hτ.mem_pieces _ hσ.toFun_mem _ hτ.toFun_mem
        (hσ.chart_eq.trans hτ.chart_eq.symm) (hσ.chart_eq.symm ▸ ⟨hm, ha⟩)

end GaugeAnalysis.Marking
