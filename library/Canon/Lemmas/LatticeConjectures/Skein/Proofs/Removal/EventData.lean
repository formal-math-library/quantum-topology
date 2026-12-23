/-
The data of a time at which a family crosses the axes of tubes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.LooseStable
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Stages
import Mathlib.Data.Fintype.Card

/-!
# The data of a time of crossings

At a time of crossings of a family in general position there are finitely many crossing
parameters, coordinates at each of them, and sizes: of windows of parameters that separate them,
of boxes in the coordinates that meet nothing else, and of an interval of times.

## Main definitions and results

* `LatticeConjectures.Removal.EventData`: the data.
* `LatticeConjectures.Removal.exists_eventData`: they exist.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {M : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of the crossings of the family `F` with `A` at the time `t₀`: their ribbons `rib`
and parameters `pos`, coordinates `coord` with framing directions `dir` and orientations `side`,
the radius `radius` of the windows, the size `size` of the boxes and the length `gap` of the
interval of times. -/
structure EventData (ψ : ℝ × ℝ × ℝ → M) (N : Set (ℝ × ℝ × ℝ)) (A : Set M) (F : LooseFamily C)
    (t₀ : ℝ) where
  /-- The number of crossings. -/
  count : ℕ
  /-- Their ribbons. -/
  rib : Fin count → Fin F.graph.ribbons
  /-- Their parameters. -/
  pos : Fin count → ℝ
  /-- Coordinates of space at them. -/
  coord : Fin count → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The directions of time in the coordinates. -/
  side : Fin count → ℝ
  /-- The first axes of the coordinates. -/
  dir : Fin count → ℝ × ℝ × ℝ
  /-- The radius of the windows. -/
  radius : ℝ
  /-- The size of the boxes. -/
  size : ℝ
  /-- The length of the interval of times. -/
  gap : ℝ
  radius_pos : 0 < radius
  size_pos : 0 < size
  gap_pos : 0 < gap
  size_le : 2 * size ≤ radius
  gap_le : gap ≤ t₀ ∧ t₀ + gap ≤ 1
  pos_mem : ∀ i, 2 * radius ≤ pos i ∧ pos i ≤ 1 - 2 * radius
  pos_sep : ∀ i j, i ≠ j → rib i = rib j → 2 * radius ≤ |pos i - pos j|
  side_sign : ∀ i, side i = 1 ∨ side i = -1
  coord_contDiff : ∀ i, ContDiff ℝ ∞ (coord i)
  coord_injOn : ∀ i, InjOn (coord i) (Metric.closedBall 0 radius)
  coord_det : ∀ i, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) radius,
    0 < det3 (fderiv ℝ (coord i) y (1, 0, 0)) (fderiv ℝ (coord i) y (0, 1, 0))
      (fderiv ℝ (coord i) y (0, 0, 1))
  coord_mapsTo : ∀ i, MapsTo (coord i) (Metric.closedBall 0 radius) N
  coord_plane : ∀ i v h,
    coord i (0, v, h) = F.strand (rib i) (t₀ + side i * v, pos i + h)
  coord_axis : ∀ i, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) radius,
    ψ (coord i y) ∈ A ↔ y.2 = 0
  coord_dir : ∀ i v h, fderiv ℝ (coord i) (0, v, h) (1, 0, 0) = dir i
  framing_segment : ∀ i s, |s - pos i| ≤ radius → ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![deriv (fun s => F.strand (rib i) (t₀, s)) s,
      (1 - l) • F.framing (rib i) (t₀, s) + l • dir i]
  crossing : ∀ r t, |t - t₀| ≤ gap → ∀ s ∈ Icc (0 : ℝ) 1, ψ (F.strand r (t, s)) ∈ A →
    t = t₀ ∧ ∃ i, rib i = r ∧ pos i = s
  plaque_notMem : ∀ t, |t - t₀| ≤ gap → ∀ c, ∀ q ∈ unitSquare, ψ (F.plaque c (t, q)) ∉ A
  strand_far : ∀ i y, ‖y‖ ≤ 2 * size → ∀ t, |t - t₀| ≤ gap → ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    r ≠ rib i ∨ radius ≤ |s - pos i| → F.strand r (t, s) ≠ coord i y
  plaque_far : ∀ i y, ‖y‖ ≤ 2 * size → ∀ t, |t - t₀| ≤ gap → ∀ c, ∀ q ∈ unitSquare,
    F.plaque c (t, q) ≠ coord i y

/-- The times of the data are times of the family. -/
theorem EventData.time_mem {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {A : Set M}
    {F : LooseFamily C} {t₀ : ℝ} (D : EventData ψ N A F t₀) {t : ℝ} (ht : |t - t₀| ≤ D.gap) :
    t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨by linarith [D.gap_le.1], by linarith [D.gap_le.2]⟩

/-- Near a crossing parameter the segment from the framing to a transverse direction stays
independent of the velocity. -/
theorem eventually_segment_independent (F : LooseFamily C) (r : Fin F.graph.ribbons) (t₀ : ℝ)
    {p : ℝ} {e : ℝ × ℝ × ℝ}
    (h : ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ (F.strand r) (t₀, p) (0, 1), (1 - l) • F.framing r (t₀, p) + l • e]) :
    ∀ᶠ s in 𝓝 p, ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![deriv (fun s => F.strand r (t₀, s)) s, (1 - l) • F.framing r (t₀, s) + l • e] := by
  have hderiv : ∀ s, deriv (fun s => F.strand r (t₀, s)) s =
      fderiv ℝ (F.strand r) (t₀, s) (0, 1) := fun s => deriv_slice (F.strand_contDiff r) t₀ s
  simp only [hderiv]
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun l hl => ?_
  have hc : Continuous fun z : ℝ × ℝ => ![fderiv ℝ (F.strand r) (t₀, z.1) (0, 1),
      (1 - z.2) • F.framing r (t₀, z.1) + z.2 • e] := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact (((F.strand_contDiff _).continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_fst)).clm_apply continuous_const
    · exact ((continuous_const.sub continuous_snd).smul
        ((F.framing_contDiff _).continuous.comp (continuous_const.prodMk continuous_fst))).add
        (continuous_snd.smul continuous_const)
  exact (hc.continuousAt (x := (p, l))).eventually
    ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).mem_nhds (h l hl))

/-- Near a point of a strand all other points of loose data and all plaques are away from it. -/
theorem eventually_far_point (F : LooseFamily C) {t₀ : ℝ} (htI : t₀ ∈ Icc (0 : ℝ) 1)
    {r₀ : Fin F.graph.ribbons} {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {R : ℝ} (hR : 0 < R)
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : Continuous Ψ) (hx₀ : Ψ 0 = F.strand r₀ (t₀, p))
    (hpl : ∀ c, ∀ q ∈ unitSquare, F.plaque c (t₀, q) ≠ F.strand r₀ (t₀, p)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × ℝ), t₀), (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        r ≠ r₀ ∨ R ≤ |s - p| → F.strand r (z.2, s) ≠ Ψ z.1) ∧
      ∀ c, ∀ q ∈ unitSquare, F.plaque c (z.2, q) ≠ Ψ z.1 := by
  refine ((eventually_all (p := fun r (z : (ℝ × ℝ × ℝ) × ℝ) => ∀ s ∈ Icc (0 : ℝ) 1,
    r ≠ r₀ ∨ R ≤ |s - p| → F.strand r (z.2, s) ≠ Ψ z.1)).2 fun r => ?_).and
    ((eventually_all (p := fun c (z : (ℝ × ℝ × ℝ) × ℝ) =>
      ∀ q ∈ unitSquare, F.plaque c (z.2, q) ≠ Ψ z.1)).2 fun c => ?_)
  · refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    by_cases hh : r ≠ r₀ ∨ R ≤ |s - p|
    · have hne : F.strand r (t₀, s) ≠ Ψ 0 := fun h => by
        rw [hx₀] at h
        obtain ⟨hr, hs'⟩ :=
          (F.isLoose t₀ htI).strand_injective r r₀ s hs p (Ioo_subset_Icc_self hp) h
        rcases hs' with hs' | ⟨-, hs'⟩
        · rcases hh with hh | hh
          · exact hh hr
          · rw [hs', sub_self, abs_zero] at hh
            linarith
        · have hlt : |s - p| < 1 :=
            abs_sub_lt_iff.2 ⟨by linarith [hs.2, hp.1], by linarith [hs.1, hp.2]⟩
          linarith
      have hc1 : Continuous fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => F.strand r (z.1.2, z.2) :=
        (F.strand_contDiff r).continuous.comp (continuous_fst.snd.prodMk continuous_snd)
      have hc2 : Continuous fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => Ψ z.1.1 :=
        hΨ.comp continuous_fst.fst
      filter_upwards [(isOpen_ne_fun hc1 hc2).mem_nhds
        (show (((0 : ℝ × ℝ × ℝ), t₀), s) ∈ _ from hne)] with z hz _ using hz
    · have hcl : IsClosed {x : ℝ | r ≠ r₀ ∨ R ≤ |x - p|} := by
        by_cases hr : r ≠ r₀
        · simp only [hr, not_false_eq_true, ne_eq, true_or, ofPred_true]
          exact isClosed_univ
        · simp only [hr, false_or]
          exact isClosed_le continuous_const (continuous_id.sub continuous_const).abs
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (((0 : ℝ × ℝ × ℝ), t₀), s) ∈ _ from hh)] with z hz hz' using absurd hz' hz
  · refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hne : F.plaque c (t₀, q) ≠ Ψ 0 := fun h =>
      hpl c q hq (h.trans hx₀)
    have hc1 : Continuous fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => F.plaque c (z.1.2, z.2) :=
      (F.plaque_contDiff c).continuous.comp (continuous_fst.snd.prodMk continuous_snd)
    have hc2 : Continuous fun z : ((ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => Ψ z.1.1 :=
      hΨ.comp continuous_fst.fst
    exact (isOpen_ne_fun hc1 hc2).mem_nhds
      (show (((0 : ℝ × ℝ × ℝ), t₀), q) ∈ _ from hne)

/-- Small windows round finitely many parameters: they separate parameters of equal labels, stay
inside the unit interval, their balls lie in given neighbourhoods of `0`, and given properties
that hold near each parameter hold in them. -/
theorem eventually_windows {ι κ : Type*} [Finite ι] {X : Type*} [PseudoMetricSpace X] {x : X}
    {Ω : ι → Set X} (hΩ : ∀ i, Ω i ∈ 𝓝 x) {rib : ι → κ} {pos : ι → ℝ}
    (hpos : ∀ i, pos i ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ i j, i ≠ j → rib i = rib j → pos i ≠ pos j) {p : ι → ℝ → Prop}
    (hp : ∀ i, ∀ᶠ s in 𝓝 (pos i), p i s) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i, Metric.closedBall x R ⊆ Ω i ∧
      2 * R ≤ pos i ∧ 2 * R ≤ 1 - pos i ∧
      (∀ j, i ≠ j → rib i = rib j → 2 * R ≤ |pos i - pos j|) ∧
      ∀ s, |s - pos i| ≤ R → p i s := by
  classical
  refine eventually_all.2 fun i => ?_
  have h1 : ∀ᶠ R in 𝓝 (0 : ℝ), Metric.closedBall x R ⊆ Ω i := by
    obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ i)
    filter_upwards [eventually_le_nhds hd] with R hR
    exact (Metric.closedBall_subset_closedBall hR).trans hd'
  have hlt : ∀ {c : ℝ}, 0 < c → ∀ᶠ R in 𝓝 (0 : ℝ), 2 * R ≤ c := fun {c} hc => by
    filter_upwards [eventually_le_nhds (half_pos hc)] with R hR
    linarith
  have h4 : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ j, i ≠ j → rib i = rib j → 2 * R ≤ |pos i - pos j| := by
    refine eventually_all.2 fun j => ?_
    by_cases hij : i ≠ j ∧ rib i = rib j
    · filter_upwards [hlt (abs_pos.2 (sub_ne_zero.2 (hne i j hij.1 hij.2)))] with R hR _ _ using hR
    · exact Eventually.of_forall fun R ha hb => absurd ⟨ha, hb⟩ hij
  obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hp i)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
    (hlt (hpos i).1).filter_mono nhdsWithin_le_nhds,
    (hlt (sub_pos.2 (hpos i).2)).filter_mono nhdsWithin_le_nhds,
    h4.filter_mono nhdsWithin_le_nhds,
    (eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds] with R r1 r2 r3 r4 r5
  exact ⟨r1, r2, r3, r4, fun s hs => hd' (by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hs.trans r5)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Data of a time of crossings exist.** -/
theorem exists_eventData {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {W A : Set M} {m : ℕ}
    {σ : Fin m → ℝ × ℝ × ℝ → M} (hψ : IsSpaceChart o ψ N) (hW : MapsTo ψ N W)
    (hU : IsOpen (W \ A)) (hσ : ∀ j, IsSpaceChart o (σ j) univ)
    (hdisj : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (hA : A = ⋃ j, range fun z : ℝ => σ j (0, 0, z)) (F : LooseFamily C)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t) ⊆ N)
    (hpl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, ψ (F.plaque c (t, q)) ∉ A)
    (htr : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j z,
      σ j (0, 0, z) = ψ (F.strand r (t, s)) →
      LinearIndependent ℝ ![fderiv ℝ (F.strand r) (t, s) (1, 0),
        fderiv ℝ (F.strand r) (t, s) (0, 1),
        deriv (invFunOn ψ N ∘ fun z : ℝ => σ j (0, 0, z)) z])
    (hlevel : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, ψ (F.strand r (t, level e)) ∉ A) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) : Nonempty (EventData ψ N A F t₀) := by
  classical
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  set P := {e : Fin F.graph.ribbons × ℝ | e.2 ∈ Icc (0 : ℝ) 1 ∧ ψ (F.strand e.1 (t₀, e.2)) ∈ A}
    with hP
  have hPfin : P.Finite := by
    refine (finite_iUnion fun r => ((finite_axis_crossings hψ hW hU hσ hdisj hA F hF htr r).image
      fun p : ℝ × ℝ => (r, p.2))).subset ?_
    rintro ⟨r, s⟩ ⟨hs, hA'⟩
    exact mem_iUnion.2 ⟨r, (t₀, s), ⟨⟨htI, hs⟩, hA'⟩, rfl⟩
  have : Fintype P := hPfin.fintype
  let ev := (Fintype.equivFin P).symm
  set rib : Fin (Fintype.card P) → Fin F.graph.ribbons := fun i => (ev i).1.1 with hrib
  set pos : Fin (Fintype.card P) → ℝ := fun i => (ev i).1.2 with hpos
  have hposI : ∀ i, pos i ∈ Icc (0 : ℝ) 1 := fun i => (ev i).2.1
  have hmemA : ∀ i, ψ (F.strand (rib i) (t₀, pos i)) ∈ A := fun i => (ev i).2.2
  have hIoo : ∀ i, pos i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨(hposI i).1.lt_of_ne fun h => hlevel (rib i) t₀ htI false (by
        simpa [level, ← h] using hmemA i),
      (hposI i).2.lt_of_ne fun h => hlevel (rib i) t₀ htI true (by
        simpa [level, h] using hmemA i)⟩
  have hderiv : ∀ r s, deriv (fun s => F.strand r (t₀, s)) s =
      fderiv ℝ (F.strand r) (t₀, s) (0, 1) := fun r s => deriv_slice (F.strand_contDiff r) t₀ s
  have hco : ∀ i, ∃ (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (w : ℝ) (e : ℝ × ℝ × ℝ),
      (w = 1 ∨ w = -1) ∧ ContDiff ℝ ∞ Ψ ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ InjOn Ψ Ω ∧
      (∀ y ∈ Ω, 0 < det3 (fderiv ℝ Ψ y (1, 0, 0)) (fderiv ℝ Ψ y (0, 1, 0))
        (fderiv ℝ Ψ y (0, 0, 1))) ∧
      MapsTo Ψ Ω N ∧ (∀ v h, Ψ (0, v, h) = F.strand (rib i) (t₀ + w * v, pos i + h)) ∧
      (∀ y ∈ Ω, ψ (Ψ y) ∈ A ↔ y.2 = 0) ∧ (∀ v h, fderiv ℝ Ψ (0, v, h) (1, 0, 0) = e) ∧
      ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![fderiv ℝ (F.strand (rib i)) (t₀, pos i) (0, 1),
        (1 - l) • F.framing (rib i) (t₀, pos i) + l • e] := fun i => by
    obtain ⟨j, z₀, hz⟩ := mem_iUnion.1 (hA ▸ hmemA i)
    refine exists_crossing_coordinates hψ hσ hdisj hA (F.strand_contDiff _)
      (hF t₀ htI (strand_mem_shapePoints (S := F.shapeAt t₀) (rib i) (hposI i))) hz
      (htr _ t₀ htI _ (hposI i) j z₀ hz) ?_
    rw [← hderiv]
    exact (F.isLoose t₀ htI).framing_independent (rib i) (pos i) (hposI i)
  choose Ψ Ω w e hw hΨ hΩ h0 hinj hdet hmaps hplane haxis hdir hseg using hco
  -- the radius of the windows
  have hR := eventually_windows (fun i => (hΩ i).mem_nhds (h0 i)) hIoo
    (fun i j hij hr h => hij (ev.injective (Subtype.ext (Prod.ext hr h))))
    fun i => eventually_segment_independent F (rib i) t₀ (hseg i)
  obtain ⟨R, hR, hRpos⟩ := (hR.and self_mem_nhdsWithin).exists
  -- the far points
  have hfar : ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × ℝ), t₀), ∀ i, (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      r ≠ rib i ∨ R ≤ |s - pos i| → F.strand r (z.2, s) ≠ Ψ i z.1) ∧
      ∀ c, ∀ q ∈ unitSquare, F.plaque c (z.2, q) ≠ Ψ i z.1 := by
    refine eventually_all.2 fun i => ?_
    refine eventually_far_point F htI (hIoo i) hRpos (hΨ i).continuous ?_
      fun c q hq h => hpl t₀ htI c q hq (by rw [h]; exact hmemA i)
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, hplane]
    simp
  obtain ⟨ε, hε, hεfar⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hfar
  obtain ⟨ρ, hρ, hgap⟩ := exists_crossing_gap hψ hW hU hσ hdisj hA F hF hpl htr t₀
  have hg : 0 < min (min ρ ε) (min t₀ (1 - t₀)) :=
    lt_min (lt_min hρ hε) (lt_min ht₀.1 (sub_pos.2 ht₀.2))
  have htime : ∀ t, |t - t₀| ≤ min (min ρ ε) (min t₀ (1 - t₀)) → t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [(abs_le.1 (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))).1],
      by linarith [(abs_le.1 (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))).2]⟩
  refine ⟨{
    count := Fintype.card P
    rib := rib
    pos := pos
    coord := Ψ
    side := w
    dir := e
    radius := R
    size := min (R / 2) (ε / 2)
    gap := min (min ρ ε) (min t₀ (1 - t₀))
    radius_pos := hRpos
    size_pos := lt_min (half_pos hRpos) (half_pos hε)
    gap_pos := hg
    size_le := by linarith [min_le_left (R / 2) (ε / 2)]
    gap_le := ⟨(min_le_right _ _).trans (min_le_left _ _), by
      linarith [(min_le_right (min ρ ε) (min t₀ (1 - t₀))).trans (min_le_right _ _)]⟩
    pos_mem := fun i => ⟨(hR i).2.1, by linarith [(hR i).2.2.1]⟩
    pos_sep := fun i => (hR i).2.2.2.1
    side_sign := hw
    coord_contDiff := hΨ
    coord_injOn := fun i => (hinj i).mono (hR i).1
    coord_det := fun i y hy => hdet i y ((hR i).1 hy)
    coord_mapsTo := fun i y hy => hmaps i ((hR i).1 hy)
    coord_plane := hplane
    coord_axis := fun i y hy => haxis i y ((hR i).1 hy)
    coord_dir := hdir
    framing_segment := fun i => (hR i).2.2.2.2
    crossing := fun r t ht s hs hA' => ?_
    plaque_notMem := fun t ht c q hq => ?_
    strand_far := fun i y hy t ht r s hs h => ?_
    plaque_far := fun i y hy t ht c q hq => ?_ }⟩
  · have htI' := htime t ht
    have ht' : t = t₀ := by
      by_contra hne
      exact hgap t htI' (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) hne _
        (strand_mem_shapePoints (S := F.shapeAt t) r hs) hA'
    subst ht'
    refine ⟨rfl, (Fintype.equivFin P) ⟨(r, s), hs, hA'⟩, ?_, ?_⟩ <;>
      simp [hrib, hpos, ev]
  · exact hpl t (htime t ht) c q hq
  · refine (hεfar (show (y, t) ∈ Metric.closedBall ((0 : ℝ × ℝ × ℝ), t₀) ε from ?_) i).1 r s hs h
    simp only [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, Real.dist_eq, max_le_iff]
    exact ⟨by linarith [min_le_right (R / 2) (ε / 2)],
      ht.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  · refine (hεfar (show (y, t) ∈ Metric.closedBall ((0 : ℝ × ℝ × ℝ), t₀) ε from ?_) i).2 c q hq
    simp only [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, Real.dist_eq, max_le_iff]
    exact ⟨by linarith [min_le_right (R / 2) (ε / 2)],
      ht.trans ((min_le_left _ _).trans (min_le_right _ _))⟩

end LatticeConjectures.Removal
