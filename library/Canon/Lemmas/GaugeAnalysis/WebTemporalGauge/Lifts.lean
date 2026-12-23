/-
Lifts of bundles over the product of the line with a bifold that are constant in time at an end.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPush
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Variations
import Canon.Lemmas.FurtherTheorems.DottedFoams.LiftHomotopy

/-!
# Lifts over a product cylinder

Let `Q` be a bundle over the product of the line with a bifold, with a lift to `SU(2)` which at an
end is a lift of a bundle over the bifold.  An isomorphism to `Q` from a bundle constant in time
extends to the lifts if it does at one time, as the cylinder is deformed to its slice.  Conversely,
an isomorphism that extends gives one over the slices, and so does each isomorphism near it.

## Main definitions

* `GaugeAnalysis.WebTemporalGauge.IsProductLift`: lifts that are constant in time at an end.

## Main results

* `GaugeAnalysis.WebTemporalGauge.isCompatible_temporalFrame`: extension from one time.
* `GaugeAnalysis.WebTemporalGauge.isCompatible_of_near`: extension near the limit.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set TopologicalSpace InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- Over an end of the product the lift `L₄` is the lift `L'` at each time. -/
def IsProductLift (e : Bool) {P' : BifoldBundle A} {Q : BifoldBundle (atlas A)} {R : Set M}
    {R₄ : Set (ℝ × M)} (L' : SpinLift P' R) (L₄ : SpinLift Q R₄) : Prop :=
  (∀ p ∈ L'.pieces, piece (some e) p ∈ L₄.pieces) ∧
  ∀ p ∈ L'.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
    ∀ t ∈ window (some e), L₄.lift (piece (some e) p) (piece (some e) q) (joinTime t x)
      (joinTime t y) = L'.lift p q x y

/-- An isomorphism that is one at a time of the end extends to the lifts over that time. -/
theorem isCompatible_time (e : Bool) {P : BifoldBundle A} {Q : BifoldBundle (atlas A)}
    {K : FrameZeroForm (atlas A)} (hK : (bundle P).IsBundleIso Q K) {t : ℝ}
    (ht : t ∈ window (some e)) (hK1 : ∀ i, ∀ x ∈ A.domain i, K (some e, i) (joinTime t x) = 1)
    {L : SpinLift P (U \ (S ∪ w))} {R₄ : Set (ℝ × M)} {L₄ : SpinLift Q R₄}
    (h : IsProductLift e L L₄) : (spin L).IsCompatible L₄ {m | m.1 = t} K := by
  refine ⟨fun p q z z' => L₄.lift (piece (some e) (under p)) q z z', ?_, ?_, ?_⟩
  · rintro _ ⟨o, p, hp, rfl⟩ q hq z hz z' hz' hc (hm : z 0 = t)
    have hr := ((spin L).isOpen_piece _ ⟨o, p, hp, rfl⟩).2 z hz
    have hr' := (L₄.isOpen_piece q hq).2 z' hz'
    have hz1 : z ∈ (piece (some e) p).2 := ⟨hm ▸ ht, hz.2⟩
    have hr1 := (L₄.isOpen_piece _ (h.1 p hp)).2 z hz1
    have k1 := hK.2.2 (o, p.1) q.1 z z' hr.1 hr'.1 hc
    have k2 := hK.2.2 (some e, p.1) q.1 z z' hr1.1 hr'.1 hc
    have k3 := hK1 p.1 (spaceProj z) hr1.1.1.2
    rw [← hm, joinTime_spaceProj] at k3
    rw [k3, mul_one] at k2
    have := L₄.liftsRotation _ (h.1 p hp) q hq z hz1 z' hz' hc
    beta_reduce
    rw [under_piece]
    exact (k2.trans k1.symm) ▸ this
  · rintro _ ⟨o, p, hp, rfl⟩ _ ⟨o', p', hp', rfl⟩ q hq q' hq' z hz z' hz' y hy y' hy' e1 e2 e3
      (hm : z 0 = t)
    have hm' : z' 0 = t := (congrArg Prod.fst e1).symm.trans hm
    have hz1 : z ∈ (piece (some e) p).2 := ⟨hm ▸ ht, hz.2⟩
    have hz1' : z' ∈ (piece (some e) p').2 := ⟨hm' ▸ ht, hz'.2⟩
    have k := h.2 p hp p' hp' _ hz.2 _ hz'.2 (congrArg Prod.snd e1) t ht
    nth_rw 1 [← hm] at k
    rw [← hm', joinTime_spaceProj, joinTime_spaceProj] at k
    change L₄.lift (piece (some e) (under (piece o' p'))) q' z' y' *
      L.lift (under (piece o p)) (under (piece o' p')) (spaceProj z) (spaceProj z') =
        L₄.lift q q' y y' * L₄.lift (piece (some e) (under (piece o p))) q z y
    rw [under_piece, under_piece, ← k,
      L₄.lift_comp _ (h.1 p hp) _ (h.1 p' hp') q' hq' z hz1 z' hz1' y' hy' e1 (e1.symm.trans e3),
      L₄.lift_comp _ (h.1 p hp) q hq q' hq' z hz1 y hy y' hy' e2 (e2.symm.trans e3)]
  · rintro _ ⟨o, p, hp, rfl⟩ q hq V ψ hl
    have hl' : (atlas A).IsLift (some e, p.1) q.1 (V ∩ {z | z 0 ∈ window (some e)}) ψ :=
      ⟨hl.1.inter ((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)),
        fun z hz => ⟨hz.2, (hl.2.1 hz.1).2⟩, fun z hz => hl.2.2.1 hz.1,
        hl.2.2.2.1.mono inter_subset_left, fun z hz => hl.2.2.2.2 z hz.1⟩
    simp only [under_piece]
    refine (L₄.continuousOn_lift _ (h.1 p hp) q hq _ ψ hl').mono ?_
    rintro z ⟨hz, hzq, (hm : z 0 = t)⟩
    have hw : z 0 ∈ window (some e) := hm ▸ ht
    exact ⟨⟨⟨hz.1, hw⟩, hw, hz.2.2⟩, hzq⟩

/-- **Extension from one time.**  An isomorphism from a bundle constant in time that is one at a
time of the end extends to the lifts. -/
theorem isCompatible_temporalFrame [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {P : BifoldBundle A} {Q : BifoldBundle (atlas A)} {K : FrameZeroForm (atlas A)}
    (hK : (bundle P).IsBundleIso Q K)
    (hK1 : ∀ i, ∀ x ∈ A.domain i, K (some false, i) (joinTime (-1) x) = 1)
    {L : SpinLift P (U \ (S ∪ w))}
    {L₄ : SpinLift Q ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M))}
    (h : IsProductLift false L L₄) :
    (spin L).IsCompatible L₄ ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w)) K := by
  have hK' := isBundleIso_star hK
  obtain ⟨L₁, h₁⟩ := exists_spinPush hK' L₄
  let O : Opens (ℝ × M) := ⟨_, MarkedExamples.isOpen_range L₄⟩
  have hO : Disjoint (O : Set (ℝ × M)) (univ ×ˢ S) :=
    disjoint_left.2 fun m hm hS => hm.2 (Or.inl hS)
  let F : C(unitInterval × O, O) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ)) * p.2.1.1 - p.1, p.2.1.2), by
      obtain ⟨-, m, ⟨-, hm⟩, hm'⟩ := p
      exact ⟨⟨trivial, hm⟩,
        fun h => hm' (h.imp (fun h => ⟨trivial, h.2⟩) fun h => ⟨trivial, h.2⟩)⟩⟩,
      by fun_prop⟩
  have h₂ : (spin L).IsCompatible L₁ (O : Set (ℝ × M)) fun _ _ => 1 := by
    refine FurtherTheorems.DottedFoams.isCompatible_of_homotopy hO F (fun m => ?_)
      (T := {m | m.1 = -1}) (fun m => ?_) ?_
    · exact Subtype.ext (Prod.ext (by simp [F]) rfl)
    · simp [F]
    · have h₃ : (spin L).IsCompatible L₄ ({m | m.1 = -1} ∩ O) K :=
        isCompatible_mono inter_subset_left
          (isCompatible_time false hK (show (-1 : ℝ) < 0 by norm_num) hK1 h)
      exact isCompatible_congr
        (isCompatible_trans hK' inter_subset_right h₃ (isCompatible_mono inter_subset_right h₁))
        fun i x hx => (hK.2.1 i x hx).1
  exact isCompatible_congr
    (isCompatible_trans (isBundleIso_star hK') subset_rfl h₂ (isCompatible_symm hK' h₁))
    fun i x _ => by simp

/-- A path of isomorphisms from a bundle constant in time gives one at each time, and if the path
extends to the lifts, so does each member. -/
theorem isCompatible_slice (e : Bool) {P P' : BifoldBundle A} {Q : BifoldBundle (atlas A)}
    {K : FrameZeroForm (atlas A)} (hK : (bundle P).IsBundleIso Q K)
    (hQ : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      ∀ t ∈ window (some e), Q.transition (some e, i) (some e, j) (joinTime t x) (joinTime t y) =
        P'.transition i j x y)
    {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift P' (U \ (S ∪ w))}
    {L₄ : SpinLift Q ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M))}
    (h : IsProductLift e L' L₄)
    (hL : (spin L).IsCompatible L₄ ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w)) K)
    {t : ℝ} (ht : t ∈ window (some e)) :
    P.IsBundleIso P' (fun i x => K (some e, i) (joinTime t x)) ∧
      L.IsCompatible L' (U \ (S ∪ w)) fun i x => K (some e, i) (joinTime t x) := by
  have hj : ContDiff ℝ ∞ fun x : Coord 3 => joinTime t x :=
    contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)
  have hd {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
      joinTime t x ∈ (atlas A).domain (some e, i) := ⟨ht, by simpa using hx⟩
  have hc {i j : A.Index} {x y : Coord 3} (hxy : A.chart i x = A.chart j y) :
      (atlas A).chart (some e, i) (joinTime t x) = (atlas A).chart (some e, j) (joinTime t y) :=
    Prod.ext rfl (by simpa [WebProductCylinder.atlas, chartMap] using hxy)
  have hR {i : A.Index} {x : Coord 3} (hx : A.chart i x ∈ U \ (S ∪ w)) :
      (atlas A).chart (some e, i) (joinTime t x) ∈
        ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M)) := by
    simpa [WebProductCylinder.atlas, chartMap] using hx
  have hpc {p : A.Index × Set (Coord 3)} {x : Coord 3} (hx : x ∈ p.2) :
      joinTime t x ∈ (piece (some e) p).2 := ⟨ht, by simpa using hx⟩
  refine ⟨⟨fun i => (hK.1 _).comp hj.contDiffOn fun x hx => hd hx, fun i x hx => hK.2.1 _ _ (hd hx),
    fun i j x y hx hy hxy => ?_⟩, ?_⟩
  · have k := hK.2.2 (some e, i) (some e, j) _ _ (isRegularPoint_join ht hx)
      (isRegularPoint_join ht hy) (hc hxy)
    rw [hQ i j x y hx hy hxy t ht] at k
    simpa [bundle] using k
  obtain ⟨u, h1, h2, h3⟩ := hL
  refine ⟨fun p q x y => u (piece (some e) p) (piece (some e) q) (joinTime t x) (joinTime t y),
    fun p hp q hq x hx y hy hxy hm => ?_, fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy'
      e1 e2 e3 hm => ?_, fun p hp q hq V ψ hl => ?_⟩
  · have k := h1 _ ⟨some e, p, hp, rfl⟩ _ (h.1 q hq) _ (hpc hx) _ (hpc hy) (hc hxy) (hR hm)
    rwa [show Q.transition (piece (some e) p).1 (piece (some e) q).1 (joinTime t x) (joinTime t y) =
      P'.transition p.1 q.1 x y from hQ _ _ _ _ ((L.isOpen_piece p hp).2 x hx).1
        ((L'.isOpen_piece q hq).2 y hy).1 hxy t ht] at k
  · have k := h2 _ ⟨some e, p, hp, rfl⟩ _ ⟨some e, p', hp', rfl⟩ _ (h.1 q hq) _ (h.1 q' hq')
      _ (hpc hx) _ (hpc hx') _ (hpc hy) _ (hpc hy') (hc e1) (hc e2) (hc e3) (hR hm)
    rw [h.2 q hq q' hq' y hy y' hy' (e2.symm.trans e3) t ht] at k
    simpa [spin] using k
  · have hl' : (atlas A).IsLift (some e, p.1) (some e, q.1)
        {z | z 0 ∈ window (some e) ∧ spaceProj z ∈ V} fun z => joinTime (z 0) (ψ (spaceProj z)) :=
      have k := isLift_joinTime hl
      ⟨((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter k.1,
        fun z hz => ⟨hz.1, hl.2.1 hz.2⟩, fun z hz => ⟨hz.1, (k.2.2.1 hz.2).2⟩,
        k.2.2.2.1.mono fun z hz => hz.2, fun z hz => k.2.2.2.2 z hz.2⟩
    refine ((h3 _ ⟨some e, p, hp, rfl⟩ _ (h.1 q hq) _ _ hl').comp hj.continuous.continuousOn
      fun x hx => ?_).congr fun x _ => by simp
    exact ⟨⟨⟨ht, by simpa using hx.1.1⟩, hpc hx.1.2⟩, by simpa using hpc hx.2.1, hR hx.2.2⟩

/-- **Extension near the limit.**  If an isomorphism from a bundle constant in time extends to the
lifts, so does each isomorphism over the bifold near its value at a time of the end. -/
theorem isCompatible_of_near (e : Bool) {P P' : BifoldBundle A}
    {Q : BifoldBundle (atlas A)} {K : FrameZeroForm (atlas A)} (hK : (bundle P).IsBundleIso Q K)
    (hQ : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      ∀ t ∈ window (some e), Q.transition (some e, i) (some e, j) (joinTime t x) (joinTime t y) =
        P'.transition i j x y)
    {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift P' (U \ (S ∪ w))}
    {L₄ : SpinLift Q ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w) : Set (ℝ × M))}
    (h : IsProductLift e L' L₄)
    (hL : (spin L).IsCompatible L₄ ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w)) K)
    {ε : FrameZeroForm A} (hε : P.IsBundleIso P' ε) {t : ℝ} (ht : t ∈ window (some e))
    (hn : ∀ i x, A.IsRegularPoint i x → ‖K (some e, i) (joinTime t x) - ε i x‖ < 1) :
    L.IsCompatible L' (U \ (S ∪ w)) ε := by
  obtain ⟨hi, hc⟩ := isCompatible_slice e hK hQ h hL ht
  have hσ := isBundleIso_trans hε (isBundleIso_star hi)
  have h₁ := isCompatible_of_near_one hσ (fun i x hx => ?_) L (U \ (S ∪ w))
  · refine isCompatible_congr (isCompatible_trans hi subset_rfl h₁ hc) fun i x hx => ?_
    rw [← mul_assoc, mul_star_of_isRotation (hi.2.1 i x hx), one_mul]
  · have hK' := hi.2.1 i x hx.1
    rw [← CStarRing.norm_mem_unitary_mul _ (mem_unitary_of_isRotation hK'), mul_sub, ← mul_assoc,
      mul_star_of_isRotation hK', one_mul, mul_one, norm_sub_rev]
    exact hn i x hx

end GaugeAnalysis.WebTemporalGauge

end
