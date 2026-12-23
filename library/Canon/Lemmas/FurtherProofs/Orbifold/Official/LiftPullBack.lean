/-
Lifts of bifold bundles to determinant one on products with times.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionAtlas
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices

/-!
# Pull-backs of lifts

On the product of an open set of times with a bifold of dimension three a bundle may be the
pull-back of a bundle on the latter.  Then its lifts to determinant one may be pulled back as well,
and so may isomorphisms which extend to the lifts.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.exists_isLiftPullBack`: the pull-back of a lift.
* `FurtherProofs.Orbifold.Official.IsPiece.isCompatible_pullBack`: the pull-back of an
  isomorphism.
-/

open scoped Quaternion
open Set InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} {P P' : BifoldBundle A}
  {Q Q' : BifoldBundle A'} {V V' : Set W} {U U' : Set M} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index}

private theorem timeCons_spacePart (z : Coord 4) : timeCons (z 0) (spacePart z) = z :=
  timeEquiv.apply_symm_apply z

private theorem continuous_spacePart : Continuous spacePart :=
  continuous_snd.comp timeEquiv.symm.continuous

/-- Changes of charts have continuous parts in space. -/
private theorem continuousOn_spacePart {i j : A.Index} {N : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hψ : A.IsLift i j N ψ) : ContinuousOn (fun r => (spacePart r, spacePart (ψ r))) N :=
  continuous_spacePart.continuousOn.prodMk
    (continuous_spacePart.comp_continuousOn hψ.2.2.2.1.continuousOn)

variable (T k) in
/-- The piece `p` of a chart at the times in `T`. -/
def pullPiece (p : A'.Index × Set (Coord 3)) : A.Index × Set (Coord 4) :=
  (k p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})

theorem eq_of_pullPiece_eq {t : ℝ} (ht : t ∈ T) {p q : A'.Index × Set (Coord 3)}
    (e : pullPiece T k p = pullPiece T k q) : k p.1 = k q.1 ∧ p.2 = q.2 := by
  refine ⟨congrArg Prod.fst e, Set.ext fun x => ?_⟩
  have h1 := congrArg (timeCons t x ∈ ·.2) e
  simpa [pullPiece, ht, timeCons, spacePart] using h1

namespace IsPiece

variable {g : BifoldMetric A} {g' : BifoldMetric A'} (h : IsPiece g g' T c k)
include h

/-- Points of two charts over one point of the piece. -/
theorem chart_eq_iff {i j : A'.Index} {z z' : Coord 4} (hz : z ∈ A.domain (k i))
    (hz' : z' ∈ A.domain (k j)) : A.chart (k i) z = A.chart (k j) z' ↔
      z 0 = z' 0 ∧ A'.chart i (spacePart z) = A'.chart j (spacePart z') := by
  rw [h.domain_eq] at hz hz'
  rw [← timeCons_spacePart z, ← timeCons_spacePart z', h.chart_timeCons i hz.1 hz.2,
    h.chart_timeCons j hz'.1 hz'.2, h.injOn.eq_iff ⟨hz.1, trivial⟩ ⟨hz'.1, trivial⟩, Prod.mk.injEq]
  rfl

/-- The indices of one chart of the piece belong to copies of one chart. -/
theorem isCopy {t : ℝ} (ht : t ∈ T) {i j : A'.Index} (e : k i = k j) : A'.IsCopy A' i j := by
  have h1 (x) : x ∈ A'.domain i ↔ x ∈ A'.domain j := by
    have h2 := congrArg (timeCons t x ∈ A.domain ·) e
    simpa [h.domain_eq, ht, timeCons, spacePart] using h2
  refine ⟨Finset.map_injective (Fin.succEmb 3) ((h.axes_eq i).symm.trans
    ((congrArg A.axes e).trans (h.axes_eq j))), Set.ext h1, fun x hx => ?_⟩
  have h2 := congrFun (congrArg A.chart e) (timeCons t x)
  rw [h.chart_timeCons _ ht hx, h.chart_timeCons _ ht ((h1 x).1 hx)] at h2
  exact congrArg Prod.snd (h.injOn ⟨ht, trivial⟩ ⟨ht, trivial⟩ h2)

/-- The regular points of the piece. -/
theorem isRegularPoint_iff {i : A'.Index} {z : Coord 4} :
    A.IsRegularPoint (k i) z ↔ z 0 ∈ T ∧ A'.IsRegularPoint i (spacePart z) := by
  rw [BifoldAtlas.IsRegularPoint, h.domain_eq, h.isFree_iff, mem_ofPred_eq, and_assoc]
  rfl

open Classical in
/-- **The pull-back of a lift.** -/
theorem exists_isLiftPullBack (hP : IsPullBack P Q T k) (hT : T.Nonempty) {l : SpinLift Q U}
    (hl : ∀ p ∈ l.pieces, ∀ q ∈ l.pieces, k p.1 = k q.1 → p.2 = q.2 → ∀ x ∈ p.2,
      l.lift p q x x = 1) : ∃ L : SpinLift P (c '' (T ×ˢ U)),
        L.pieces = pullPiece T k '' l.pieces ∧ IsLiftPullBack L l T k := by
  obtain ⟨t, ht⟩ := hT
  let K := pullPiece T k '' l.pieces
  let f (p q : A.Index × Set (Coord 4)) (z z' : Coord 4) : ℍ[ℝ] := if h : p ∈ K ∧ q ∈ K then
    l.lift h.1.choose h.2.choose (spacePart z) (spacePart z') else 0
  have hreg {p} (hp : p ∈ l.pieces) {z} (hz : z ∈ (pullPiece T k p).2) :
      A.IsRegularPoint (k p.1) z :=
    h.isRegularPoint_iff.2 ⟨hz.1, ((l.isOpen_piece p hp).2 _ hz.2).1⟩
  have hch {p q} (hp : p ∈ l.pieces) (hq : q ∈ l.pieces) {z z'} (hz : z ∈ (pullPiece T k p).2)
      (hz' : z' ∈ (pullPiece T k q).2) (e : A.chart (k p.1) z = A.chart (k q.1) z') :
      z 0 = z' 0 ∧ A'.chart p.1 (spacePart z) = A'.chart q.1 (spacePart z') :=
    (h.chart_eq_iff (hreg hp hz).1 (hreg hq hz').1).1 e
  have hf {p q} (hp : p ∈ l.pieces) (hq : q ∈ l.pieces) {x y : Coord 3} (hx : x ∈ p.2)
      (hy : y ∈ q.2) (e : A'.chart p.1 x = A'.chart q.1 y) {z z' : Coord 4} (hz : spacePart z = x)
      (hz' : spacePart z' = y) : f (pullPiece T k p) (pullPiece T k q) z z' = l.lift p q x y := by
    have h1 : pullPiece T k p ∈ K ∧ pullPiece T k q ∈ K := ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩
    have h2 {p p'} (e : pullPiece T k p' = pullPiece T k p) {x} (hp : p ∈ l.pieces)
        (hp' : p' ∈ l.pieces) (hx : x ∈ p.2) : x ∈ p'.2 ∧ A'.chart p'.1 x = A'.chart p.1 x ∧
          l.lift p p' x x = 1 ∧ l.lift p' p x x = 1 := by
      obtain ⟨e1, e2⟩ := eq_of_pullPiece_eq ht e
      have hx' := e2.symm ▸ hx
      exact ⟨hx', (h.isCopy ht e1).eqOn_chart ((l.isOpen_piece p' hp').2 x hx').1.1,
        hl p hp p' hp' e1.symm e2.symm x hx, hl p' hp' p hp e1 e2 x hx'⟩
    obtain ⟨hp', ep⟩ := h1.1.choose_spec
    obtain ⟨hq', eq⟩ := h1.2.choose_spec
    obtain ⟨a1, a2, a3, -⟩ := h2 ep hp hp' hx
    obtain ⟨b1, b2, -, b4⟩ := h2 eq hq hq' hy
    simp only [f, dif_pos h1, hz, hz']
    rw [← one_mul (l.lift _ _ x y), ← b4, l.lift_comp _ hp' _ hq' _ hq x a1 y b1 y hy
      (a2.trans (e.trans b2.symm)) b2, ← mul_one (l.lift _ _ x y), ← a3, l.lift_comp _ hp _ hp' _ hq
        x hx x a1 y hy a2.symm (a2.trans e)]
  refine ⟨{
    pieces := K
    isOpen_piece := ?_
    exists_piece := ?_
    lift := f
    liftsRotation := ?_
    lift_comp := ?_
    continuousOn_lift := ?_ }, rfl, fun p hp => ⟨p, hp, rfl⟩, fun p hp q hq x hx y hy e t _ =>
      hf hp hq hx hy e rfl rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(h.isOpen.preimage (continuous_fst.comp timeEquiv.symm.continuous)).inter
      ((l.isOpen_piece p hp).1.preimage continuous_spacePart), fun z hz => ⟨hreg hp hz,
        (z 0, A'.chart p.1 (spacePart z)), ⟨hz.1, ((l.isOpen_piece p hp).2 _ hz.2).2⟩, ?_⟩⟩
    rw [← h.chart_timeCons p.1 hz.1 ((l.isOpen_piece p hp).2 _ hz.2).1.1]
    exact congrArg (A.chart (k p.1)) (timeCons_spacePart z)
  · rintro _ ⟨⟨t, m⟩, ⟨ht, hm⟩, rfl⟩
    obtain ⟨p, hp, x, hx, rfl⟩ := l.exists_piece m hm
    exact ⟨_, ⟨p, hp, rfl⟩, timeCons t x, ⟨ht, hx⟩,
      h.chart_timeCons p.1 ht ((l.isOpen_piece p hp).2 x hx).1.1⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ z hz z' hz' e
    obtain ⟨e0, e1⟩ := hch hp hq hz hz' e
    have h1 := hP p.1 q.1 _ _ ((l.isOpen_piece p hp).2 _ hz.2).1 ((l.isOpen_piece q hq).2 _ hz'.2).1
      e1 (z 0) hz.1
    rw [e0, timeCons_spacePart, ← e0, timeCons_spacePart] at h1
    rw [hf hp hq hz.2 hz'.2 e1 rfl rfl, pullPiece, pullPiece, h1]
    exact l.liftsRotation p hp q hq _ hz.2 _ hz'.2 e1
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨o, ho, rfl⟩ z hz z' hz' z'' hz'' e e'
    have e1 := (hch hp hq hz hz' e).2
    have e2 := (hch hq ho hz' hz'' e').2
    rw [hf hp hq hz.2 hz'.2 e1 rfl rfl, hf hq ho hz'.2 hz''.2 e2 rfl rfl,
      hf hp ho hz.2 hz''.2 (e1.trans e2) rfl rfl]
    exact l.lift_comp p hp q hq o ho _ hz.2 _ hz'.2 _ hz''.2 e1 e2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ N ψ hψ
    have h1 {r} (hr : r ∈ {r ∈ N ∩ (pullPiece T k p).2 | ψ r ∈ (pullPiece T k q).2}) :=
      (hch hp hq hr.1.2 hr.2 (hψ.2.2.2.2 r hr.1.1).symm).2
    exact ((continuousOn_lift_pairs l hp hq).comp ((continuousOn_spacePart hψ).mono fun r hr =>
      hr.1.1) fun r hr => ⟨hr.1.2.2, hr.2.2, h1 hr⟩).congr fun r hr =>
        hf hp hq hr.1.2.2 hr.2.2 (h1 hr) rfl rfl

/-- The pieces of a lift which has a pull-back agree if they belong to one piece of the latter. -/
private theorem lift_eq_one {t : ℝ} (ht : t ∈ T) {L : SpinLift P V} {l : SpinLift Q U}
    (hL : IsLiftPullBack L l T k) {p q : A'.Index × Set (Coord 3)} (hp : p ∈ l.pieces)
    (hq : q ∈ l.pieces) (e : pullPiece T k p = pullPiece T k q) {x : Coord 3} (hx : x ∈ p.2) :
    x ∈ q.2 ∧ A'.chart p.1 x = A'.chart q.1 x ∧ l.lift p q x x = 1 := by
  obtain ⟨e1, e2⟩ := eq_of_pullPiece_eq ht e
  have hx' := e2 ▸ hx
  have e3 := (h.isCopy ht e1).eqOn_chart ((l.isOpen_piece p hp).2 x hx).1.1
  refine ⟨hx', e3, ?_⟩
  rw [← hL.2 p hp q hq x hx x hx' e3 t ht]
  exact (congrArg (L.lift (pullPiece T k p) · _ _) e.symm).trans (lift_self L (hL.1 p hp) ⟨ht, hx⟩)

/-- The changes of frames of a pull-back. -/
private theorem lift_pullPiece {L : SpinLift P V} {l : SpinLift Q U} (hL : IsLiftPullBack L l T k)
    {p q : A'.Index × Set (Coord 3)} (hp : p ∈ l.pieces) (hq : q ∈ l.pieces) {z z' : Coord 4}
    (hz : z ∈ (pullPiece T k p).2) (hz' : z' ∈ (pullPiece T k q).2)
    (e : A.chart (k p.1) z = A.chart (k q.1) z') :
    L.lift (pullPiece T k p) (pullPiece T k q) z z' = l.lift p q (spacePart z) (spacePart z') := by
  obtain ⟨e0, e1⟩ := (h.chart_eq_iff (h.isRegularPoint_iff.2
    ⟨hz.1, ((l.isOpen_piece p hp).2 _ hz.2).1⟩).1 (h.isRegularPoint_iff.2
      ⟨hz'.1, ((l.isOpen_piece q hq).2 _ hz'.2).1⟩).1).1 e
  have h1 := hL.2 p hp q hq _ hz.2 _ hz'.2 e1 (z 0) hz.1
  rwa [e0, timeCons_spacePart, ← e0, timeCons_spacePart] at h1

open Classical in
/-- **The pull-back of an isomorphism** which extends to the lifts. -/
theorem isCompatible_pullBack (hT : T.Nonempty) (hP' : IsPullBack P' Q' T k) {L : SpinLift P V}
    {L' : SpinLift P' V'} {l : SpinLift Q U} {l' : SpinLift Q' U'} (hL : IsLiftPullBack L l T k)
    (hL₀ : L.pieces = pullPiece T k '' l.pieces) (hL' : IsLiftPullBack L' l' T k)
    (hL₀' : L'.pieces = pullPiece T k '' l'.pieces) {τ : FrameZeroForm A} {σ : FrameZeroForm A'}
    (hτ : ∀ i, ∀ z ∈ A.domain (k i), τ (k i) z = σ i (spacePart z)) {O : Set M}
    (hσ : l.IsCompatible l' O σ) : L.IsCompatible L' (c '' (T ×ˢ O)) τ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hσ
  obtain ⟨t, ht⟩ := hT
  let v (p q : A.Index × Set (Coord 4)) (z z' : Coord 4) : ℍ[ℝ] :=
    if h : p ∈ pullPiece T k '' l.pieces ∧ q ∈ pullPiece T k '' l'.pieces then
      u h.1.choose h.2.choose (spacePart z) (spacePart z') else 0
  have hv {p q} (hp : p ∈ l.pieces) (hq : q ∈ l'.pieces) {z z' : Coord 4} (hz : spacePart z ∈ p.2)
      (hz' : spacePart z' ∈ q.2) (e : A'.chart p.1 (spacePart z) = A'.chart q.1 (spacePart z'))
      (hO : A'.chart p.1 (spacePart z) ∈ O) : v (pullPiece T k p) (pullPiece T k q) z z' =
        u p q (spacePart z) (spacePart z') := by
    have h1 : pullPiece T k p ∈ pullPiece T k '' l.pieces ∧
        pullPiece T k q ∈ pullPiece T k '' l'.pieces := ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩
    obtain ⟨hp', ep⟩ := h1.1.choose_spec
    obtain ⟨hq', eq⟩ := h1.2.choose_spec
    obtain ⟨a1, a2, a3⟩ := h.lift_eq_one ht hL hp hp' ep.symm hz
    obtain ⟨b1, b2, b3⟩ := h.lift_eq_one ht hL' hq hq' eq.symm hz'
    have h2 := hu2 p hp _ hp' q hq _ hq' _ hz _ a1 _ hz' _ b1 a2 e (e.trans b2) hO
    rw [a3, b3, mul_one, one_mul] at h2
    simp only [v, dif_pos h1, h2]
  have hreg {p} (hp : p ∈ l.pieces) {z} (hz : z ∈ (pullPiece T k p).2) :
      A.IsRegularPoint (k p.1) z :=
    h.isRegularPoint_iff.2 ⟨hz.1, ((l.isOpen_piece p hp).2 _ hz.2).1⟩
  have hreg' {p} (hp : p ∈ l'.pieces) {z} (hz : z ∈ (pullPiece T k p).2) :
      A.IsRegularPoint (k p.1) z :=
    h.isRegularPoint_iff.2 ⟨hz.1, ((l'.isOpen_piece p hp).2 _ hz.2).1⟩
  have hO {p} (hp : p ∈ l.pieces) {z} (hz : z ∈ (pullPiece T k p).2)
      (hm : A.chart (k p.1) z ∈ c '' (T ×ˢ O)) : A'.chart p.1 (spacePart z) ∈ O := by
    obtain ⟨⟨s, m⟩, ⟨hs, hm⟩, e⟩ := hm
    rw [← timeCons_spacePart z, h.chart_timeCons p.1 hz.1 ((l.isOpen_piece p hp).2 _ hz.2).1.1] at e
    obtain rfl : m = A'.chart p.1 (spacePart z) :=
      congrArg Prod.snd (h.injOn ⟨hs, trivial⟩ ⟨hz.1, trivial⟩ e)
    exact hm
  rw [SpinLift.IsCompatible, hL₀, hL₀']
  refine ⟨v, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ z hz z' hz' e hm
    obtain ⟨e0, e1⟩ := (h.chart_eq_iff (hreg hp hz).1 (hreg' hq hz').1).1 e
    have h1 := hP' p.1 q.1 _ _ ((l.isOpen_piece p hp).2 _ hz.2).1
      ((l'.isOpen_piece q hq).2 _ hz'.2).1 e1 (z 0) hz.1
    rw [e0, timeCons_spacePart, ← e0, timeCons_spacePart] at h1
    rw [hv hp hq hz.2 hz'.2 e1 (hO hp hz hm), pullPiece, pullPiece, h1, hτ _ _ (hreg hp hz).1]
    exact hu1 p hp q hq _ hz.2 _ hz'.2 e1 (hO hp hz hm)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ x hx x' hx' y hy y' hy' e
      e' e'' hm
    have e1 := ((h.chart_eq_iff (hreg hp hx).1 (hreg hp' hx').1).1 e).2
    have e2 := ((h.chart_eq_iff (hreg hp hx).1 (hreg' hq hy).1).1 e').2
    have e3 := ((h.chart_eq_iff (hreg hp hx).1 (hreg' hq' hy').1).1 e'').2
    have hm' := hO hp hx hm
    rw [h.lift_pullPiece hL hp hp' hx hx' e, h.lift_pullPiece hL' hq hq' hy hy' (e'.symm.trans e''),
      hv hp hq hx.2 hy.2 e2 hm', hv hp' hq' hx'.2 hy'.2 (e1.symm.trans e3) (e1 ▸ hm')]
    exact hu2 p hp p' hp' q hq q' hq' _ hx.2 _ hx'.2 _ hy.2 _ hy'.2 e1 e2 e3 hm'
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ N ψ hψ
    have h1 {r} (hr : r ∈ {r ∈ N ∩ (pullPiece T k p).2 | ψ r ∈ (pullPiece T k q).2 ∧
        A.chart (pullPiece T k p).1 r ∈ c '' (T ×ˢ O)}) :=
      ((h.chart_eq_iff (hreg hp hr.1.2).1 (hreg' hq hr.2.1).1).1 (hψ.2.2.2.2 r hr.1.1).symm).2
    exact ((continuousOn_pairs (hu3 p hp q hq) (fun x hx => ((l.isOpen_piece p hp).2 x hx).1)
      fun x hx => ((l'.isOpen_piece q hq).2 x hx).1).comp ((continuousOn_spacePart hψ).mono
        fun r hr => hr.1.1) fun r hr => ⟨hr.1.2.2, hr.2.1.2, hO hp hr.1.2 hr.2.2, h1 hr⟩).congr
          fun r hr => hv hp hq hr.1.2.2 hr.2.1.2 (h1 hr) (hO hp hr.1.2 hr.2.2)

end IsPiece

end FurtherProofs.Orbifold.Official
