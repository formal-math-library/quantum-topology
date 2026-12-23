/-
Pull-backs of lifts of bifold bundles to the unit quaternions.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts

/-!
# Pull-backs of lifts

A lift of a bifold bundle to the unit quaternions may be pulled back piece by piece, along maps of
the pieces which carry points over one point to points over one point.  Isomorphisms of lifts are
pulled back with them.

## Main definition

* `InstantonWeb.SpinLift.IsPulled`: pull-backs of lifts.

## Main results

* `InstantonWeb.SpinLift.exists_isPulled`: they exist.
* `InstantonWeb.SpinLift.IsPulled.trans`: composites.
* `InstantonWeb.SpinLift.IsPulled.isCompatible`: isomorphisms are pulled back.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold.Official (continuousOn_pairs continuousOn_lift_pairs)

noncomputable section

namespace InstantonWeb.SpinLift

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} {A : BifoldAtlas n I W S} {P P' : BifoldBundle A} {R R' : Set W}
  {n₁ : ℕ} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {W₁ : Type*} [TopologicalSpace W₁]
  [ChartedSpace H₁ W₁] {S₁ : Set W₁} {A₁ : BifoldAtlas n₁ I₁ W₁ S₁} {P₁ P₁' : BifoldBundle A₁}
  {R₁ R₁' : Set W₁}

/-- The lift `K` is the pull-back of the lift `L`: the maps `e p` of the pieces `p` of `K` to the
pieces `a p` of `L` carry points over one point to points over one point. -/
structure IsPulled (K : SpinLift P R) (L : SpinLift P₁ R₁)
    (a : A.Index × Set (Coord n) → A₁.Index × Set (Coord n₁))
    (e : A.Index × Set (Coord n) → Coord n → Coord n₁) : Prop where
  mem_pieces {p : A.Index × Set (Coord n)} : p ∈ K.pieces → a p ∈ L.pieces
  continuousOn {p : A.Index × Set (Coord n)} : p ∈ K.pieces → ContinuousOn (e p) p.2
  mapsTo {p : A.Index × Set (Coord n)} : p ∈ K.pieces → MapsTo (e p) p.2 (a p).2
  chart_eq {p q : A.Index × Set (Coord n)} : p ∈ K.pieces → q ∈ K.pieces → ∀ {x y}, x ∈ p.2 →
    y ∈ q.2 → A.chart p.1 x = A.chart q.1 y →
      A₁.chart (a p).1 (e p x) = A₁.chart (a q).1 (e q y)
  lift_eq {p q : A.Index × Set (Coord n)} : p ∈ K.pieces → q ∈ K.pieces → ∀ {x y}, x ∈ p.2 →
    y ∈ q.2 → A.chart p.1 x = A.chart q.1 y → K.lift p q x y = L.lift (a p) (a q) (e p x) (e q y)

/-- A lift is the pull-back of itself. -/
theorem isPulled_refl (L : SpinLift P R) : L.IsPulled L id fun _ => id where
  mem_pieces hp := hp
  continuousOn _ := continuousOn_id
  mapsTo _ := mapsTo_id _
  chart_eq _ _ _ _ _ _ h := h
  lift_eq _ _ _ _ _ _ _ := rfl

/-- **Pull-backs of lifts** exist. -/
theorem exists_isPulled (L : SpinLift P₁ R₁) {s : Set (A.Index × Set (Coord n))}
    (hs : ∀ p ∈ s, IsOpen p.2 ∧ ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R)
    (hR : ∀ m ∈ R, ∃ p ∈ s, ∃ x ∈ p.2, A.chart p.1 x = m)
    {a : A.Index × Set (Coord n) → A₁.Index × Set (Coord n₁)}
    {e : A.Index × Set (Coord n) → Coord n → Coord n₁} (ha : ∀ p ∈ s, a p ∈ L.pieces)
    (he : ∀ p ∈ s, ContinuousOn (e p) p.2) (hae : ∀ p ∈ s, MapsTo (e p) p.2 (a p).2)
    (hP : ∀ p ∈ s, ∀ q ∈ s, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A₁.chart (a p).1 (e p x) = A₁.chart (a q).1 (e q y) ∧
        P.transition p.1 q.1 x y = P₁.transition (a p).1 (a q).1 (e p x) (e q y)) :
    ∃ K : SpinLift P R, K.pieces = s ∧ K.IsPulled L a e :=
  ⟨{  pieces := s
      isOpen_piece := hs
      exists_piece := hR
      lift := fun p q x y => L.lift (a p) (a q) (e p x) (e q y)
      liftsRotation := fun p hp q hq x hx y hy h => (hP p hp q hq x hx y hy h).2 ▸
        L.liftsRotation _ (ha p hp) _ (ha q hq) _ (hae p hp hx) _ (hae q hq hy)
          (hP p hp q hq x hx y hy h).1
      lift_comp := fun p hp q hq r hr x hx y hy z hz h h' => L.lift_comp _ (ha p hp) _ (ha q hq) _
        (ha r hr) _ (hae p hp hx) _ (hae q hq hy) _ (hae r hr hz) (hP p hp q hq x hx y hy h).1
          (hP q hq r hr y hy z hz h').1
      continuousOn_lift := fun p hp q hq _ ψ hψ => (continuousOn_lift_pairs L (ha p hp)
        (ha q hq)).comp (((he p hp).mono fun _ hr => hr.1.2).prodMk ((he q hq).comp
          (hψ.2.2.2.1.continuousOn.mono fun _ hr => hr.1.1) fun _ hr => hr.2)) fun r hr =>
            ⟨hae p hp hr.1.2, hae q hq hr.2, (hP p hp q hq r hr.1.2 (ψ r) hr.2
              (hψ.2.2.2.2 r hr.1.1).symm).1⟩ }, rfl, ha _, he _, hae _,
    fun hp hq _ _ hx hy h => (hP _ hp _ hq _ hx _ hy h).1, fun _ _ _ _ _ _ _ => rfl⟩

variable {K : SpinLift P R} {L : SpinLift P₁ R₁}
  {a a' : A.Index × Set (Coord n) → A₁.Index × Set (Coord n₁)}
  {e e' : A.Index × Set (Coord n) → Coord n → Coord n₁}

/-- **Composites.** -/
theorem IsPulled.trans (hK : K.IsPulled L a e) {n₂ : ℕ} {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace H₂ W₂] {S₂ : Set W₂}
    {A₂ : BifoldAtlas n₂ I₂ W₂ S₂} {P₂ : BifoldBundle A₂} {R₂ : Set W₂} {L₂ : SpinLift P₂ R₂}
    {b : A₁.Index × Set (Coord n₁) → A₂.Index × Set (Coord n₂)}
    {f : A₁.Index × Set (Coord n₁) → Coord n₁ → Coord n₂} (hL : L.IsPulled L₂ b f) :
    K.IsPulled L₂ (fun p => b (a p)) fun p x => f (a p) (e p x) where
  mem_pieces hp := hL.mem_pieces (hK.mem_pieces hp)
  continuousOn hp := (hL.continuousOn (hK.mem_pieces hp)).comp (hK.continuousOn hp) (hK.mapsTo hp)
  mapsTo hp := (hL.mapsTo (hK.mem_pieces hp)).comp (hK.mapsTo hp)
  chart_eq hp hq _ _ hx hy h := hL.chart_eq (hK.mem_pieces hp) (hK.mem_pieces hq) (hK.mapsTo hp hx)
    (hK.mapsTo hq hy) (hK.chart_eq hp hq hx hy h)
  lift_eq hp hq _ _ hx hy h := (hK.lift_eq hp hq hx hy h).trans (hL.lift_eq (hK.mem_pieces hp)
    (hK.mem_pieces hq) (hK.mapsTo hp hx) (hK.mapsTo hq hy) (hK.chart_eq hp hq hx hy h))

/-- **Isomorphisms of lifts** are pulled back. -/
theorem IsPulled.isCompatible (hK : K.IsPulled L a e) {K' : SpinLift P' R'} {L' : SpinLift P₁' R₁'}
    (hK' : K'.IsPulled L' a' e') {T₁ : Set W₁} {τ₁ : FrameZeroForm A₁}
    (h : L.IsCompatible L' T₁ τ₁) {T : Set W} {τ : FrameZeroForm A}
    (hT : ∀ p ∈ K.pieces, ∀ q ∈ K'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ T → A₁.chart (a p).1 (e p x) = A₁.chart (a' q).1 (e' q y) ∧
        A₁.chart (a p).1 (e p x) ∈ T₁ ∧ P'.transition p.1 q.1 x y * τ p.1 x =
          P₁'.transition (a p).1 (a' q).1 (e p x) (e' q y) * τ₁ (a p).1 (e p x)) :
    K.IsCompatible K' T τ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  refine ⟨fun p q x y => u (a p) (a' q) (e p x) (e' q y), fun p hp q hq x hx y hy h hm => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' h h' h'' hm => ?_,
    fun p hp q hq U ψ hψ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hT p hp q hq x hx y hy h hm
    rw [h3]
    exact hu1 _ (hK.mem_pieces hp) _ (hK'.mem_pieces hq) _ (hK.mapsTo hp hx) _ (hK'.mapsTo hq hy)
      h1 h2
  · rw [hK.lift_eq hp hp' hx hx' h, hK'.lift_eq hq hq' hy hy' (h'.symm.trans h'')]
    exact hu2 _ (hK.mem_pieces hp) _ (hK.mem_pieces hp') _ (hK'.mem_pieces hq) _
      (hK'.mem_pieces hq') _ (hK.mapsTo hp hx) _ (hK.mapsTo hp' hx') _ (hK'.mapsTo hq hy) _
      (hK'.mapsTo hq' hy') (hK.chart_eq hp hp' hx hx' h) (hT p hp q hq x hx y hy h' hm).1
      (hT p hp q' hq' x hx y' hy' h'' hm).1 (hT p hp q hq x hx y hy h' hm).2.1
  · refine (continuousOn_pairs (hu3 _ (hK.mem_pieces hp) _ (hK'.mem_pieces hq))
      (fun x hx => ((L.isOpen_piece _ (hK.mem_pieces hp)).2 x hx).1)
      fun x hx => ((L'.isOpen_piece _ (hK'.mem_pieces hq)).2 x hx).1).comp
        (((hK.continuousOn hp).mono fun r hr => hr.1.2).prodMk ((hK'.continuousOn hq).comp
          (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2.1)) fun r hr => ?_
    obtain ⟨h1, h2, -⟩ := hT p hp q hq r hr.1.2 (ψ r) hr.2.1 (hψ.2.2.2.2 r hr.1.1).symm hr.2.2
    exact ⟨hK.mapsTo hp hr.1.2, hK'.mapsTo hq hr.2.1, h2, h1⟩

end InstantonWeb.SpinLift
