/-
Bifold bundles with lifts which come near each point from a given one.
-/
import Canon.Lemmas.GaugeAnalysis.WebRegularChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConvexFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Bundles which are given near each point

Changes of frames between the charts of a bifold which near each point are those of a given bundle
are the changes of frames of a bundle.  The same holds for lifts to unit quaternions.

## Main definitions

* `FurtherProofs.FoamMaps.IsLocalCharts`: charts which are charts of another bifold.
* `FurtherProofs.FoamMaps.IsLocalModel`: given bundles near a point.

## Main results

* `FurtherProofs.FoamMaps.HasLocalModels.exists_bundle`: the bundle.
* `FurtherProofs.FoamMaps.HasLocalModels.exists_spinLift`: the lift.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open InstantonWeb.FlatModel (isRotation_one)
open FurtherProofs.Orbifold.Official (IsSmoothChange exists_smoothFactor
  isFree_iff_of_isLift)

noncomputable section

namespace FurtherProofs.FoamMaps

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S R U w : Set W} {A : BifoldAtlas n I W S} {B : BifoldAtlas n I W R}

/-- The charts `i a` of the bifold `A` are the charts `k a` of the bifold `B` in other coordinates,
where these are defined. -/
structure IsLocalCharts (A : BifoldAtlas n I W S) (B : BifoldAtlas n I W R) {κ : Type*}
    (i : κ → A.Index) (k : κ → B.Index) (φ : κ → OpenPartialHomeomorph (Coord n) (Coord n)) :
    Prop where
  contDiffOn (a : κ) : ContDiffOn ℝ ∞ (φ a) (φ a).source
  contDiffOn_symm (a : κ) : ContDiffOn ℝ ∞ (φ a).symm (φ a).target
  target_subset (a : κ) : (φ a).target ⊆ B.domain (k a)
  isFree {a : κ} {x : Coord n} : x ∈ (φ a).source → IsFree (A.axes (i a)) x →
    IsFree (B.axes (k a)) (φ a x)
  chart_eq {a b : κ} {x y : Coord n} : x ∈ (φ a).source → y ∈ (φ b).source →
    A.chart (i a) x = A.chart (i b) y → B.chart (k a) (φ a x) = B.chart (k b) (φ b y)

/-- Near the point `m` the changes of frames `T` and the unit quaternions `q` on the pieces in `Q`
are those of the marked connection `c`, in other coordinates. -/
structure IsLocalModel {κ : Type*} (T : A.Index → A.Index → Coord n → Coord n → End3)
    (Q : Set (A.Index × Set (Coord n)))
    (q : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]) (m : W)
    (c : MarkedConnection B U w) (i : κ → A.Index) (k : κ → B.Index)
    (φ : κ → OpenPartialHomeomorph (Coord n) (Coord n)) (D : κ → Set (Coord n) → Set (Coord n)) :
    Prop extends IsLocalCharts A B i k φ where
  exists_index {j : A.Index} {x : Coord n} : x ∈ A.domain j → A.chart j x = m →
    ∃ a, i a = j ∧ x ∈ (φ a).source
  transition_eq {a b : κ} {x y : Coord n} : x ∈ (φ a).source → y ∈ (φ b).source →
    IsFree (A.axes (i a)) x → IsFree (A.axes (i b)) y → A.chart (i a) x = A.chart (i b) y →
      T (i a) (i b) x y = c.bundle.transition (k a) (k b) (φ a x) (φ b y)
  mem_pieces {a : κ} {V : Set (Coord n)} : (i a, V) ∈ Q → (k a, D a V) ∈ c.spin.pieces ∧
    MapsTo (φ a) (V ∩ (φ a).source) (D a V)
  lift_eq {a b : κ} {V V' : Set (Coord n)} {x y : Coord n} : (i a, V) ∈ Q → (i b, V') ∈ Q →
    x ∈ V ∩ (φ a).source → y ∈ V' ∩ (φ b).source → A.chart (i a) x = A.chart (i b) y →
      q (i a, V) (i b, V') x y = c.spin.lift (k a, D a V) (k b, D b V') (φ a x) (φ b y)

variable {κ : Type*} {T : A.Index → A.Index → Coord n → Coord n → End3}
  {Q : Set (A.Index × Set (Coord n))}
  {q : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]} {m : W}
  {c : MarkedConnection B U w} {i : κ → A.Index} {k : κ → B.Index}
  {φ : κ → OpenPartialHomeomorph (Coord n) (Coord n)} {D : κ → Set (Coord n) → Set (Coord n)}

namespace IsLocalCharts

variable (h : IsLocalCharts A B i k φ) {a b : κ} {V : Set (Coord n)} {ψ : Coord n → Coord n}
  {x : Coord n}
include h

theorem isRegularPoint (hx : x ∈ (φ a).source) (hf : IsFree (A.axes (i a)) x) :
    B.IsRegularPoint (k a) (φ a x) :=
  ⟨h.target_subset a ((φ a).map_source hx), h.isFree hx hf⟩

/-- Changes of charts in the other coordinates. -/
theorem isLift (hψ : A.IsLift (i a) (i b) V ψ) :
    B.IsLift (k a) (k b) ((φ a).target ∩ (φ a).symm ⁻¹' (V ∩ ψ ⁻¹' (φ b).source))
      fun x => φ b (ψ ((φ a).symm x)) := by
  refine ⟨(φ a).symm.isOpen_inter_preimage (hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1
    (φ b).open_source), fun x hx => h.target_subset a hx.1, fun x hx => h.target_subset b
      ((φ b).map_source hx.2.2), (h.contDiffOn b).comp (hψ.2.2.2.1.comp ((h.contDiffOn_symm a).mono
        inter_subset_left) fun x hx => hx.2.1) fun x hx => hx.2.2, fun x hx => ?_⟩
  rw [h.chart_eq hx.2.2 ((φ a).map_target hx.1) (hψ.2.2.2.2 _ hx.2.1), (φ a).right_inv hx.1]

end IsLocalCharts

variable (T Q q) in
/-- Near each point the changes of frames `T` and the unit quaternions `q` on the pieces in `Q` are
those of a marked connection. -/
def HasLocalModels : Prop :=
  ∀ m : W, ∃ (κ : Type) (R U w : Set W) (B : BifoldAtlas n I W R) (c : MarkedConnection B U w)
    (i : κ → A.Index) (k : κ → B.Index) (φ : κ → OpenPartialHomeomorph (Coord n) (Coord n))
    (D : κ → Set (Coord n) → Set (Coord n)), IsLocalModel T Q q m c i k φ D

namespace HasLocalModels

variable (h : HasLocalModels T Q q)
include h

theorem isRotation {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) : IsRotation (T i j x y) := by
  obtain ⟨κ, R, U, w, B, c, i, k, φ, D, h⟩ := h (A.chart i x)
  obtain ⟨a, rfl, ha⟩ := h.exists_index hx.1 rfl
  obtain ⟨b, rfl, hb⟩ := h.exists_index hy.1 e.symm
  rw [h.transition_eq ha hb hx.2 hy.2 e]
  exact c.bundle.isRotation _ _ _ _ (h.isRegularPoint ha hx.2) (h.isRegularPoint hb hy.2)
    (h.chart_eq ha hb e)

/-- **The bundle** with the given changes of frames. -/
theorem exists_bundle (h' : ∀ i, ∃ (R : Set W) (B : BifoldAtlas n I W R) (P : BifoldBundle B)
    (k : B.Index), B.axes k = A.axes i ∧ A.domain i ⊆ B.domain k ∧ ∀ x y, A.IsRegularPoint i x →
      A.IsRegularPoint i y → A.chart i x = A.chart i y → T i i x y = P.transition k k x y) :
    ∃ P : BifoldBundle A, P.transition = T := by
  classical
  refine ⟨{
    transition := T
    isRotation := fun i j x y hx hy e => h.isRotation hx hy e
    transition_self := fun i x hx => ?_
    transition_comp := fun i j l x y z hx hy hz e e' => ?_
    exists_extension := fun i j U ψ hψ => ?_
    nontrivial_action := fun i x hx s hs hs1 hsx hst U f hU hxU hf he => ?_ }, rfl⟩
  · obtain ⟨κ, R, U, w, B, c, i, k, φ, D, h⟩ := h (A.chart i x)
    obtain ⟨a, rfl, ha⟩ := h.exists_index hx.1 rfl
    rw [h.transition_eq ha ha hx.2 hx.2 rfl,
      c.bundle.transition_self _ _ (h.isRegularPoint ha hx.2)]
  · obtain ⟨κ, R, U, w, B, c, i, k, φ, D, h⟩ := h (A.chart i x)
    obtain ⟨a, rfl, ha⟩ := h.exists_index hx.1 rfl
    obtain ⟨b, rfl, hb⟩ := h.exists_index hy.1 e.symm
    obtain ⟨d, rfl, hd⟩ := h.exists_index hz.1 (e.trans e').symm
    rw [h.transition_eq ha hb hx.2 hy.2 e, h.transition_eq hb hd hy.2 hz.2 e',
      h.transition_eq ha hd hx.2 hz.2 (e.trans e')]
    exact c.bundle.transition_comp _ _ _ _ _ _ (h.isRegularPoint ha hx.2)
      (h.isRegularPoint hb hy.2) (h.isRegularPoint hd hz.2) (h.chart_eq ha hb e)
        (h.chart_eq hb hd e')
  · have h1 {y} (hy : y ∈ U) (hf : IsFree (A.axes i) y) : IsFree (A.axes j) (ψ y) :=
      (isFree_iff_of_isLift hψ hy).2 hf
    let T' (y : Coord n) : End3 := if y ∈ U ∧ IsFree (A.axes i) y then T i j y (ψ y) else 1
    have h2 : ∀ r ∈ U, IsSmoothChange {y | IsFree (A.axes i) y} r (fun _ => 1) T' := fun r hr => by
      obtain ⟨κ, R, U', w, B, c, i, k, φ, D, h⟩ := h (A.chart i r)
      obtain ⟨a, rfl, ha⟩ := h.exists_index (hψ.2.1 hr) rfl
      obtain ⟨b, rfl, hb⟩ := h.exists_index (hψ.2.2.1 hr) (hψ.2.2.2.2 r hr)
      obtain ⟨g, hg, hg'⟩ := c.bundle.exists_extension _ _ _ _ (h.isLift hψ)
      have h3 : MapsTo (φ a) (U ∩ ψ ⁻¹' (φ b).source ∩ (φ a).source)
          ((φ a).target ∩ (φ a).symm ⁻¹' (U ∩ ψ ⁻¹' (φ b).source)) := fun y hy =>
        ((φ a).image_source_inter_eq' _).subset ⟨y, hy.symm, rfl⟩
      refine ⟨_, g ∘ φ a, (hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1
        (φ b).open_source).inter (φ a).open_source, ⟨⟨hr, hb⟩, ha⟩,
          hg.comp ((h.contDiffOn a).mono inter_subset_right) h3, fun y hy => ?_⟩
      rw [mul_one, Function.comp_apply, hg' _ (h3 hy.1) (h.isFree hy.1.2 hy.2),
        (φ a).left_inv hy.1.2, ← h.transition_eq hy.1.2 hy.1.1.2 hy.2 (h1 hy.1.1.1 hy.2)
          (hψ.2.2.2.2 y hy.1.1.1).symm]
      exact (if_pos ⟨hy.1.1.1, hy.2⟩).symm
    obtain ⟨f, hf, -, he⟩ := exists_smoothFactor (fun _ => isRotation_one) (fun y => by
      dsimp only [T']
      split_ifs with hy
      exacts [h.isRotation ⟨hψ.2.1 hy.1, hy.2⟩ ⟨hψ.2.2.1 hy.1, h1 hy.1 hy.2⟩
        (hψ.2.2.2.2 y hy.1).symm, isRotation_one])
      (BifoldConnection.dense_setOf_isFree (A.axes i)) hψ.1 h2
    exact ⟨f, hf, fun r hr hr' => ((mul_one _).symm.trans (he r ⟨hr, hr'⟩)).trans
      (if_pos ⟨hr, hr'⟩)⟩
  · obtain ⟨R, B, P, k, h1, h2, h3⟩ := h' i
    refine P.nontrivial_action k x (h2 hx) s (h1 ▸ hs) hs1 hsx (h1 ▸ hst) (U ∩ A.domain i) f
      (hU.inter (A.isOpen_domain i)) ⟨hxU, hx⟩ (hf.mono inter_subset_left) fun r hr hr' => ?_
    have h4 : A.IsRegularPoint i r := ⟨hr.2, h1 ▸ hr'.2⟩
    have h5 := A.stable_domain i s hs hr.2
    have h6 := (A.chart_eq_iff i r hr.2 _ h5).2 ⟨s, hs, rfl⟩
    rw [he r hr.1 h4,
      h3 _ _ h4 ((isRegularPoint_iff h5).2 (h6 ▸ (isRegularPoint_iff hr.2).1 h4)) h6]

/-- **The lift** with the given pieces and quaternions. -/
theorem exists_spinLift {P : BifoldBundle A} (hP : P.transition = T) {O : Set W}
    (h1 : ∀ p ∈ Q, IsOpen p.2 ∧ ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ O)
    (h2 : ∀ m ∈ O, ∃ p ∈ Q, ∃ x ∈ p.2, A.chart p.1 x = m) :
    ∃ L : SpinLift P O, L.pieces = Q ∧ L.lift = q := by
  subst hP
  refine ⟨⟨Q, h1, h2, q, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro ⟨i, V⟩ hp ⟨j, V'⟩ hp' x hx y hy e
    obtain ⟨κ, R, U, w, B, c, i, k, φ, D, h⟩ := h (A.chart i x)
    have hx' := ((h1 _ hp).2 x hx).1
    have hy' := ((h1 _ hp').2 y hy).1
    obtain ⟨a, rfl, ha⟩ := h.exists_index hx'.1 rfl
    obtain ⟨b, rfl, hb⟩ := h.exists_index hy'.1 e.symm
    rw [h.lift_eq hp hp' ⟨hx, ha⟩ ⟨hy, hb⟩ e, h.transition_eq ha hb hx'.2 hy'.2 e]
    exact c.spin.liftsRotation _ (h.mem_pieces hp).1 _ (h.mem_pieces hp').1 _
      ((h.mem_pieces hp).2 ⟨hx, ha⟩) _ ((h.mem_pieces hp').2 ⟨hy, hb⟩) (h.chart_eq ha hb e)
  · rintro ⟨i, V⟩ hp ⟨j, V'⟩ hp' ⟨l, V''⟩ hp'' x hx y hy z hz e e'
    obtain ⟨κ, R, U, w, B, c, i, k, φ, D, h⟩ := h (A.chart i x)
    obtain ⟨a, rfl, ha⟩ := h.exists_index ((h1 _ hp).2 x hx).1.1 rfl
    obtain ⟨b, rfl, hb⟩ := h.exists_index ((h1 _ hp').2 y hy).1.1 e.symm
    obtain ⟨d, rfl, hd⟩ := h.exists_index ((h1 _ hp'').2 z hz).1.1 (e.trans e').symm
    rw [h.lift_eq hp hp' ⟨hx, ha⟩ ⟨hy, hb⟩ e, h.lift_eq hp' hp'' ⟨hy, hb⟩ ⟨hz, hd⟩ e',
      h.lift_eq hp hp'' ⟨hx, ha⟩ ⟨hz, hd⟩ (e.trans e')]
    exact c.spin.lift_comp _ (h.mem_pieces hp).1 _ (h.mem_pieces hp').1 _ (h.mem_pieces hp'').1 _
      ((h.mem_pieces hp).2 ⟨hx, ha⟩) _ ((h.mem_pieces hp').2 ⟨hy, hb⟩) _
        ((h.mem_pieces hp'').2 ⟨hz, hd⟩) (h.chart_eq ha hb e) (h.chart_eq hb hd e')
  · rintro ⟨i, V⟩ hp ⟨j, V'⟩ hp' U ψ hψ r hr
    obtain ⟨κ, R, U', w, B, c, i, k, φ, D, h⟩ := h (A.chart i r)
    obtain ⟨a, rfl, ha⟩ := h.exists_index (hψ.2.1 hr.1.1) rfl
    obtain ⟨b, rfl, hb⟩ := h.exists_index (hψ.2.2.1 hr.1.1) (hψ.2.2.2.2 r hr.1.1)
    have h3 := c.spin.continuousOn_lift _ (h.mem_pieces hp).1 _ (h.mem_pieces hp').1 _ _
      (h.isLift hψ)
    have h4 : U ∩ ψ ⁻¹' (φ b).source ∩ (φ a).source ∈ 𝓝 r :=
      ((hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 (φ b).open_source).inter
        (φ a).open_source).mem_nhds ⟨⟨hr.1.1, hb⟩, ha⟩
    refine (continuousWithinAt_inter h4).1 (((h3.comp ((φ a).continuousOn.mono fun y hy => hy.2.2)
      fun y hy => ?_).congr fun y hy => ?_) r ⟨hr, mem_of_mem_nhds h4⟩)
    · refine ⟨⟨((φ a).image_source_inter_eq' _).subset ⟨y, hy.2.symm, rfl⟩,
        (h.mem_pieces hp).2 ⟨hy.1.1.2, hy.2.2⟩⟩, ?_⟩
      rw [(φ a).left_inv hy.2.2]
      exact (h.mem_pieces hp').2 ⟨hy.1.2, hy.2.1.2⟩
    · rw [Function.comp_apply, (φ a).left_inv hy.2.2]
      exact h.lift_eq hp hp' ⟨hy.1.1.2, hy.2.2⟩ ⟨hy.1.2, hy.2.1.2⟩ (hψ.2.2.2.2 y hy.1.1.1).symm

end HasLocalModels

end FurtherProofs.FoamMaps
