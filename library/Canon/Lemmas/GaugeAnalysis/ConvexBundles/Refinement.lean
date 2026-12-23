/-
Bifold bundles over smaller charts come from bundles over charts with convex domains.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldCone.Models
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Restriction
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointAtlas

/-!
# Bifold bundles over smaller charts

A bundle over the charts of an atlas restricts to smaller charts.  If the charts have convex
domains, every bundle over the smaller charts arises so, up to isomorphism: no bundle is lost by
asking for a frame on each of the larger charts.

## Main definitions

* `InstantonWeb.BifoldAtlas.IsRestriction.bundle`: the restriction of a bundle to smaller charts.

## Main results

* `InstantonWeb.BifoldAtlas.IsRestriction.exists_isBundleIso`: every bundle over the smaller charts
  is isomorphic to the restriction of one over charts with convex domains.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis

noncomputable section

namespace InstantonWeb.BifoldAtlas.IsRestriction

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A B : BifoldAtlas n I M S} {f : B.Index → A.Index}
  (hf : B.IsRestriction A f)

include hf

/-- The free points of a restricted chart. -/
theorem isFree_iff {j : B.Index} {y : Coord n} (hy : y ∈ B.domain j) :
    IsFree (B.axes j) y ↔ IsFree (A.axes (f j)) y := by
  rw [← not_iff_not, ← B.chart_mem_iff j y hy, ← A.chart_mem_iff (f j) y ((hf j).1 hy),
    (hf j).2 hy]

/-- The regular points of a restricted chart. -/
theorem isRegularPoint {j : B.Index} {y : Coord n} (hy : B.IsRegularPoint j y) :
    A.IsRegularPoint (f j) y :=
  ⟨(hf j).1 hy.1, (hf.isFree_iff hy.1).1 hy.2⟩

/-- Changes of restricted charts are changes of charts. -/
theorem isLift {i j : B.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : B.IsLift i j U ψ) : A.IsLift (f i) (f j) U ψ :=
  ⟨h.1, h.2.1.trans (hf i).1, fun _ hr => (hf j).1 (h.2.2.1 hr), h.2.2.2.1, fun r hr => by
    rw [← (hf j).2 (h.2.2.1 hr), h.2.2.2.2 r hr, (hf i).2 (h.2.1 hr)]⟩

/-- The points of restricted charts over one point. -/
theorem chart_eq {i j : B.Index} {x y : Coord n} (hx : x ∈ B.domain i) (hy : y ∈ B.domain j) :
    A.chart (f i) x = A.chart (f j) y ↔ B.chart i x = B.chart j y := by
  rw [(hf i).2 hx, (hf j).2 hy]

/-- The sign changes of a restricted chart that fix a point of it are those of the chart. -/
theorem mem_signGroup_iff {j : B.Index} {y : Coord n} (hy : y ∈ B.domain j)
    {s : Fin n → ℤˣ} (hs : signAct s y = y) :
    s ∈ signGroup (B.axes j) ↔ s ∈ signGroup (A.axes (f j)) := by
  have key : ∀ {t : Fin n → ℤˣ} {r : Coord n}, (∀ k, r k ≠ 0) → signAct s r = signAct t r → s = t :=
    fun {t r} hr he => funext fun k => by
      have h : ((s k : ℤ) : ℝ) * r k = ((t k : ℤ) : ℝ) * r k := congrArg (fun v : Coord n => v k) he
      exact Units.ext (Int.cast_injective (α := ℝ) (mul_right_cancel₀ (hr k) h))
  have ho : IsOpen (B.domain j ∩ signAct s ⁻¹' B.domain j) :=
    (B.isOpen_domain j).inter ((B.isOpen_domain j).preimage (continuous_signAct s))
  obtain ⟨r, ⟨hr, hr'⟩, h0⟩ := BifoldCone.exists_forall_ne_zero ho (x := y)
    ⟨hy, by rw [mem_preimage, hs]; exact hy⟩
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := (A.chart_eq_iff (f j) r ((hf j).1 hr) _ ((hf j).1 hr')).1
      ((hf.chart_eq hr hr').2 ((B.chart_eq_iff j r hr _ hr').2 ⟨s, h, rfl⟩))
    exact key h0 he ▸ ht
  · intro h
    obtain ⟨t, ht, he⟩ := (B.chart_eq_iff j r hr _ hr').1
      ((hf.chart_eq hr hr').1 ((A.chart_eq_iff (f j) r ((hf j).1 hr) _ ((hf j).1 hr')).2
        ⟨s, h, rfl⟩))
    exact key h0 he ▸ ht

/-- **The restriction of a bundle** to smaller charts. -/
def bundle (P : BifoldBundle A) : BifoldBundle B where
  transition i j := P.transition (f i) (f j)
  isRotation _ _ x y hx hy h := P.isRotation _ _ x y (hf.isRegularPoint hx) (hf.isRegularPoint hy)
    ((hf.chart_eq hx.1 hy.1).2 h)
  transition_self _ x hx := P.transition_self _ x (hf.isRegularPoint hx)
  transition_comp _ _ _ x y z hx hy hz h h' := P.transition_comp _ _ _ x y z (hf.isRegularPoint hx)
    (hf.isRegularPoint hy) (hf.isRegularPoint hz) ((hf.chart_eq hx.1 hy.1).2 h)
    ((hf.chart_eq hy.1 hz.1).2 h')
  exists_extension _ _ U ψ h := (P.exists_extension _ _ U ψ (hf.isLift h)).imp fun _ hg =>
    ⟨hg.1, fun r hr hfr => hg.2 r hr ((hf.isFree_iff (h.2.1 hr)).1 hfr)⟩
  nontrivial_action i x hx s hs h1 hsx hst U g hU hxU hg hgr :=
    P.nontrivial_action (f i) x ((hf i).1 hx) s ((hf.mem_signGroup_iff hx hsx).1 hs) h1 hsx
      (fun t ht htx => hst t ((hf.mem_signGroup_iff hx htx).2 ht) htx)
      (U ∩ B.domain i) g (hU.inter (B.isOpen_domain i)) ⟨hxU, hx⟩ (hg.mono inter_subset_left)
      fun r hr hr' => hgr r hr.1 ⟨hr.2, (hf.isFree_iff hr.2).2 hr'.2⟩

/-- **A bundle over smaller charts is the restriction of a bundle** over charts with convex domains,
up to isomorphism. -/
theorem exists_isBundleIso (hA : ∀ i, Convex ℝ (A.domain i)) (Q : BifoldBundle B) :
    ∃ (P : BifoldBundle A) (τ : FrameZeroForm B), (hf.bundle P).IsBundleIso Q τ := by
  obtain ⟨h, h'⟩ := hf.isJoined
  set C := A.joint B h h'
  have hcov : C.Covers (Sum.inr : B.Index → C.Index) := B.exists_chart
  have hleft : C.Covers (Sum.inl : A.Index → C.Index) := A.exists_chart
  obtain ⟨R, rfl⟩ : ∃ R : BifoldBundle C, R.part hcov = Q :=
    exists_part_eq hcov Sum.inr_injective (fun i hi => by
      rcases i with i | j
      · exact hA i
      · exact absurd (mem_range_self j) hi) Q
  have hl : ∀ j, C.IsLift (Sum.inl (f j)) (Sum.inr j) (B.domain j) id := fun j =>
    ⟨B.isOpen_domain j, (hf j).1, mapsTo_id _, contDiffOn_id, (hf j).2⟩
  choose τ hτ hτr using fun j => R.exists_extension _ _ _ _ (hl j)
  have hτr' : ∀ j y, B.IsRegularPoint j y →
      τ j y = R.transition (Sum.inl (f j)) (Sum.inr j) y y := fun j y hy =>
    hτr j y hy.1 ((hf.isFree_iff hy.1).1 hy.2)
  have hreg : ∀ j y, B.IsRegularPoint j y → C.IsRegularPoint (Sum.inl (f j)) y := fun j y hy =>
    hf.isRegularPoint hy
  refine ⟨R.part hleft, τ, hτ, fun j y hy => ?_, fun i j x y hx hy e => ?_⟩
  · refine isRotation_of_isFree (T := B.axes j) (B.isOpen_domain j) (hτ j).continuousOn
      (fun r hr hfr => ?_) hy
    rw [hτr' j r ⟨hr, hfr⟩]
    exact R.isRotation _ _ _ _ (hreg j r ⟨hr, hfr⟩) (show C.IsRegularPoint (Sum.inr j) r from
      ⟨hr, hfr⟩) ((hf j).2 hr).symm
  · have hx' : C.IsRegularPoint (Sum.inr i) x := hx
    have hy' : C.IsRegularPoint (Sum.inr j) y := hy
    rw [hτr' i x hx, hτr' j y hy]
    refine (R.transition_comp _ _ _ x x y (hreg i x hx) hx' hy' ((hf i).2 hx.1).symm e).trans ?_
    exact (R.transition_comp _ _ _ x y y (hreg i x hx) (hreg j y hy) hy'
      ((hf.chart_eq hx.1 hy.1).2 e) ((hf j).2 hy.1).symm).symm

end InstantonWeb.BifoldAtlas.IsRestriction
