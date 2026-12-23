/-
The atlas of all charts of two atlases of one bifold.
-/
import Canon.InstantonFloer.Webs.Bifold

/-!
# The joint atlas of two atlases of one bifold

Two bifold atlases of one pair are atlases of one bifold if smooth maps over the identity join their
charts.  Then all their charts together are an atlas.  An atlas whose charts are restrictions of the
charts of another is a case.

## Main definitions

* `InstantonWeb.BifoldAtlas.IsJoined`: smooth maps join the charts of two atlases.
* `InstantonWeb.BifoldAtlas.joint`: the atlas of all their charts.
* `InstantonWeb.BifoldAtlas.IsRestriction`: the charts of one atlas are restrictions of charts of
  another.

## Main results

* `InstantonWeb.BifoldAtlas.IsRestriction.isJoined`: such atlases are atlases of one bifold.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace InstantonWeb.BifoldAtlas

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- Any two points of charts of `A` and of `B` over one point of the bifold are joined by a smooth
map of charts over the identity. -/
def IsJoined (A B : BifoldAtlas n I M S) : Prop :=
  ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ B.domain j, A.chart i x = B.chart j y →
    ∃ (U : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen U ∧ x ∈ U ∧ U ⊆ A.domain i ∧ ψ x = y ∧
      MapsTo ψ U (B.domain j) ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, B.chart j (ψ r) = A.chart i r

/-- The atlas of all charts of two atlases of one bifold. -/
def joint (A B : BifoldAtlas n I M S) (h : A.IsJoined B) (h' : B.IsJoined A) :
    BifoldAtlas n I M S where
  Index := A.Index ⊕ B.Index
  axes := Sum.elim A.axes B.axes
  card_axes := Sum.rec A.card_axes B.card_axes
  domain := Sum.elim A.domain B.domain
  isOpen_domain := Sum.rec A.isOpen_domain B.isOpen_domain
  stable_domain := Sum.rec A.stable_domain B.stable_domain
  chart := Sum.elim A.chart B.chart
  continuousOn_chart := Sum.rec A.continuousOn_chart B.continuousOn_chart
  isOpen_image := Sum.rec A.isOpen_image B.isOpen_image
  chart_eq_iff := Sum.rec A.chart_eq_iff B.chart_eq_iff
  chart_mem_iff := Sum.rec A.chart_mem_iff B.chart_mem_iff
  exists_chart p := (A.exists_chart p).imp' Sum.inl fun _ hi => hi
  contMDiffAt_chart := Sum.rec A.contMDiffAt_chart B.contMDiffAt_chart
  bijective_mfderiv := Sum.rec A.bijective_mfderiv B.bijective_mfderiv
  exists_lift := Sum.rec (fun i => Sum.rec (A.exists_lift i) (h i))
    fun i => Sum.rec (h' i) (B.exists_lift i)

/-- The charts of `B` are restrictions of the charts of `A` named by `f`. -/
def IsRestriction (B A : BifoldAtlas n I M S) (f : B.Index → A.Index) : Prop :=
  ∀ j, B.domain j ⊆ A.domain (f j) ∧ EqOn (B.chart j) (A.chart (f j)) (B.domain j)

/-- An atlas whose charts are restrictions of the charts of another is joined to it both ways. -/
theorem IsRestriction.isJoined {A B : BifoldAtlas n I M S} {f : B.Index → A.Index}
    (hf : B.IsRestriction A f) : A.IsJoined B ∧ B.IsJoined A := by
  refine ⟨fun i j x hx y hy h => ?_, fun j i y hy x hx h => ?_⟩
  · obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hl⟩ := A.exists_lift i (f j) x hx y ((hf j).1 hy)
      (h.trans ((hf j).2 hy))
    exact ⟨U ∩ ψ ⁻¹' B.domain j, ψ, hψ.continuousOn.isOpen_inter_preimage hU (B.isOpen_domain j),
      ⟨hxU, by rwa [mem_preimage, hψx]⟩, inter_subset_left.trans hUd, hψx, fun r hr => hr.2,
      hψ.mono inter_subset_left, fun r hr => ((hf j).2 hr.2).trans (hl r hr.1)⟩
  · obtain ⟨U, ψ, hU, hyU, hUd, hψy, hm, hψ, hl⟩ := A.exists_lift (f j) i y ((hf j).1 hy) x hx
      (((hf j).2 hy).symm.trans h)
    exact ⟨U ∩ B.domain j, ψ, hU.inter (B.isOpen_domain j), ⟨hyU, hy⟩, inter_subset_right, hψy,
      fun r hr => hm hr.1, hψ.mono inter_subset_left,
      fun r hr => (hl r hr.1).trans ((hf j).2 hr.2).symm⟩

end InstantonWeb.BifoldAtlas
