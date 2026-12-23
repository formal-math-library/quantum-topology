/-
Lemmas only: congruence of series up to the relations below a degree.
-/
import Canon.Geometry.SkeinCount.Series
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The closure of the relations

Two series are congruent below a degree when their difference agrees below it with a combination
of the relations.  This is an equivalence relation, so a family over a dense part of a connected
set of times which is locally constant for it is constant.

* `SkeinsOnBranes.IsCongruentBelow`: congruence below a degree.
* `SkeinsOnBranes.CompletedSkein.mk_eq_mk_iff`: equal classes are congruence below every degree.
* `IsPreconnected.rel_of_forall_eventually`: locally constant families are constant.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

/-- A relation that holds between the values at nearby points of a dense part of a preconnected
set holds between all values on that part. -/
theorem IsPreconnected.rel_of_forall_eventually {α β : Type*} [TopologicalSpace α]
    {r : β → β → Prop} (hr : Equivalence r) {s D : Set α} (hs : IsPreconnected s) (hDs : D ⊆ s)
    (hsD : s ⊆ closure D) {f : α → β} (h : ∀ x ∈ s, ∃ y, ∀ᶠ z in 𝓝[D] x, r (f z) y) {x y : α}
    (hx : x ∈ D) (hy : y ∈ D) : r (f x) (f y) := by
  have : Nonempty β := ⟨f x⟩
  choose! G hG using h
  have hloc : ∀ z ∈ s, ∀ᶠ z' in 𝓝[s] z, r (G z) (G z') := by
    intro z hz
    obtain ⟨O, hO, hzO, hsub⟩ := mem_nhdsWithin.1 (hG z hz)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), self_mem_nhdsWithin] with z' hz'
      hz's
    have : (𝓝[D] z').NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hsD hz's)
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ := (((hG z' hz's).and
      (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz'))).and self_mem_nhdsWithin).exists
    exact hr.trans (hr.symm (hsub ⟨h2, h3⟩)) h1
  have hself : ∀ z ∈ D, r (f z) (G z) := fun z hz => (hG z (hDs hz)).self_of_nhdsWithin hz
  exact hr.trans (hself x hx) (hr.trans
    (hs.induction₂ (fun z z' => r (G z) (G z')) hloc (fun _ _ _ _ _ _ => hr.trans)
      (fun _ _ _ _ => hr.symm) (hDs hx) (hDs hy)) (hr.symm (hself y hy)))

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {o : Manifold.Orientation IM M}

/-- The series agree below the degree `N` up to a combination of the relations. -/
def IsCongruentBelow (o : Manifold.Orientation IM M) (N : ℤ) (f g : SeriesSpace IM M) : Prop :=
  ∃ x ∈ Submodule.span (LaurentSeries (FramingRing M)) (relators o),
    ∀ n < N, x.coeff n = (f - g).coeff n

theorem equivalence_isCongruentBelow (o : Manifold.Orientation IM M) (N : ℤ) :
    Equivalence (IsCongruentBelow o N) where
  refl f := ⟨0, Submodule.zero_mem _, fun n _ => by rw [sub_self]⟩
  symm := fun {f g} ⟨x, hx, hx'⟩ => ⟨-x, Submodule.neg_mem _ hx, fun n hn => by
    rw [← neg_sub f g]
    exact congrArg Neg.neg (hx' n hn)⟩
  trans := fun {f g h} ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, Submodule.add_mem _ hx hy,
    fun n hn => by
    rw [← sub_add_sub_cancel f g h]
    exact congrArg₂ (· + ·) (hx' n hn) (hy' n hn)⟩

/-- Two series have one class in the completed skein exactly when they are congruent below every
degree. -/
theorem CompletedSkein.mk_eq_mk_iff {f g : SeriesSpace IM M} :
    CompletedSkein.mk o f = CompletedSkein.mk o g ↔ ∀ N, IsCongruentBelow o N f g :=
  Submodule.Quotient.eq _

end SkeinsOnBranes

end
