/-
The union of two bifold atlases.
-/
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# The union of two bifold atlases

Two atlases of one bifold, with smooth changes of charts between them, are parts of the atlas of all
their charts.  Marked connections in the charts of the two atlases are the same if they are parts of
one in all charts.

## Main definitions

* `InstantonWeb.BifoldAtlas.HasLifts A A'`: the changes of charts between the atlases are smooth.
* `InstantonWeb.BifoldAtlas.union A A'`: the charts of both atlases.
* `InstantonWeb.BifoldAtlas.IsCopy A A' i j`: a chart which is in both atlases.
* `InstantonWeb.BifoldAtlas.IsPart A B f O`: over `O` the atlas `A` is a part of the atlas `B`.
* `InstantonWeb.MarkedConnection.IsReduced c`: copies of one chart have the same frames.
* `InstantonWeb.MarkedConnection.IsPart c R f`: the marked connection `c` is a part of `R`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

namespace BifoldAtlas

/-- The changes of charts from the atlas `A` to the atlas `A'` lift to smooth maps. -/
def HasLifts (A A' : BifoldAtlas n I M S) : Prop :=
  ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A'.domain j, A.chart i x = A'.chart j y →
    ∃ (V : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen V ∧ x ∈ V ∧ V ⊆ A.domain i ∧ ψ x = y ∧
      MapsTo ψ V (A'.domain j) ∧ ContDiffOn ℝ ∞ ψ V ∧ ∀ r ∈ V, A'.chart j (ψ r) = A.chart i r

/-- The charts of two atlases. -/
def union (A A' : BifoldAtlas n I M S) (h : A.HasLifts A') (h' : A'.HasLifts A) :
    BifoldAtlas n I M S where
  Index := A.Index ⊕ A'.Index
  axes := Sum.elim A.axes A'.axes
  card_axes := Sum.rec A.card_axes A'.card_axes
  domain := Sum.elim A.domain A'.domain
  isOpen_domain := Sum.rec A.isOpen_domain A'.isOpen_domain
  stable_domain := Sum.rec A.stable_domain A'.stable_domain
  chart := Sum.elim A.chart A'.chart
  continuousOn_chart := Sum.rec A.continuousOn_chart A'.continuousOn_chart
  isOpen_image := Sum.rec A.isOpen_image A'.isOpen_image
  chart_eq_iff := Sum.rec A.chart_eq_iff A'.chart_eq_iff
  chart_mem_iff := Sum.rec A.chart_mem_iff A'.chart_mem_iff
  exists_chart p := (A.exists_chart p).imp' Sum.inl fun _ h => h
  contMDiffAt_chart := Sum.rec A.contMDiffAt_chart A'.contMDiffAt_chart
  bijective_mfderiv := Sum.rec A.bijective_mfderiv A'.bijective_mfderiv
  exists_lift := Sum.rec (fun i => Sum.rec (A.exists_lift i) (h i))
    fun i => Sum.rec (h' i) (A'.exists_lift i)

/-- The chart `i` of the atlas `A` is the chart `j` of the atlas `A'`. -/
structure IsCopy (A A' : BifoldAtlas n I M S) (i : A.Index) (j : A'.Index) : Prop where
  axes_eq : A.axes i = A'.axes j
  domain_eq : A.domain i = A'.domain j
  eqOn_chart : EqOn (A.chart i) (A'.chart j) (A.domain i)

/-- Over the set `O`, and so everywhere if it is not given, the chart `i` of the atlas `A` is the
chart `f i` of the atlas `B`. -/
structure IsPart (A B : BifoldAtlas n I M S) (f : A.Index → B.Index) (O : Set M := univ) :
    Prop where
  axes_eq (i : A.Index) : B.axes (f i) = A.axes i
  domain_inter_eq (i : A.Index) :
    B.domain (f i) ∩ A.chart i ⁻¹' O = A.domain i ∩ A.chart i ⁻¹' O
  chart_eq (i : A.Index) : B.chart (f i) = A.chart i

theorem IsPart.domain_eq {A B : BifoldAtlas n I M S} {f : A.Index → B.Index} (h : A.IsPart B f)
    (i : A.Index) : B.domain (f i) = A.domain i := by
  simpa using h.domain_inter_eq i

variable {A A' : BifoldAtlas n I M S} (h : A.HasLifts A') (h' : A'.HasLifts A)

theorem isPart_inl : A.IsPart (A.union A' h h') Sum.inl :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem isPart_inr : A'.IsPart (A.union A' h h') Sum.inr :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end BifoldAtlas

variable {A B : BifoldAtlas n I M S}

/-- In copies of one chart the frames of the bundle are the same, and so are those of the lift. -/
structure MarkedConnection.IsReduced (c : MarkedConnection A U w) : Prop where
  transition_eq_one {i j : A.Index} {x : Coord n} : A.IsCopy A i j → A.IsRegularPoint i x →
    c.bundle.transition i j x x = 1
  lift_eq_one {p q : A.Index × Set (Coord n)} {x : Coord n} : p ∈ c.spin.pieces →
    q ∈ c.spin.pieces → A.IsCopy A p.1 q.1 → p.2 = q.2 → x ∈ p.2 → c.spin.lift p q x x = 1

/-- In the charts `f i` the bundle `R` is the bundle `P`. -/
def BifoldBundle.IsPart (P : BifoldBundle A) (R : BifoldBundle B) (f : A.Index → B.Index) : Prop :=
  ∀ i j, R.transition (f i) (f j) = P.transition i j

/-- In the charts `f i` the marked connection `R` is the marked connection `c`. -/
structure MarkedConnection.IsPart (c : MarkedConnection A U w) (R : MarkedConnection B U w)
    (f : A.Index → B.Index) : Prop where
  bundle : c.bundle.IsPart R.bundle f
  form_eq (i : A.Index) : R.form (f i) = c.form i
  mem_pieces {p : A.Index × Set (Coord n)} : p ∈ c.spin.pieces → (f p.1, p.2) ∈ R.spin.pieces
  lift_eq {p q : A.Index × Set (Coord n)} : p ∈ c.spin.pieces → q ∈ c.spin.pieces →
    R.spin.lift (f p.1, p.2) (f q.1, q.2) = c.spin.lift p q

end InstantonWeb
