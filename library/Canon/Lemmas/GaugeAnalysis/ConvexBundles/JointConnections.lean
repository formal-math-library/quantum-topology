/-
Marked connections over two atlases of one bifold.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointAtlas
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.MarkedConnections

/-!
# Marked connections over two atlases

A marked connection over all charts of two atlases of one bifold restricts to each of them.  Two
marked connections over the two atlases are isomorphic if they are the restrictions of one, up to
isomorphism.  If the chart domains are convex, each marked connection over the one atlas is
isomorphic to one over the other.

## Main definitions

* `InstantonWeb.MarkedConnection.left`, `InstantonWeb.MarkedConnection.right`: the restrictions.
* `InstantonWeb.MarkedConnection.Corresponds`: isomorphic marked connections over two atlases.

## Main results

* `InstantonWeb.MarkedConnection.exists_left_isIso`: every marked connection is a restriction.
* `InstantonWeb.MarkedConnection.Corresponds.exists_isIso_iff`: isomorphisms correspond.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis

noncomputable section

namespace InstantonWeb.MarkedConnection

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A B : BifoldAtlas n I M S} {h : A.IsJoined B}
  {h' : B.IsJoined A}

/-- Being isomorphic is an equivalence relation. -/
theorem equivalence_isIso : Equivalence fun c c' : MarkedConnection A U w => ∃ τ, c.IsIso c' τ :=
  ⟨fun c => ⟨_, BifoldConnection.isIso_refl c⟩, fun ⟨_, h⟩ => ⟨_, BifoldConnection.isIso_symm h⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, BifoldConnection.isIso_trans h h'⟩⟩

/-- The restriction of a marked connection over the charts of two atlases to the first. -/
def left (d : MarkedConnection (A.joint B h h') U w) : MarkedConnection A U w :=
  part (A := A.joint B h h') (κ := Sum.inl) A.exists_chart Sum.inl_injective d

/-- The restriction of a marked connection over the charts of two atlases to the second. -/
def right (d : MarkedConnection (A.joint B h h') U w) : MarkedConnection B U w :=
  part (A := A.joint B h h') (κ := Sum.inr) B.exists_chart Sum.inr_injective d

/-- Every marked connection is a restriction if the charts of the other atlas are convex. -/
theorem exists_left_isIso (hB : ∀ j, Convex ℝ (B.domain j)) (c : MarkedConnection A U w) :
    ∃ d : MarkedConnection (A.joint B h h') U w, d.left.IsIso c fun _ _ => 1 :=
  exists_part_isIso (A := A.joint B h h') (κ := Sum.inl) A.exists_chart Sum.inl_injective
    (Sum.rec (fun i hi => absurd (mem_range_self i) hi) fun j _ => hB j) c

theorem exists_right_isIso (hA : ∀ i, Convex ℝ (A.domain i)) (c : MarkedConnection B U w) :
    ∃ d : MarkedConnection (A.joint B h h') U w, d.right.IsIso c fun _ _ => 1 :=
  exists_part_isIso (A := A.joint B h h') (κ := Sum.inr) B.exists_chart Sum.inr_injective
    (Sum.rec (fun i _ => hA i) fun j hj => absurd (mem_range_self j) hj) c

theorem exists_left_isIso_iff {d d' : MarkedConnection (A.joint B h h') U w} :
    (∃ τ, d.left.IsIso d'.left τ) ↔ ∃ τ, d.IsIso d' τ :=
  exists_isIso_part_iff (A := A.joint B h h') (κ := Sum.inl) A.exists_chart Sum.inl_injective

theorem exists_right_isIso_iff {d d' : MarkedConnection (A.joint B h h') U w} :
    (∃ τ, d.right.IsIso d'.right τ) ↔ ∃ τ, d.IsIso d' τ :=
  exists_isIso_part_iff (A := A.joint B h h') (κ := Sum.inr) B.exists_chart Sum.inr_injective

/-- The marked connections `c` and `c'` over two atlases of one bifold are isomorphic: up to
isomorphism they are the restrictions of one marked connection over all charts of both. -/
def Corresponds (h : A.IsJoined B) (h' : B.IsJoined A) (c : MarkedConnection A U w)
    (c' : MarkedConnection B U w) : Prop :=
  ∃ d : MarkedConnection (A.joint B h h') U w, (∃ τ, d.left.IsIso c τ) ∧ ∃ τ, d.right.IsIso c' τ

variable {c₁ c₂ : MarkedConnection A U w} {c₁' c₂' : MarkedConnection B U w}

/-- **Marked connections are isomorphic exactly if the corresponding ones are.** -/
theorem Corresponds.exists_isIso_iff (h₁ : c₁.Corresponds h h' c₁')
    (h₂ : c₂.Corresponds h h' c₂') : (∃ τ, c₁.IsIso c₂ τ) ↔ ∃ τ, c₁'.IsIso c₂' τ := by
  obtain ⟨d₁, e₁, e₁'⟩ := h₁
  obtain ⟨d₂, e₂, e₂'⟩ := h₂
  have hA := equivalence_isIso (A := A) (U := U) (w := w)
  have hB := equivalence_isIso (A := B) (U := U) (w := w)
  have h1 := (exists_left_isIso_iff (d := d₁) (d' := d₂)).trans exists_right_isIso_iff.symm
  exact ⟨fun e => hB.trans (hB.symm e₁') (hB.trans (h1.1 (hA.trans e₁ (hA.trans e (hA.symm e₂))))
    e₂'), fun e => hA.trans (hA.symm e₁) (hA.trans (h1.2 (hB.trans e₁' (hB.trans e
      (hB.symm e₂')))) e₂)⟩

/-- A connection isomorphic to a corresponding one corresponds. -/
theorem Corresponds.trans (h₁ : c₁.Corresponds h h' c₁') (e : ∃ τ, c₁'.IsIso c₂' τ) :
    c₁.Corresponds h h' c₂' :=
  h₁.imp fun _ h => ⟨h.1, equivalence_isIso.trans h.2 e⟩

end InstantonWeb.MarkedConnection
