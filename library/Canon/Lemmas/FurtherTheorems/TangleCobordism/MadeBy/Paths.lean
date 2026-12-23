/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Paths on circles

An injective path on finitely many circles runs along one of them, or against it.  So one runs from
one end of the path to the other, and on the way one passes the points of the path.

## Main definitions

* `FurtherTheorems.TangleCobordism.RunsPast`: running from one point to the next past given points.
* `FurtherTheorems.TangleCobordism.HasArcs`: four points joined in pairs.
* `FurtherTheorems.TangleCobordism.AreArcs`: the only two runs from one point of a set to the next.

## Main results

* `FurtherTheorems.TangleCobordism.runsPast_or`: an injective path is a run in one direction.
-/

open Set Function

namespace FurtherTheorems.TangleCobordism

section Action

variable {Q : Type*} [AddAction ℝ Q] {S S' W W' : Set Q} {x y z x' y' : Q}

/-- On the way from one point to the next there are other points. -/
theorem Runs.exists_midpoint (h : Runs S x y) : ∃ w ∉ S, Runs S x w ∧ Runs S w y := by
  obtain ⟨δ, hδ, rfl, h⟩ := h
  have h1 : 0 < δ / 2 ∧ δ / 2 < δ := ⟨by linarith, by linarith⟩
  exact ⟨_, h _ h1, ⟨_, h1.1, rfl, fun θ hθ => h θ ⟨hθ.1, hθ.2.trans h1.2⟩⟩,
    runs_of_lt h1.2 fun θ hθ => h θ ⟨h1.1.trans hθ.1, hθ.2⟩⟩

/-- Two runs that lead to one point have common points before. -/
theorem Runs.exists_notMem (h : Runs S x z) (h' : Runs S' y z) : ∃ w, w ∉ S ∧ w ∉ S' := by
  obtain ⟨δ, hδ, rfl, h⟩ := h
  obtain ⟨δ', hδ', e, h'⟩ := h'
  obtain ⟨ε, h0, h1⟩ := exists_between (lt_min hδ hδ')
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  refine ⟨(δ - ε) +ᵥ x, h _ ⟨by linarith, by linarith⟩, ?_⟩
  rw [sub_eq_neg_add, ← vadd_vadd, ← e, vadd_vadd, ← sub_eq_neg_add]
  exact h' _ ⟨by linarith, by linarith⟩

/-- Running on from the point `x` one comes to `y`, passes the points of `W` on the way, and meets
no point of the set `S` in between. -/
def RunsPast (S W : Set Q) (x y : Q) : Prop :=
  Runs S x y ∧ ∀ w ∈ W, Runs S x w ∧ Runs S w y

/-- One run after another. -/
theorem RunsPast.trans (h : RunsPast S W x y) (hy : y ∉ S) (h' : RunsPast S W' y z) :
    RunsPast S (insert y (W ∪ W')) x z := by
  refine ⟨h.1.trans hy h'.1, ?_⟩
  rintro w (rfl | hw | hw)
  · exact ⟨h.1, h'.1⟩
  · exact ⟨(h.2 w hw).1, (h.2 w hw).2.trans hy h'.1⟩
  · exact ⟨h.1.trans hy (h'.2 w hw).1, (h'.2 w hw).2⟩

/-- One runs from one of the points `x`, `y` to the other past the points of `W`. -/
def Joins (S W : Set Q) (x y : Q) : Prop :=
  RunsPast S W x y ∨ RunsPast S W y x

/-- The condition is symmetric. -/
theorem Joins.symm (h : Joins S W x y) : Joins S W y x := Or.symm h

/-- Two points that are joined to a third one, at which one does not stop, are joined. -/
theorem Joins.trans (h : Joins S W x z) (h' : Joins S W' y z) (hz : z ∉ S) (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x ≠ y) : Joins S (insert z (W ∪ W')) x y := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact absurd (h.1.left_unique h'.1 hx hy) hxy
  · exact Or.inl (h.trans hz h')
  · rw [union_comm]
    exact Or.inr (h'.trans hz h)
  · exact absurd (h.1.right_unique h'.1 hx hy) hxy

/-- The four points are joined in pairs, and there is nothing else between the points of `S`. -/
def HasArcs (S : Set Q) (p : Fin 4 → Q) : Prop :=
  ∃ W W', Joins S W (p 0) (p 1) ∧ Joins S W' (p 2) (p 3) ∧ Sᶜ ⊆ W ∪ W'

/-- One runs from the point `x` of the set `S` to the next one `y`, from `x'` to `y'`, and from no
other point of `S` to the next one. -/
def AreArcs (S : Set Q) (x y x' y' : Q) : Prop :=
  Runs S x y ∧ Runs S x' y' ∧
    ∀ u ∈ S, ∀ v ∈ S, Runs S u v → (u = x ∧ v = y) ∨ (u = x' ∧ v = y')

/-- The order of the two arcs does not matter. -/
theorem AreArcs.symm (h : AreArcs S x y x' y') : AreArcs S x' y' x y :=
  ⟨h.2.1, h.1, fun u hu v hv huv => (h.2.2 u hu v hv huv).symm⟩

/-- If there is nothing else between the points of `S`, two runs are the only ones. -/
theorem RunsPast.areArcs (h : RunsPast S W x y) (h' : RunsPast S W' x' y') (hW : Sᶜ ⊆ W ∪ W')
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) : AreArcs S x y x' y' := by
  refine ⟨h.1, h'.1, fun u hu v hv huv => ?_⟩
  obtain ⟨w, hw, h1, h2⟩ := huv.exists_midpoint
  refine (hW hw).imp (fun hw => ?_) fun hw => ?_
  · exact ⟨h1.left_unique (h.2 w hw).1 hu hx, h2.right_unique (h.2 w hw).2 hv hy⟩
  · exact ⟨h1.left_unique (h'.2 w hw).1 hu hx', h2.right_unique (h'.2 w hw).2 hv hy'⟩

/-- Four points joined in pairs are the ends of two arcs. -/
theorem HasArcs.areArcs {p : Fin 4 → Q} (h : HasArcs S p) (hp : ∀ i, p i ∈ S) :
    (AreArcs S (p 0) (p 1) (p 2) (p 3) ∨ AreArcs S (p 1) (p 0) (p 2) (p 3)) ∨
      AreArcs S (p 0) (p 1) (p 3) (p 2) ∨ AreArcs S (p 1) (p 0) (p 3) (p 2) := by
  obtain ⟨W, W', h, h', hW⟩ := h
  exact h'.imp
    (fun h' => h.imp (fun h => h.areArcs h' hW (hp _) (hp _) (hp _) (hp _))
      fun h => h.areArcs h' hW (hp _) (hp _) (hp _) (hp _))
    fun h' => h.imp (fun h => h.areArcs h' hW (hp _) (hp _) (hp _) (hp _))
      fun h => h.areArcs h' hW (hp _) (hp _) (hp _) (hp _)

end Action

variable {n : ℕ} {g : ℝ → CirclePoint n} {a b : ℝ}

/-- An injective path on circles runs along one circle in one direction. -/
theorem exists_param (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b)) :
    ∃ (i : Fin n) (φ : ℝ → ℝ), ContinuousOn φ (Icc a b) ∧
      (StrictMonoOn φ (Icc a b) ∨ StrictAntiOn φ (Icc a b)) ∧
      ∀ t ∈ Icc a b, circlePoint i (φ t) = g t := by
  have hc : Continuous fun t : ℝ => g (projIcc a b hab.le t) :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
      (projIcc a b hab.le t).2
  have h1 : Continuous fun x : CirclePoint n => x.1 := continuous_sigma fun _ => continuous_const
  have h2 : Continuous fun x : CirclePoint n => x.2 := continuous_sigma fun _ => continuous_id
  obtain ⟨c, hc0⟩ := QuotientAddGroup.mk_surjective (g (projIcc a b hab.le 0)).2
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := (AddCircle.isCoveringMap_coe
    (2 * Real.pi)).existsUnique_continuousMap_lifts ⟨_, h2.comp hc⟩ 0 c hc0
  have h3 : ∀ t ∈ Icc a b, circlePoint (g (projIcc a b hab.le 0)).1 (φ t) = g t := by
    intro t ht
    have h4 := PreconnectedSpace.constant inferInstance (h1.comp hc) (x := 0) (y := t)
    have h5 : ((φ t : ℝ) : AddCircle (2 * Real.pi)) = (g (projIcc a b hab.le t)).2 := congrFun hφ t
    rw [comp_apply, comp_apply] at h4
    rw [circlePoint, h4, h5, projIcc_of_mem hab.le ht]
  refine ⟨_, φ, φ.continuous.continuousOn, φ.continuous.continuousOn.strictMonoOn_of_injOn_Icc'
    hab.le fun s hs t ht hst => hi hs ht ?_, h3⟩
  rw [← h3 s hs, ← h3 t ht, hst]

/-- An injective path on circles is a run from one of its ends to the other. -/
theorem runsPast_or (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    {S : Set (CirclePoint n)} (hS : ∀ t ∈ Ioo a b, g t ∉ S) :
    RunsPast S (g '' Ioo a b) (g a) (g b) ∨ RunsPast S (g '' Ioo a b) (g b) (g a) := by
  obtain ⟨i, φ, hc, hφ, hg⟩ := exists_param hab hg hi
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, φ s < φ t → Runs S (g s) (g t) := by
    intro s hs t ht hst
    have h1 := runs_of_lt (S := S) (x := circlePoint i 0) hst fun θ hθ => ?_
    · simpa only [vadd_circlePoint, zero_add, hg s hs, hg t ht] using h1
    · obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc (hc.mono (uIcc_subset_Icc hs ht))
        (Icc_subset_uIcc (Ioo_subset_Icc_self hθ))
      have hu' := uIcc_subset_Icc hs ht hu
      have h2 : u ≠ s := fun h => hθ.1.ne (by rw [h])
      have h3 : u ≠ t := fun h => hθ.2.ne (by rw [h])
      rw [vadd_circlePoint, zero_add, hg u hu']
      refine hS u ?_
      rcases mem_uIcc.1 hu with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact ⟨hs.1.trans_lt (h4.lt_of_ne h2.symm), (h5.lt_of_ne h3).trans_le ht.2⟩
      · exact ⟨ht.1.trans_lt (h4.lt_of_ne h3.symm), (h5.lt_of_ne h2).trans_le hs.2⟩
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  refine hφ.imp (fun hφ => ⟨key a ha b hb (hφ ha hb hab), ?_⟩)
    fun hφ => ⟨key b hb a ha (hφ ha hb hab), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨key a ha t ht' (hφ ha ht' ht.1), key t ht' b hb (hφ ht' hb ht.2)⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' := Ioo_subset_Icc_self ht
    exact ⟨key b hb t ht' (hφ ht' hb ht.2), key t ht' a ha (hφ ha ht' ht.1)⟩

end FurtherTheorems.TangleCobordism
