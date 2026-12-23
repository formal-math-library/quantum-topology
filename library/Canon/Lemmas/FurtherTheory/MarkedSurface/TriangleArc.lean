/-
Arcs through the glued sides of triangles.
-/
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Mathlib.Topology.Connected.PathConnected

/-!
# Arcs through the sides of triangles

A sequence of triangles in which a side of each lies on the same edge as a side of the next is run
through by an arc of the surface glued from the triangles. If there is a crossing, then all such
arcs are homotopic.

## Main results

* `MarkedSurface.exists_recordedArcs`: pieces in the triangles make up arcs with given crossings.
* `MarkedSurface.isPathConnected_recordedArcs`: such arcs are deformed into each other.
-/

open Set unitInterval Surface

namespace MarkedSurface

variable {F E : Type*} {d : ℕ}

/-- Pieces in the triangles, joined at their ends, make up arcs with a given record, which change
continuously with the pieces. -/
theorem exists_recordedArcs {side : F → Fin 3 → E} {U : Type*} [TopologicalSpace U]
    {face : Fin (d + 1) → F} {exit entry : Fin d → Fin 3}
    (y : Fin (d + 1) → C(U × unitInterval, stdSimplex ℝ (Fin 3)))
    (h0 : ∀ u, ∃ i, (y 0 (u, 0)).1 i = 1) (h1 : ∀ u, ∃ i, (y (Fin.last d) (u, 1)).1 i = 1)
    (hs : ∀ u (j : Fin d), (y j.castSucc (u, 1)).1 (exit j + 2) = 0 ∧
      (y j.succ (u, 0)).1 (entry j + 2) = 0)
    (hn : ∀ u j k, (y j (u, 0)).1 k = 0 → (y j (u, 1)).1 k = 0 → d = 0 ∧ y j (u, 0) ≠ y j (u, 1))
    (hp : ∀ u j s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (y j (u, s)).1 i)
    (hg : ∀ u (j : Fin d), ∃ h h',
      IdealRealization.mk side (face j.castSucc) ⟨(y j.castSucc (u, 1)).1, h⟩ =
        IdealRealization.mk side (face j.succ) ⟨(y j.succ (u, 0)).1, h'⟩) :
    ∃ H : C(U, C(Ioo (0 : ℝ) (d + 1), IdealRealization side)), ∀ u,
      H u ∈ recordedArcs side face exit entry ∧
      ∀ (j : Fin (d + 1)) (s : unitInterval) (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1)),
        ∃ hx, H u ⟨(j : ℕ) + s, h⟩ = IdealRealization.mk side (face j) ⟨(y j (u, s)).1, hx⟩ := by
  have hm : ∀ (j : Fin (d + 1)) u (s : unitInterval), ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1) →
      (y j (u, s)).1 ∈ idealTriangle := fun j u s h =>
    mem_idealTriangle_of_piece (x := (y j).comp ⟨fun s => (u, s), by fun_prop⟩) (hp u j)
      (fun e => by
        subst e
        exact Fin.cases (fun h => by simp at h) (fun i _ => (hg u i).choose_spec.choose) j h)
      (fun e => by
        subst e
        exact Fin.lastCases (fun h => by simp at h) (fun i _ => (hg u i).choose) j h)
  obtain ⟨H, hH⟩ := exists_glued_curve (side := side) (face := face) y hm fun j u h h' =>
    (hg u j).choose_spec.choose_spec
  exact ⟨H.curry, fun u => ⟨⟨fun j => (y j).comp ⟨fun s => (u, s), by fun_prop⟩, h0 u, h1 u, hs u,
    hn u, hp u, fun j s h => ⟨hm j u s h, hH j u s h⟩⟩, fun j s h => ⟨hm j u s h, hH j u s h⟩⟩⟩

/-- **A crossing record determines its arc.** If the side `exit j` of each triangle lies on the same
edge as the side `entry j` of the next, and no triangle is left by the side by which it was entered,
then there is an oriented arc with this record, and any two are deformed into each other through
such arcs. -/
theorem isPathConnected_recordedArcs {side : F → Fin 3 → E} {face : Fin (d + 1) → F}
    {exit entry : Fin d → Fin 3}
    (hside : ∀ j, side (face j.castSucc) (exit j) = side (face j.succ) (entry j))
    (hturn : ∀ j j' : Fin d, (j : ℕ) + 1 = j' → entry j ≠ exit j') (hd : 0 < d) :
    IsPathConnected (recordedArcs side face exit entry) := by
  obtain ⟨d, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨γ₀, x, hx0, hx1, hx, hab, hxi, hγ₀⟩ := exists_minimal_curve hside hturn
  have hs : ∀ j : Fin (d + 1), (x j.castSucc 1).1 (exit j + 2) = 0 ∧
      (x j.succ 0).1 (entry j + 2) = 0 := fun j => by simp [hx, sideMiddle]
  refine ⟨γ₀, ⟨x, ⟨_, hx0⟩, ⟨_, hx1⟩, hs, fun j k h0 h1 => absurd h1 (hab j k h0), hxi, hγ₀⟩,
    fun {γ} hγ => ?_⟩
  obtain ⟨x', ⟨i, hi⟩, ⟨i', hi'⟩, hs', hn', hp', hγ⟩ := hγ
  replace hn' : ∀ j k, (x' j 0).1 k = 0 → (x' j 1).1 k ≠ 0 := fun j k h0 h1 =>
    hd.ne' (hn' j k h0 h1).1
  obtain ⟨H', hH'⟩ := exists_recordedArcs (side := side) (U := unitInterval) (face := face)
    (exit := exit) (entry := entry) (fun j => ⟨fun p => between p.1 (x j p.2) (x' j p.2),
      continuous_between continuous_fst ((x j).continuous.comp continuous_snd)
        ((x' j).continuous.comp continuous_snd)⟩)
    (fun u => ⟨exit 0 + 2, by
      obtain rfl := eq_of_vertex hi fun h => hn' 0 _ h (hs' 0).1
      simp only [ContinuousMap.coe_mk, between_apply, hx0, hi]; ring⟩)
    (fun u => ⟨entry (Fin.last d) + 2, by
      obtain rfl := eq_of_vertex hi' fun h => hn' (Fin.last (d + 1)) _ (hs' (Fin.last d)).2 h
      simp only [ContinuousMap.coe_mk, between_apply, hx1, hi']; ring⟩)
    (fun u j => ⟨by
      simp only [ContinuousMap.coe_mk, between_apply, (hs j).1, (hs' j).1]; ring, by
      simp only [ContinuousMap.coe_mk, between_apply, (hs j).2, (hs' j).2]; ring⟩)
    (fun u j k h0 h1 => by
      exfalso
      by_cases hu : u = 1
      · have h : u ≠ 0 := hu ▸ one_ne_zero
        exact hn' j k ((between_eq_zero h0).2 h) ((between_eq_zero h1).2 h)
      · exact hab j k ((between_eq_zero h0).1 hu) ((between_eq_zero h1).1 hu))
    (fun u j s h0 h1 k => lt_of_le_of_ne ((between u (x j s) (x' j s)).2.1 k) fun h => by
      by_cases hu : u = 1
      · exact (hp' j s h0 h1 k).ne' ((between_eq_zero h.symm).2 (hu ▸ one_ne_zero))
      · exact (hxi j s h0 h1 k).ne' ((between_eq_zero h.symm).1 hu))
    (fun u j => by
      have t : ((j : ℕ) : ℝ) + 1 ∈ Ioo (0 : ℝ) ((d + 1 : ℕ) + 1) :=
        ⟨by positivity, add_lt_add_left (by exact_mod_cast j.2) 1⟩
      obtain ⟨h1, e1⟩ := hγ j.castSucc 1 (by simpa using t)
      obtain ⟨h2, e2⟩ := hγ j.succ 0 (by simpa using t)
      have e := mk_between_sideMiddle (hs' j).1 (hs' j).2 (e1.symm.trans (Eq.trans (by simp) e2)) u
      simp only [ContinuousMap.coe_mk, (hx j).1, (hx j).2]
      exact ⟨between_mem (sideMiddle_mem _) h1 u, between_mem (sideMiddle_mem _) h2 u, e⟩)
  refine ⟨⟨H', ?_, ?_⟩, fun u => (hH' u).1⟩
  · refine ContinuousMap.ext fun t => ?_
    obtain ⟨j, s, h, rfl⟩ := exists_piece_time t
    refine ((hH' 0).2 j s h).choose_spec.trans (Eq.trans ?_ (hγ₀ j s h).choose_spec.symm)
    simp only [ContinuousMap.coe_mk, between_zero]
  · refine ContinuousMap.ext fun t => ?_
    obtain ⟨j, s, h, rfl⟩ := exists_piece_time t
    refine ((hH' 1).2 j s h).choose_spec.trans (Eq.trans ?_ (hγ j s h).choose_spec.symm)
    simp only [ContinuousMap.coe_mk, between_one]

end MarkedSurface
