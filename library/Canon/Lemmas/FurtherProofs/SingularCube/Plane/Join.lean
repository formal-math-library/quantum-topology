/-
One surface between links after another.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SurfaceMoves

/-!
# One surface after another

Two surfaces between links, the second from the link where the first ends, are put one after the
other.  The map of the surface which results is the composite of their maps.

## Main definition

* `FurtherProofs.SingularCube.joinSurface`: one surface after the other.

## Main results

* `FurtherProofs.SingularCube.IsSurface.join`: **it is a surface**.
* `FurtherProofs.SingularCube.LinkGroups.exists_isMap_join`: **its map is the composite**.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The surface `D` up to the time `b`, and after it the surface `D'` with the time moved by `s`. -/
def joinSurface {Y : Type*} (D D' : Set (ℝ × Y)) (b s : ℝ) : Set (ℝ × Y) :=
  {p | p.1 ≤ b ∧ p ∈ D ∨ b < p.1 ∧ (p.1 + s, p.2) ∈ D'}

section Mem

variable {Y : Type*} {D D' : Set (ℝ × Y)} {b s : ℝ} {p : ℝ × Y}

theorem mem_joinSurface_of_le (hp : p.1 ≤ b) : p ∈ joinSurface D D' b s ↔ p ∈ D := by
  simp [joinSurface, hp, hp.not_gt]

theorem mem_joinSurface_of_lt (hp : b < p.1) :
    p ∈ joinSurface D D' b s ↔ (p.1 + s, p.2) ∈ D' := by
  simp [joinSurface, hp, hp.not_ge]

end Mem

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L L' L₁ : Set Y} {D D' : Set (ℝ × Y)} {a b a' b' s : ℝ}

section Join

variable (h : IsSurface U L₀ D a b L L₁) (h' : IsSurface U L₀ D' a' b' L₁ L') (hs : b + s = a')

include h h' hs

/-- Near the time `b` both surfaces are the product with the link in the middle. -/
theorem IsSurface.eventually_mem_joinSurface :
    ∀ᶠ u in 𝓝 b, ∀ y, ((u, y) ∈ joinSurface D D' b s ↔ y ∈ L₁) ∧ ((u, y) ∈ D ↔ y ∈ L₁) ∧
      ((u + s, y) ∈ D' ↔ y ∈ L₁) := by
  have hc : Tendsto (· + s) (𝓝 b) (𝓝 a') := hs ▸ (continuous_id.add continuous_const).tendsto b
  filter_upwards [h.eventually_right, hc.eventually h'.eventually_left] with u h₁ h₂ y
  refine ⟨?_, h₁ y, h₂ y⟩
  rcases le_or_gt u b with hu | hu
  · rw [mem_joinSurface_of_le (p := (u, y)) hu, h₁ y]
  · rw [mem_joinSurface_of_lt (p := (u, y)) hu, h₂ y]

/-- Up to the time `b` it is the first surface. -/
theorem IsSurface.mem_interior_joinSurface_of_le {t : ℝ} (ht : t ≤ b) :
    t ∈ interior {u | ∀ y, (u, y) ∈ joinSurface D D' b s ↔ (u, y) ∈ D} := by
  rw [mem_interior_iff_mem_nhds]
  rcases ht.eq_or_lt with rfl | ht
  · filter_upwards [h.eventually_mem_joinSurface h' hs] with u hu y
    exact (hu y).1.trans (hu y).2.1.symm
  · filter_upwards [eventually_lt_nhds ht] with u hu y
    exact mem_joinSurface_of_le (p := (u, y)) hu.le

/-- From the time `b` it is the second surface. -/
theorem IsSurface.mem_interior_joinSurface_of_ge {t : ℝ} (ht : b ≤ t) :
    t ∈ interior {u | ∀ y, (u, y) ∈ joinSurface D D' b s ↔ (u + s, y) ∈ D'} := by
  rw [mem_interior_iff_mem_nhds]
  rcases ht.eq_or_lt with rfl | ht
  · filter_upwards [h.eventually_mem_joinSurface h' hs] with u hu y
    exact (hu y).1.trans (hu y).2.2.symm
  · filter_upwards [eventually_gt_nhds ht] with u hu y
    exact mem_joinSurface_of_lt (p := (u, y)) hu

/-- The first part of the surface. -/
theorem IsSurface.join_left : IsSurface U L₀ (joinSurface D D' b s) a b L L₁ :=
  h.congr isOpen_interior (fun _ ht => h.mem_interior_joinSurface_of_le h' hs ht.2)
    fun _ ht y => (interior_subset ht y).symm

/-- The second part of the surface. -/
theorem IsSurface.join_right : IsSurface U L₀ (joinSurface D D' b s) b (b' - s) L₁ L' := by
  subst hs
  exact (IsSurface.comp_time (c := 1) (d := s) one_pos (by simpa using h')).congr isOpen_interior
    (fun _ ht => h.mem_interior_joinSurface_of_ge h' rfl ht.1) fun _ ht y => by
      simpa using (interior_subset ht y).symm

/-- **One surface after the other** is a surface if it has no closed components. -/
theorem IsSurface.join (he : ∀ A, IsClosed A → IsClosed ((joinSurface D D' b s ∩
      Icc a (b' - s) ×ˢ univ) \ A) → A ⊆ joinSurface D D' b s ∩ Ioo a (b' - s) ×ˢ univ → A = ∅) :
    IsSurface U L₀ (joinSurface D D' b s) a (b' - s) L L' := by
  have h₁ := h.join_left h' hs
  have h₂ := h.join_right h' hs
  refine ⟨h₁.lt.trans h₂.lt, fun {p} hp => ?_, fun {p} hp => ?_, h₁.eventually_left,
    h₂.eventually_right, fun {A} => he A⟩
  all_goals rcases le_total p.1 b with hb | hb
  exacts [h₁.isSubmanifoldAt ⟨hp.1, hb⟩, h₂.isSubmanifoldAt ⟨hb, hp.2⟩, h₁.mem_iff ⟨hp.1, hb⟩,
    h₂.mem_iff ⟨hb, hp.2⟩]

end Join

/-- **The map of one surface after another** is the composite of their maps, up to sign. -/
theorem LinkGroups.exists_isMap_join (T : LinkGroups U L₀) {m : T.Group L →+ T.Group L₁}
    {m' : T.Group L₁ →+ T.Group L'} (h : T.IsMap D a b L L₁ m) (h' : T.IsMap D' a' b' L₁ L' m')
    (hs : b + s = a') (hD : IsSurface U L₀ (joinSurface D D' b s) a (b' - s) L L') :
    ∃ m'', T.IsMap (joinSurface D D' b s) a (b' - s) L L' m'' ∧
      ∃ u : ℤˣ, ∀ x, m' (m x) = u • m'' x := by
  obtain ⟨m'', hm''⟩ := T.exists_isMap hD
  have h₁ := T.isSurface h
  have h₂ := T.isSurface h'
  exact ⟨m'', hm'', h.exists_apply_eq (d := s) (by rwa [hs, sub_add_cancel]) hm'' isOpen_interior
    isOpen_interior (fun _ ht => h₁.mem_interior_joinSurface_of_le h₂ hs ht.2)
    (fun _ ht => h₁.mem_interior_joinSurface_of_ge h₂ hs ht.1) (fun _ ht => interior_subset ht)
    fun _ ht => interior_subset ht⟩

end FurtherProofs.SingularCube
