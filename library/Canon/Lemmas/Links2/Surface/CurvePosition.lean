/-
Lemmas on transversal crossings of curves and on curves in minimal position.
-/
import Canon.Published2.CurvePosition
import Canon.Lemmas.Links2.Surface.LocalCrossing
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection

/-!
# Lemmas on the position of curves

* `crossAt_iff_exists_chart`: two curves cross at a point exactly when a plane chart about the
  point takes them to the two coordinate axes.
* `CrossAt.symm`, `CrossAt.image`, `CrossAt.exists_isolating`, `crossOnce_iff_crossAt`,
  `finite_inter_of_crossAt`: symmetry, invariance, isolation of crossings.
* `inMinimalPosition_iff_forall_le`, `inMinimalPosition_iff_forall_le_right`: minimal position as
  a minimum over isotopic curves.
-/

open Topology Set

namespace Published2.CurvePosition

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : Set X} {x : X}

/-- Two curves cross at `x` exactly when an open embedding of the plane sends the origin to `x`
and straightens them: the points sent into the first are those of the horizontal axis, the points
sent into the second those of the vertical axis. -/
theorem crossAt_iff_exists_chart : CrossAt a b x ↔ ∃ φ : ℝ × ℝ → X, IsOpenEmbedding φ ∧
    φ (0, 0) = x ∧ φ ⁻¹' a = {p | p.2 = 0} ∧ φ ⁻¹' b = {p | p.1 = 0} :=
  LocalCrossing.exists_crossOnce_iff_exists_chart

/-- Crossing at a point is symmetric in the two curves. -/
theorem CrossAt.symm (h : CrossAt a b x) : CrossAt b a x := by
  obtain ⟨⟨hxa, hxb⟩, U, hU, hxU, h⟩ := h
  exact ⟨⟨hxb, hxa⟩, U, hU, hxU, h.symm⟩

/-- The image of a crossing under an open embedding is a crossing. -/
theorem CrossAt.image {ι : X → Y} (hι : IsOpenEmbedding ι) (h : CrossAt a b x) :
    CrossAt (ι '' a) (ι '' b) (ι x) := by
  obtain ⟨⟨hxa, hxb⟩, U, hU, hxU, h⟩ := h
  refine ⟨⟨mem_image_of_mem _ hxa, mem_image_of_mem _ hxb⟩, ι '' U, hι.isOpenMap U hU,
    mem_image_of_mem _ hxU, ?_⟩
  rw [← image_inter hι.injective, ← image_inter hι.injective]
  exact h.image hι

/-- Crossing at a point is invariant under homeomorphisms. -/
theorem crossAt_image_homeomorph (e : X ≃ₜ Y) :
    CrossAt (e '' a) (e '' b) (e x) ↔ CrossAt a b x := by
  refine ⟨fun h => ?_, fun h => h.image e.isOpenEmbedding⟩
  simpa [image_image] using h.image e.symm.isOpenEmbedding

/-- A crossing is an isolated common point of the two curves. -/
theorem CrossAt.exists_isolating (h : CrossAt a b x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ a ∩ b ∩ U = {x} := by
  obtain ⟨⟨hxa, hxb⟩, U, hU, hxU, φ, -, hab, -, -⟩ := h
  have hx : x ∈ (a ∩ U) ∩ (b ∩ U) := ⟨⟨hxa, hxU⟩, hxb, hxU⟩
  refine ⟨U, hU, hxU, ?_⟩
  rw [show a ∩ b ∩ U = (a ∩ U) ∩ (b ∩ U) by ext; simp only [mem_inter_iff]; tauto, hab]
  rw [hab, mem_singleton_iff] at hx
  rw [hx]

/-- Two curves cross once exactly when they have a single common point and cross there. -/
theorem crossOnce_iff_crossAt :
    Surface.CrossOnce a b ↔ ∃ x, a ∩ b = {x} ∧ CrossAt a b x := by
  constructor
  · rintro ⟨φ, hφ, hab, ha, hb⟩
    exact ⟨φ (0, 0), hab, crossAt_iff_exists_chart.2 ⟨φ, hφ, rfl, ha, hb⟩⟩
  · rintro ⟨x, hab, h⟩
    obtain ⟨φ, hφ, rfl, ha, hb⟩ := crossAt_iff_exists_chart.1 h
    exact ⟨φ, hφ, hab, ha, hb⟩

/-- Two compact curves of a Hausdorff surface that cross at each of their common points have only
finitely many common points. -/
theorem finite_inter_of_crossAt [T2Space X] (ha : IsCompact a) (hb : IsCompact b)
    (h : ∀ x ∈ a ∩ b, CrossAt a b x) : (a ∩ b).Finite := by
  refine (ha.inter hb).finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  obtain ⟨U, hU, -, hUx⟩ := (h x hx).exists_isolating
  exact ⟨U, hU, by rw [inter_comm, hUx]⟩

/-- Minimal position as a minimum: two simple closed curves with finitely many common points are
in minimal position exactly when no two curves isotopic to them have fewer. -/
theorem inMinimalPosition_iff_forall_le : InMinimalPosition a b ↔
    Surface.IsSimpleClosedCurve a ∧ Surface.IsSimpleClosedCurve b ∧ (a ∩ b).Finite ∧
      ∀ a' b', Surface.IsotopicWithCompactSupport a a' → Surface.IsotopicWithCompactSupport b b' →
        (a ∩ b).encard ≤ (a' ∩ b').encard := by
  constructor
  · rintro ⟨ha, hb, hf, h⟩
    refine ⟨ha, hb, hf, fun a' b' ha' hb' => ?_⟩
    rw [h]
    exact Surface.geometricIntersection_le_encard_inter ha' hb'
  · rintro ⟨ha, hb, hf, h⟩
    exact ⟨ha, hb, hf, le_antisymm (Surface.le_geometricIntersection fun a' b' => h a' b')
      (Surface.geometricIntersection_le_encard_inter_self a b)⟩

/-- It is enough to move one of the two curves: they are in minimal position exactly when the
second has no isotopic copy with fewer points on the first. -/
theorem inMinimalPosition_iff_forall_le_right : InMinimalPosition a b ↔
    Surface.IsSimpleClosedCurve a ∧ Surface.IsSimpleClosedCurve b ∧ (a ∩ b).Finite ∧
      ∀ b', Surface.IsotopicWithCompactSupport b b' → (a ∩ b).encard ≤ (a ∩ b').encard := by
  rw [inMinimalPosition_iff_forall_le]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h b' hb' => h a b' (.refl a) hb', fun h a' b' ha' hb' => ?_⟩
  obtain ⟨b'', hb'', he⟩ := Surface.exists_isotopic_encard_inter_eq a b
  exact ((h b'' hb'').trans he.le).trans (Surface.geometricIntersection_le_encard_inter ha' hb')

end Published2.CurvePosition
