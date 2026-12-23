/-
Ribbons framed to the left in a drawing, and the blackboard framing.
-/
import Canon.Other.Proofs.Skein.RibbonDrawing
import Canon.Published2.ColouredRibbonGraph.Blackboard

/-!
# Ribbons framed to the left

In the drawings of the proofs a ribbon carries at each point a vector across its band. It is framed
to the left when this vector is parallel to the page and points to the left of the ribbon
(`Canon.Skein.IsFramedLeft`). The official ribbon graphs carry a normal vector on the front side of
the band.

## Main results

* `Published2.Links.RibbonGraph.forall_isFramedLeft_iff`: ribbons are framed to the left exactly
  when their bands are parallel to the page and have normals on their front side that give the
  blackboard framing.
* `Published2.Links.RibbonGraph.isFramedLeft_iff`: the same at one point.
-/

open CategoryTheory Set
open Canon.Skein (RibbonPoint IsFramedLeft coord)
open Published2.ColouredRibbonGraph (IsBlackboardFramed)
open RibbonGraphB (det3)
open scoped Manifold

universe v u

namespace Published2.Links.RibbonGraph

variable {C : Type u} [Category.{v} C]

/-- The coordinates of a vector of space. -/
noncomputable def coords (v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : ℝ × ℝ × ℝ :=
  (coord 0 v, coord 1 v, coord 2 v)

/-- The point of a ribbon with the normal vector `n`. -/
noncomputable def withNormal (d : RibbonPoint C (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (n : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  ((d.framed.proj 0, d.framed.proj 1, d.framed.proj 2), coords d.direction, n, d.colour)

/-- **Ribbons framed to the left have the blackboard framing.** -/
theorem forall_isFramedLeft_iff (S : Set (RibbonPoint C (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    (∀ d ∈ S, IsFramedLeft d) ↔ (∀ d ∈ S, coord 2 d.framed = 0) ∧
      ∃ n : RibbonPoint C (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → ℝ × ℝ × ℝ,
        (∀ d ∈ S, 0 < det3 (coords d.direction) (coords d.framed) (n d)) ∧
        IsBlackboardFramed (0, 0, 1) ((fun d => withNormal d (n d)) '' S, ∅) := by
  have key : ∀ (v w : ℝ × ℝ × ℝ) (a b : ℝ), det3 v w (a • (0, 0, 1) + b • v) =
      a * (v.1 * w.2.1 - v.2.1 * w.1) := fun v w a b => by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · refine fun h => ⟨fun d hd => (h d hd).1, fun _ => (0, 0, 1), fun d hd => ?_, ?_⟩
    · have := key (coords d.direction) (coords d.framed) 1 0
      rw [one_smul, zero_smul, add_zero, one_mul] at this
      exact this ▸ (h d hd).2
    · rintro _ ⟨d, -, rfl⟩
      exact ⟨1, one_pos, 0, by simp [withNormal]⟩
  · rintro ⟨h, n, hn, hb⟩ d hd
    obtain ⟨a, ha, b, hab⟩ := hb _ ⟨d, hd, rfl⟩
    have h1 := hn d hd
    rw [show n d = a • (0, 0, 1) + b • coords d.direction from hab, key] at h1
    exact ⟨h d hd, pos_of_mul_pos_right h1 ha.le⟩

/-- **A ribbon is framed to the left at a point** exactly when its band is parallel to the page
there and has a normal on its front side that gives the blackboard framing. -/
theorem isFramedLeft_iff (d : RibbonPoint C (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    IsFramedLeft d ↔ coord 2 d.framed = 0 ∧
      ∃ n, 0 < det3 (coords d.direction) (coords d.framed) n ∧
        IsBlackboardFramed (0, 0, 1) ({withNormal d n}, ∅) := by
  have h := forall_isFramedLeft_iff {d}
  simp only [mem_singleton_iff, forall_eq, image_singleton] at h
  exact h.trans (and_congr_right fun _ =>
    ⟨fun ⟨n, hn⟩ => ⟨n d, hn⟩, fun ⟨n, hn⟩ => ⟨fun _ => n, hn⟩⟩)

end Published2.Links.RibbonGraph
