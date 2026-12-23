/-
Three discs glued along their boundary circles, triangulated.
-/
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# Three discs on a circle

The simplest closed simple polyhedron with a singular circle: three discs with one boundary circle.
On the basis vectors `e₀, …, e₄` of `ℝ⁵` the circle is the boundary of the triangle `e₀ e₁ e₂`, the
discs are this triangle and the cones over the circle with the apices `e₃` and `e₄`.

## Main definitions

* `FurtherTheory.ThreeDiscs.threeDiscs`: the triangulated polyhedron.
* `FurtherTheory.ThreeDiscs.discOf`: the disc of a triangle.

## Main results

* `FurtherTheory.ThreeDiscs.isSingularEdge_iff`: the singular edges are the sides of the circle.
-/

open Set Geometry Geometry.SimplicialComplex SpineModels

noncomputable section

namespace FurtherTheory.ThreeDiscs

/-- A set of labels spans a face: at most three labels, the two apices not together. -/
def IsCell (u : Finset (Fin 5)) : Prop :=
  u.Nonempty ∧ u.card ≤ 3 ∧ ¬(3 ∈ u ∧ 4 ∈ u)

instance : DecidablePred IsCell := fun u => by unfold IsCell; infer_instance

/-- The labels on the circle. -/
abbrev circle : Finset (Fin 5) :=
  {0, 1, 2}

/-- The abstract complex. -/
def cells : PreAbstractSimplicialComplex (Fin 5) where
  faces := {u | IsCell u}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun h => hs.2.2 ⟨hts h.1, hts h.2⟩⟩⟩

/-- Three discs with one boundary circle, in `ℝ⁵`. -/
def threeDiscs : SimplicialComplex ℝ (Fin 5 → ℝ) :=
  realise cells

theorem image_mem_faces {u : Finset (Fin 5)} : u.image corner ∈ threeDiscs.faces ↔ IsCell u :=
  image_corner_mem_faces_iff

theorem mem_faces {t : Finset (Fin 5 → ℝ)} :
    t ∈ threeDiscs.faces ↔ ∃ u, IsCell u ∧ u.image corner = t :=
  mem_faces_realise_iff

theorem finite_faces : threeDiscs.faces.Finite :=
  finite_faces_realise cells

/-- The disc of a triangle: `0` for the middle one, `1` and `2` for the cones. -/
def discOf (t : Finset (Fin 5 → ℝ)) : Fin 3 :=
  if corner 3 ∈ t then 1 else if corner 4 ∈ t then 2 else 0

/-- The edge of two labels is singular when its labels lie on three triangles. -/
theorem isSingularEdge_corner {a b : Fin 5} : threeDiscs.IsSingularEdge (corner a) (corner b) ↔
    a ≠ b ∧ a ∈ circle ∧ b ∈ circle := by
  have hset : {t | t ∈ threeDiscs.faces ∧ t.card = 3 ∧ corner a ∈ t ∧ corner b ∈ t} =
      ↑((Finset.univ.filter fun u : Finset (Fin 5) =>
        IsCell u ∧ u.card = 3 ∧ a ∈ u ∧ b ∈ u).image fun u => u.image corner) := by
    ext t
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hc, ha, hb⟩
      obtain ⟨u, hu, rfl⟩ := mem_faces.1 ht
      rw [Finset.card_image_of_injective _ corner_injective] at hc
      exact ⟨u, ⟨hu, hc, by simpa [corner_injective.eq_iff] using ha,
        by simpa [corner_injective.eq_iff] using hb⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hc, ha, hb⟩, rfl⟩
      exact ⟨image_mem_faces.2 hu, by rwa [Finset.card_image_of_injective _ corner_injective],
        Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
  rw [IsSingularEdge, hset, encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ (Finset.image_injective corner_injective),
    corner_injective.ne_iff]
  have key : ∀ a b : Fin 5, (a ≠ b ∧ 3 ≤ (Finset.univ.filter fun u : Finset (Fin 5) =>
      IsCell u ∧ u.card = 3 ∧ a ∈ u ∧ b ∈ u).card) ↔
        a ≠ b ∧ a ∈ circle ∧ b ∈ circle := by
    decide +kernel
  rw [← key a b]
  exact and_congr_right fun _ => Nat.ofNat_le_cast

/-- **The singular edges** are the sides of the triangle on the circle. -/
theorem isSingularEdge_iff {w x : Fin 5 → ℝ} : threeDiscs.IsSingularEdge w x ↔
    w ≠ x ∧ w ∈ ({corner 0, corner 1, corner 2} : Set (Fin 5 → ℝ)) ∧
      x ∈ ({corner 0, corner 1, corner 2} : Set (Fin 5 → ℝ)) := by
  have mem : ∀ a : Fin 5, corner a ∈ ({corner 0, corner 1, corner 2} : Set (Fin 5 → ℝ)) ↔
      a ∈ circle := fun a => by
    simp [corner_injective.eq_iff]
  constructor
  · intro h
    obtain ⟨t, ht, -, hw, hx⟩ := encard_ne_zero.1 fun h0 => absurd (h0 ▸ h.2) (by norm_num)
    obtain ⟨u, -, rfl⟩ := mem_faces.1 ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := isSingularEdge_corner.1 h
    exact ⟨corner_injective.ne h1, (mem a).2 h2, (mem b).2 h3⟩
  · rintro ⟨h, hw, hx⟩
    obtain ⟨a, rfl⟩ : ∃ a, corner a = w := by rcases hw with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b, corner b = x := by rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    exact isSingularEdge_corner.2 ⟨fun e => h (e ▸ rfl), (mem a).1 hw, (mem b).1 hx⟩

end FurtherTheory.ThreeDiscs
